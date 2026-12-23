<a id="alienos-networking--proven-egress-specification-os_net_access--os_net_"></a>
# AlienOS Networking & Proven Egress Specification (`os.net_access` + `os.net_*`)

- **Status:** Shipped / Archived Historical Design Record (v31.0 landed on `main`; extended and superseded for newer transports by [AlienOS Networking v2](alien-os-networking-v2-design.md) and [v3](alien-os-networking-v3-design.md); live docs: [`docs/os-networking.md`](../../os-networking.md)).
- **Scope:** capability-addressed, non-POSIX AlienOS networking: (1) zero-import decision kernel [`lib/os/net_access.aln`](../../../lib/os/net_access.aln) (44 functions) extracted via `build/alien-lean` into `bench/verify/os/OsNetAccessExtracted.lean` (**510 public / 532 total** theorems across `OsNetAccessSafety`, `OsNetAccessObligations`, `OsNetAccessBridge`, `AlienOsNetCert`).
  - (2) `NetBroker` (`lib/os/net_core*.aln`) enforcing `K1..K18`; (3) backends `native`, `native-vmm`, `host`, `browser-live`, `mock`; (4) certified per-boot policy `AOSN1` v3.
- **Companion specifications:** [AlienFS & Proven Access](alien-fs-proven-access-design.md) (shared spine), [AlienOS App API & SDK](../../os.md), Networking v2 and v3 (above).
- **Shared spine & hard boundaries:** `ACC_MAX_ID = 4503599627370495` (`2^52 - 1`), saturating counters (never wrap), closed 6-bit sink ABI (`SINK-LOCAL=1`, `SINK-UI-RENDER=2`, `SINK-IPC-LOCAL=4`, `SINK-NET-LOOPBACK=8`, `SINK-NET-EXTERNAL=16`, `SINK-AI-AGENT=32`; v1 grants use `16`), `DomainState` + `DomainProvLock[dom_id]`, canonical domain registry (`1..13`, `33=timed`, `46=nic_drv`), `CRYPTO_HITS = 0`, Wave R0 caps (`<= 2,000` LOC/file, `<= 150` LOC/fn, 0 waivers).

## 0. Review Resolution Map

Archived: review rounds 1-29 (final `v31.0`, incl. the FLOW rank-3 guard locator `F0 -> F1b`) are folded into the specification below.

## 1. Thesis, Threat Model & Proof Boundary

- **1.1 Why Capability-Addressed Networking:** removes five POSIX hazards by construction: **no ambient authority** (every request, listener and object export needs a live kernel-held `NetCap` naming host pattern, port range, scheme/zone/sink sets, TLS mode and quotas); **unified resolve-classify-dial** (every DNS answer classified by `os-net-zone-v4` / `os-net-zone-v6`, only the exact classified literal dialed).
  - **Broker-owned redirects (`K13`):** cross-origin hops permanently strip credentials, headers and bodies and re-authorize; **unified storage-network provenance** (egress checks live `DomainState`, ingress merges before observation); **opt-in profiles** (`T0` links `0 B` of networking, `T1` zero crypto).
- **1.2 Trust Model, Adversaries, Guarantees & Non-Goals:**
  - **TCB:** Layer-0 kernel, `os.access`, `os.net_access`, `NetBroker`, read-only crypto modules, pinned `AOSP1` / `AOSN1` boot policies, plus per-backend TCB (`MMU + IOMMU` on `native`, reference VMM on `native-vmm`, host OS/ACR on `host`, host browser on `browser-live`).
  - **Guarantees (`G1..G8`):** `G1` no ambient authority; `G2` destination zone confinement; `G3` provenance-gated egress; `G4` TLS peer authentication before payload; `G5` single-use `ONESHOT` burn at commit; `G6` chain-sticky redirect safety; `G7` ingress provenance merge before observation; `G8` bounded revocation/quarantine tail.
  - **Non-goals:** availability against peers/on-path attackers/`nic_drv`, traffic-analysis timing/size side channels, covert timing of permitted requests.
- **1.3 Proof Boundary:** mechanically verified (`OsNetAccessSafety.lean`): `N1..N19` and witnesses `NW1..NW19` over extracted `lib/os/net_access.aln`, plus cross-module provenance bridge `N17` in `OsNetAccessBridge.lean`. Stateful broker invariants `K1..K18` are enforced by `os.net_core` and adversarial tests:
  - `K1` single egress reservation+claim (`H-TX`), `K2` ingress merge before exposure, `K3` burn at commit (`S4`), `K4` exact classified-literal dial, `K5` zero blocking I/O under Ranks 4-8/`IfcQueueLock`, `K6` 9-tuple epoch binding on `ConnRecord`, `K7` hierarchical connection ledgers, `K8` reboot-only quarantine, `K9` canonical 8-hop ancestor words.
  - `K10` TLS session gate before payload, `K11` strict DNS all-answers validation, `K12` copy-out from DMA before parsing, `K13` chain-sticky redirect re-authorization, `K14` `ONESHOT` continuation projection, `K15` TLS leaf key consistency, `K16` closed mint paths (boot `AOSN1` + `net-derive`), `K17` single-transaction delivery publication with provenance merge, `K18` bidirectional DMA-vs-NetBroker pool exclusion.
- **1.4 Principals & Domain Registry:** AlienFS canonical domain IDs (`1..13`, plus `33 = timed` and `46 = nic_drv` for HW-HAL). `alien-browser` (`dom = 5`) is a single AlienOS principal; tabs are isolated inside AlienBrowser (per-tab `TabFetchTicket` in v2/v3). `NetBroker` lives in the kernel TCB (`dom = 1`) on native targets.

## 2. Profiles, Backends, Modules & Import Closures

- **2.1 Network Profiles:** **`T0`**: `0 B` static net RAM, zero `os.net*` modules. **`T1`**: Ethernet, ARP, IPv4, ICMPv4, UDP on `ZONE-LAN` only, certified host map, zero crypto, `<= 16,384 B` static net RAM. **`T1-TLS`**: deferred to v2/v3.
  - **`T2` / `T3-HW`**: `native` / `native-vmm` (connected UDP + DNS over UDP in v1; native TCP/IPv6/TLS in v2/v3) and `host` (HTTP/1.1 + TLS 1.3 + DoH). **`T3-Wasm`**: `browser-live` (HTTPS `REQUEST` over host `fetch`, reduced guarantees) and `mock` (full deterministic simulation incl. flows).
- **2.2 Transport Backends & v1 Feature Matrix:** separates IPv4 literal dialing (`native`/`native-vmm`/`host`), DNS resolution (UDP/DoH), HTTP/1.1, TLS 1.3 (`host` in v1; native in v2/v3), `flow-export` (`host`/`mock`), and reduced browser-live `fetch`.
- **2.3 Module Inventory:** `lib/os/net_*.aln`: `os.net_access` (zero-import extracted kernel), `os.net_abi`, `os.net_url`, `os.net_profiles`, `os.net_l2l3`, `os.net_dns`, `os.net_http1`, `os.net_flow`, `os.net_core_state`, `os.net_core_ifc`, `os.net_core_pipe`, `os.net_core_t1`, `os.net_core`, `os.net_client`, `os.net_virtio`, `os.net_native_loop`, `os.net_tls_host`, `os.net_host_loop`, `os.net_entropy_host`, `os.net_mock`, `os.net_wasm_port`, `os.net_wasm`.
- **2.4 Exact Import Closures per Profile:** enforced by `tests/os/net/run_os_net_modularity_test.aln` against manifests in `tests/fixtures/os_net_closures/` (`T0` zero net imports, `T1` zero crypto/host/wasm/browser imports, `T2-host` zero native/virtio/wasm imports, `T3-Wasm` zero native/acr/host imports).
- **2.5 Deferred Items & Companion Prerequisites:** native TCP, native IPv6/NDP, HW-HAL `LinkBackend` & resume, `T1-TLS`, duplex `wss://`/`alnr://`, QUIC/HTTP/3, HTTP/2, native TCP server, `SINK-NET-LOOPBACK = 8` and AlienBrowser `TabFetchTicket` were deferred in v1 and landed in v2/v3.

<a id="3-proven-networking-libos_net_accessaln"></a>
## 3. Proven Networking: `lib/os/net_access.aln`

- **3.1 Encodings:** all decision roots take scalar fixnum-domain inputs (`inFix61`, `[0, ACC_MAX_ID]` for counters/epochs/timestamps, bitmasks for zones/schemes/sinks/ops/flags, 8-hop ancestor words `h0..h7` for `os-net-chain-alive`).
- **3.2 Kernel State:** pure stateless predicates evaluated by `NetBroker` over live snapshots of `NetCapRecord`, `DomainState`, `ConnRecord`, and `IfcState`.
- **3.3 Normative Reference Source:** the 44-function zero-import kernel is checked in verbatim at `lib/os/net_access.aln` and extracted without edits into `bench/verify/os/OsNetAccessExtracted.lean`.
- **3.4 Lean 4 Theorems & Witnesses:** `bench/verify/os/OsNetAccessSafety.lean`, `OsNetAccessObligations.lean`, `OsNetAccessBridge.lean`, `AlienOsNetCert.lean` (**510 public / 532 total**, `0 sorry`):
  - `N1_lifecycle_and_quarantine`, `N2_zone_classification` (against independent literal `ZoneSpec`), `N3_zone_sink_confinement`, `N4_provenance_egress`, `N5_tls_session_gate`, `N6_scheme_port_host`, `N7_untrusted_confinement`, `N8_derive_attenuation`, `N9_redirect_policy`, `N10_stream_liveness_and_quota`.
  - `N11_flow_pairing`, `N12_quota_no_overflow`, `N13_chain_alive_canonical`, `N14_listen_accept`, `N15_admin_supervisor_only`, `N16_deny_by_default_bounds`, `N17_prov_rule_matches_os_access`, `N18_revoke_authority`, `N19_relational_clauses`, plus witnesses `NW1..NW19`.

### 3.5 Extraction & Verification Pipeline

Extracted via `build/alien --expand-macros` + `build/alien-lean --module OsNetAccessExtracted --import-prelude`, checked by `make verify-aliennet` (`bench/verify/run_verify.aln --verify-acr-file`) with `#print axioms` audits and semantic mutation kills in `tests/run_os_net_access_test.aln`.

## 4. NetBroker Semantics

### 4.1 Global Lock Order, Reservations, Claims & the No-I/O Rule

Total lock order across AlienFS, AlienNet and HW-HAL, acquired strictly in ascending rank, with zero blocking I/O under AlienNet locks (`K5`):
1. `StoreCoordinator` (AlienFS); 2. `DeliveryGate` (AlienFS); 3. `SpaceCommitBarrier[space_id]` (AlienFS).
4. `NetCoordinator` (AlienNet mutex: mint/derive/revoke/admin); 5. `NetDeliveryGate` (AlienNet writer-preferring RW: shared operational cuts; exclusive quarantine/reset/publish).
6. `ConnBarrier[id]` (per `OpRecord`/`ConnRecord`/`ResolveRecord`); 7. `NetSlotLock` (RW over `NetCapTable` & ledgers); 8. `DomainProvLock[dom_id]` (shared AlienFS/AlienNet provenance lock).
9. `AOSK -> Log/AOSB` (AlienFS) or `IfcQueueLock[ifc, q]` (AlienNet non-blocking NIC ring/doorbell cut); 10. HW-HAL device locks (after Rank 9).

- **4.2 `NetOutcome` ABI & Milestones:** every non-blocking service call returns a typed `NetOutcome` (`NetOk`, clean pre-commit failure, reset, or indeterminate after transport contact); `K17` single-transaction publication merges ingress provenance before any caller-visible status/header/body byte is released.
- **4.3 Outbound Request Lifecycle (`net-request`, `net-open`):** `S0` validate URL/headers/staging copy, `S1` cache lookup, `S2` resolver query if needed, `S3` classify all answers + route selection, `S4` commit & `ONESHOT` burn (`K3`), `S5` dial exact literal (`K4`), `S6` TLS session gate (`K10`), `S7` `H-TX` claimed writes (`K1`), `S8` RX copy-out + provenance merge (`K2`/`K17`), `S9` orderly close / redirect hop (`K13`).
- **4.4 AlienFS `flow-export` Composition (`net-flow-export`):** composes a `CAP-FLAG-ONESHOT | CAP-FLAG-SCOPED-OBJ` AlienFS picker `ObjectCap` (`cap_kind = 2`, pinned `cid`, `sinks = 16`) with an HTTPS `NetCap` (`flow_method in {PUT, POST}`, exact `flow_path`, `max_redirects = 0`).
  - `F0` returns an opaque rank-3 guard locator (`FsOwnerLookup`), `F1b` locks rank-3 before ranks 5..8, and `FsChunkCheck` authorizes per-chunk streaming with atomic burn at commit.
- **4.5 Ingress Provenance, FLOW Labels & DMA Exclusion:** `os-acc-hwm-recv` on every received peer/resolver outcome (`K17`); `K18` bidirectional DMA-vs-NetBroker pool separation, so no delivery-eligible domain shares DMA memory with untrusted NIC rings.
- **4.6 Derivation, Revocation, Ledgers, Leases & Application Policies:** `net-derive` enforces strict monotone attenuation (`N8`, `depth < 8`, `target_slots < 128`) and hierarchical ledgers (`K7`); `net-revoke` bumps `slot_epoch` (`N18`), immediately invalidating descendant chains (`N13`).
- **4.7 Network Quarantine:** one-way terminal quarantine (`K8`, reboot-only exit in v1) under exclusive `NetDeliveryGate` halts new reservations/claims and drains in-flight records.
- **4.8 Listeners & Loopback (Deferred):** reserved in `os.net_access` (`N14`) in v1; implemented in v3.
- **4.9 Service Calls, Handles & Permission Matrix:** Tier-2 non-blocking `os.sys` calls (`net-request`, `net-open`, `net-send`, `net-recv`, `net-poll`, `net-close`, `net-flow-export`, `net-derive`, `net-revoke`, `net-admin`) on principal-bound `(handle, handle_gen)` pairs (foreign handle -> `ERR_PERM`).

## 5. Naming, Resolution & Address Classification

- **5.1 Canonical URLs (`os.net_url`):** strict RFC 3986 parser rejecting userinfo, non-ASCII/unnormalized hosts, invalid ports, and ambiguous paths.
- **5.2 Host Patterns:** exact hostnames and single leading wildcard labels (`*.example.com`) against canonical lowercase hostnames; IP literals never match hostname wildcards.
- **5.3 Resolution:** certified host map and bounded DNS cache first (`S1`), then certified resolvers (`S2`) under hardened `DnsOpts` (`K11`) requiring **all** answers to pass zone classification before admission (`S3`).
- **5.4 Classification Rules:** extracted `os-net-zone-v4` / `os-net-zone-v6` (`0 = ZONE-DENY`, `1 = ZONE-LOOPBACK`, `2 = ZONE-LAN`, `3 = ZONE-PUBLIC`) plus native on-link effective-zone reclassification (`pipe-effective-zone-v4`), blocking IMDS (`169.254.169.254`, `fd00:ec2::254`, `fd20:ce::254`), unspecified, multicast, and reserved ranges.

## 6. Transport Security & Protocol Adapters

### 6.1 TLS Policy

TLS 1.3 only (`tls_ver = 13`, `resumed = 0`, ALPN checked, `N5`) across modes `1 = CA`, `2 = CA+PIN`, `3 = PIN-only`, with optional hybrid PQ KEX (`kex_policy`).

- **6.2 `host` Backend Adapter (Exact Read-Only Calls):** consumes `lib/acr_net.aln` and `lib/acr_tls.aln` strictly read-only (`CRYPTO_HITS = 0`), enforcing `K4` literal dialing and `K15` parsed-leaf key consistency between CertificateVerify and SAN/pin checks.

### 6.3 Native TLS Prerequisite: `TlsSansIoPort` (Crypto-Owned Request)

Specified as a v1 prerequisite; implemented in v2 and upgraded to `TlsSansIoPortV2` in v3.

- **6.4 HTTP/1.1 Adapter (`os.net_http1`):** pure bounded client codec (`<= 64 KiB` response head) enforcing `K13` per-hop redirect re-authorization and chain-sticky cross-origin stripping (`N9`).
- **6.5 Duplex TLS Adapters (Deferred):** implemented as `wss://` (`os.net_ws*`) and `alnr://` (`os.net_alnr*`) in v2.

### 6.6 L2, L3 & UDP Rules (`native`, `native-vmm`)

Bounded Ethernet II, ARP (on-link certified subnet only), IPv4 (no fragments/options), minimal ICMPv4 error handling, and connected UDP endpoints (`os.net_l2l3`).

- **6.7 Native TCP (Deferred):** implemented in v2 (`os.net_tcp_access`, `os.net_tcp`), with the native TCP server in v3.

## 7. NIC Driver Isolation & Recovery (`native`, `native-vmm`)

### 7.1 Authority, Data Path & Completion Protocol

Untrusted Ring-3 `nic_drv` (`dom = 46`, zero NetCaps) has zero policy authority; `NetBroker` copies every RX frame out of DMA into private memory (`K12`) and validates completion generations before parsing.

### 7.2 Fault Handling & Teardown Order

Faults fence the interface under exclusive `NetDeliveryGate` and wait for confirmed IOMMU/device teardown before releasing DMA frames; faults are terminal in v1 (automatic checked-post resume added in v2/v3).

- **7.3 `native-vmm` (Reference VMM) Contract:** uses the software DMA aperture of [`alien-os-smp-net.md`](alien-os-smp-net.md) on KVM guests.
- **7.4 Platforms Without an Enforceable DMA Boundary:** non-IOMMU `T1` boards link the frame driver into the kernel TCB with static pool-only programming and explicit board qualification.

### 7.5 Power Transitions

Interfaces are suspended/quiesced through the ordered fence before platform power state transitions.

## 8. Browser Wasm Backends (`T3-Wasm`)

- **8.1 Confinement:** single-thread Wasm32 with zero native/ACR/OS-socket imports (`tests/fixtures/os_net_closures/t3_wasm_prod.txt`).
- **8.2 `browser-live` (Reduced Guarantees):** HTTPS `REQUEST` through host `fetch()` (`credentials: "omit"`, `redirect: "error"`), disclosing that the host browser controls DNS/IP/TLS and Private Network Access; `<= 12.3125 MiB` working set.
- **8.3 `mock`:** deterministic pure simulation covering all of `S0..S9` and `flow-export` offline.

## 9. `AOSN1` Certified Network Policy

- **9.1 Wire Layout (Version 3):** canonical little-endian binary policy (`"AOSN1POL"`, `version = 3`, global flags, domain, interface, resolver, host-map and grant rows) with its SHA-256 digest bound into `AOSP1` / boot manifests.
- **9.2 Boot Validator (`os.net_profiles`, All Rules Fail-Closed):** `V1..V15` at boot: canonical version/flags, strictly sorted unique IDs, domain registry membership (`V6`), `allow_loopback = 0`, single native interface (`V11`), `PLAIN` LAN confinement (`V9`), and cross-checks against `AOSP1`.
- **9.3 Canonical Demo Policies & Certified Properties:** pinned demo policies (`t0`, `t1`, `t2h`, `t3w`) certified by `AlienOsNetCert.lean`. **9.4 Runtime Changes:** policies are immutable for a boot; updates require reboot/policy rollover.

## 10. Flagship Flows

- **10.1 AlienPic Single-Photo Upload (AlienFS + AlienNet):** `files` mints one `ONESHOT | SCOPED-OBJ` `ObjectCap` (`cid`-pinned, `sinks = 16`); `alien-pic` calls `net-flow-export` through `NetBroker`, which burns the picker cap atomically at commit and streams the verified photo over HTTPS without widening domain provenance.
- **10.2 AlienBrowser Chrome (Single Principal):** `alien-browser` (`dom = 5`) mediates all outbound HTTPS fetches through `NetBroker` under `ZONE-PUBLIC`-only grants (`N7` / `AOSN1`), merging ingress provenance into `dom = 5`.

## 11. Error Codes

17 canonical `os.sys` error codes (`net-err-codes` in `lib/os/net_abi.aln`), including `ERR_PERM`, `ERR_RIGHTS`, `ERR_INVAL`, `ERR_STATE`, `ERR_LIMIT`, `ERR_SIZE`, `ERR_CORRUPT`, `ERR_NOSYS`, `ERR_NET_RESET`, `ERR_NET_TIMEOUT`, `ERR_NET_PROTO`, and `ERR_NET_DNS`.

## 12. Performance & Footprint Targets (Provisional Until Measured in `anet-5`)

- **12.1 Measured Native `-O2` + Typed Alien-S S2 Results (`anet-5`):** continuously verified by `bench/alien_os/aliennet_bench.aln --check` (in `make test-aliennet`); superseded for v3 comparative benchmarking by `bench/os_net/run_bench.aln`.

## 13. Verification Matrix & Partitioned 6-Track Roadmap

- **13.1 Verification Matrix:** `make verify-aliennet` (Lean 4 `OsNetAccess*` + `AlienOsNetCert`) and `make test-aliennet` (`tests/run_os_net_access_test.aln`, `tests/os/net/run_os_net_modularity_test.aln`, `tests/run_aliennet_{l2l3,dns,http,flow_exec,mock,test}.aln`, `tests/os/net/run_os_net_proto_test.aln`).
- **13.2 Tracks (Disjoint File Ownership):** all six v1 tracks (`anet-0` through `anet-5`) landed on `main`, extended by v2 (`anet-v2-0..4`) and v3 (`anet-v3-0..5`).

## Appendix A: Normative Structs, Encodings & Verified Golden Vectors

- **A.1 Core Structs:** `NetCapRecord`, `ConnRecord`, `OpRecord`, `ResolveRecord`, `IfcState`, `FsOwnerLookup`, `NetResponseHead`, `NetOutcome` live in `lib/os/net_abi.aln` and `lib/os/net_core_state.aln`.
- **A.2 Encodings:** fixed little-endian binary encodings for `AOSN1` v3 records, bitmasks, and canonical 8-hop ancestor words.
- **A.3 Verified Golden Vectors:** pinned policy SHA-256 digests and wire golden vectors live in `bench/verify/os/AlienOsNetCert.lean` and `tests/run_os_net_access_test.aln`.
- **A.4 Address Classification Matrix (70 Normative Vectors):** all 70 IPv4/IPv6 zone-classification vectors (`NW11`) are kernel-verified in `bench/verify/os/OsNetAccessSafety.lean` and tested in `tests/run_os_net_access_test.aln`.
- **A.4a Normative Zone Prefix Table (the source of `ZoneSpec`):** independent hand-transcribed table verified in `OsNetAccessSafety.lean`:
  - IPv4: `0.0.0.0/8`, `10.0.0.0/8`, `100.64.0.0/10`, `127.0.0.0/8`, `169.254.0.0/16`, `172.16.0.0/12`, `192.168.0.0/16`, multicast/reserved.
  - IPv6: `::/128`, `::1/128`, `::ffff:0:0/96`, `64:ff9b::/96`, `fc00::/7`, `fd00:ec2::254`, `fd20:ce::254`, `fe80::/10`, `ff00::/8`, `2000::/3` minus documentation/special prefixes.
- **A.5 Redirect Truth Table (`os-net-redirect-step`):** exact RFC 9110 handling of `301`/`302`/`303`/`307`/`308`, `max_redirects <= 5`, HTTPS-only scheme preservation, chain-sticky cross-origin safe-method/empty-body stripping (`N9`).
- **A.6 `T1` Static Network Data Layout (Page-Mapped, Allocated at Init):** fixed `<= 16,384 B` static layout for `T1` IPv4/ARP/UDP pools, a single interface record, the `next_open_not_before` pacing word, and RX/TX frame buffers.
- **A.7 Per-Root Input Domains (`N16`):** complete scalar outer-bound domains checked by `N16_deny_by_default_bounds` in `bench/verify/os/OsNetAccessSafety.lean`.
- **A.8 Witness Argument Tuples (`NW1..NW10`, `NW12..NW19`):** executable `by decide` positive and negative witness tuples verified in `bench/verify/os/OsNetAccessSafety.lean` and `OsNetAccessObligations.lean`.
