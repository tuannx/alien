<a id="alienos-networking-os_net_"></a>
# AlienOS Networking (`os.net_*`)

> **Related docs:** [AlienOS Guide](os.md) · [AlienOS Internals](os-internals.md) · [Wireless Guide](os-wireless.md) · [AlienOS Boot](os-boot.md) · [Cryptography](cryptography.md) · [Historical Design Specs](designs/os/alien-os-networking-v3-design.md)

AlienOS networking is a capability-enforced, zero-ambient-authority stack spanning isolated microkernel domains, userspace protocol modules, browser `wasm32` bridges, and `/dev/kvm` VirtIO-Net guests. Socket dials, listener binds, loopback transfers, DNS resolution, and interface state transitions are gated by pure scalar decision kernels checked with Lean 4.36.0 proofs and integration tests.

## Core Architecture

- **Capability Policy & Wire Format (`AOSN1` v3-v7):**
  - The 44-function zero-import decision kernel ([`lib/os/net_access.aln`](../lib/os/net_access.aln)) enforces zone separation (`LOOPBACK`, `LAN`, `WAN`), grant masks, rate and connection limits, and provenance confinement (`SINK-NET-LOOPBACK = 8`, `SINK-NET-EXTERNAL = 16`).
  - `AOSN1` v6-v7 policies unify IPv4/IPv6 interface descriptors, non-overlapping listener grants (`ListenGrantSpec`), loopback bindings (`LoopbackBindSpec`), and wireless extensions under strict least-version validation.
- **Transport, TLS 1.3, QUIC v1 & HTTP/2-3:**
  - Pure-Alien IPv6/NDP ([`lib/os/net_ipv6.aln`](../lib/os/net_ipv6.aln)), client TCP ([`lib/os/net_tcp.aln`](../lib/os/net_tcp.aln), [`lib/os/net_tcp_access.aln`](../lib/os/net_tcp_access.aln)), server TCP ([`lib/os/net_tcp_srv.aln`](../lib/os/net_tcp_srv.aln)), sans-I/O native TLS 1.3 ([`lib/os/net_tls_native.aln`](../lib/os/net_tls_native.aln)), QUIC v1 and HTTP/3 with static QPACK ([`lib/os/net_h3.aln`](../lib/os/net_h3.aln)), HTTP/2, WebSocket, and `ALNR` duplex codecs.
  - Hardened DoH and DoT resolution binds pending DoH requests to `(resolver_id, conn_gen, stream_id, policy_epoch, net_ep)` and DoT queries to unique per-connection transaction IDs and interface epochs, re-verifying completed cache evidence fail-closed at route admission.
- **HW-HAL Link Backend & Browser `T3-Wasm` Bridge:**
  - [`lib/os/net_hal_link.aln`](../lib/os/net_hal_link.aln) connects networking to the HW-HAL link layer with atomic admission rundown, per-buffer release and scrub ledgers, and rank-ordered locking (Ranks 1-10, lock-free IRQ fault intake).
  - [`lib/browser/net_tab.aln`](../lib/browser/net_tab.aln) and [`lib/browser/net_svc.aln`](../lib/browser/net_svc.aln) enforce per-tab origin confinement, strict CORS safelists, and host-authenticated capability slots for `wasm32` browser tabs.
- **SMP + VirtIO-Net `/dev/kvm` Guests:**
  - Multi-vCPU x86-64 guests ([`examples/alien_os/smp_net_x64/`](../examples/alien_os/smp_net_x64/README.md)) run a virtio-mmio v2 driver with Ethernet, ARP, IPv4, UDP echo, HTTP/1.0, and framed RPC.
  - The standalone pure [Typed Alien-S](alien-s.md) web unikernel ([`bench/alien_os/uk_web/`](../bench/alien_os/uk_web/README.md)) runs HTTP/1.1 over passive TCP on `/dev/kvm` + `vhost-net`, gated by `alien-ir-verify --strict-unpriv`.

## Verification & Quickstart

```sh
export PATH="$PWD/build:$PATH"
make verify-aliennet                                                       # Lean 4.36.0 proofs & MIR gates
build/alien-run --lib-dir lib tests/os/run_os_smp_net_test.aln --require-kvm  # Fail-closed SMP + VirtIO-Net KVM checks
make test-os-uk-web                                                        # Typed Alien-S web unikernel probe
```

- **Formal assurance:** Mechanized Lean 4.36.0 proofs cover the zero-import scalar decision kernels (`OsNetAccessSafety`, `OsNetAccessObligations`, `OsNetAccessBridge`, `AlienOsNetCert`, `OsNetTcpSafety`, and `OsNetFreestandingBridge`) with `0 sorry` (zero skipped proof steps inside Lean), paired with end-to-end integration and cut tests. All networking changes preserve `CRYPTO_HITS = 0` (zero edits to crypto-owned `lib/crypto*` modules; read-only consumption via explicit port contracts).

## Architecture & Historical Design Docs

- [AlienOS Networking v3 Specification](designs/os/alien-os-networking-v3-design.md): `AOSN1` v6, loopback provenance, native TCP server, `TlsSansIoPortV2`, QUIC v1/HTTP/3, HTTP/2, DoH/DoT, and browser bridge.
- [AlienOS Networking v2 Specification](designs/os/alien-os-networking-v2-design.md): `AOSN1` v4 IPv6, pure client TCP, HW-HAL `LinkBackend`, and freestanding leaves.
- [AlienOS Networking v1 Specification](designs/os/alien-os-networking-design.md): Original capability decision kernel, `AOSN1` v3 wire format, and lock ranks 1-10.
- [AlienOS SMP + VirtIO-Net Guide](designs/os/alien-os-smp-net.md): 1/2/4-vCPU INIT-SIPI-SIPI, LAPIC preemption, TLB shootdowns, and virtio-mmio v2 benchmarks.
- [AlienOS Wireless Guide](os-wireless.md) and [Wireless v4 Design](designs/os/alien-os-wireless-v4-design.md).
