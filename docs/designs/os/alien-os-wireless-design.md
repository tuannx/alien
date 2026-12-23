# AlienOS Wireless Networking & Proven Radio Access Specification (v3)

- **Status:** Shipped / Archived Historical Design Record (landed across Waves `awl-0..4` on `main`; extended by [AlienOS Wireless Networking v4](alien-os-wireless-v4-design.md); see canonical live guide in [`docs/os-wireless.md`](../../os-wireless.md)).
- **Scope:** Capability-addressed, fault-isolated, formally verified wireless networking for AlienOS across four radio families: (1) FullMAC Wi-Fi (`802.11` + WPA3-SAE-H2E / IPv6 OWE + 802.11w PMF), (2) Bluetooth Low Energy (`BLE 5.x` HCI / L2CAP / ATT-GATT / LESC Numeric Comparison), (3) Embedded Wireless (`IEEE 802.15.4 + 6LoWPAN`), and (4) Cellular (`LTE / 5G` USB MBIM 1.0/2.0).
- **Companions:**
  - [`docs/designs/os/alien-os-networking-design.md`](alien-os-networking-design.md) (`NetBroker`, `os.net_access`, `AOSN1` v3, `G1..G8`, `K1..K18`)
  - [`docs/designs/os/alien-os-networking-v2-design.md`](alien-os-networking-v2-design.md) (`os.net_tcp`, `os.net_hal_link`, `os.net_ipv6`, `HalEntropyStateV2`, `AOSN1` v4)
  - [`docs/designs/os/alien-os-hw-hal-design.md`](alien-os-hw-hal-design.md) (`LinkBackend`/`LinkQual`, `os.hal_*`)
  - [`docs/designs/os/alien-os-desktop-shell-design.md`](alien-os-desktop-shell-design.md) (`dom = 14` consent overlays, `ONESHOT` receipts, trusted strip privacy indicator)
  - [`docs/designs/os/alien-os-boot-pkg-keystore-design.md`](alien-os-boot-pkg-keystore-design.md) (`AOSU1` digest pinning, `KeystoreCap`)
  - [`docs/designs/os/alien-fs-proven-access-design.md`](alien-fs-proven-access-design.md) (`DomainState`, `CLS-SENSITIVE (3)`, `os-acc-hwm-next`/`recv`)
  - [`docs/designs/os/alien-os-wireless-v4-design.md`](alien-os-wireless-v4-design.md) (post-v3 opt-in v4 extensions).

---

## 0. Round 33 Resolution (Final Core Closures), Philosophy, Threat Model & Non-Goals

### 0.1 Round 33 Resolution (v33.0 -> v34.0, Zero New Locks, Zero New Atomic Words)

Archived: finalized the three closing Option-A clarifications (`WL-QUAL-HW-INTERLOCK` physical OFF vs `WL-QUAL-RFKILL-IRQ-LATCHED` software veto, kernel hard-switch IRQ handler registration before Step-4 unmasking, and scoping `term_commit_word[r]` `0 -> 2` failure CAS strictly to Phase B/C finalizers) prior to landing on `main`.

### 0.2 Core Design Principles

1. **Zero SoftMAC, zero baseband RF in AlienOS:** targets strictly FullMAC Wi-Fi, standard BLE 5.x HCI, 802.15.4 transceivers, and USB MBIM cellular modems.
2. **Trusted control brokers + untrusted RX-only adapters:** hardware-free trusted brokers (`wland 43`, `bled 45`, `wpand 32`, `wwand 39`) hold sole outbound TX authority via immutable one-use `WlTxTicket`s, while untrusted RX adapters (`wlan_drv 42`, `ble_drv 44`, `wpan_drv 38`, `wwan_drv 47`) only schedule RX buffers into trusted immutable `WlRxCompletion` snapshots.
3. **Modern-only cryptography, zero legacy downgrade:** `lib/os/net_wl_access.aln` unconditionally refuses WEP, TKIP, WPA1, WPA2-PSK, SAE hunting-and-pecking, unprotected management frames, BLE Legacy/Just-Works/Passkey/OOB pairing, unencrypted 802.15.4 (`sec_level < 6`), and raw cellular AT/vendor MBIM commands.
4. **Radio scans are location sensors:** delivery-only `AOSWLP1` permits + atomic `ScanPubCommit.pub_commit_word` CAS + `CLS-SENSITIVE (3)` (`obj-sinks = 3`) provenance merge before exposing any scan entry, count, or status; broker scan buffers tag every entry at intake with immutable `(boot_id, radio_id, attachment_id, rf_power_epoch, permit_gen, scan_txn_id, sess_id, sess_epoch, display_epoch)`.
5. **Single `NetBroker` spine (`interface_count <= 1`):** integrates Wi-Fi (`link_kind = 1`), MBIM (`link_kind = 2`), and 6LoWPAN (`link_kind = 3`) into `NetBroker` with zero wireless code in wired/Wasm profiles (`0 B` transitive).
6. **Strict crypto boundary (`CRYPTO_HITS = 0`):** zero inline crypto; all keys stay in locked `SecretBuf` handles via `lib/os/net_wl_crypto_port.aln`.

### 0.3 Threat Model, Trusted Computing Base & Honest Residuals

- **TCB:** Layer-0 kernel, HW-HAL + IOMMU/IRQ remapping, immutable `WlRxCompletion` / `WlTxTicket` bus layer (`usb_drv 41`), trusted brokers (`32, 39, 43, 45`), `NetBroker`, `os.net_wl_access`, `dom = 14` consent/indicator path, `lib/crypto*`, and signed `AOSU1` v2 + `AOSWL1` policies.
- **Untrusted:** RX-scheduling adapters (`38, 42, 44, 47`), radio firmware, wireless peripherals, over-the-air peers, and untrusted app domains.
- **Honest residuals:** FullMAC Wi-Fi firmware observes link-layer L2 traffic (confidentiality relies on TLS/AEAD); unqualified hardware without `WL-QUAL-RFKILL-GPIO` or `WL-QUAL-FORCED-RESET` carries host-cut vs device-tail residuals; clock-read-to-commit and Desktop Shell P3 already-admitted 1-frame scanout residuals; non-IOMMU `T1` boards link drivers into kernel TCB; non-bonded BLE identity is session-scoped.

### 0.4 Explicit Non-Goals (Deferred Post-v3)

SoftMAC, monitor/injection, Wi-Fi AP/P2P/mesh/802.11r/WPA3-Enterprise, Classic BT, BLE bonding/multi-peripheral/peripheral-GATT/headless pairing, SDIO/QMI/voice/SMS/AT/eSIM, Thread/Zigbee/Matter, and runtime GPIO re-energize (selected post-v3 capabilities are specified in [`alien-os-wireless-v4-design.md`](alien-os-wireless-v4-design.md)).

---

## 1. Cross-Subsystem Prerequisites, Domain Registry & Hard Boundaries

### 1.1 Domain IDs, Device Classes, Multi-Policy Boot Join & Canonical `AOSN1` v5

- **Domain IDs (HW-HAL unassigned slots):** brokers `32 = wpand`, `39 = wwand`, `43 = wland`, `45 = bled`; RX adapters `38 = wpan_drv`, `42 = wlan_drv`, `44 = ble_drv`, `47 = wwan_drv`.
- **Coordinated boot join (fail closed `ERR_NOSYS` until qualified):** HW-HAL `AOSH1` v6 (`os-dev-prof-driver-dom-p`, `dev_class 21..24`), Boot-Pkg `AOSU1` v2 (`aoswl1` SHA-256 digest pin), AlienOS Core `K18` DMA exclusion, and AlienNet seams (`os.net_profiles_v5`, `route-unauth-link-ok`, typed `L3PacketIn`/`L3PacketOut`, dynamic WWAN IP epoch bumps).
- **Canonical `AOSN1` v5 (`NetInterfaceSpec_v5`):** backwards-compatible with v3/v4 (`global_flags` bit 7 `allow_wireless` admitted only in `version in {5, 6}`), carrying `link_kind in {1=ETH, 2=IP_WWAN, 3=6LOWPAN}`, `wl_ifc_flags`, `mtu`, and conditional IPv4/IPv6 fields (`V15`: `LINK-IP-WWAN` requires `dynamic_wwan_ip = 1` and `resolver_count = 0`; `LINK-6LOWPAN` requires IPv6-only `mtu = 1280`; `owe_unauth_ap` requires IPv6-only).

### 1.2 Crypto-Owned Seams (`CRYPTO_HITS = 0`) & Locked `SecretBuf` Custody

Consumes read-only `lib/crypto*` + locked `SecretBuf` primitives (`C-WL1` P-256 ECDH & SAE-H2E, `C-WL2` AES-128-CMAC, `C-WL3` AES-128-CCM/CCM*, `C-WL4` AES-128 Key Wrap, `C-WL5` locked-buffer HMAC/HKDF/KDF-SHA256-512/AES-128 block & key fingerprint) strictly via `lib/os/net_wl_crypto_port.aln` (`WlCryptoOp` over opaque `KeySlotId`, zero GC `str` key copies).

### 1.3 Keystore, Desktop Shell & HW-HAL Seams

- Uses `lib/os/keystore.aln` (`KS-CLASS-AFU`/`KS-CLASS-UNLOCKED`, direct-to-locked-slot WPAN unseal).
- Extends `os.consent` with 5 closed `ONESHOT` wireless targets (`WL-CONSENT-SCAN`, `WL-CONSENT-JOIN`, `WL-CONSENT-BLE-PAIR`, `WL-CONSENT-WWAN-ROAM`, `WL-CONSENT-WWAN-QUOTA-RESET`) consuming kernel-owned `WlConsentReservation` entries atomically at the effect cut.

---

## 2. Module Architecture, Exact Direct Imports, R0 Budgets & Zero-Byte Closures

### 2.1 New Wireless Module Inventory (Strictly Acyclic Across Waves `awl-0..4`)

All modules satisfy Wave R0 (`<= 2,000` LOC/file, `<= 150` LOC/fn, 0 waivers):
- **Wave `awl-0`:** `os.net_wl_access` (zero-import 23-root extracted kernel), `os.net_wl_abi` (pure), `os.net_wl_profiles` (pure `AOSWL1` codec/validator).
- **Wave `awl-1` (Wi-Fi):** `os.net_profiles_v5`, `os.net_wl_crypto_port`, `os.net_wpa3` (pure sans-I/O), `os.net_wland`, `os.net_wlan_drv`.
- **Wave `awl-2` (BLE):** `os.net_ble_hci`, `os.net_ble_lesc`, `os.net_ble_gatt` (all pure sans-I/O), `os.net_ble_drv`, `os.net_bled`.
- **Wave `awl-3` (802.15.4):** `os.net_wpan` (pure), `os.net_wpan_drv`, `os.net_wpand`.
- **Wave `awl-4` (WWAN):** `os.net_wwan` (pure), `os.net_wwan_drv`, `os.net_wwand`.

### 2.2 Shared-File Wave R0 Budgets, Typed L3 Handoff & Zero-Byte Closures

Wired and Wasm profiles (`T0`, `T1`, `T1-TLS`, `T2`, `T3-Wasm`) keep `0 B` transitive wireless imports; dedicated opt-in fixtures (`t1_wpan`, `t1_wlan`, `t3_hw_{wlan,ble,wwan,wireless}.txt`) verify per-family link isolation.

---

## 3. Wi-Fi (`802.11` FullMAC + WPA3-SAE-H2E / IPv6 OWE + 802.11w PMF)

### 3.1 Qualification, Reset-Bound Firmware Staging & MAC Privacy

- Requires `WL-QUAL-EXT-AUTH` (host-driven SAE-H2E/OWE + EAPOL-Key, no raw passphrase to firmware) and `os-wl-fw-stage-ok` (`WL11`: `fw_mode = 1` host SHA-256 verified firmware lock or `fw_mode = 2` hardware secure-boot attestation bound to `reset_inc`, with closed `REQUAL-INIT` command allowlist).
- Derives per-`(boot_mac_secret, ssid_bytes)` locally-administered unicast MACs (`(mac0 & 3) == 2`) inside `WlCryptoPort`; enforces passive-first discovery (`WL2`, `WL6`).

### 3.2 WPA3-SAE-H2E, IPv6 OWE, Full EAPOL Wire Grammar & Index-Independent KRACK Defense

- Admits only `auth_mode = 1` (SAE-H2E AKM `00-0F-AC:8`, P-256, `RSNXE` H2E, `MFPR = MFPC = 1`, CCMP-128, BIP-CMAC-128) and `auth_mode = 2` (RFC 8110 IPv6-only OWE, rejecting Transition Mode, forcing `tls_mode >= 1` outbound only).
- Enforces strict EAPOL-Key wire grammar (`os-wl-eapol-rx-ok`, `WL5`, lossless 64-bit replay counter advancing only after full verification) and index-independent KRACK defense (`os-wl-key-install-ok`, `WL4`: `PTK` keyed by `(bssid, anonce, snonce, key_fp)`, `GTK`/`IGTK` keyed by `key_fp` alone independent of `key_idx`, PN/IPN floor initialized from Key RSC/IGTK RSC).

---

## 4. Bluetooth Low Energy (`BLE 5.x` -- HCI, L2CAP, ATT/GATT & LESC)

### 4.1 Mediated Transport, Controller-Side Handle Retirement, Host RPA & Universal Outbound Provenance

- Enforces `MAX_BLE_CONNS = 1` with boot-monotonic odd/even `handle_epoch` inside atomic `ble_handle_word` (odd pre-encryption, promoted to even strictly on 4-condition `HCI_Encryption_Change [v2]` `0x59` with `key_size == 16` and `WL-QUAL-HCI-HANDLE-DRAIN == 1`; any `0x05`, `0x08`, `0x30`, or contrary `0x59` immediately fences `HANDLE_FENCING` + `TX_FENCED` at intake).
- Partitions outbound ACL strictly across 4 closed lanes (`Lane A` pre-encryption broker SMP/Signaling, `Lane B-Boot` broker-only 6-step Robust-Caching GATT bootstrap binding certified `0x1801` `Service Changed` CCCD + `Database Hash` UUID bracket, `Lane B` encrypted confirmed-ATT app ops via sealed `AttSealedOp` + per-fragment `WlTxTicket`, `Lane C` post-encryption broker control replies).
- Computes host RPA inside `WlCryptoPort` (`os-wl-ble-rpa-ok`, `WL6`) and enforces `BlePeerCap` UUID/op-mask/provenance confinement (`os-wl-ble-att-ok`, `WL8`).

### 4.2 Mandatory LESC Numeric Comparison (Non-Bonding v3)

`os-wl-ble-pair-ok` (`WL1`) admits strictly `SC = 1, MITM = 1, Bonding = 0, key_size = 16` with desktop `dom = 14` 6-digit Numeric Comparison consent (`WL-CONSENT-BLE-PAIR`); bounded pools (`MAX_GATT_SERVICES_PER_PEER = 32`, `MAX_MTU = 517 B`, `MAX_ACL_INFLIGHT = 8`, `MAX_ADV_CACHE = 64`).

---

## 5. Embedded Wireless (`IEEE 802.15.4 + 6LoWPAN`) & Cellular (`LTE / 5G` MBIM)

### 5.1 IEEE 802.15.4 + 6LoWPAN (`wpand` `dom = 32` + `wpan_drv` `dom = 38`, `link_kind = 3`)

- Exact peer `sec_level in {6, 7}` AES-128-CCM* (`os-wl-wpan-tx-ok`, `os-wl-wpan-rx-ok`), per-peer Keystore-unsealed locked `KeySlotId`, crash-ordered durable `tx_fc` block reservation before TX and durable `rx_fc` floor commit before IPv6 delivery, and intake `(rf_power_epoch, ifc_epoch)` stamping.
- Pure stateless RFC 6282 IPHC/NHC (`CID = SAC = DAC = 0`, no UDP checksum elision) + FRAG1-first RFC 4944 reassembly (`os-wl-6lo-frag-ok`, `WL9`: `<= 4` slots, `40..1280 B`, 8-tuple epoch-bound key flushed on epoch bump).

### 5.2 Cellular `LTE / 5G` WWAN (`wwand` `dom = 39` + `wwan_drv` `dom = 47`, `link_kind = 2`)

- Closed USB-IF MBIM 1.0/2.0 Basic Connect UUID allowlist (forbidding AT/diag/firmware CIDs), per-class reply binding to `(attach_gen, reset_inc, txn_id, reg_gen, pdn_gen)`, and submission-tagged bulk-IN URBs.
- Intersects certified APN families with enabled `AOSN1` families (`allowed_wwan_families`), forces `ZONE-PUBLIC`-only `tls_mode >= 1` (`resolver_count == 0`), admits positive `HOME` or consented `ROAMING`/`PARTNER` states (`os-wl-wwan-pdn-ok`, `WL10`), and enforces atomic boot-lifetime metered byte ledgers under `RadioGateWord`.

---

## 6. Certified Wireless Policy (`AOSWL1`), Permits (`AOSWLP1`) & Lifecycle / Lock Discipline

<a id="61-canonical-binary-wireless-policy-aoswl1-libos_net_wl_profilesaln"></a>
### 6.1 Canonical Binary Wireless Policy (`AOSWL1`, `lib/os/net_wl_profiles.aln`)

Canonical little-endian binary format (`"AOSWL1\0"`, `version = 1`, `<= 65,536 B`, SHA-256 pinned in `AOSU1` v2) containing sorted `WlRadioRow`, `WlFwRow`, `WlanProfRow`, `BleGrantRow`, `WpanPeerRow`, and `WwanApnRow` tables validated fail-closed (`WV1..WV12`).

### 6.2 Authoritative `AOSWLP1`, Atomic `ScanPubCommit`, Radio States & Lifecycle

- `AOSWLP1` (`"AOWP"`, 88 B) gates scan admission and delivery under `PermitLock` + `RadioGateWord` (`active_cuts`, `GATE_CLOSED`, `pending_closes`, `GATE_DEAD`) + single atomic `ScanPubCommit.pub_commit_word` CAS (`wl-close-radio-saturated` on sequence saturation suppresses all output).
- Enforces origin-correlated scan intake tags, closed `SCAN-STOP-DRAIN` under `DrainOwnerLock` (`WL-QUAL-SCAN-STOP-PURGE`), lock-free non-blocking `wl-terminal-help-nonblocking()` + outer supervisor cutoff `t_normal_cutoff` (`term_commit_word[r]`), and ordered Phase A/B/C teardown draining active cuts and DMA rings before buffer release.

---

<a id="7-proven-wireless-access-kernel-libos_net_wl_accessaln--lean-4-proof-plan"></a>
## 7. Proven Wireless Access Kernel (`lib/os/net_wl_access.aln`) & Lean 4 Proof Plan

<a id="71-exact-23-root-extraction-manifest-libos_net_wl_accessaln-all-inputs-in-infix61"></a>
### 7.1 Exact 23-Root Extraction Manifest (`lib/os/net_wl_access.aln`, All Inputs in `inFix61`)

Zero-import pure 23-root decision kernel mechanically extracted into `bench/verify/os/OsNetWlExtracted.lean` covering Wi-Fi suite/EAPOL/KRACK/firmware/MAC (`os-wl-fw-stage-ok`, `os-wl-eapol-rx-ok`, `os-wl-key-install-ok`, `os-wl-mac-priv-ok`),
BLE pairing/RPA/ATT/handle promotion (`os-wl-ble-pair-ok`, `os-wl-ble-rpa-ok`, `os-wl-ble-att-ok`), 802.15.4/6LoWPAN (`os-wl-wpan-tx-ok`, `os-wl-wpan-rx-ok`, `os-wl-6lo-frag-ok`), WWAN PDN/roaming/metering (`os-wl-wwan-pdn-ok`), and scan permits (`os-wl-scan-admit-ok`, `os-wl-scan-deliver-ok`).

### 7.2 Lean 4 Safety Theorems (`WL1..WL12`), Wrapper Obligations & Mutation Gate

Proved across `OsNetWl{Extracted,Safety,Obligations,SmSafety}.lean` and `AlienOsWlCert.lean` (**102 public / 139 total** v3 theorems, `0 sorry`, wired into `make verify-aliennet`), paired with planted-fault witness/mutation tests verifying every broker wrapper supplies truthful immutable snapshot state.

---

## 8. Adversarial Test Matrix, Paired Benchmarks & Sequenced 5-Wave Plan

### 8.1 Adversarial Test Matrix (Wired Into `make test-aliennet`)

Wired suites covering all 4 radio families, `AOSWL1`/`AOSWLP1` validation, IEEE 802.11 Annex J SAE-H2E + KRACK vectors (`tests/os/net/run_os_net_wpa3_test.aln`), BLE LESC + GATT Robust Caching + handle retirement, 802.15.4 CCM* + 6LoWPAN FRAG1-first, MBIM NTB + roaming/metering, RFKILL/GPIO containment, and closure isolation (`tests/os/net/run_os_net_wl_lab_test.aln`).

### 8.2 Comparable Benchmarks (Zero Fabricated Numbers; Honest Methodology)

Measured via pure-Alien benchmark harnesses under `bench/alien_os/` and `bench/os_net/` with explicit hardware/software pairing and honest disclosure of unqualified host/simulation boundaries.

### 8.3 Sequenced 5-Wave Implementation Plan (`awl-0 .. awl-4`) & Recorded Deferrals

All five v3 waves (`awl-0` through `awl-4`) landed on `main`; post-v3 capabilities (including v4 wireless roots `WL4-R1..WL4-R13` and `AOSN1` v7) landed under [`alien-os-wireless-v4-design.md`](alien-os-wireless-v4-design.md).
