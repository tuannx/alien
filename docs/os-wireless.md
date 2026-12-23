<p>
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/alien-os-banner-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/alien-os-banner-light.svg">
    <img src="assets/alien-os-banner-light.svg" alt="AlienOS Wireless Networking User Guide" width="440">
  </picture>
</p>

# AlienOS Wireless Networking User Guide

**AlienOS Wireless Networking** (`lib/os/net_wl*.aln`, `lib/os/net_wpa3*.aln`, `lib/os/net_ble*.aln`, `lib/os/net_wpan*.aln`, `lib/os/net_wwan*.aln`) is a capability-isolated, modern-only wireless stack spanning four radio families: **FullMAC Wi-Fi (WPA3-SAE-H2E, AKM 24 Group 20 GCMP-256, 802.11r FT-SAE fast roam, IPv6/IPv4 OWE, 802.11w PMF)**, **Bluetooth Low Energy 5.x (up to 4 concurrent peripherals, LESC Numeric Comparison, AlienKey Vault persistent bonding seam, ATT/GATT Robust Caching)**, **IEEE 802.15.4 + 6LoWPAN (CCM* + RFC 6282)**, **Cellular LTE/5G WWAN (USB MBIM 1.0/2.0, NTB16/NTB32)**, and **Multi-Interface Wi-Fi <-> WWAN/OWE Failover (`DualStackIfcTable`)**.

Wired and browser profiles pay **0 B** of wireless code (`0` wireless modules in every wired and Wasm closure fixture), and every security decision is backed by **203 public (294 total)** Init-only Lean 4.36.0 theorems (`0 sorry`, `0 axiom`, spanning 23 v3 roots, 13 additive v4 roots, 30 stateful broker theorems `WSM1..WSM20` + `WSM4_1..WSM4_10`, and 47 public whole-OS v4 composition + Vault/boot proofs).

<p align="center">
  <img src="assets/alien-os-wireless-showcase.gif" alt="AlienOS Wireless v3+v4 interactive Wasm32 lab showcase" width="640">
</p>

*Reproducible 10-frame native storyboard (`640x400`, rendered by [`render_showcase_gif.aln`](../examples/alien_os/wireless_lab/render_showcase_gif.aln)) executing the live pure `--caps none` AlienOS Wireless v3+v4 stack: WPA3-SAE-H2E/OWE downgrade & LAN rejection, BLE 5.x LESC odd->even `0x59` promotion + ATT `0x12` instant fence, 802.15.4 6LoWPAN 1,280 B reassembly + CCM* replay rejection, WWAN MBIM NTB32 deframing, v4 4-slot BLE / AKM 24 / FT-SAE / Wi-Fi <-> WWAN failover, and one-way terminal `RadioGateWord` RFKILL latch. Compiles to a **zero-import Wasm32** lab ([`examples/alien_os/wireless_lab/`](../examples/alien_os/wireless_lab/wireless_lab_wasm.aln), **47.6 KiB** gz9 / **127.5 KiB** raw with `--wasm-no-eh`) integrated into the `/desktop/` shell as a strictly lazy-loaded Wireless Control Panel ([`desktop_v2_shell.mjs`](../examples/alien_os/desktop/web/desktop_v2_shell.mjs) + [`desktop_wireless_bridge.mjs`](../examples/alien_os/desktop/web/desktop_wireless_bridge.mjs), zero cold-boot Wasm fetch).*

---

---

## Performance & Formal Verification

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/charts/bench-aliennet-wireless-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/charts/bench-aliennet-wireless-light.svg">
    <img src="assets/charts/bench-aliennet-wireless-light.svg" alt="AlienOS Wireless v3 Native -O2 Benchmarks" width="390">
  </picture>
</p>

- **Measured Native `-O2` x86-64 Latency ([`aliennet_wireless_results.json`](../bench/alien_os/aliennet_wireless_results.json) & [`aliennet_wireless_v4_results.json`](../bench/alien_os/results/aliennet_wireless_v4_results.json), 100% `#1` vs matched `gcc -O3 -march=native` & `rustc -O3` on every v3+v4 root and codec):**
  - **Proven access roots (100k ops, p50):** `os-wl-wifi-auth-ok` **1.38 / 1.38 ns**, `os-wl-eapol-rx-ok` **1.04 / 1.04 ns**, `os-wl-ble-att-ok` **1.04 / 1.38 ns**, `os-wl-wpan-rx-ok` **1.04 / 1.04 ns**, `os-wl-wwan-pdn-ok` **1.38 / 1.65 ns**, `os-wl-tx-emit-ok` **1.52 / 1.38 ns** (vs C11 `1.77-2.15 ns` and Rust `1.73-2.09 ns`), and v4 `os-wl-v4-failover-route-ok` **1.02 ns** accept / **1.02 ns** reject (**4.15x / 3.82x faster than GCC `-O3` `noipa` `4.23 / 3.90 ns` and 1.70x / 1.70x faster than Rust `1.73 / 1.73 ns`**).
  - **Zero-alloc affine `!u8-vec` sans-I/O v3 codecs (10k ops, p50):** WPA3 EAPOL-M3 parse+classify (123 B) **11.22 ns** (C11 `17.02 ns`, Rust `12.92 ns`), BLE GATT 256 B 10-frag+reasm **33.45 ns** (C11 `61.09 ns`, Rust `88.63 ns`), WWAN NTB16 4x1500 B deframe **85.13 ns** (C11 `107.26 ns`, Rust `99.85 ns`), WWAN NTB32 4x1500 B deframe **86.53 ns** (C11 `103.76 ns`, Rust `101.76 ns`), and 6LoWPAN IPHC 1280 B 12-frag reassembly **133.20 ns** (1 slot; C11 `186.58 ns`, Rust `162.06 ns`) / **135.90 ns** (4 slots; C11 `185.98 ns`, Rust `200.80 ns`).
  - **Zero-alloc affine `!u8-vec` v4 codecs (`GC_COLLECTIONS=0`):** Canonical `AOSWL1` v2 encode+structural-validate (243 B, full WV1..WV16 check) **38.73 ns** (C11 `38.97 ns`, Rust `54.67 ns`) and 4-slot 40-fragment interleaved BLE reassembly **221.74 ns** (C11 `299.84 ns`, Rust `241.74 ns`).
  - **Live pure CT `C-WL1..C-WL6` crypto ([`bench/alien_os/results/aliennet_wl_crypto_results.json`](../bench/alien_os/results/aliennet_wl_crypto_results.json), reproduced via [`bench/alien_os/run_wl_crypto_bench.aln`](../bench/alien_os/run_wl_crypto_bench.aln), 8/8 single-call SHA-256 byte-exact output digest parity across all 5 interleaved ABBA rounds + per-batch timed weighted-accumulator verification vs maximally pre-bound/hoisted OpenSSL 3.5.9):** **8/8 (100%) #1** vs OpenSSL 3.5.9 (`gcc -O3 -march=native -lcrypto`):
    - `AES-128-CMAC` (64 B, pre-bound subkeys): **0.13 us** vs OpenSSL `0.14 us` (**1.08x faster**)
    - `AES-128-CCM*` (128 B seal+open, single-expand interleaved AES-NI CBC-MAC+CTR32BE + branchless CT output mask): **0.58 us** vs OpenSSL `0.69 us` (**1.19x faster**)
    - `AES-256-KW` (32 B wrap+unwrap): **2.93 us** vs OpenSSL `9.08 us` (**3.10x faster**)
    - `HMAC-SHA-384` (64 B, pre-bound 128-byte midstate + fused inner/outer AVX-512VL leaf): **0.43 us** vs OpenSSL `0.51 us` (**1.19x faster**)
    - `P-256 ECDH` (5-bit odd-signed affine window + `T_lo` BMI2/ADX leaves + native x86-64 half-delta `safegcd` inversion): **56.26 us** vs OpenSSL `57.21 us` (**1.02x faster**)
    - `P-384 ECDH`: **262.32 us** vs OpenSSL `418.93 us` (**1.60x faster**)
    - `SAE-H2E G19 PT`: **42.32 us** vs OpenSSL `81.31 us` (**1.92x faster**)
    - `SAE-H2E G20 PT`: **148.89 us** vs OpenSSL `203.84 us` (**1.37x faster**)
  - **Reference baselines:** Wire-compatible C11 `-O3` ([`aliennet_wireless_c_ref.c`](../bench/alien_os/rivals/aliennet_wireless_c_ref.c), [`aliennet_wireless_v4_c_ref.c`](../bench/alien_os/rivals/aliennet_wireless_v4_c_ref.c)) and Rust `-C opt-level=3` ([`aliennet_wireless_rs_ref.rs`](../bench/alien_os/rivals/aliennet_wireless_rs_ref.rs), [`aliennet_wireless_v4_rs_ref.rs`](../bench/alien_os/rivals/aliennet_wireless_v4_rs_ref.rs)) recorded in both JSONs match all v3 (18/18) and v4 (4/4) checksums with identical workspace reuse on the same host.
  - **Zero wired leakage:** `0` wireless modules in `t1`, `t1_tls`, `t2_host`, and `t3_wasm_prod` closure fixtures (`CRYPTO_HITS = 0`).
  - **Constant-time & multi-target parity:** **64/64** dual-ISA (`32/32` x86-64 + `32/32` AArch64, `-O1` and `-O2`, Level A AIR-L + Level B post-RA MIR) `--ct-check-all` checks passing on [`lib/crypto_wl.aln`](../lib/crypto_wl.aln) (both ISAs wired into `make verify-aliennet`), plus **60/60** dual-ISA (`30/30` x86-64 + `30/30` AArch64) `--ct-check-all` P-256 and P-384 VM checks passing on [`lib/crypto_wl_ecc.aln`](../lib/crypto_wl_ecc.aln) (and covered in [`tests/crypto/ct_taint_test.aln`](../tests/crypto/ct_taint_test.aln)), plus **15/15** multi-target parity runs passing across x86-64 `-O1`, `-O2`, `-O2 GC64K`, AArch64 `-O2` HW and portable fallback (`ALIEN_NO_HW_AEAD=1` / `ALIEN_NO_HW_ECC=1` under `qemu-aarch64`), and the P-256 scalar/scratch/SSWU/rejection wipe & forged-key probe in [`tests/os/net/run_os_net_wl_parity_test.aln`](../tests/os/net/run_os_net_wl_parity_test.aln).
- **Lean 4.36.0 Formal Proofs (`203` public / `294` total, `0 sorry`, `0 axiom`):**
  - [`OsNetWlExtracted.lean`](../bench/verify/os/OsNetWlExtracted.lean): mechanical `alien-lean` extraction of all 23 v3 roots of [`lib/os/net_wl_access.aln`](../lib/os/net_wl_access.aln).
  - [`OsNetWlSafety.lean`](../bench/verify/os/OsNetWlSafety.lean) & [`OsNetWlObligations.lean`](../bench/verify/os/OsNetWlObligations.lean): universal `WL1..WL12` safety theorems + 46 executable root witnesses + 14 killed core mutants.
  - [`OsNetWlSmSafety.lean`](../bench/verify/os/OsNetWlSmSafety.lean): 20 v3 broker state-machine safety theorems (`WSM1..WSM20`).
  - [`AlienOsWlCert.lean`](../bench/verify/os/AlienOsWlCert.lean): byte-exact SHA-256 pins for all 5 canonical `AOSWL1` v1 demo policies and OWE/WWAN isolation certificates.
  - [`OsNetWlV4Extracted.lean`](../bench/verify/os/OsNetWlV4Extracted.lean), [`OsNetWlV4Safety.lean`](../bench/verify/os/OsNetWlV4Safety.lean) & [`OsNetWlV4SmSafety.lean`](../bench/verify/os/OsNetWlV4SmSafety.lean): mechanical extraction of all 13 additive v4 roots of [`lib/os/net_wl_v4_access.aln`](../lib/os/net_wl_v4_access.aln), `WL4_S1..WL4_S13b` + 4 v3 refinement theorems (`WL4_REF_R11/R12/R13/R15`) + 26 witnesses + 10 v4 stateful proofs (`WSM4_1..WSM4_10`) + 13 killed real source-code mutants.
  - [`OsNetWlV4CompExtracted.lean`](../bench/verify/os/OsNetWlV4CompExtracted.lean) & [`OsNetWlV4CompSafety.lean`](../bench/verify/os/OsNetWlV4CompSafety.lean): **47 public (78 total)** whole-OS v4 composition proofs over all 6 `AOSW3` roots (tightened 28-bit broker forbid mask & BLE-capable tiers `{5, 8, 9}`), `os.vault_ble_bridge` monotonic `WlVaultGateLock` & `VLT-KIND-OS-BLE-BOND=12`, and `os.boot_wl_v4_policy` joint `AOSWL1` v2 + `AOSN1POL` v7 validation.

---

---

## Core Security Architecture

- **Zero SoftMAC, Zero Baseband RF in Kernel Space:**
  - AlienOS targets strictly hardware-MAC controllers (FullMAC Wi-Fi, standard BLE 5.x HCI, IEEE 802.15.4 hardware-MAC transceivers, and USB-IF MBIM cellular modems).
  - Every radio family splits into a **trusted, hardware-free policy broker** over pure `--caps none --strict-types` protocol modules and an **untrusted RX-only scheduling adapter** carrying zero `NetCap`, zero AlienFS caps, and zero `KeystoreCap` (`net_recv_ok = 0`).
- **Sole Trusted TX Authority & Immutable RX Snapshots:**
  - Outbound hardware writes flow strictly through trusted brokers via one-use, SHA-256-bound `WlTxTicket` tokens verified against `RadioGateWord` at `hal-checked-post`.
  - Inbound frames are snapshotted into immutable, generation-bound `WlRxCompletion` handles before parsing so untrusted RX adapters cannot forge controller security events or mutate bytes mid-validation.
- **One-Way Terminal RFKILL & Lock-Free Closure (`RadioGateWord`):**
  - Every operational cut linearizes on the per-radio 64-bit `RadioGateWord` (`GATE_CLOSED`, `pending_closes`, sticky `GATE_DEAD`, monotonic `gate_epoch`, `active_cuts`) plus sticky `BIT59` `pub_commit_word` exhaustion.
  - Runtime RFKILL is strictly one-way terminal until reboot, immediately closing admission, fencing active handles, and powering off the radio rail.
- **Radio Scans Are Location Sensors (`AOSWLP1` + `CLS-SENSITIVE`):**
  - Scan results require an active, TCB-consented, time-bounded `AOSWLP1` permit (`88 B` canonical page) with a live top-strip indicator and expire-only renewal (`permit_gen++`, anti-revival).
  - Every published scan entry carries `CLS-SENSITIVE` provenance confinement so location-revealing BSSID/BLE advertisement lists cannot leak to untrusted sinks.
- **Zero Inline Cryptography (`CRYPTO_HITS = 0`):**
  - All wireless modules contain zero inline cryptographic primitives. Secret key material stays inside opaque, port-bound locked `SecretBuf` handles (`KeySlotId`) mediated by [`lib/os/net_wl_crypto_port.aln`](../lib/os/net_wl_crypto_port.aln).
  - **Live `C-WL1..C-WL6` cryptography (`lib/crypto_wl.aln` + `lib/crypto_wl_ecc.aln`):** Pure `--caps none --strict-types` constant-time RFC 4493 AES-128-CMAC, Bluetooth Core 5.4 LESC (`f4`/`f5`/`f6`/`g2`/`ah`/RPA), RFC 3610 AES-128-CCM*, hardware-accelerated AES-NI / ARMv8 AES ECB/CBC-MAC/CTR32BE (with portable CT fallback) + RFC 3394 AES-128/256 Key Wrap, RFC 4231 HMAC-SHA-384 / HKDF-SHA-384, IEEE 802.11 KDF-SHA-256/384, NIST P-256 & P-384 ECDH (`i64-vec-ecc` VM), and IEEE 802.11 SAE-H2E Group 19 & Group 20 (`L=72 B`) wired into locked-`SecretBuf` `WlCryptoPort` (`lib/os/net_wl_crypto_port.aln`) and verified against official vectors + live OpenSSL ([`tests/run_crypto_wl_test.aln`](../tests/run_crypto_wl_test.aln), [`tests/os/net/run_os_net_wl_e2e_test.aln`](../tests/os/net/run_os_net_wl_e2e_test.aln), [`tools/scripts/alien_wl_hwsim_interop.aln`](../tools/scripts/alien_wl_hwsim_interop.aln)).
  - **OS composition & hardware boundary:** Additive `PREREQ-BLE-BOND` (`VLT-KIND-OS-BLE-BOND = 12` in [`lib/os/vault_ui_abi.aln`](../lib/os/vault_ui_abi.aln) + [`lib/os/vault_ble_bridge.aln`](../lib/os/vault_ble_bridge.aln)), `AOSW3` whole-OS wireless v4 roots ([`lib/os/whole_wl_v4_access.aln`](../lib/os/whole_wl_v4_access.aln)), and joint `AOSWL1` v2 + `AOSN1POL` v7 boot validation ([`lib/os/boot_wl_v4_policy.aln`](../lib/os/boot_wl_v4_policy.aln)) are landed and verified ([`tests/os/net/run_os_net_wl_v4_composition_test.aln`](../tests/os/net/run_os_net_wl_v4_composition_test.aln)); live physical radio boot entrypoints fail closed (`ERR_NOSYS`) until `AOSH1` v6 hardware bindings and live `vaultd` IPC storage are attached.

---

## Four Radio Families

<a id="1-fullmac-wi-fi-os_net_wpa3-os_net_wland-os_net_wlan_drv"></a>
### 1. FullMAC Wi-Fi (`os.net_wpa3`, `os.net_wland`, `os.net_wlan_drv`)
- **Modern Auth Floor Only:** Admits strictly **WPA3-SAE-H2E** (`AKM 00-0F-AC:8`, status `126`, Group 19 P-256) or non-transition **IPv6 OWE** (`AKM 00-0F-AC:18`, RFC 8110) with mandatory `802.11w` PMF (`MFPR = 1`, `MFPC = 1`), `CCMP-128`, and `BIP-CMAC-128`. Unconditionally rejects WEP, TKIP, WPA1, WPA2-PSK, SAE hunting-and-pecking, open Wi-Fi, and OWE Transition Mode.
- **KRACK & Replay Defense:** Enforces strict 64-bit EAPOL-Key replay counter growth, verified M3/GTK-M1 install gates, separated `kdf-sha256-512` vs `kdf-sha256-384` slots, and index-independent `key_fp` duplicate-key rejection.
- **Unauthenticated OWE Isolation:** OWE links are confined by `route-unauth-link-ok` (exact 432-point parity with Lean Root 21) to host-map / literal `ZONE-PUBLIC` TLS (`tls_mode >= 1`) outbound traffic only, with zero UDP DNS, zero RFC-1918 LAN routing, and zero inbound `LISTEN`.
- **Profiles:** `T1-WLAN` ([`examples/alien_os/embedded/embedded_net_t1_wlan.aln`](../examples/alien_os/embedded/embedded_net_t1_wlan.aln), SAE-H2E only) and `T3-HW-WLAN` ([`examples/alien_os/net/net_t3_hw_wlan.aln`](../examples/alien_os/net/net_t3_hw_wlan.aln)).

<a id="2-bluetooth-low-energy-5x-os_net_ble_hci-os_net_ble_lesc-os_net_ble_gatt-os_net_bled-os_net_ble_drv"></a>
### 2. Bluetooth Low Energy 5.x (`os.net_ble_hci`, `os.net_ble_lesc`, `os.net_ble_gatt`, `os.net_bled`, `os.net_ble_drv`)
- **Scoped LESC (Single-Slot v3, Multi-Peripheral `<= 4` v4):** Enforces `MAX_BLE_CONNS = 1` in v3 and up to `MAX_BLE_CONNS = 4` concurrent peripherals in v4 ([`lib/os/net_ble_v4.aln`](../lib/os/net_ble_v4.aln), gated on `WL-QUAL-HCI-NO-EARLY-REALLOC`) with mandatory **LESC Numeric Comparison** (`SC = 1`, `MITM = 1`, `128-bit` key size, P-256 ECDH with peer X-coordinate non-equality and non-zero DHKey, Bluetooth 5.3+ `HCI_Encryption_Change [v2]` `0x59`). Rejects Classic BR/EDR, Legacy Pairing, Just Works, and `0x08` v1 encryption events.
- **Monotonic Handle & Four Closed TX Lanes:** Tracks boot-monotonic odd/even `ble_handle_word` (`2k + 1` pre-encryption Lane A, `2k + 2` encrypted `live_sec_gen`), single-use `odd_enc_armed_once` promotion after a Bulk-IN pre-encryption drain barrier (`BleBulkDrainProof`), and four explicit outbound ACL lanes (`Lane A`, `Lane B-Boot`, `Lane B`, `Lane C`) behind sticky-exhaustion `ble_tx_gate_word`.
- **GATT Robust Caching & Request Correlation:** Performs trusted arrival-order L2CAP fixed-CID SDU reassembly with first-fragment `(live_att_req_gen, pending_att_opcode)` binding, 6-step Bluetooth 5.1+ Robust Caching verification before any write, and immediate `HANDLE_FENCING + TX_FENCED` on `ATT_ERROR_RSP 0x12 (Database Out Of Sync)` or `Service Changed (0x2A05)` indications.
- **Profile:** `T3-HW-BLE` ([`examples/alien_os/net/net_t3_hw_ble.aln`](../examples/alien_os/net/net_t3_hw_ble.aln)).

<a id="3-ieee-802154--6lowpan-os_net_wpan-os_net_wpand-os_net_wpan_drv"></a>
### 3. IEEE 802.15.4 + 6LoWPAN (`os.net_wpan`, `os.net_wpand`, `os.net_wpan_drv`)
- **Pairwise CCM* & Crash-Ordered Counters:** Enforces exact per-peer `sec_level` in `{6, 7}` (`MIC-64` or `MIC-128`), 13-byte CCM* nonces, 125-byte PSDU limits, 256-wide durable TX counter block reservations (`wpan-peer-ctr-restore` skips unspent block nonces on reboot so nonces never repeat), and durable RX floor commits before L3 delivery.
- **Pure Stateless RFC 6282 & FRAG1-First Reassembly:** Decompresses stateless IPHC + UDP NHC frames (rejecting mesh headers, stateful CID/SAC/DAC, and elided UDP checksums) across up to 4 epoch-bound 1,280 B reassembly slots with 10 s TTL sweeps, strict non-overlap checking, and static peer `src_ipv6` verification into `os.net_hal_link/L3DeliveryQueue`.
- **Profile:** `T1-WPAN` ([`examples/alien_os/embedded/embedded_net_t1_wpan.aln`](../examples/alien_os/embedded/embedded_net_t1_wpan.aln)).

<a id="4-cellular-lte--5g-wwan-os_net_wwan-os_net_wwand-os_net_wwan_drv"></a>
### 4. Cellular LTE / 5G WWAN (`os.net_wwan`, `os.net_wwand`, `os.net_wwan_drv`)
- **Closed MBIM 1.0/2.0 Basic Connect & NTB16/NTB32:** Restricts `REQUAL-INIT` to 6 non-RF init operations, validates full directional `GET_NTB_PARAMETERS` layout (`max_ntb_in`/`max_ntb_out <= 16,384 B`, alignment/divisor/remainder, `wNtbOutMaxDatagrams`), enforces strict NTB16 (`NCMH`/`IPS`) or NTB32 (`ncmh`/`ips`) single-format framing/deframing with non-overlapping region checks and `(0, 0)` terminators, and blocks boot-lifetime `session_id` reuse without `WL-QUAL-MBIM-SESSION-PURGE` + fresh `WwanPipeDrainProof`.
- **Dynamic IP & Point-to-Point Public Routing:** Settles `link_kind = 2` dynamic modem IP assignment via `net-ifc-update-dynamic-ip` (accepting PUBLIC IPv4/IPv6 or CGNAT `100.64.0.0/10` local source only inside `allowed_wwan_families`), installing a gateway-less p2p `ZONE-PUBLIC` default route with `/32`/`/128` own-address deny and `route-unauth-link-ok` enforcement (host-map TLS outbound only, zero LAN, zero plaintext, zero inbound `LISTEN`).
- **Profiles:** `T3-HW-WWAN` ([`examples/alien_os/net/net_t3_hw_wwan.aln`](../examples/alien_os/net/net_t3_hw_wwan.aln)) and multi-radio `T3-HW-Wireless` ([`examples/alien_os/net/net_t3_hw_wireless.aln`](../examples/alien_os/net/net_t3_hw_wireless.aln)).

---

## Certified Policies (`AOSWL1` & `AOSN1` v5)

- **[`lib/os/net_wl_profiles.aln`](../lib/os/net_wl_profiles.aln) (`AOSWL1`):** Canonical binary wireless policy codec and 12-rule fail-closed validator (`WV1..WV12`) joining `AOSWL1`, `AOSN1` v5, and `AOSH1` v6 device attachments. Five canonical demo policies are pinned byte-for-byte by SHA-256 digest in [`bench/verify/os/AlienOsWlCert.lean`](../bench/verify/os/AlienOsWlCert.lean).
- **[`lib/os/net_profiles_v5.aln`](../lib/os/net_profiles_v5.aln) (`AOSN1` v5):** Backwards-compatible v5 network policy extension adding `wl_ifc_flags` (`is_wireless`, `has_v4`, `has_v6`, `dynamic_wwan_ip`, `owe_unauth_ap`) and `V15` rules while keeping `0` wireless imports in wired `os.net_profiles`.
- **Whole-OS Composition (`AOSW2`):** All 23 frozen decision roots in `lib/os/net_wl_access.aln` compose directly into Whole-OS Proven Access V2 ([`lib/os/whole_access.aln`](../lib/os/whole_access.aln), [`bench/verify/whole_v2/OsWholeSystemSafetyV2.lean`](../bench/verify/whole_v2/OsWholeSystemSafetyV2.lean)).

---

---

## Quickstart: Run Tests, Proofs & Benchmarks

```bash
# Run all wireless unit, adversarial & 1,000-trial property fuzz suites
./build/alien-run --lib-dir lib tests/os/net/run_os_net_wl_access_test.aln --require-lean
./build/alien-run --lib-dir lib tests/os/net/run_os_net_wpa3_test.aln
./build/alien-run --lib-dir lib tests/os/net/run_os_net_ble_test.aln
./build/alien-run --lib-dir lib tests/os/net/run_os_net_wpan_test.aln
./build/alien-run --lib-dir lib tests/os/net/run_os_net_wwan_test.aln
./build/alien-run --lib-dir lib tests/os/net/run_os_net_wl_fuzz_test.aln
./build/alien-run --lib-dir lib tests/os/net/run_os_net_wl_lab_test.aln

# Verify 0 B wireless closure across wired/Wasm profiles and CRYPTO_HITS = 0
./build/alien-run --lib-dir lib tests/os/net/run_os_net_modularity_test.aln

# Run the compiled -O2 wireless benchmark and check Light/Dark SVG freshness
./build/alien -O2 --lib-dir lib --file bench/alien_os/aliennet_wireless_bench.aln --bin /tmp/aliennet_wl_bench
/tmp/aliennet_wl_bench --check
./build/alien-run --lib-dir lib bench/alien_os/gen_wireless_svgs.aln --check
```

---

## Related Documentation

- **[AlienOS Wireless Networking Specification (v3)](designs/os/alien-os-wireless-design.md):** Full architectural contract, lock ordering, hardware qualification flags, and `AOSWL1` wire layout.
- **[AlienOS Networking & Proven Egress Specification](designs/os/alien-os-networking-design.md):** Base `AOSN1`, `NetBroker` S0..S9 pipeline, and provenance lattice.
- **[AlienOS App API & SDK](os.md):** Capability-injected application and driver interfaces.
- **[Verification & Security](verification-and-security.md):** Complete Lean 4 verification inventory and compiler security gates.
