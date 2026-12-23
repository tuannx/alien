# AlienOS Whole-OS Composed Proven Access V4 (`AOSW4`) Design

- **Status:** Approved v13.1 (3-way adversarial design review `APPROVE`, `0C/0H/0M`, final R13 findings folded below; ratified under `docs/design-review.md` review-outcome authority).
- **Owner:** AlienOS Whole-OS & Capability Architecture (`lib/os/whole_v4_access.aln`, `lib/os/whole_audit_v4.aln`, `tools/os_whole_audit.aln`, `bench/verify/whole_v4/`).
- **Extends:** Strictly extends [Whole-OS Composed Proven Access V1](alien-os-proven-access-composed-design.md) (`AOSW1`, 20 roots), [Whole-OS Composed Proven Access V2](alien-os-whole-access-v2-design.md) (`AOSW2`, 33 roots), and [Whole-OS Composed Proven Access V3](alien-os-whole-access-v3-design.md) (`AOSW3`, 44 roots) without modifying `lib/os/whole_access.aln`, any V1..V3 root signature, any frozen peer decision kernel, `src/`, or `lib/crypto*`.

## 1. Motivation, Scope, and Non-Negotiable Boundaries

`AOSW3` (`lib/os/whole_access.aln`, 44 roots, 28-bit `held-v3`) composes the 11 kernels frozen at V3 ratification.

Since then 9 more pure, zero-import, Lean-extracted decision/state-machine kernels landed:

- Post-Quantum hybrid vault sync (`AOSVLTSYNC2`), Wireless v4 (multi-BLE, Wi-Fi 7 AKM-24/FT-Roam, OWE v4, USB sibling drain fence, failover), native AlienNet v2/v3 transports (TCP, TLS 1.3, QUIC v1, HTTP/3).
- Wave M5 Boot/Keystore super-root & Display Lock Fence (`AOSHF-AGG1`), Section 8 Desktop media indicator-before-capture & trusted shutter, Desktop session/SAK teardown, and Approved v4.13 raw-flash physical silicon qualification (`AOSEJ2`).

`AOSW4` delivers four artifacts:

- **Pure composed scalar kernel (`lib/os/whole_v4_access.aln`):** all 9 newer frozen kernels atop frozen `lib/os/whole_access.aln` (20 composed kernels, 56 roots, 40-bit `held-v4`), plus opt-in pure V4 state-transition adapter helpers (`v4-shutter-step`, `v4-lock-fence-step`, `v4-pq-commit-step`, `v4-flash-step4-step`) tested in `tests/os/run_os_whole_access_test.aln` without modifying frozen peer runtime services.
- **`Init`-only Lean 4.36.0 proofs (`bench/verify/whole_v4/`):** 0-drift extraction (`OsWholeSystemV4Extracted.lean`) and universal theorems `W5-V4`, `W13..W16` (`OsWholeSystemSafetyV4.lean`).
- **Zero-crypto auditor (`lib/os/whole_audit_v4.aln` + `tools/os_whole_audit.aln`):** strict `(aosw4 (version 4) ...)` audit, `--require-v4`, `--expect-anchor <64-hex>`, `--expect-boot-pair <b1>:<b2>`, domain-separated `aosw4_digest`, mandatory `AOSWS1` `(policy-digest ...)` verification, and Lean V4 certificate emission proving Root 56 over every declared domain row.
- **Live 4-vCPU KVM Capstone gate (`tests/os/run_os_capstone_aosw4_test.aln`, `make test-os-capstone-aosw4`):** Boot #1 -> Cold Reboot #2 host-observed TPM anchor, policy digest & ordered boot-pair bound to `aosw4_digest`, Lean-verified V4 certificate, 17-case hostile mutation matrix.

### 1.1 Hard Invariants and Freeze Boundaries

- **Zero edits** to `src/` (compiler, runtime, Wasm codegen, `alien-lean`, `alien-ir-verify`), to `lib/crypto*`, and to `lib/os/whole_access.aln` (all 44 V1/V2/V3 roots, constants, `OsWholeSystemExtracted.lean`, V1..V3 proofs stay byte-identical); **zero crypto imports** in `lib/os/whole_v4_access.aln`, `lib/os/whole_audit_v4.aln`, `tools/os_whole_audit.aln` (`CRYPTO_HITS = 0`).
- **Zero edits to all 20 frozen peer kernels:** V1..V3 (`os.access`, `os.net_access`, `os.ui_access`, `os.dev_access`, `os.boot_access`, `os.net_wl_access`, `os.vault_access`, `os.net_ipv6_access`, `os.net_tcp_srv_access`, `os.vault_v2_access`, `os.ui_v2_sm`) plus V4 (`os.vault_pq_access`, `os.net_wl_v4_access`, `os.net_tcp_access`, `os.net_tls_access`, `os.net_quic_access`, `os.net_h3_access`, `os.boot_m5_sm`, `os.media_sm`, `os.ui_session_sm`).
- **LOC & purity caps:** `lib/os/whole_v4_access.aln <= 1,200` LOC (`--caps none --strict-types`, 52-bit safe scalar `fx*` only, zero `fxshl`, zero `partial`, zero heap allocation); `lib/os/whole_audit_v4.aln <= 900` LOC (`--caps none --strict-types`); `tools/os_whole_audit.aln <= 2,000` LOC (byte-identical CLI output, exit status, and certificates on V1, V2, V3 manifests).
- **Zero modularity/footprint impact:** `0 B` delta on `T0`, `T1`, `T1-Enc`, Stage-1 boot, and all embedded/Wasm32 profiles (`make test-alienfs-modularity` 100% green).
- **Honest scope:** this wave proves the composed scalar kernel, provides opt-in pure V4 adapter helpers tested in `tests/os/run_os_whole_access_test.aln`, and certifies static V4 manifests + live 4-vCPU KVM TPM boot-anchor/boot-pair provenance; frozen peer runtime services are untouched; Root 55 is strictly a scalar conjunct inside the typed `SiliconQualAuth` / `floor_lock` doorbell boundary and never replaces opaque `SiliconQualAuth`.

## 2. Exact 40-Bit Authority Bitspace, Inherited Frozen Ledger, and Canonical Forbid Masks

<a id="21-frozen-inherited-bits-027-verbatim-from-libos_whole_accessaln"></a>
### 2.1 Frozen Inherited Bits (`0..27`, verbatim from `lib/os/whole_access.aln`)

- Bits `0..2` (`WC-HELD-MASK-FS = 7`): `0 = FS-SPACE (1)`, `1 = FS-VIEW (2)`, `2 = FS-OBJECT (4)`. Bits `3..5` (`WC-HELD-MASK-NET = 56`): `3 = NET-ENDPOINT (8)`, `4 = NET-LISTEN (16)`, `5 = NET-ADMIN (32, priv)`.
- Bits `6..11` (`WC-HELD-MASK-UI = 4032`): `6 = UI-DESKTOP-ROOT (64)`, `7 = UI-SURFACE (128)`, `8 = UI-INPUT (256)`, `9 = UI-CAMERA (512)`, `10 = UI-MIC (1024)`, `11 = UI-SPEAKER (2048)` (`WC-HELD-MASK-UI-MEDIA = 3584`).
- Bits `12..15` (`WC-HELD-MASK-DEV = 61440`): `12 = DEV-MMIO (4096, priv)`, `13 = DEV-IRQ (8192, priv)`, `14 = DEV-DMA (16384, priv)`, `15 = DEV-CLASS (32768, priv)`. Bits `16..17` (`WC-HELD-MASK-KS = 196608`): `16 = KS-USE (65536)`, `17 = KS-PRIV (131072, priv)`.
- Bits `18..20` (`WC-HELD-MASK-WL = 1835008`): `18 = WL-RADIO (262144, priv)`, `19 = WL-SCAN (524288)`, `20 = WL-BLE-ATT (1048576)`. Bits `21..23` (`WC-HELD-MASK-VLT = 14680064`): `21 = VAULT-SECRET (2097152, priv)`, `22 = VLT-UI (4194304, priv)`, `23 = VLT-LEASE (8388608)`.
- Bits `24..27` (`V3`): `24 = NET-TCP-SRV (16777216)`, `25 = VLT-V2-SYNC (33554432, priv)`, `26 = UI-CLIPBOARD (67108864)`, `27 = UI-STORE-APP (134217728)`. Frozen V3 privileged mask `WC-HELD-V3-PRIV = 40300576` (bits `5, 12..15, 17, 18, 21, 22, 25`).
- Inherited Boot ABI wire enum (`docs/designs/os/alien-os-boot-pkg-keystore-design.md`, `lib/os/boot_codec.aln`, `lib/os/whole_audit_v3.aln`): `apps` use strictly `{1 = TC-SYSTEM (first-party system app), 2 = TC-STORE (third-party store app), 8 = TC-UNTRUSTED (NEVER privileged)}`; `0 = TC-TCB` is exclusively the V4 `principals` classification (never an `AOSA1` app class).

### 2.2 New Additive V4 Authority Bits (`28..39`, exact decimal powers of 2, zero `fxshl`)

- Privileged, eligible for `trust-class == 0` `TC-TCB` principals OR `dom == 18` `vaultd` with `trust-class == 1` `TC-SYSTEM` and `untrusted == 0`: bit 28 (`268435456`) `WC-HELD-VLT-PQ-PROPOSE`; bit 29 (`536870912`) `WC-HELD-VLT-PQ-QUORUM`.
- Eligible for `trust-class in {0, 1}` with `untrusted == 0`: bit 30 (`1073741824`) `WC-HELD-WL-V4-WIFI-FT`; bit 31 (`2147483648`) `WC-HELD-WL-V4-BLE-MULTI`; bit 32 (`4294967296`) `WC-HELD-WL-V4-USB-FENCE`; bit 33 (`8589934592`) `WC-HELD-NET-TCP-TLS`; bit 34 (`17179869184`) `WC-HELD-NET-QUIC-H3`; bit 37 (`137438953472`) `WC-HELD-MEDIA-CAPTURE`.
- Privileged, eligible only for `trust-class == 0` `TC-TCB` principals with `untrusted == 0`: bit 35 (`34359738368`) `WC-HELD-BOOT-M5-AGG`; bit 36 (`68719476736`) `WC-HELD-BOOT-M5-UNLOCK`; bit 38 (`274877906944`) `WC-HELD-UI-SESSION-SAK`; bit 39 (`549755813888`) `WC-HELD-FS-FLASH-QUAL` (participates via `sub-v1 & 8` `WC-SUB-DEV`).

### 2.3 V4 Participant Subsystem Mask (`WC-SUB-V4-*`, 9 bits, `0..511`) & Exact Per-Capability Mapping

- Bits: `0 (1)` `WC-SUB-V4-VLT-PQ`, `1 (2)` `WC-SUB-V4-WL-V4`, `2 (4)` `WC-SUB-V4-TCP`, `3 (8)` `WC-SUB-V4-TLS`, `4 (16)` `WC-SUB-V4-QUIC`, `5 (32)` `WC-SUB-V4-H3`, `6 (64)` `WC-SUB-V4-BOOT-M5`, `7 (128)` `WC-SUB-V4-MEDIA`, `8 (256)` `WC-SUB-V4-UI-SESSION`; maximum `WC-SUB-V4-MAX = 511`.
- **Exact per-capability-bit -> required participant mapping (enforced inside Root 56):**
  - Bit 28 or 29 (`VLT-PQ-*`) -> `(fxand sub-v4 321) == 321` (`VLT-PQ | BOOT-M5 | UI-SESSION`). Bit 30, 31, or 32 (`WL-V4-*`) -> `(fxand sub-v4 2) != 0`.
  - Bit 33 (`NET-TCP-TLS`) -> `(fxand sub-v4 12) != 0` (`TCP` enables `op=1`, `TLS` enables `op=2`, `12` both). Bit 34 (`NET-QUIC-H3`) -> `(fxand sub-v4 48) == 48` (`QUIC | H3`).
  - Bit 35 (`BOOT-M5-AGG`) -> `(fxand sub-v4 64) != 0`. Bit 36 (`BOOT-M5-UNLOCK`) -> `(fxand sub-v4 320) == 320` (`BOOT-M5 | UI-SESSION`). Bit 37 (`MEDIA-CAPTURE`) -> `(fxand sub-v4 384) == 384` (`MEDIA | UI-SESSION`).
  - Bit 38 (`UI-SESSION-SAK`) -> `(fxand sub-v4 256) != 0`. Bit 39 (`FS-FLASH-QUAL`) -> `(fxand sub-v1 8) != 0` (`WC-SUB-DEV` from explicit manifest `v4-sub-v1`).

### 2.4 Strictly Pairwise Mutually-Exclusive 40-Bit Canonical Role & Policy Masks

Every V4 domain belongs to **at most one** of 7 disjoint roles: `R_PQ` (`28..29`), `R_WL4` (`30..32`), `R_NET4` (`33..34`), `R_M5` (`35..36`), `R_MEDIA` (`37`), `R_SAK` (`38`), `R_FLASH` (`39`). All literals match their exact 40-bit sets, proven bidirectionally in Lean (`W13a`):

- `WC-HELD-V4-MAX = 1099511627775` (`2^40 - 1`); `WC-HELD-V4-PRIV-NEW = 928518242304` (bits `28, 29, 35, 36, 38, 39`); `WC-HELD-V4-PRIV = 928558542880` (`WC-HELD-V3-PRIV | WC-HELD-V4-PRIV-NEW`).
- `WC-HELD-V4-PQ-FORBID = 1098666405944`, `WC-HELD-V4-WL-FORBID = 1091993468928`, `WC-HELD-V4-NET-FORBID = 1073657868288`, `WC-HELD-V4-BOOT-M5-FORBID = 996432154168`, `WC-HELD-V4-MEDIA-FORBID = 962003660832`, `WC-HELD-V4-SAK-FORBID = 824566411320`, `WC-HELD-V4-FLASH-FORBID = 549755555384`.
- `WC-HELD-V4-STORE-FORBID = 1099377409599` (complement of `{6, 7, 8, 27}` across `0..39`); `WC-HELD-V4-FRAMED-RO-FORBID = 1099377409597` (complement of `{1, 6, 7, 8, 27}` across `0..39`).

## 3. Twelve Mechanically Extracted Composed Roots (`Roots 45..56`)

`WC-ROOT-COUNT-V4 = 56` (`20 V1 + 13 V2 + 11 V3 + 12 V4`). Every root validates flags (`0` or `1`), 40-bit `held-v4` (`0..1099511627775`), field-specific 52-bit safe scalar bounds (honoring `-1` empty BLE sibling slots in Root 47 and `-2` unknown H3 frames in Root 50), `quarantined == 0`, required participant bits, and frozen peer roots. Shorthands:

- **Lock-fence coherence** (shared snapshot via `KC-UNLOCKED`, class `4`): `m5/m5-uf-aead-class-ok 4 m5-lock-st boot-eq ep-eq == 1`, `ssm/os-ui-ssm-unlocked-live-p framed-ro ssm-lock-st quarantined pending-handoff == 1`, and `m5-lock-st == ssm-lock-st`.
- **WL common** (Roots 46..48): `(fxand sub-v4 2) != 0`, the root's bit set, `(fxand held-v4 WC-HELD-V4-WL-FORBID) == 0`, `framed-ro == 0`, `rfkill == 0`, and `wl-v4/os-wl-v4-policy-v2-ok tier version ...`.
- **Net common** (Roots 49..50): `(fxand held-v4 WC-HELD-V4-NET-FORBID) == 0`, `framed-ro == 0`, `1 <= zone <= 3`, zone-derived `eff-sink = (if zone == 1 then 8 else 16)`, `(fxand sinks-ceil eff-sink) == eff-sink`, `0 <= hwm <= 3`, `0 <= fhwm <= 3`, `0 <= max-cls <= 3`, `hwm <= max-cls`.
  - Plus conjoined 4-arg frozen provenance `net/os-net-prov-ok hwm fhwm sinks-ceil eff-sink` (enforcing `hwm < 3`, `fhwm < 2`, sink membership, and `eff-sink == 16 => hwm < 2` across all zones per `lib/os/net_access.aln`) and the stricter unpinned PUBLIC guard (`zone == 3` and `pinned == 0 => hwm == 0`).

Roots:

- **Root 45 (`os-whole-v4-vault-pq-op-ok`) -- AlienKey v2.1 PQ Hybrid Wrap / Pre-Unwrap Quorum / Post-Unwrap Commit:**
  - Common: `(fxand sub-v4 321) == 321`, `framed-ro == 0`, `0 <= fhwm <= 3` and `fhwm < 2`, `(fxand held-v4 WC-HELD-V4-PQ-FORBID) == 0`, lock-fence coherence, `sync-halted == 0`, `no-conflicting-sibling-cert == 1` (enforced BEFORE unwrap too, matching `lib/os/vault_pq_sync.aln`).
  - `op-kind == 1` (completed unwrap validation): bit 28 (`VLT-PQ-PROPOSE`), `pre-quorum-ok == 1`, AND `pq/os-vlt-pq-wrap-ok`.
    - Opt-in `v4-pq-commit-step` pre-invocation gating checks BOTH bit 28 AND the candidate-bound passing `op-kind == 2` permit against the live fence generation BEFORE invoking unwrap, carries the exact immutable validated KEM attachment bytes (or revalidates `sha256(attachment) == certified_attachment_hash`) into unwrap, then calls `op-kind == 1` on the unwrap result; tests reject quorum-only authority without bit 28, tampered attachment bytes, and stale/mismatched permits before unwrap.
  - `op-kind == 2` (pre-unwrap candidate transition + quorum): bit 29 (`VLT-PQ-QUORUM`), `pq/os-vlt-pq-epoch-transition-ok`, AND `pq/os-vlt-pq-quorum-finalize-ok`.
  - `op-kind == 3` (post-unwrap, pre-publication durable commit): bit 29, `pre-quorum-ok == 1`, `cand-bound-ok == 1` (`v4-pq-commit-step` binds op-2 validation, op-1 unwrap result, and durability evidence to the same `(vault_uuid, parent_digest, candidate_digest, fence_gen)` and rejects stale fence generations), AND `pq/os-vlt-pq-epoch-accept-ok` (`my-wrap-key-commit-ok == 1`, `state-persisted-ok == 1`).
- **Root 46 (`os-whole-v4-wl-wifi-roam-ok`) -- Wireless v4 Wi-Fi 7 AKM-24 / FT-Roam / OWE v4:** WL common (bit 30) and `wl-v4/os-wl-v4-activation-gate-ok 1 ...`.
  - `op-kind == 1` (initial Wi-Fi 7 auth): `wl-v4/os-wl-v4-wifi-auth-ok`, `akm == 24 => has-akm24 == 1`, AND **`(v4-auth-mode == 4 and akm == 9) => has-ft-sae == 1`** (exact frozen FT-SAE initial mode from `lib/os/net_wl_v4_access.aln`). `op-kind == 2` (FT-SAE / FT-Roam reassociation): `has-ft-sae == 1` AND `wl-v4/os-wl-v4-ft-roam-ok`.
  - `op-kind == 3` (OWE v4 unauthenticated AP): `has-owe-v4 == 1`, `wl-v4/os-wl-v4-owe-v4-ok`, AND `0 <= hwm <= 3`, `0 <= fhwm <= 3`, `hwm < 2`, `fhwm < 2`.
- **Root 47 (`os-whole-v4-wl-ble-bond-ok`) -- Wireless v4 Multi-Slot BLE Pair / Resume / Revoke:** WL common (bit 31) and `wl-v4/os-wl-v4-activation-gate-ok 2 ...`; sibling slot parameters allow `-1` (empty slot sentinel).
  - `op-kind == 1` (pair) / `op-kind == 2` (resume): `version == 2`, `has-ble-bond == 1` (hence `tier in {5, 8, 9}`), `(max-conns > 1 => has-multi-ble == 1)`, `ble-slot-ok`, and `ble-bond-pair-ok` (pair) or `ble-bond-resume-ok` (resume).
  - `op-kind == 3` (revoke): **intentionally permitted under both `version == 1` and `version == 2`** (cleanup after policy downgrade) once `wl-v4/os-wl-v4-bond-revoke-ok` passes.
- **Root 48 (`os-whole-v4-wl-usb-failover-ok`) -- Wireless v4 USB Drain Fence & Failover Route IFC:** WL common (bit 32).
  - `op-kind == 1` (USB sibling drain fence): `has-multi-ble == 1` (multi-BLE tier-policy enablement in `tier in {5, 8, 9}`), `bus-kind == 2` (USB strictly), AND `wl-v4/os-wl-v4-usb-drain-fence-ok`.
  - `op-kind == 2` (failover route): `has-failover == 1` (signed tier-policy failover enablement in `tier in {5, 8, 9}`), `0 <= hwm <= 3`, `0 <= fhwm <= 3`, `wl-v4/os-wl-v4-failover-route-ok`, AND `unauth-backup == 1 => hwm < 2 /\ fhwm < 2`.
- **Root 49 (`os-whole-v4-net-tcp-tls-ok`) -- Native TCP Active-Open & TLS 1.3 App TX Admission:** Net common, bit 33 set.
  - `op-kind == 1` (TCP active-open, scalar conjunct inside the broker's endpoint-dial gate in `lib/os/net_core_pipe.aln`): `(fxand sub-v4 4) != 0`, `endpoint-dial-ok == 1` (exact frozen `os.net_access` endpoint-grant & destination-match verdict on the same live snapshot), AND `tcp/os-net-tcp-open-admit`.
  - `op-kind == 2` (TLS 1.3 app TX): `(fxand sub-v4 8) != 0`, `tls/os-net-tls-app-tx-ok`, `provider-bound > 0`, `conn-tx-limit > 0`, `suite-lim = (if suite == 1 then 8388608 else if suite == 2 then 281474976710655 else 0)`, `eff-lim = min(suite-lim, provider-bound, conn-tx-limit)`, `eff-lim > 0`, `tls/os-net-tls-seq-limit-ok seq eff-lim`.
    - AND mode-conditioned full-chain time check (matching `lib/os/net_tls_native.aln`): `auth-mode in {1, 2, 3}`; CA modes `auth-mode in {1, 2}` require `chain-complete == 1` (verified leaf, every intermediate, trust anchor), `all-members-valid == 1`, `time-quality == 3`, AND `tls/os-net-tls-chain-time-ok` over `[max not_before, min not_after]`.
    - `all-members-valid == 1` means every individual certificate interval satisfies `0 <= not_before <= not_after <= 4503599627370495` BEFORE intersection reduction (rejecting a negative intermediate `not_before` hidden by `max`). T1-TLS PIN-only `auth-mode == 3` requires `pinned == 1` without wall-clock chain-time.
- **Root 50 (`os-whole-v4-net-quic-h3-ok`) -- Native QUIC v1 1-RTT & HTTP/3 Frame Admission:** Net common, `(fxand sub-v4 48) == 48`, bit 34 set.
  - Peer guards: `state == 3` (`QUIC-STATE-ESTABLISHED`), **`suite == 4865`** (exact frozen TLS_AES_128_GCM_SHA256 `8,388,608` ceiling per `lib/os/net_quic_v1.aln`, rejecting unsupported suites), `ctx-aead-limit > 0`, `eff-lim = min(8388608, ctx-aead-limit)`, `quic/os-net-quic-tx-auth-ok`, `quic/os-net-quic-post-ok` with `orderly-close-auth = 0` (ordinary post path).
  - Also `quic/os-net-quic-aead-limit-ok pkts-sealed eff-lim`, `quic/os-net-quic-spin-zero-ok`, and `h3/os-net-h3-frame-allowed-ok` (honoring the `-2` unknown-frame sentinel, forbidding `PUSH_PROMISE` type `5` by client policy and reserved HTTP/2 frames).
- **Root 51 (`os-whole-v4-boot-m5-agg-ok`) -- Wave M5 `AOSHF-AGG1` Super-Root & `.aosa` T-RESERVE:** `(fxand sub-v4 64) != 0`, bit 35 set, `(fxand held-v4 WC-HELD-V4-BOOT-M5-FORBID) == 0`, `framed-ro == 0`, `frz == 0`, `0 <= fhwm <= 3` and `fhwm < 2`, `boot-anchor-ok == 1`; `op-kind == 1` (`m5-agg-begin-ok == 1`), `op-kind == 2` (`m5-agg-finish-ok == 1`), `op-kind == 3` (`63 <= dom-hwm <= 1048574` AND `m5-pkg-reserve-next-hwm dom-hwm consent-ok == dom-hwm + 1`).
- **Root 52 (`os-whole-v4-boot-m5-unlock-ok`) -- Display Lock Fence Coherence (`Begin` vs `KC-UNLOCKED` Release):** `(fxand sub-v4 320) == 320`, bit 36 set, `(fxand held-v4 WC-HELD-V4-BOOT-M5-FORBID) == 0`, `framed-ro == 0`, `pending-handoff == 0`, `m5-lock-st == ssm-lock-st`.
  - `op-kind == 1` (unlock begin): `m5/m5-uf-unlock-admit m5-lock-st enrolled frz == 1` AND `ssm/os-ui-ssm-unlock-begin-ok framed-ro quarantined ssm-lock-st live-ready == 1`. `op-kind == 2` (`KC-UNLOCKED` class `4` release): `m5/m5-uf-aead-class-ok 4 m5-lock-st boot-eq ep-eq == 1` AND `ssm/os-ui-ssm-unlocked-live-p framed-ro ssm-lock-st quarantined pending-handoff == 1`.
- **Root 53 (`os-whole-v4-media-capture-ok`) -- Section 8 Media Capture Indicator-Before-Capture & Shutter Scalar Admission:** `(fxand sub-v4 384) == 384`, bit 37 set, `(fxand held-v4 WC-HELD-V4-MEDIA-FORBID) == 0`, `framed-ro == 0`, lock-fence coherence, `screen-locked == 0`.
  - `op-kind == 1` (camera preview): bit `512` + `os-media-sm-preview-deliver-ok == 1`; `op-kind == 2` (still): bit `512` + `still-resv-match == 1` + `os-media-sm-still-deliver-ok == 1`; `op-kind == 3` (mic PCM): bit `1024` + `os-media-sm-pcm-deliver-ok == 1`; `op-kind == 4` (single-shot shutter scalar admission): bit `512` + `os-media-sm-shutter-step == 1`.
  - Opt-in `v4-shutter-step` atomically retires each qualified Root-11 event identity (`ev_id`) / one-shot dispatch receipt at mint time (no event mints a second token) and binds the token to `(camera_session_id, preview_epoch, placed_visible_ok == 1)`.
  - At first consumption it rechecks all three bindings, then atomically consumes the token, debits capture budget and bounded staging credit, advances `shutter-seq` via `os-media-sm-shutter-next-{token,seq}`, and creates a session-bound `still_resv_id` linked to `(live_acq_id, sample_id)`, matched and atomically removed at `op-kind == 2` delivery.
  - Tests: duplicate mint from the same `ev_id`, wrong-session first use, consumption after preview invalidation, reused activation with advanced seq, budget exhaustion across distinct activations, delivery after acquisition invalidation, unrelated still, repeat delivery.
- **Root 54 (`os-whole-v4-ui-session-sak-ok`) -- Desktop Host-Envelope Admission, Sticky `framed_ro`, Present/Handoff & SAK:** frozen `os.ui_session_sm` host-op enum `1 = VISIBILITY`, `2 = PRESENTATION`, `3 = SAK`, `4 = INPUT`, `5 = AUTHORITY`.
  - Common: `(fxand sub-v4 256) != 0`, `tok-ok == 1`, `ssm/os-ui-ssm-boot-nonce-ok == 1`, sticky mode `ssm/os-ui-ssm-next-framed-ro already prev-framed req-framed == next-framed`, and `ssm/os-ui-ssm-host-op-allowed next-framed op-kind == 1`.
  - `op-kind == 2` (`PRESENT`, unified for `next-framed` `1` and `0`, matching `lib/os/consent_state.aln` and `lib/os/ui_svc_wm.aln`) classifies FIRST via `k = ssm/os-ui-ssm-handoff-latch-kind` (ordinary non-latching presentations with cleared handoff IDs `0` need no `present-match-p == 1`):
    - `k == 0` (ordinary non-latching, incl. cleared handoff IDs `0`): `verified == 1`, `next-lock-st == prev-lock-st`, `next-pending == pending-handoff` (positive witness with cleared IDs `0`).
    - `k == 1` (lock-frame latch): `ssm/os-ui-ssm-present-match-p == 1`, `scanout-gen-eq == 1`, `frame-fence-gen == live-fence-gen`, AND `lock-ev-gen-eq == 1` (recording `(live_fence_gen, live_lock_ev_gen)` per `lib/os/consent_state.aln`); stale `frame-fence-gen` or `lock-ev-gen-eq == 0` returns `false`, and `v4-lock-fence-step` invalidates saved lock-frame evidence on fence, scanout, OR `lock_evidence_gen` change.
    - `k == 1` strictly rejects `prev-lock-st == 1` (`UNLOCKED`) and `prev-lock-st == 4` (`UNLOCKING-DISPLAY`), splitting into:
      - `prev-lock-st in {0, 2}` (`NEVER-UNLOCKED` / `LOCKED`, e.g. unframed boot lock handoff before first unlock): evidence-only latch recording `(live_fence_gen, live_lock_ev_gen)`, consuming the host submission (`next-pending == 0`), preserving `next-lock-st == prev-lock-st`.
      - That evidence is verified at authenticated unlock commit `{0, 2} -> 4`, which requires live `framed-ro == 0`, BOTH saved lock-frame freshness AND verdict bound `(verdict_fence_gen == live_fence_gen /\ verdict_lock_ev_gen == live_lock_ev_gen)` per `lib/os/ui_svc_io.aln`, then increments `lock_evidence_gen`, clears the saved lock-frame generation, and mints a fresh `neutral_handoff_tok` (tested with a `framed-ro == 1` commit rejection where both freshness checks pass).
      - `prev-lock-st == 3` (`LOCKING`): two-evidence joint lock-barrier completion; the host submission is consumed on frame latch; while `ks-barrier-acked == 0` OR `ack-fence-gen != live-fence-gen`, `next-lock-st` MUST stay `3` (`LOCKING`).
      - ONLY when `frame-fence-gen == live-fence-gen` AND `lock-ev-gen-eq == 1` AND `ks-barrier-acked == 1` AND `ack-fence-gen == live-fence-gen` may `next-lock-st` become `(if was-never-unlocked == 1 then 0 else 2)` with `next-pending == 0`.
    - `k == 2` (neutral-frame unlock latch `4 -> 1`, per `lib/os/consent_state.aln`): `ssm/os-ui-ssm-present-match-p == 1`, `next-framed == 0` (framed PRESENT can NEVER promote to `UNLOCKED`), `prev-lock-st == 4` (`UNLOCKING-DISPLAY`), `handoff-tok-eq == 1` (the fresh `neutral_handoff_tok` minted at authenticated unlock commit), `scanout-gen-eq == 1`, `next-lock-st == ssm/os-ui-ssm-handoff-next-lock`, `next-pending == ssm/os-ui-ssm-handoff-next-pending`.
      - `k == 2` does NOT re-check the cleared pre-commit `lock_evidence_gen` (already checked and incremented by authenticated commit on `{0, 2} -> 4`).
    - `next-framed == 1` additionally enforces `(fxand held-v4 WC-HELD-V4-FRAMED-RO-FORBID) == 0` and `next-lock-st != 1`.
    - Opt-in `v4-lock-fence-step` tests: full first-boot unlock (`0` evidence-only latch -> authenticated commit `0 -> 4` -> neutral latch `4 -> 1`), scheduling-gap `lock_evidence_gen` bump rejecting commit BEFORE `0 -> 4`.
      - Also re-latching a fresh post-gap frame before presenting a stale pre-gap verdict (rejected), ordinary cleared-ID presentation (`k == 0`), `prev-lock-st == 1` rejection on `k == 1`, scanout-change invalidation of saved frame evidence, both ack orders, stale-frame and stale-barrier fence-gen rejections in both orders, neutral-latch guards, both terminal states `{0, 2}`.
  - `op-kind == 1` with `next-framed == 1`: `(fxand held-v4 WC-HELD-V4-FRAMED-RO-FORBID) == 0`.
  - `op-kind in {3, 4, 5}`: `next-framed == 0`, bit 38 set, `(fxand held-v4 WC-HELD-V4-SAK-FORBID) == 0`; for `op-kind == 3` (`SAK`), `ssm/os-ui-ssm-sak-next-lock prev-lock-st next-framed == next-lock-st` AND, when `ssm/os-ui-ssm-sak-barrier-needed prev-lock-st next-lock-st == 1` OR `pending-sak-ack == 1`, `sak-barrier-done == 1`.
- **Root 55 (`os-whole-v4-flash-silicon-write-ok`) -- Raw-Flash `AOSEJ2` Physical Silicon-Qual Scalar Conjunct:** scalar conjunct inside the typed `SiliconQualAuth` / `floor_lock` doorbell boundary (`lib/os/hal_flash_ej.aln`).
  - Common: `(fxand sub-v1 8) != 0`, bit 39 set, `(fxand held-v4 WC-HELD-V4-FLASH-FORBID) == 0`, `framed-ro == 0`, mutating ops only (`2 <= op <= 4`, rejecting `op == 1` read), `auth-kind == 2` (`0` absent and `1` `SimFlashAuth` rejected), `floor-fenced == 0`, `0 <= floor-ep <= cert-rev-ep <= 4503599627370495`, `attach-gen-eq == 1`, `quiesce-fenced == 0`, `key-preflight-ok == 1`, `dev/os-flash-op-ok` (Root 22) == `true`.
  - 4-segment floor vs authorized below-floor terminal completion (per Approved v4.13 Section 1 & Flash Journal v2.6): `below-floor-mode == 0` (ordinary write/erase admission) requires `usable-segs >= 4`.
  - `below-floor-mode == 1` (authorized post-LIVE below-floor Step-4 recovery on an append-capable successor before latching `ERR_RO` and withholding any writable handle): admits `op in {2, 3, 4}` ONLY when `step4-live-succ == 1`, `step4-reserved-pend == 1`, `step4-append-ok == 1`, AND `step4-target-bound == 1`.
  - `below-floor-mode == 2` (authorized `4 -> 3` terminal `RETIRE` journal append pair during Step 3 hygiene or `FORMAT` cleanup right after a confirmed terminal erase failure drops usable segments from `4` to `3`, before latching `ERR_RO`): admits ONLY `op == 2` (`PROGRAM` of the exact `RETIRE` record pair on the live append-capable successor lane) when **`usable-segs == 3`** (rejecting `usable-segs <= 2` or `>= 4`), `step4-live-succ == 1`, `step4-append-ok == 1`, AND `step4-target-bound == 1`.
    - For mode 2, `step4-target-bound` is derived by `v4-flash-step4-step` strictly from a confirmed terminal erase failure transition for that segment (tested against a byte-exact `RETIRE` with no qualifying `4 -> 3` transition).
  - Non-extracted opt-in adapter `v4-flash-step4-step` (keeping `lib/os/whole_v4_access.aln` zero-allocation scalar) derives the exact command `(expected_op, expected_byte_off, expected_byte_len, expected_payload_bytes)` from live `(writer_seg, reserved_seq, geometry, lane_page_cursor, step4_phase, pending_logical_blk, current_phys_mapping, selected_phys_target, live_meta_erase_gen)` via canonical `ej-encode-record` + stride padding.
    - Encoding: pre-spare `BAD` against `current_phys_mapping`, `RETIRE` against the failed segment (`4 -> 3`), `DONE.b = live_meta_erase_gen[blk] + 1` ONLY for metadata blocks `0..3` and `DONE.b = 0` for non-metadata blocks `>= 4`, exact zero-fill next-page bytes for `op == 4`; it computes `sha256` inside the adapter to produce scalar `step4-target-bound`.
    - Tests: `4 -> 3` terminal `RETIRE`, legal NAND spare remap, pre-spare `BAD` on an already-remapped block, valid non-metadata `DONE` (`blk >= 4, b == 0`), stale sequence at a reused slot, unrelated block, out-of-phase command, wrong `meta_erase_gen`, wrong invalidate page.
- **Root 56 (`os-whole-v4-manifest-domain-ok`) -- 40-Bit Grant-Derived Role, Eligibility, Participant & Lock-Mode Closure:** computes every eligibility, role forbid, and participant requirement **internally** from `held-v4`:
  - Validates `0 <= dom-id <= 4503599627370495`, `0 <= held-v4 <= WC-HELD-V4-MAX`, `trust-class in {0, 1, 2, 8}` (`0 = TC-TCB` V4 principals only; `1 = TC-SYSTEM` first-party system app; `2 = TC-STORE`; `8 = TC-UNTRUSTED`), `untrusted in {0, 1}`, `framed-ro in {0, 1}`, `flash-auth-req in {0, 1, 2}`, `m5-lock-mode in {0, 1}`, `0 <= sub-v1 <= 15`, `0 <= sub-v4 <= 511`.
  - Untrusted consistency: `trust-class == 8` (`TC-UNTRUSTED`) denies ALL V4 bits (`28..39`) regardless of `untrusted`, AND `untrusted == 1 => (fxand held-v4 (WC-HELD-V4-MAX - 268435455)) == 0`.
  - Privileged eligibility: PQ bits `{28, 29}` (`805306368`) require `untrusted == 0` AND (`trust-class == 0` OR (`dom-id == 18` AND `trust-class == 1`)), binding `vaultd` (`dom = 18`, `TC-SYSTEM`, matching `tools/os_whole_audit.aln` and `lib/os/vault_pq_sync.aln`) without opening PQ bits to any other `TC-SYSTEM` app; other privileged bits `{35, 36, 38, 39}` (`927712935936`) require `untrusted == 0` AND `trust-class == 0` (`TC-TCB` only).
  - Unprivileged eligibility: `(fxand held-v4 (WC-HELD-V4-MAX - 268435455)) != 0 => (untrusted == 0 /\ (trust-class == 0 \/ trust-class == 1))`.
  - `TC-STORE` confinement (intentional V4 tightening over V3; system store-registry services use `trust-class == 0` without bit 27): `(trust-class == 2) <=> ((fxand held-v4 134217728) != 0)`, and when `trust-class == 2`, `(fxand held-v4 WC-HELD-V4-STORE-FORBID) == 0`. `framed-ro == 1 => (fxand held-v4 WC-HELD-V4-FRAMED-RO-FORBID) == 0`.
  - Pairwise mutual exclusion across all 7 roles `R_i`: `(fxand held-v4 R_i) != 0 => (fxand held-v4 F_i) == 0`; exact per-capability-bit participant closure (Section 2.3); any lock-gated bit `{28, 29, 36, 37}` requires `m5-lock-mode == 1`; bit `39` (`FS-FLASH-QUAL`) requires `flash-auth-req == 2`.

## 4. `AOSW4` Manifest Grammar, Canonical Digest, Zero-Crypto Auditor & Live KVM Gate

### 4.1 Strict `AOSW4` Grammar, Inherited V1..V3 Audit Prerequisite & Canonical `aosw4_digest`

- Grammar: `(aosw4 (version 4) ...)` strictly extends `(aosw3 (version 3) ...)`; V1/V2/V3 parsers stay byte-identical.
- **Full inherited V1..V3 audit prerequisite:** before V4 closure or certificate emission, the auditor runs the complete frozen V1..V3 Pass-1/Pass-2 audit (V3 TCP listener/zone/port confinement, V2 wireless/vault rules, V1 ceilings/epochs) on the projected V3 manifest and fails closed on any inherited finding.
- **`v4-sub-v1`:** `inherited-sub-v1` is derived strictly from the manifest's inherited presence mask (bit `0` FS if `aosp1`/spaces present, bit `1` NET if `aosn1`/net grants, bit `2` UI if `aosd1`/ui grants, bit `3` DEV if `aosh1` binding OR dev grants); an optional `(v4-sub-v1 m)` override MUST satisfy `(fxand m inherited-sub-v1) == m` (cannot assert absent DEV) and defaults to `inherited-sub-v1`.
- **Conflict-free trust-class & principal grant derivation:**
  - `apps` keep the inherited required `(trust-class 1|2|8)` field untouched (`1 = TC-SYSTEM`, `2 = TC-STORE`, `8 = TC-UNTRUSTED`, no conflict with `tools/os_whole_audit.aln` or `lib/os/boot_codec.aln`); effective V4 class is the inherited `trust-class`.
  - So apps hold unprivileged V4 bits when `trust-class == 1` and `untrusted == 0`, privileged PQ bits `{28, 29}` ONLY when `dom-id == 18` (`vaultd`, `TC-SYSTEM`, `untrusted == 0`; verified with a manifest-plus-adapter witness through pre-quorum, unwrap, and commit), and ZERO other privileged V4 bits (`trust-class == 8` `TC-UNTRUSTED` is denied all V4 bits even if `untrusted == 0`).
  - `principals` add optional `(v4-role-class 0|1|2|8)` (default `0 = TC-TCB`); grant-only `held-v4` seeds **both** app grants AND principal keystore grants (`KS-USE` bit 16 / `KS-PRIV` bit 17 from `principals` keystore declarations; V3's seed untouched) plus `(v4-caps (<cap-kind> ...))` mapping to bits `28..39`.
  - Trust premise: the V4 audit/certificate proves consistency under the manifest's declared principal/app classifications; Stage-1 verified boot `AOSU1`/`AOSV1` establishes runtime principal identity.
  - Per-domain optional V4 clauses (validated over ALL declared domains BEFORE `--app` filtering): `(v4-caps (...))`, `(v4-sub-mask <0..511>)`, `(framed-ro 0|1)`, `(flash-auth-req 0|1|2)`, `(m5-lock-mode 0|1)` (defaults `0`).
- **Normative byte encoding of `aosw4_digest` & `--expect-step-sha256`:**
  - Closed 12-token `v4-caps` table (serialized in strict ASCII byte order): `"boot-m5-agg"` (bit 35), `"boot-m5-unlock"` (bit 36), `"fs-flash-qual"` (bit 39), `"media-capture"` (bit 37), `"net-quic-h3"` (bit 34), `"net-tcp-tls"` (bit 33), `"ui-session-sak"` (bit 38), `"vlt-pq-propose"` (bit 28), `"vlt-pq-quorum"` (bit 29), `"wl-v4-ble-multi"` (bit 31), `"wl-v4-usb-fence"` (bit 32), `"wl-v4-wifi-ft"` (bit 30). Unknown or duplicate tokens fail closed.
  - `aosw4_digest`: lowercase hex SHA-256 over exact UTF-8 bytes `"AOSW4-DIGEST-V1\n" || "v3=" || aosw3_digest_hex || "\n" || "sub_v1=" || dec(v4_sub_v1) || "\n"`, then one line per declared domain ID sorted strictly ascending:
    - `"dom=" || dec(id) || "|cls=" || dec(eff_cls) || "|unt=" || dec(untrusted) || "|sub4=" || dec(v4_sub_mask) || "|fro=" || dec(framed_ro) || "|far=" || dec(flash_auth_req) || "|m5l=" || dec(m5_lock_mode) || "|h4=" || dec(held_v4) || "|caps=" || join_ascii_sorted_unique(v4_caps, ",") || "\n"`.
  - `--expect-step-sha256`: lowercase hex SHA-256 over exact UTF-8 bytes `"AOSW4-STEP-V1|" || join_dec(old_14_ints, ",") || "|" || join_dec(new_14_ints, ",")` (14-integer old + 14-integer new epoch vectors in frozen `os-wc-epoch-step-ok` parameter order, base-10 ASCII, no leading zeros or spaces).
  - Verified by shared golden vectors (host producer & auditor) AND a permutation-invariance test scoped to **V4 domain-row declaration order and V4 `v4-caps` token order** (`aosw3_digest` preserves inherited V2/V3 `vltcap` ordering verbatim).

<a id="42-zero-crypto-auditor--exact-static-vs-host-bound-certificate-contracts-libos_whole_audit_v4aln--toolsos_whole_auditaln"></a>
### 4.2 Zero-Crypto Auditor & Exact Static vs Host-Bound Certificate Contracts (`lib/os/whole_audit_v4.aln` + `tools/os_whole_audit.aln`)

- `lib/os/whole_audit_v4.aln` (`<= 900` LOC, `--caps none --strict-types`, 0 crypto imports): grant-only `held-v4` (including principal keystore grants), Pass-2 Root 56 closure over every declared domain, canonical `aosw4_digest`, V4 Lean cert emission.
- `tools/os_whole_audit.aln` (`<= 2,000` LOC): `(aosw4 (version 4) ...)`, `--require-v4` (`ERR_WOS_VERSION` on `< 4` before fallback or cert emission), `--expect-policy-digest <64-hex>` (independent host-supplied expected `aosw4_digest`, preventing paired manifest+snapshot substitution under identical host boot pins), `--expect-anchor <64-hex>`, `--expect-boot-pair <b1>:<b2>`.
  - **`--expect-step-sha256 <64-hex>`:** independent host-computed SHA-256 over the canonical 28-integer Root-7 `(old-vec, new-vec)` pair, removing substitution of non-boot vector fields while the live provenance claim stays scoped to host-observed `(b1, b2, content_replay_ok, space3_oid_1, space3_oid_2, tpm_sha1, tpm_sha2)`.
- **Two-mode V4 certificate contract (`AlienOsWholeSystemCert_v4.lean`):**
  - **Static mode** (none of `--expect-policy-digest`, `--expect-anchor`, `--expect-boot-pair`, `--expect-step-sha256`): emits `wos_v4_digest_pinned` (pinning `aosw4_digest`) + `wos_v4_domains_all_closed` (`os_whole_v4_manifest_domain_ok_typed ... = true` over EVERY declared domain row of the complete grant-derived inventory).
  - **Host-bound mode** (`--expect-policy-digest` AND `--expect-anchor` AND `--expect-boot-pair` AND `--expect-step-sha256` AND `--snapshot`; partial host-bound flags fail closed with `ERR_WOS_BIND`): requires `aosw4_digest == expect_policy_digest`, `boot-anchor` mode `2`, `manifest.live.boot == b2`, `b2 > b1`, matching `policy-digest`, and an exact unique Root-7 `b1 -> b2` snapshot step whose 28-integer vector pair matches `--expect-step-sha256`.
    - Emits (1) `wos_v4_digest_and_anchor_pinned`, (2) `wos_v4_boot_step_sound` (`os_wc_epoch_step_ok_typed <exact host-verified old vector> <exact host-verified new vector> = true`), (3) `wos_v4_domains_all_closed`.
  - **Completeness & byte-exact freshness:** the trusted auditor establishes completeness across all declared rows; verifiers (`tests/os/run_os_whole_audit_test.aln` + `tests/os/run_os_capstone_aosw4_test.aln`) check byte-exact regeneration of the certificate from the manifest and expected host policy/anchor/step pins (negative regression: deleting one domain row from an otherwise valid certificate is rejected).

### 4.3 Live 4-vCPU KVM Capstone `AOSW4` Gate (`tests/os/run_os_capstone_aosw4_test.aln`)

- `make test-os-capstone-aosw4` runs the frozen Capstone V2.1 kernel (`examples/alien_os/unified_x64/kcapstone.c`, untouched) across two ordered live 4-vCPU KVM boots:
  - Boot #1 persists an export (newly allocated `space3_oid_1`) and TPM state `tpm_sha1` (host-assigned monotonic persistence boot index `b1 = 1`).
  - Cold Reboot #2 verifies presence and exact byte-content replay of Boot #1's export (`content_replay_ok = 1`), creates a second export with strictly increasing OID (`space3_oid_2 > space3_oid_1`), and persists `tpm_sha2` (`b2 = 2`).
  - The host computes the mode-2 anchor `sha256("AOSW4-KVM-ANCHOR-V1|" || b1 || "|" || b2 || "|" || space3_oid_1 || "|" || space3_oid_2 || "|" || tpm_sha1 || "|" || tpm_sha2)`, derives the deterministic 28-integer Root-7 vector pair for `(b1, b2)` and its `--expect-step-sha256`, sets `manifest.live.boot = b2`, and pins `--expect-policy-digest <host-policy-sha256>`.
  - It runs `tools/os_whole_audit.aln --manifest <path> --require-v4 --expect-policy-digest <policy-sha256> --expect-anchor <anchor-sha256> --expect-boot-pair 1:2 --expect-step-sha256 <step-sha256> --snapshot <snap> --emit-lean <cert>` and kernel-verifies `AlienOsWholeSystemCert_v4.lean` under Lean 4.36.0 (`0 sorry`, `0` user axioms, `-DwarningAsError=true`).
- All **17 hostile mutation cases** must fail (case 17: paired valid-manifest + matching-snapshot substitution against host `--expect-policy-digest` -> `ERR_WOS_BIND`):
  1. Downgrade to `AOSW3` under `--require-v4` -> `ERR_WOS_VERSION`.
  2. `AOSWS1` `(policy-digest ...)` mismatch -> `ERR_WOS_BIND`.
  3. Wrong `--expect-anchor` vs manifest `boot-anchor` -> `ERR_WOS_BIND`.
  4. Substituted valid-but-wrong `--expect-boot-pair` OR same `(b1, b2)` with a substituted legal Root-7 vector (`--expect-step-sha256` mismatch) -> `ERR_WOS_BIND`.
  5. Valid manifest + matching `policy-digest` whose `manifest.live.boot != b2` -> `ERR_WOS_BIND`.
  6. Non-monotonic boot epoch rollback in `AOSWS1` -> rejected.
  7. Physical flash domain with `fs-flash-qual` + `flash-auth-req 1` (`SimFlashAuth`) -> rejected.
  8. First-party domain (`trust-class 1`) claiming privileged `boot-m5-agg` -> rejected.
  9. `TC-STORE` (`trust-class 2`) app claiming any V4 bit (`net-tcp-tls`) -> rejected.
  10. `framed-ro 1` domain holding mutating V4 bit (`boot-m5-unlock`) -> rejected.
  11. PQ Vault domain (`vlt-pq-quorum`) holding `net-tcp-tls` -> rejected.
  12. PQ Vault domain holding `boot-m5-agg` (role collision) -> rejected.
  13. Native Net domain (`net-quic-h3`) holding `wl-v4-wifi-ft` (role collision) -> rejected.
  14. Media Capture domain (`media-capture`) holding `vlt-pq-propose` -> rejected.
  15. Lock-gated domain (`vlt-pq-propose`) with `m5-lock-mode 0` -> rejected.
  16. Partial host-bound CLI flags (`--expect-anchor` without `--expect-boot-pair`) or unknown V4 grant / out-of-range `v4-sub-mask 512` -> rejected.

## 5. `Init`-Only Lean 4.36.0 Extraction & Proof Contract (`bench/verify/whole_v4/`)

### 5.1 Two-Step Extraction Recipe & Flat-Name Verifier Registry

- **Exact two-step extraction (matching `bench/verify/run_verify.aln`):**
  1. `./build/alien --expand-macros --file lib/os/whole_v4_access.aln --lib-dir lib --out <tmp_expanded.aln>`
  2. `./build/alien-lean --file <tmp_expanded.aln> --roots <12 V4 roots> --module OsWholeSystemV4Extracted --import-prelude --out bench/verify/whole_v4/OsWholeSystemV4Extracted.lean`
- **Flat-name `Init`-only allowlist:** `OsWholeSystemSafetyV4.lean` uses flat import keys (as in `bench/verify/run_verify.aln`), importing ONLY `Init` transitively via `AlienPrelude`, `OsWholeSystemV4Extracted`, and the independent frozen peer extracts:
  - Peer extracts: (`OsWholeSystemExtracted`, `OsNetAccessExtracted`, `OsVaultPqExtracted`, `OsNetWlV4Extracted`, `OsNetTcpExtracted`, `OsNetTlsNativeExtracted`, `OsNetQuicExtracted`, `OsNetH3Extracted`, `OsBootM5SmExtracted`, `OsUiMediaSmExtracted`, `OsUiSessionSmExtracted`, `OsDevAccessExtracted`).
  - `OsVaultPqExtracted`, `OsWholeSystemV4Extracted`, `OsWholeSystemSafetyV4` are registered in `bench/verify/run_verify.aln` (`0 sorry`, `0` user axioms, `0 native_decide`, `-DwarningAsError=true`, `100% #print axioms`, 0-drift re-extraction).

### 5.2 Required Theorem Families (`W5-V4`, `W13..W16`)

- **`W5-V4` Bridges & Boundary Parity:** exact `rfl` / definitional bridges from every extracted `_typed` root `45..56` to its independent specification over its exact input domain (including signed `-1` BLE empty-slot and `-2` H3 unknown-frame sentinels), plus bridges to the independent peer extracts.
- **`W13a` Exact 40-Bit Disjointness & Bidirectional Mask Characterization:** all 40 bits `0..39` pairwise disjoint, `WC-HELD-V4-MAX < 2^52`, exact bidirectional bit-membership for all 9 forbid masks, pairwise mutual exclusion across all 7 V4 roles.
- **`W13` Cross-Subsystem Display Lock-Fence & Media Capture Non-Leakage (under shared lock-fence snapshot premise):** across Roots 45 (all 3 PQ branches), 52 `op-kind == 2` (`KC-UNLOCKED` class `4` release), and 53 (preview, still, PCM, shutter), each of:
  - `m5_lock_st != 1`, `ssm_lock_st != 1`, `m5_lock_st != ssm_lock_st`, `framed_ro == 1`, `pending_handoff != 0`, `quarantined == 1` gives `false`.
  - Indicator-before-publication: `presented_epoch < arm_epoch` or `strip_indicator_latched != 1` => Root 53 `false` on every branch.
- **`W14` Native Transport (`TCP`/`TLS 1.3`/`QUIC`/`HTTP/3`) & Wireless v4 IFC Confinement (per-operation):**
  - Root 49 `op-kind == 2` (TLS 1.3): `provider_bound <= 0`, `conn_tx_limit <= 0`, `seq >= eff_lim`, or (CA `auth_mode in {1, 2}`) `time_quality != 3` => `false`; PIN-only `auth_mode == 3` with `pinned == 1` preserves T1-TLS compatibility.
  - Root 50 (QUIC/H3): `state != 3`, `suite != 4865`, `ctx_aead_limit <= 0`, `pkts_sealed >= min(8388608, ctx_aead_limit)`, `spin_bit != 0`, or `frame_type == 5` (`PUSH_PROMISE` forbidden by policy) => `false`.
  - Roots 49 & 50: `zone` outside `1..3`, missing zone-derived sink (`8` loopback / `16` LAN+PUBLIC), `os-net-prov-ok` violations (`hwm >= 3`, `fhwm >= 2`, or `eff_sink == 16 /\ hwm >= 2`), OR `zone == 3` with `pinned == 0` and `hwm > 0` => `false`.
  - Roots 46, 47 & 48: a missing signed tier-policy enable bit (`has_akm24` for `akm=24`, `has_ft_sae` for initial `mode=4, akm=9` and roam `op=2`, `has_owe_v4` for `op=3`, `has_ble_bond` for BLE pair/resume, `has_multi_ble` for `max_conns > 1` & USB drain fence, `has_failover` for failover route) or unsupported tier => `false`.
    - Root 48 `op=1` with `bus_kind != 2` => `false`; Root 48 `op=2` with `unauth_backup == 1` and (`hwm >= 2` or `fhwm >= 2`) => `false`.
- **`W15` Wave M5 Super-Root Freshness, PQ Quorum Finality & Physical Flash `SiliconQualAuth` Command Admission:**
  - Root 51: `frz == 1` => `false` on all 3 branches; `op-kind == 3` (T-RESERVE) with `dom_hwm < 63` or `dom_hwm > 1048574` => `false`.
  - Root 45: `op-kind == 1` or `3` with `pre_quorum_ok == 0` => `false`; `op-kind == 2` & `3` with `sync_halted == 1`, `no_conflicting_sibling_cert == 0`, `duplicate_signer == 1`, `revoked_signer == 1`, or insufficient continuing voters => `false`.
  - Root 55: `op == 1`, `auth_kind == 0`, `auth_kind == 1` (`SimFlashAuth`), `floor_fenced == 1`, `cert_rev_ep < floor_ep`, `quiesce_fenced == 1`, `key_preflight_ok == 0`, `framed_ro == 1`, (`below_floor_mode == 0` and `usable_segs < 4`), (`below_floor_mode == 2` and `op != 2`), OR (`below_floor_mode == 2` and `usable_segs != 3`) => `false`.
    - Plus positive witnesses for `below_floor_mode == 1` (`op in {2, 3, 4}`) and `below_floor_mode == 2` (`usable_segs == 3` `4 -> 3` terminal `RETIRE` `op == 2`); full below-floor recovery & `RETIRE` completion (`ERR_RO` latch + withheld writable handle) is verified in `v4-flash-step4-step` in `tests/os/run_os_whole_access_test.aln`.
- **`W16` V1..V3 Preservation, Eligibility, Sticky `framed_ro`, `TC-STORE`, `m5-lock-mode` & Constructive Witnesses:**
  - Exact low-28-bit preservation `held_v4 &&& 268435455 = held_v3 ||| principal_ks_grants` (exactly `held_v4 &&& 268435455 = held_v3` on every `apps` row, where `principal_ks_grants = 0`).
  - `trust_class == 1` (`TC-SYSTEM`) is denied privileged bits `{35, 36, 38, 39}` for EVERY `dom-id` and PQ bits `{28, 29}` for EVERY `dom-id != 18` (positive `dom-id == 18` `vaultd` witness); `trust_class == 8` (`TC-UNTRUSTED`) and `TC-STORE` (`trust_class == 2`) are denied ALL bits `28..39`; `m5-lock-mode == 0` is denied lock-gated bits `{28, 29, 36, 37}`.
  - `framed_ro == 1` forbids every bit in `WC-HELD-V4-FRAMED-RO-FORBID` and (with `already == 1` and `prev_framed == 1`) cannot downgrade via `os-ui-ssm-next-framed-ro`; positive witnesses for EVERY operation branch AND negative witnesses for every security guard across Roots `45..56`.

## 6. Phased Delivery Plan

- **Phase 1 (Design Ratification):** 3-way adversarial design review to unanimous `APPROVE`, index in `docs/README.md`, land to `origin/main`.
- **Phase 2 (Kernel + Lean Extraction & Proofs):** implement `lib/os/whole_v4_access.aln` (plus pure opt-in V4 adapter helpers), generate 0-drift `bench/verify/whole_v4/OsWholeSystemV4Extracted.lean`, prove `bench/verify/whole_v4/OsWholeSystemSafetyV4.lean`, register in `bench/verify/run_verify.aln`, `Makefile` (`verify-os-whole-access`), and `tools/scripts/check-test-hygiene.aln`.
- **Phase 3 (Zero-Crypto Auditor + Tests + Live KVM Gate):** implement `lib/os/whole_audit_v4.aln`; wire `--require-v4`, `--expect-policy-digest`, `--expect-anchor`, `--expect-boot-pair`, `--expect-step-sha256` into `tools/os_whole_audit.aln`.
  - Phase 3 also: add `tests/fixtures/os_whole/v4_full_os.aosw4`; create `tests/os/run_os_capstone_aosw4_test.aln` (`make test-os-capstone-aosw4`); extend `tests/run_os_whole_kernel_test.aln` and `tests/os/run_os_whole_{audit,proof,access}_test.aln`; verify 0 B modularity impact and byte-identical V1..V3 outputs.
- **Phase 4 (Review & Docs):** cross-family adversarial code review; sync `README.md`, `docs/verification-and-security.md`, `docs/cli-and-tooling.md`; pass `sync-doc-links --check`, `check-test-hygiene`, `./build/alien-test --only 0`; land to `origin/main`.
