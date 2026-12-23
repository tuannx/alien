# AlienOS Whole-OS Composed Proven Access V2 (`AOSW2`): Seven-Subsystem Composition with Wireless & AlienKey Credential Vault

- **Status:** Approved v3.7 (unanimous 3-way adversarial design review).
- **Builds On:**
  - V1 Whole-OS Composed Access: [`docs/designs/os/alien-os-proven-access-composed-design.md`](alien-os-proven-access-composed-design.md) (`AOSW1`, 5 subsystems, Roots `1..20`, `W1..W6`).
  - Proven Wireless Access: [`docs/designs/os/alien-os-wireless-design.md`](alien-os-wireless-design.md) (`lib/os/net_wl_access.aln`, 23 frozen extracted roots, `bench/verify/os/OsNetWlSafety.lean`).
  - AlienKey Credential Vault: [`docs/designs/os/alien-os-vault-design.md`](alien-os-vault-design.md) (`lib/os/vault_access.aln`, 18 frozen extracted roots, `bench/verify/vault/OsVaultSafety.lean`, `PREREQ-REG`).

## 1. Motivation, Architectural Thesis, and Honest Threat Model

### 1.1 The Seven-Subsystem Composition Gap

V1 ([`lib/os/whole_access.aln`](../../../lib/os/whole_access.aln), `AOSW1`) composes AlienFS `os.access`, AlienNet `os.net_access`, Desktop `os.ui_access`, HW-HAL `os.dev_access`, and Boot `os.boot_access` across 20 extracted scalar roots (`W1..W6`) plus the build-time auditor [`tools/os_whole_audit.aln`](../../../tools/os_whole_audit.aln). Two more subsystems have frozen, extracted `Init`-only Lean 4.36.0 kernels:

- **AlienOS Wireless (`lib/os/net_wl_access.aln`, 23 frozen roots):** Wi-Fi / SAE / OWE, BLE RPA / Pairing / ATT, 802.15.4 WPAN / 6LoWPAN, WWAN MBIM PDN, RF-kill kill-switch, and untrusted RX-scheduling radio driver isolation.
- **AlienKey Credential Vault (`lib/os/vault_access.aln`, 18 frozen roots, `PREREQ-REG`):** `vaultd` / `alien-key` (Section 1.3), encrypted `user_vault` Space (`space_id = 4`, `CLS-SENSITIVE (3)`, `SINK-LOCAL (1)` only, `SINK-AI-AGENT = 0`), single-use TCB consent receipts (`SYSTGT-VAULT-LEASE = 6`, `SYSTGT-VAULT-ACTION = 7`), and blind agent delegation (Browser / Net / Certified App sinks) under the explicit `WC-PATH-VAULT-BLIND` / `WC-HELD-VAULT-SECRET` declassification boundary.

Local proofs (`OsNetWlSafety.lean`, `OsVaultSafety.lean`) leave four cross-subsystem properties that V2 joins in `os/whole_access.aln`, proves in `bench/verify/os/OsWholeSystemSafetyV2.lean`, and audits over the full manifest grant inventory in `tools/os_whole_audit.aln`:

- **Wireless driver isolation across subsystems** (Root 21, `W7a`; Section 1.3 driver class).
- **Tier-bound radio emission & route confinement** (Section 4.2, `W7b..W7d`): only `T3-HW` (`tier = 6`) is wireless-capable; RF-kill, quarantine, or terminal latch denies every phase including `REQUAL-INIT`; OWE/WWAN `DATA` is confined to `req_zone = 3 (ZONE-PUBLIC)` via internally derived route flags bound to the kernel-owned radio and live negotiated-link record.
- **Vault `user_vault` exclusivity, `vaultd` zero-net isolation, and read-to-egress non-disclosure** (Roots `27..31`, `W8`, Section 6.1 inventory checks): reading `user_vault` forces the post-read sink ceiling to `SINK-LOCAL`; agents use credentials only via `WC-PATH-VAULT-BLIND = 6` with mode-bound sinks (`Browser = 5`, `AlienNet = 17`, certified non-agent App).
- **Immediate state denial vs. permanent monotone epoch revocation** (`W9`): RF-kill, `radio_state != 0`, vault lock, desktop lock, quarantine, or framed-RO deny Root 32 at once (`W9b`); monotone advances (boot, domain gen, FS/Net/UI/Dev triples, Wireless `(att, rf_ep)`, Vault `(lock_ep, disp_ep, pol_ep)`) permanently revoke stale authorities (`W9a`) even after RF-kill or lock clears.

### 1.2 Architectural Thesis and Honest Enforcement Boundary

Extend `AOSW1` (5 subsystems, Roots `1..20`, `W1..W6`) to **7 subsystems (`AOSW2`, Roots `1..33`, `W1..W9`)** under four invariants:

- **100% V1 backward compatibility:** Roots `1..20`, `WC-ROOT-COUNT = 20`, `WC-HELD-MAX = 262143`, `WC-HELD-PRIV = 192544`, `WC-PATH-RENDER..LOOPBACK = 1..5`, `W1..W6`, and `AOSW1` parsing stay unchanged. V2 appends `WC-ROOT-COUNT-V2 = 33`, Roots `21..33`, `WC-PATH-VAULT-BLIND = 6`, held bits `18..23`, `AOSW2` manifests, and `W7..W9`.
- **Zero restatement, definitional `rfl` bridges:** every V2 root calls frozen exported roots of `os.net_wl_access`, `os.vault_access`, `os.access`, `os.boot_access` directly; `OsWholeSystemSafetyV2.lean` proves `rfl` equality for every transitively extracted callee against `OsNetWlExtracted` and `OsVaultExtracted`.
- **Zero modularity impact (`0 B` delta) and zero crypto in auditor:** `lib/os/whole_access.aln` and `tools/os_whole_audit.aln` stay opt-in (`0 B` delta on `T0`, `T1`, `T1-Enc`, Stage-1). The auditor never imports `lib/os/net_wl_profiles.aln` or any `lib/crypto*` module; it imports only crypto-free `os.net_wl_access`, `os.net_wl_abi`, `os.vault_access`, `os.vault_profiles`, and runtime builtin `sha256`.
- **Honest Enforcement & Proof Boundary** (consistent with V1 Section 4.11 `Runtime Integration Status`):
  - **Build-time enforcement (`tools/os_whole_audit.aln` + `AlienOsWholeSystemCert.lean`):** audits the complete grant inventory across 7 subsystems, derives `held-v2` from `FSCAP`, `NETCAP`, `UICAP`, `DEVCAP`, `KSCAP`, `WLCAP`, `VLTCAP`, rejects fail-closed every privilege widening, omitted driver/vault declaration, or cross-domain `user_vault` leak, and emits the deterministic Lean 4 certificate.
  - **Runtime adapter contract** (implemented separately under AlienKey `PREREQ-REG` and Wireless `awl-1..4`, zero edits to frozen runtime modules in this track): the `dom = 1` kernel adapter builds all inputs from kernel-authoritative state under `PermitLock`.
    - For active-radio calls (`tx-phase in {1, 2}`, Scan, WPAN, WWAN, BLE ATT) and Vault calls it derives `subs-ext` strictly from the operation (`1` Wireless, `2` Vault, `3` combined; never `0`), binds BOTH the V2 operational root and Root 32 `os-wc-v2-ext-coherent-p` to the same caller (`caller-dom`, `caller-gen`), authority (`wl-boot`, `wl-radio-id`, `wl-att`, `wl-rf-ep` / `vlt-boot`, `vlt-lock-ep`, `vlt-disp-ep`, `vlt-pol-ep`), and live state records.
    - It evaluates the frozen sink predicate (`os-vlt-blind-{browser,net,app}-ok` for blind auth; Root 22 as the final TX gate, supplemented by Roots 24/25 for WPAN/WWAN, with `req-wl-bit`, `link-gen`, `live-link-auth-mode`, and route attributes read from the same kernel-owned TX/radio/link record).
    - **Mandatory Space-4 runtime mediation and lock linearization:** every AlienFS operation with ANY kernel-resolved operand targeting reserved `WC-VLT-SPACE-ID (4)` (`user_vault`), including source operands of multi-Space operations and calls through generic or legacy AlienFS entry points, is a Vault call and MUST linearize Root 27 (`os-wc-vault-space-isolation-ok`) + Root 32 (`subs-ext` bit `2` set) against Vault lock and epoch transitions through the commit point.
    - Linearization: hold `PermitLock` across authorization and access, or revalidate Roots 27 and 32 under `PermitLock` at commit and discard staged read bytes/references or uncommitted mutation on failure.
    - For every Space-4 read, the decoded `os-acc-hwm-next` provenance (`dom_sinks_ceil <= 1`) is installed on the reading domain before publishing bytes or a usable reference and is supplied to every subsequent egress check.
    - For `REQUAL-INIT` (`tx-phase = 0`, `radio-state = 2` firmware staging, which skips Root 32's `radio-state = 0` check), the adapter evaluates Root 22 with V1 Root 6 `os-wc-coherent-p(0, caller-dom, caller-gen, live-boot, launch-boot, launch-gen, ...)` so `launch-boot == live-boot` and `launch-gen == caller-gen` hold on requalification too.
    - Check + lease-use accounting / TX emission execute under the same `PermitLock`; `att` / `rf_ep` bump on radio reset and `lock_ep` / `disp_ep` / `pol_ep` bump on lock/session/policy transitions, so stale authorities stay revoked after recovery.
    - Mandatory negative adapter tests (`awl-1..4` / `PREREQ-REG`): missing `subs-ext` bit, mismatched authority/coherence records, stale requalification launch, `test_generic_fs_space4_denied_when_vault_locked` (generic AlienFS entry denies Space 4 whenever `vlt-state != 1` or `caller-dom != 18`).
    - Also `test_space4_lock_transition_aborts_before_commit` (a Vault lock between authorization and commit publishes no staged bytes/references and commits no Space-4 mutation); pure scalar combined-gate probes live in `tests/run_os_whole_kernel_test.aln`.
  - **Adapter-attested inputs:** `fw-qualified`, `link-up`, `scan-permit-ok`, `len-ok`, and `rcpt-*-eq` are attested by `dom = 1` / `dom = 18` under `PermitLock` (like V1 `digest-ok`/`signer-ok`); all cross-subsystem epoch checks, tier-to-profile maps, route flags, and unlock states are computed inside the extracted roots.

### 1.3 Threat Model and Principal Classification

- **TCB domains (never untrusted app/agent or wireless driver):**
  - `dom = 1`: Layer-0/1 kernel (`supervisor`, `PermitLock`, `VaultLeaseTable`, `VaultPublishToken`, radio RF-kill and epoch authority). `dom = 2`: `init` (`supervisor`, keystore `COUNTER` principal).
  - `dom = 3`: `AlienFiles` (system file manager, `trust_class = 1`; authorized in frozen `os-vlt-os-cred-use-ok` for `cred_kind = 2` AlienFS Space DEK alongside `dom = 1`).
  - `dom = 14`: display compositor (secure layer, TCB consent UI). `dom = 17`: AlienNet `netstack` (blind HTTPS header-injection sink `lease_mode = 4`).
  - `dom = 18`: `vaultd` (`TCB_SERVICE`, sole owner of `user_vault` `space_id = 4`, sole `WC-HELD-VAULT-SECRET` holder; zero AlienNet, UI, HW-HAL, Wireless, `VLT-UI`, or `VLT-LEASE`).
  - `dom = 19`: `alien-key` (display-confined Vault UI, sole `WC-HELD-VLT-UI` holder; zero direct AlienFS, AlienNet, HW-HAL, Keystore, Wireless, `VAULT-SECRET`, or `VLT-LEASE`).
  - `dom = 43`: wireless network manager / OS Wi-Fi credential consumer (frozen `os-vlt-os-cred-use-ok` for `cred_kind = 3`).
- **Non-TCB domains:**
  - `dom = 5` (`AlienBrowser`): sink for blind form/Passkey/TOTP injection (`lease_mode in 1..3`); never a blind agent.
  - Blind AI agents: strictly `(4, 6..13) U (64..1048575)` (excluding `1, 2, 3, 5, 14, 17, 18, 19, 43`), holding `WC-HELD-VLT-LEASE` and zero `WC-HELD-V2-PRIV` bits.
  - Untrusted wireless radio drivers: outside `{1, 2, 3, 14, 17, 18, 19, 43}`, holding `WC-HELD-WL-RADIO` and HW-HAL device grants only (`net_recv_ok = 0`, `single_iso_grp = 1`, zero FS/Net/UI/KS/Scan/BLE-ATT/Vault bits; per-radio physical resource binding enforced separately by HW-HAL / `AOSWL1` `WV1..WV12`).

## 2. Modularity, Import Boundaries, and the Zero-Edit Set

### 2.1 Zero-Edit Set (Hard Boundaries)

Track 3 (`wos-v2`) makes **ZERO edits** to:

- `src/` (compiler, runtime, AIR, `alien-lean`) and `lib/crypto*.aln` (`CRYPTO_HITS = 0`).
- Frozen read-only: `lib/os/net_wl_access.aln`, `lib/os/net_wl_abi.aln`, `lib/os/net_wl_profiles.aln`; `lib/os/vault_access.aln`, `lib/os/vault_abi.aln`, `lib/os/vault_ui_abi.aln`, `lib/os/vault_profiles.aln`, `lib/os/vault_store.aln`, `lib/os/vault_lease.aln`, `lib/os/vault_broker.aln`, `lib/os/vault_browser.aln`, `lib/os/vault_net.aln`, `lib/os/vault_net_host.aln`, `lib/os/vault_app_sink.aln`.
- Frozen read-only (imported via `LEAN_PATH`): `bench/verify/vault/*` and `bench/verify/os/OsNetWl*.lean`.
- Frozen read-only: `lib/os/access.aln`, `lib/os/net_access.aln`, `lib/os/ui_access.aln`, `lib/os/dev_access.aln`, `lib/os/boot_access.aln`; plus `lib/os/fs_*.aln`, `lib/os/ui_svc*.aln`, `examples/alien_os/desktop/apps/*`.

### 2.2 Permitted File Edits and New Files

- `docs/designs/os/alien-os-whole-access-v2-design.md` (this spec, indexed in `docs/README.md`); `docs/README.md` (index entry linking `ALIEN-OS-WHOLE-ACCESS-V2-DESIGN.md`); `docs/verification-and-security.md` (register `OsWholeSystemSafetyV2.lean` in the proof inventory).
- `lib/os/whole_access.aln` (`<= 1,400` LOC): import `os.net_wl_access` and `os.vault_access`; keep Roots `1..20` and `WC-ROOT-COUNT = 20`; append V2 constants (`WC-PATH-VAULT-BLIND`, `WC-HELD-VAULT-SECRET`, `WC-ROOT-COUNT-V2 = 33`), tier-profile maps, and Roots `21..33`.
- `lib/os/whole_ceilings.aln` (`<= 280` LOC): canonical V2 Wireless and Vault tier expectations, `dom = 18` / `dom = 19` declarations, `user_vault` Space ID (`4`) ceiling row, and canonical `T3-HW` `AOSWL1` digest constant (pinned by cross-test parity against `os.net_wl_profiles`).
- `tools/os_whole_audit.aln` (`<= 1,950` LOC): `AOSW1` (unchanged V1 behavior; rejected under `--require-v2`) and `AOSW2` (version 2, `WLCAP`, `VLTCAP`, `WL_PROFILE`, `WL_DRIVER`, `VAULT_PROFILE`, `VAULT_SPACE`, `VAULT_UI`, `BIND aoswl1`/`aosvp1`, inventory-driven role/exclusivity checks, V2 certificate emission). Zero crypto imports, verified transitively: `os.vault_profiles` -> `os.vault_abi` -> `os.vault_ui_abi` -> `os.vault_access` + `result`; `os.net_wl_abi` -> `os.net_abi` + `result`.
- `lib/os/whole_audit_v2.aln` (`<= 450` LOC, new, zero crypto): pure `--caps none --strict-types` `AOSW2` parser, inventory-driven 7-subsystem auditor, and V2 certificate theorem emitter, imported only by `tools/os_whole_audit.aln` (`0 B` impact on `T0`/`T1`/`T1-Enc`/Stage-1).
- `bench/verify/os/OsWholeSystemExtracted.lean` (generated): re-extracted by `build/alien-lean` over all 33 roots. `bench/verify/os/AlienOsWholeSystemCert.lean` (generated): emitted by `tools/os_whole_audit.aln --canonical`, importing `OsWholeSystemSafety` and `OsWholeSystemSafetyV2`. `bench/verify/os/OsWholeSystemObligations.lean` (extended): V2 rows for Roots `21..33` and `W7..W9`.
- `bench/verify/whole_v2/OsWholeSystemSafetyV2.lean` (`<= 1,400` LOC, new): `Init`-only Lean 4.36.0 proofs of `W5-V2` `rfl` bridges, named mask derivations, and universal `W7..W9` (`0 sorry`, no user-declared axioms, `0 native_decide`).
- `tests/run_os_whole_kernel_test.aln` and `tests/os/run_os_whole_{audit,proof,access}_test.aln` (extended): append `bench/verify/vault` to `LEAN_PATH` in `run_os_whole_proof_test.aln`; V2 root extraction/parity/mutation tests.
  - Also 27+ negative `AOSW2` probes (omitted declarations, partial wireless flags, every V2 held bit); zero crypto in the auditor's transitive import closure; canonical `AOSWL1` digest parity against `os.net_wl_profiles`; header tier-to-profile parity (`tier 6 -> wl_profile 5`, `tier 5 -> wl_profile 4`); `0 B` modularity on `T0`/`T1`/`T1-Enc`/Stage-1.
- `Makefile`: wire `OsWholeSystemSafetyV2.lean` into `verify-os-whole-access` / `check-test-hygiene` if required.

## 3. Verified Frozen Callee ABI Inventory (Exact Verbatim Signatures)

Signatures are verbatim from the frozen sources.

<a id="31-frozen-wireless-roots-libos_net_wl_accessaln"></a>
### 3.1 Frozen Wireless Roots (`lib/os/net_wl_access.aln`)

- **R01 `os-wl-valid-id-p`** (1 arg): `(x)` -> `1 <= x <= 4503599627370495`. **R02 `os-wl-valid-ts-p`** (1 arg): `(x)` -> `0 <= x <= 4503599627370495`. **R03 `os-wl-flag-p`** (1 arg): `(x)` -> `x == 0 || x == 1`.
- **R04 `os-wl-lease-ok`** (2 args): `(now-ms lease-exp)` (transitively called by R16). **R05 `os-wl-rfkill-clear-p`** (4 args): `(global-rfkill radio-state quarantined term-latch)`.
- **R06 `os-wl-driver-role-ok`** (6 args): `(dom-id has-net-cap has-fs-cap has-ks-cap net-recv-ok single-iso-grp)`.
- **R08 `os-wl-scan-admit-ok`** (24 args): `(boot live-boot radio live-radio att live-att pgen live-pgen sess live-sess sep live-sep rpep live-rpep dep live-dep now-ms exp-ms led-class led-hw-qual led-rb ui-ind rfkill quarantined)`.
- **R16 `os-wl-ble-att-ok`** (31 args): `(dir cap-active anc-alive boot-eq att-eq conn-eq sec-gen-eq db-eq owner-eq gen-eq slot-ep-eq req-match now-ms lease-exp enc-link enc-key-size link-sec cap-min-sec op-bit cap-ops svc-match mtu cap-max-mtu bytes-used req-len byte-quota dom-hwm dom-fhwm dom-sinks rfkill quarantined)`.
- **R17 `os-wl-wpan-tx-ok`** (9 args): `(sec-level req-sec-level tx-fc persistent-tx-ctr-ok key-prov-ok pan-match peer-known rfkill quarantined)`.
- **R20 `os-wl-wwan-pdn-ok`** (15 args): `(apn-match basic-connect-cid reg-state roaming-allowed roaming-consent plmn-consent-match reg-gen-eq pdn-gen-eq pkt-family-ok bytes-used pkt-len metered-quota mtu rfkill quarantined)`.
- **R21 `os-wl-route-ifc-ok`** (5 args): `(ifc-owe ifc-wwan dir-inbound-new req-zone req-tls-mode)`. **R23 `os-wl-profile-matrix-ok`** (2 args): `(profile-id wl-flags)`.
- **R22 `os-wl-tx-emit-ok`** (16 args): `(tx-phase cmd-class radio-state fw-qualified reset-inc-eq att-eq rf-ep-eq link-gen-eq link-up scan-permit-ok uses-entropy ent-restore-match ent-reseed-match len-ok term-latch quarantined)`.

<a id="32-frozen-alienkey-vault-roots-libos_vault_accessaln"></a>
### 3.2 Frozen AlienKey Vault Roots (`lib/os/vault_access.aln`)

- **R01 `os-vlt-valid-id-p`** (1 arg): `(x)` -> `1 <= x <= 4503599627370495`. **R03 `os-vlt-flag-p`** (1 arg): `(x)` -> `x == 0 || x == 1`.
- **R04 `os-vlt-lease-time-ok`** (2 args): `(now-ms exp-ms)` (transitively called by R11, R17). **Private helper `os-vlt-action-receipt-ok`** (14 args, transitively extracted via R08, R15).
- **R05 `os-vlt-state-unlocked-ok`** (8 args): `(boot live-boot desktop-state vault-state lock-ep live-lock-ep qstate framed-ro)`.
- **R08 `os-vlt-reveal-ok`** (18 args): `(caller-dom caller-untrusted unlocked-ok cred-kind totp-interval-ok rcpt-valid rcpt-unused rcpt-consumer-dom rcpt-target-kind rcpt-op rcpt-action-match rcpt-entry-match rcpt-boot-eq rcpt-lock-ep-eq rcpt-disp-ep-eq rcpt-decision now-ms rcpt-exp-ms)`.
- **R11 `os-vlt-lease-live-ok`** (27 args): `(boot live-boot lock-ep live-lock-ep disp-ep live-disp-ep policy-ep live-policy-ep lease-active agent-dom live-agent-dom agent-gen live-agent-gen entry-id live-entry-id policy-ver live-policy-ver lease-mode req-mode used-cnt max-uses now-ms exp-ms desktop-state vault-state qstate framed-ro)`.
- **R15 `os-vlt-os-cred-use-ok`** (18 args): `(caller-dom unlocked-ok cred-kind obj-id-match op-auth rcpt-valid rcpt-unused rcpt-consumer-dom rcpt-target-kind rcpt-op rcpt-action-match rcpt-entry-match rcpt-boot-eq rcpt-lock-ep-eq rcpt-disp-ep-eq rcpt-decision now-ms rcpt-exp-ms)`.
- **R16 `os-vlt-profile-matrix-ok`** (5 args): `(profile-id has-vault-mod has-net-grant-vaultd tpm-backed wasm-disclosed)`.
- **R17 `os-vlt-publish-commit-ok`** (35 args): `(pub-state boot live-boot lock-ep live-lock-ep disp-ep live-disp-ep desktop-state vault-state qstate framed-ro lease-revoked now-ms lease-exp-ms agent-dom live-agent-dom agent-gen live-agent-gen broker-gen live-broker-gen entry-id live-entry-id policy-ver live-policy-ver policy-ep live-policy-ep target-dom live-target-dom target-gen live-target-gen sink-ep live-sink-ep lease-mode req-mode totp-step-eq)`.

<a id="33-frozen-alienfs--boot-roots-reused-in-v2-libos_accessaln-libos_boot_accessaln"></a>
### 3.3 Frozen AlienFS & Boot Roots Reused in V2 (`lib/os/access.aln`, `lib/os/boot_access.aln`)

- **`acc/os-acc-hwm-next`** (8 args, `lib/os/access.aln:230`): `(cur-hwm cur-fhwm cur-sinks obj-cls origin-foreign obj-sinks caller-dom obj-owner)` -> computes `ns = fxand cur-sinks obj-sinks`, packed as `nh + nf*16 + ns*256`.
- **`acc/os-acc-egress-allowed-core`** (19 args, `lib/os/access.aln:278`): `(cap-active anc-alive cap-boot live-boot cap-owner caller-dom cap-gen caller-gen cap-obj-ep live-obj-ep cap-slot-ep live-slot-ep cap-sinks dom-hwm dom-fhwm dom-sinks-ceil req-sink now-ms lease-exp)` -> calls `os-acc-sink-gate-ok(cap-sinks, dom-hwm, dom-fhwm, dom-sinks-ceil, req-sink)`, which requires `(fxand dom-sinks-ceil req-sink) == req-sink`.
- **`acc/os-acc-fs-allowed-core`** (43 args, `lib/os/access.aln:433`):
  - `(cap-active obj-erased anc-alive cap-boot live-boot cap-owner caller-dom cap-gen caller-gen cap-obj-ep live-obj-ep cap-slot-ep live-slot-ep cap-space target-space cap-obj-id target-obj-id cap-grantor cap-pol-ep obj-pol-ep cap-ops cap-types cap-sinks cap-flags cap-max-cls conf-cls sealed new-cls new-sealed old-sinks new-sinks old-foreign new-foreign space-min-cls dom-hwm dom-fhwm dom-sinks-ceil obj-owner obj-type scope-ok req-op now-ms lease-exp)`.
- **`ba/os-ba-valid-id-p`** (1 arg, `lib/os/boot_access.aln`): `(x)` -> `1 <= x <= 4503599627370495`.

<a id="4-libos_whole_accessaln-v2-complete-frozen-abi--normative-specification"></a>
## 4. `lib/os/whole_access.aln` V2: Complete Frozen ABI & Normative Specification

### 4.1 Closed V2 Encodings (V1 Constants Strictly Preserved)

All V1 constants stay **unchanged**: `WC-ROOT-COUNT = 20`, `WC-PATH-RENDER..LOOPBACK = 1..5`, `WC-SUB-FS..DEV = 1..8`, `WC-HELD-FS-SPACE..KS-PRIV = 1..131072`, `WC-HELD-MAX = 262143`, `WC-HELD-PRIV = 192544`, `WC-OP-* = 1..9`. V2 appends:

- **Root count:** `WC-ROOT-COUNT-V2 = 33` (Roots `1..20` V1 + Roots `21..33` V2).
- **Vault declassification path (`PREREQ-REG`):** `WC-PATH-VAULT-BLIND = 6` is the single explicit vault blind-injection boundary (`os-wc-v2-path-sink(6) = 0`, never an AlienFS raw-byte egress sink; paths `1..5` delegate identically to V1 `os-wc-path-sink`).
- **Extended subsystem bits:** `WC-SUB-WL = 16` (bit 4), `WC-SUB-VLT = 32` (bit 5), `WC-SUB-V2-MAX = 63`, plus ext-pair mask `subs-ext in 0..3` (`1 = Wireless`, `2 = Vault`) for Roots `32..33`.
- **Extended 24-bit held mask (`held-v2 in 0..16777215`):** bits `0..17` identical to V1 `WC-HELD-*`; `WC-HELD-WL-RADIO = 262144` (bit 18, privileged: wireless radio driver only); `WC-HELD-WL-SCAN = 524288` (bit 19: scan permit holder); `WC-HELD-WL-BLE-ATT = 1048576` (bit 20: BLE ATT client cap).
  - `WC-HELD-VAULT-SECRET = 2097152` (bit 21, privileged: `dom = 18 vaultd` ONLY; exact `PREREQ-REG` symbol); `WC-HELD-VLT-UI = 4194304` (bit 22, privileged: `dom = 19 alien-key` ONLY); `WC-HELD-VLT-LEASE = 8388608` (bit 23: blind `VaultAuthLease` agent handle).
  - `WC-HELD-V2-MAX = 16777215` (`2^24 - 1`); `WC-HELD-V2-PRIV = 6746144` (`192544 + 262144 + 2097152 + 4194304`).
  - Named subsystem masks (derived algebraically in Lean from bit definitions, never opaque literals): `WC-HELD-MASK-FS = 7` (bits `0..2`), `WC-HELD-MASK-NET = 56` (bits `3..5`), `WC-HELD-MASK-UI = 4032` (bits `6..11`), `WC-HELD-MASK-DEV = 61440` (bits `12..15`), `WC-HELD-MASK-KS = 196608` (bits `16..17`), `WC-HELD-MASK-WL = 1835008` (bits `18..20`), `WC-HELD-MASK-VLT = 14680064` (bits `21..23`).
  - `WC-HELD-WL-DRV-FORBID = 16453631` (`FS + NET + UI + KS + WL-SCAN + WL-BLE-ATT + VLT`, exact complement of `DEV | WL-RADIO` in `0..16777215`).
  - `WC-HELD-VLT-SPC-FORBID = 14614520` (`NET + UI + DEV + KS-PRIV + WL + VLT-UI + VLT-LEASE`, exact complement of `FS | KS-USE | VAULT-SECRET` in `0..16777215`).
  - `WC-HELD-VLT-UI-FORBID = 12578879` (`FS + NET + DEV + KS + WL + VAULT-SECRET + VLT-LEASE`, exact complement of `UI | VLT-UI` in `0..16777215`); `WC-HELD-VLT-OS-FORBID = 12845056` (`WL-RADIO + VLT-UI + VLT-LEASE`).
- **Reserved principal & Vault Space constants:** `WC-DOM-VAULTD = 18`, `WC-DOM-VAULT-UI = 19`, `WC-VLT-SPACE-ID = 4`, `WC-VLT-SPACE-CLS = 3`, `WC-VLT-SPACE-SINK-MASK = 1`.

### 4.2 Internal Pure Scalar Tier-Profile Maps & Helpers (Canonical Tiers `0..11`)

Every V2 operational root takes the canonical Whole-OS `tier` (`0..11`, matching `lib/os/vault_profiles.aln` and `lib/os/whole_ceilings.aln`) and maps it internally via pure extracted helpers (zero free profile spoofing):

- **`os-wc-tier-wl-profile(tier)`** (`0..11 -> 0..5`, `-1` out of range, rejected by `os-wl-profile-matrix-ok`): `tier 0 (T0)` -> `0`, `tier 1 (T1)` -> `1`, `tier 2 (T1-Enc)` -> `1`, `tier 3 (T1-TLS)` -> `2`, `tier 4 (T2)` -> `3`, `tier 5 (T3-Wasm)` -> `4`.
  - `tier 6 (T3-HW)` -> `5` (`wl_flags in 0..15`), `tier 7 (Stage-1)` -> `0`, `tier 8 (Browser-Cold)` -> `4`, `tier 9 (T1-UDP)` -> `1`, `tier 10 (T2-TPM)` -> `3`, `tier 11 (T2-Testbed)` -> `3`; every tier except 6 forces `wl_flags = 0`.
- **`os-wc-tier-vlt-profile(tier)`** (`0..11 -> 0..11`, `-1` out of range): identity on `0..11`, exactly matching `os-vlt-profile-matrix-ok`: headless/Stage-1/Browser-Cold tiers `0, 1, 2, 3, 7, 8, 9` require `has_vault_mod = 0`; `4, 6, 11` require `has_vault_mod = 1, tpm = 0, wasm = 0`; `5` requires `has_vault_mod = 1, tpm = 0, wasm = 1`; `10` requires `has_vault_mod = 1, tpm = 1, wasm = 0`.
- **`os-wc-held-v2-valid-p(held-v2)`:** `(and (fx>= held-v2 0) (fx<= held-v2 16777215))`.
- **`os-wc-blind-agent-dom-p(dom)`:** `(and (or (and (fx>= dom 4) (fx<= dom 13)) (and (fx>= dom 64) (fx<= dom 1048575))) (not (fx= dom 5)))` (excludes `1, 2, 3, 5, 14..63`, including `14, 17, 18, 19, 43`).
- **`os-wc-blind-target-ok(lease-mode, target-dom, target-held-v2, agent-dom)`:** `lease-mode in {1, 2, 3}` (Browser): `(fx= target-dom 5)` (`AlienBrowser`); `lease-mode == 4` (AlienNet): `(fx= target-dom 17)` (`netstack`); any other mode: `nil`.
  - `lease-mode == 5` (Certified App): `(and (os-wc-blind-agent-dom-p target-dom) (not (fx= target-dom agent-dom)) (os-wc-held-v2-valid-p target-held-v2) (fx= (fxand target-held-v2 8388608) 0) (fx= (fxand target-held-v2 6746144) 0))` (non-agent, unprivileged target; app-sink certification enforced alongside by frozen `os-vlt-blind-app-ok` at the runtime adapter).
- **`os-wc-v2-path-sink(path)`:** `0` for `path = 6` (`WC-PATH-VAULT-BLIND`), V1 `os-wc-path-sink(path)` for `1..5`, else `0`.

### 4.3 Authoritative Specification of Roots `21..33` (Exact Signatures & Arities)

Every arity matches its parameter tuple exactly; all 13 roots are `<= 49` scalar parameters (matching V1's 49-arg `os-wc-flow-transfer-ok`). Notation (all exact):

- `<R08 os-wl-scan-admit-ok tuple>` etc. splices the Section 3 callee parameter tuple verbatim in order; "over its tuple" passes that tuple by name.
- "Matrix check": `wl/os-wl-profile-matrix-ok(os-wc-tier-wl-profile(tier), wl-flags)` (Roots `22..26`) or `vlt/os-vlt-profile-matrix-ok(os-wc-tier-vlt-profile(tier), 1, 0, tpm-backed, wasm-disclosed)` (Roots `27..31`). Every root taking `held-v2` requires `os-wc-held-v2-valid-p(held-v2)` (Roots 22/24/25 via Root 21).
- "Containment": `os-wc-wl-driver-containment-ok(caller-dom, held-v2, net-recv-ok, single-iso-grp)` with live `net-recv-ok` and `single-iso-grp` (never hardcoded). "RF-kill clear": `wl/os-wl-rfkill-clear-p(rfkill, radio-state, quarantined, term-latch)`.
- "Receipt unlocked": `vlt/os-vlt-state-unlocked-ok(rcpt-boot, live-boot, desktop-state, vault-state, rcpt-lock-ep, live-lock-ep, qstate, framed-ro)`, `vlt/os-vlt-valid-id-p(live-disp-ep)`, and `(fx= rcpt-disp-ep live-disp-ep)`.

Roots:

- **Root 21: `os-wc-wl-driver-containment-ok` (4 args)** `(dom-id held-v2 net-recv-ok single-iso-grp)`: `dom-id` not in `{1, 2, 3, 14, 17, 18, 19, 43}`, `(fxand held-v2 262144) == 262144` (`WC-HELD-WL-RADIO`), `(fxand held-v2 16453631) == 0` (`WC-HELD-WL-DRV-FORBID`; HW-HAL `DEV` bits permitted subject to `single-iso-grp = 1` and HW-HAL/`AOSWL1` per-radio binding), AND `wl/os-wl-driver-role-ok(dom-id, 0, 0, 0, net-recv-ok, single-iso-grp)`.
- **Root 22: `os-wc-wl-tx-route-ok` (33 args)**
  - Signature: `(tier wl-flags req-wl-bit caller-dom held-v2 net-recv-ok single-iso-grp global-rfkill radio-state quarantined term-latch tx-phase cmd-class fw-qualified reset-inc live-reset-inc att live-att rf-ep live-rf-ep link-gen live-link-gen link-up scan-permit-ok uses-entropy ent-restore-match ent-reseed-match len-ok link-auth-mode live-link-auth-mode dir-inbound-new req-zone req-tls-mode)`
  - Matrix check, `req-wl-bit in {1, 2, 4, 8}`, `(fxand wl-flags req-wl-bit) == req-wl-bit`, containment; `wl/os-wl-flag-p(global-rfkill)` AND `(fx= global-rfkill 0)` (global RF-kill blocks ALL phases including `tx-phase = 0` `REQUAL-INIT`); when `tx-phase != 0`: `wl/os-wl-rfkill-clear-p(global-rfkill, radio-state, quarantined, term-latch)`.
  - Valid IDs on `live-reset-inc`, `live-att`, `live-rf-ep`, `live-link-gen`; inline equalities `ri-eq`, `att-eq`, `rf-eq`, `lg-eq`; calls `wl/os-wl-tx-emit-ok(tx-phase, cmd-class, radio-state, fw-qualified, ri-eq, att-eq, rf-eq, lg-eq, link-up, scan-permit-ok, uses-entropy, ent-restore-match, ent-reseed-match, len-ok, term-latch, quarantined)`.
  - Phase-scoped disjoint link-auth encoding (adapter-derived from the same kernel-owned radio and live link context as `req-wl-bit` and `link-gen`): `tx-phase in {0, 1}` (`REQUAL-INIT` / `PRE-LINK-CTRL`, before association) requires `link-auth-mode == 0` AND `live-link-auth-mode == 0`.
  - `tx-phase == 2` (`DATA`) with `req-wl-bit == 1` (Wi-Fi) requires `link-auth-mode in {1, 2}` (`1 = WPA3-SAE`, `2 = OWE`), `live-link-auth-mode in {1, 2}`, and `link-auth-mode == live-link-auth-mode`; `tx-phase == 2` with `req-wl-bit != 1` requires both `== 0`.
  - Derive `ifc-wwan = if (fx= req-wl-bit 8) 1 0` and `ifc-owe = if (and (fx= req-wl-bit 1) (fx= live-link-auth-mode 2)) 1 0`; when `tx-phase == 2`, call `wl/os-wl-route-ifc-ok(ifc-owe, ifc-wwan, dir-inbound-new, req-zone, req-tls-mode)`.
- **Root 23: `os-wc-wl-scan-gate-ok` (30 args)** `(tier wl-flags caller-dom held-v2 radio-state term-latch <R08 os-wl-scan-admit-ok tuple>)`: matrix check, `(fxand wl-flags 1) == 1`, `wl/os-wl-valid-id-p(caller-dom)`, `caller-dom not in {18, 19}`, `(fxand held-v2 524288) == 524288` (`WC-HELD-WL-SCAN`), `(fxand held-v2 14680064) == 0` (0 Vault bits), RF-kill clear, AND `wl/os-wl-scan-admit-ok` over its tuple.
- **Root 24: `os-wc-wl-wpan-gate-ok` (21 args)** `(tier wl-flags caller-dom held-v2 net-recv-ok single-iso-grp radio-state term-latch att live-att rf-ep live-rf-ep <R17 os-wl-wpan-tx-ok tuple>)` (supplements final TX gate Root 22): matrix check, `(fxand wl-flags 4) == 4`, containment, RF-kill clear, `wl/os-wl-valid-id-p(live-att)`, `fx= att live-att`, `wl/os-wl-valid-id-p(live-rf-ep)`, `fx= rf-ep live-rf-ep`, AND `wl/os-wl-wpan-tx-ok` over its tuple.
- **Root 25: `os-wc-wl-wwan-gate-ok` (32 args)** (supplements final TX gate Root 22)
  - Signature: `(tier wl-flags caller-dom held-v2 net-recv-ok single-iso-grp radio-state term-latch att live-att rf-ep live-rf-ep apn-match basic-connect-cid reg-state roaming-allowed roaming-consent plmn-consent-match reg-gen live-reg-gen pdn-gen live-pdn-gen pkt-family-ok bytes-used pkt-len metered-quota mtu dir-inbound-new req-zone req-tls-mode rfkill quarantined)`
  - Matrix check, `(fxand wl-flags 8) == 8`, containment, RF-kill clear, valid IDs & equalities on `(att, live-att)`, `(rf-ep, live-rf-ep)`, `(reg-gen, live-reg-gen)`, `(pdn-gen, live-pdn-gen)`, `wl/os-wl-wwan-pdn-ok(...)`, AND `wl/os-wl-route-ifc-ok(0, 1, dir-inbound-new, req-zone, req-tls-mode)`.
- **Root 26: `os-wc-wl-ble-att-gate-ok` (41 args)** `(tier wl-flags caller-dom held-v2 radio-state term-latch boot live-boot att live-att rf-ep live-rf-ep <R16 os-wl-ble-att-ok tuple minus boot-eq att-eq>)`, i.e. `dir cap-active anc-alive conn-eq` .. `rfkill quarantined`.
  - Matrix check, `(fxand wl-flags 2) == 2`, `wl/os-wl-valid-id-p(caller-dom)`, `caller-dom not in {18, 19}`, `(fxand held-v2 1048576) == 1048576`, `(fxand held-v2 14680064) == 0`, RF-kill clear, valid IDs on `live-boot`, `live-att`, `live-rf-ep` with inline `boot-eq`, `att-eq` and `fx= rf-ep live-rf-ep`, AND `wl/os-wl-ble-att-ok` over its tuple.
- **Root 27: `os-wc-vault-space-isolation-ok` (49 args, exact match to V1's 49-arg `os-wc-flow-transfer-ok`)** `(tier tpm-backed wasm-disclosed held-v2 cap-kind cap-meta <acc/os-acc-fs-allowed-core 43-arg tuple>)`:
  - Matrix check; pinned `user_vault` identity matching the auditor: `(fx= target-space 4)` AND `(fx= cap-space 4)` (`WC-VLT-SPACE-ID`); exclusive `vaultd`: `(fx= caller-dom 18)`, `(fx= obj-owner 18)`, `(fxand held-v2 2097152) == 2097152` (`WC-HELD-VAULT-SECRET`), `(fxand held-v2 14614520) == 0` (`WC-HELD-VLT-SPC-FORBID`).
  - Confidentiality & local-only sink floor: `(fx= space-min-cls 3)`, `(fx= conf-cls 3)`, `(fx= new-cls 3)`, `(fx= cap-sinks 1)`, `(fx= old-sinks 1)`, `(fx= new-sinks 1)`, `(fx= cap-meta 0)`.
  - Calls `os-wc-fs-within-p(cap-kind, cap-space, cap-ops, cap-types, cap-sinks, cap-meta, cap-max-cls, 4, 1, 63, 4095, 1, 0, 3)` and `acc/os-acc-fs-allowed-core` directly over all 43 verbatim arguments.
- **Root 28: `os-wc-vault-blind-lease-ok` (32 args)** `(tier tpm-backed wasm-disclosed held-v2 path <R11 os-vlt-lease-live-ok tuple>)`: `(fx= path 6)` (`WC-PATH-VAULT-BLIND`), matrix check, `os-wc-blind-agent-dom-p(agent-dom)`, `(fxand held-v2 8388608) == 8388608` (`WC-HELD-VLT-LEASE`), `(fxand held-v2 6746144) == 0` (zero `WC-HELD-V2-PRIV`).
  - `vlt/os-vlt-state-unlocked-ok(boot, live-boot, desktop-state, vault-state, lock-ep, live-lock-ep, qstate, framed-ro)`, AND `vlt/os-vlt-lease-live-ok(...)` (27 args).
- **Root 29: `os-wc-vault-blind-commit-ok` (41 args)** `(tier tpm-backed wasm-disclosed held-v2 target-held-v2 path <R17 os-vlt-publish-commit-ok tuple>)`:
  - `(fx= path 6)`, matrix check, `os-wc-blind-agent-dom-p(agent-dom)`, `(fxand held-v2 8388608) == 8388608`, `(fxand held-v2 6746144) == 0`, AND `vlt/os-vlt-publish-commit-ok(...)` (35 args).
  - **`os-wc-blind-target-ok(lease-mode, target-dom, target-held-v2, agent-dom)`**: modes `1..3` -> `target-dom = 5`, mode `4` -> `target-dom = 17`, mode `5` -> unprivileged non-agent app domain with `target-held-v2 & (VLT-LEASE | V2-PRIV) == 0`.
- **Root 30: `os-wc-vault-ui-reveal-ok` (28 args)**
  - Signature: `(tier tpm-backed wasm-disclosed held-v2 rcpt-boot live-boot desktop-state vault-state rcpt-lock-ep live-lock-ep rcpt-disp-ep live-disp-ep qstate framed-ro caller-dom caller-untrusted cred-kind totp-interval-ok rcpt-valid rcpt-unused rcpt-consumer-dom rcpt-target-kind rcpt-op rcpt-action-match rcpt-entry-match rcpt-decision now-ms rcpt-exp-ms)`
  - `rcpt-boot`, `rcpt-lock-ep`, `rcpt-disp-ep` are normatively the exact epoch fields stored in the consumed `SYSTGT-VAULT-ACTION (7)` receipt. Matrix check, `(fxand held-v2 4194304) == 4194304` (`WC-HELD-VLT-UI`), **`(fxand held-v2 12578879) == 0`** (`WC-HELD-VLT-UI-FORBID`), receipt unlocked.
  - AND `vlt/os-vlt-reveal-ok(caller-dom, caller-untrusted, 1, cred-kind, totp-interval-ok, rcpt-valid, rcpt-unused, rcpt-consumer-dom, rcpt-target-kind, rcpt-op, rcpt-action-match, rcpt-entry-match, 1, 1, 1, rcpt-decision, now-ms, rcpt-exp-ms)`.
- **Root 31: `os-wc-vault-os-cred-ok` (28 args)**
  - Signature: `(tier tpm-backed wasm-disclosed held-v2 rcpt-boot live-boot desktop-state vault-state rcpt-lock-ep live-lock-ep rcpt-disp-ep live-disp-ep qstate framed-ro caller-dom cred-kind obj-id-match op-auth rcpt-valid rcpt-unused rcpt-consumer-dom rcpt-target-kind rcpt-op rcpt-action-match rcpt-entry-match rcpt-decision now-ms rcpt-exp-ms)`
  - `rcpt-boot`, `rcpt-lock-ep`, `rcpt-disp-ep` are the receipt's stored epochs (`cred-kind = 4`: the exact consumed `SYSTGT-VAULT-ACTION` receipt; `cred-kind in 1..3`: the kernel-minted live session tuple). Matrix check, **`(fxand held-v2 12845056) == 0`** (`WC-HELD-VLT-OS-FORBID`), receipt unlocked.
  - AND `vlt/os-vlt-os-cred-use-ok(caller-dom, 1, cred-kind, obj-id-match, op-auth, rcpt-valid, rcpt-unused, rcpt-consumer-dom, rcpt-target-kind, rcpt-op, rcpt-action-match, rcpt-entry-match, 1, 1, 1, rcpt-decision, now-ms, rcpt-exp-ms)`.
- **Root 32: `os-wc-v2-ext-coherent-p` (28 args)**
  - Signature: `(subs-ext caller-dom caller-gen live-boot launch-boot launch-gen wl-boot wl-radio-id wl-att wl-rf-ep live-wl-radio-id live-wl-att live-wl-rf-ep wl-rfkill wl-radio-state wl-quar wl-term vlt-boot vlt-lock-ep vlt-disp-ep vlt-pol-ep live-vlt-lock-ep live-vlt-disp-ep live-vlt-pol-ep vlt-desk-st vlt-state vlt-qstate vlt-framed-ro)`
  - `0 <= subs-ext <= 3`, `ba/os-ba-valid-id-p` on `caller-dom`, `caller-gen`, `live-boot`, `launch-boot == live-boot`, `launch-gen == caller-gen`; live counters `live-wl-radio-id`, `live-wl-att`, `live-wl-rf-ep`, `live-vlt-lock-ep`, `live-vlt-disp-ep`, `live-vlt-pol-ep` are always valid positive IDs (`>= 1`).
  - When `(fxand subs-ext 1) == 1`: `wl-boot == live-boot`, `wl-radio-id == live-wl-radio-id`, `wl-att == live-wl-att`, `wl-rf-ep == live-wl-rf-ep`, `wl/os-wl-rfkill-clear-p(wl-rfkill, wl-radio-state, wl-quar, wl-term)`; when absent: `wl-boot = wl-radio-id = wl-att = wl-rf-ep = wl-rfkill = wl-radio-state = wl-quar = wl-term = 0`.
  - When `(fxand subs-ext 2) == 2`: `vlt/os-vlt-state-unlocked-ok(vlt-boot, live-boot, vlt-desk-st, vlt-state, vlt-lock-ep, live-vlt-lock-ep, vlt-qstate, vlt-framed-ro)`, `vlt-disp-ep == live-vlt-disp-ep`, `vlt-pol-ep == live-vlt-pol-ep`; when absent: `vlt-boot = vlt-lock-ep = vlt-disp-ep = vlt-pol-ep = vlt-desk-st = vlt-state = vlt-qstate = vlt-framed-ro = 0`.
- **Root 33: `os-wc-v2-ext-epoch-revokes-p` (15 args)** `(subs-ext boot1 gen1 wl-att1 wl-rf-ep1 vlt-lock-ep1 vlt-disp-ep1 vlt-pol-ep1 boot2 gen2 wl-att2 wl-rf-ep2 vlt-lock-ep2 vlt-disp-ep2 vlt-pol-ep2)`:
  - `0 <= subs-ext <= 3`; all 14 counters are valid positive IDs (`1..4503599627370495`); monotone step matching V1 `os-wc-epoch-step-ok`: `boot2 >= boot1`, `(boot2 > boot1 || gen2 >= gen1)` (within a boot `gen` is non-decreasing; across a reboot `gen` may reset), AND `wl-att2 >= wl-att1`, `wl-rf-ep2 >= wl-rf-ep1`, `vlt-lock-ep2 >= vlt-lock-ep1`, `vlt-disp-ep2 >= vlt-disp-ep1`, `vlt-pol-ep2 >= vlt-pol-ep1`.
  - Strict revocation iff `boot2 > boot1 || gen2 > gen1 || (subs-ext & 1 == 1 && (wl-att2 > wl-att1 || wl-rf-ep2 > wl-rf-ep1)) || (subs-ext & 2 == 2 && (vlt-lock-ep2 > vlt-lock-ep1 || vlt-disp-ep2 > vlt-disp-ep1 || vlt-pol-ep2 > vlt-pol-ep1))`.

## 5. Lean 4.36.0 Verification Suite (`bench/verify/os/OsWholeSystemSafetyV2.lean`)

All proofs compile with `lean -DwarningAsError=true` (`Init`-only Lean 4.36.0, `0 sorry`, no user-declared axioms, `0 native_decide`, 100% `#print axioms` audited). `LEAN_PATH` includes `bench/verify/os` and `bench/verify/vault` (read-only).

### 5.1 Definitional `rfl` Composition Bridges (`W5-V2`) & Mask Derivation Lemmas

Every extracted function in `OsWholeSystemExtracted` is module-prefixed (V1 namespace convention, zero name collisions) and bridged via `:= rfl` against `OsNetWlExtracted` / `OsVaultExtracted` over the exact transitive callee closure:

- Wireless bridges: `os_wl_valid_id_p`, `os_wl_valid_ts_p`, `os_wl_flag_p`, `os_wl_lease_ok`, `os_wl_rfkill_clear_p`, `os_wl_driver_role_ok`, `os_wl_scan_admit_ok`, `os_wl_ble_att_ok`, `os_wl_wpan_tx_ok`, `os_wl_wwan_pdn_ok`, `os_wl_route_ifc_ok`, `os_wl_tx_emit_ok`, `os_wl_profile_matrix_ok`.
- Vault bridges: `os_vlt_valid_id_p`, `os_vlt_flag_p`, `os_vlt_lease_time_ok`, `os_vlt_action_receipt_ok`, `os_vlt_state_unlocked_ok`, `os_vlt_reveal_ok`, `os_vlt_lease_live_ok`, `os_vlt_os_cred_use_ok`, `os_vlt_profile_matrix_ok`, `os_vlt_publish_commit_ok`.
- Mask derivation lemmas (`decide`/`rfl` from named constants): `mask_wl_drv_forbid_eq` (`16453631`), `mask_vlt_spc_forbid_eq` (`14614520`), `mask_vlt_ui_forbid_eq` (`12578879`), `mask_vlt_os_forbid_eq` (`12845056`), `mask_v2_priv_eq` (`6746144`).

### 5.2 Universal Theorems `W7`, `W8`, and `W9`

- **`W7` (Wireless Cross-Subsystem Containment):**
  - `W7a_wl_driver_isolation`: Root 21 implies `dom not in {1, 2, 3, 14, 17, 18, 19, 43}`, `held & WC_HELD_WL_DRV_FORBID = 0`, `held & 262144 = 262144`, `net_recv_ok = 0`, and `single_iso_grp = 1`.
  - `W7b_wl_wired_wasm_zero_ops`: for every `tier in {0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11}`, ALL five wireless roots (`22..26`) return `false` for EVERY input.
  - `W7c_wl_rfkill_quarantine_latch_blocks_all`: whenever `global_rfkill = 1 \/ quarantined = 1 \/ term_latch = 1`, ALL five wireless roots (`22..26`, including `tx-phase = 0` on `global_rfkill = 1`) return `false`.
  - `W7d_wl_owe_wwan_route_confined`: in Root 22 (`tx-phase = 2` with `req-wl-bit = 8` OR `(req-wl-bit = 1 /\ live-link-auth-mode = 2)`) and Root 25 (WWAN PDN), necessarily `dir_inbound_new = 0 /\ req_zone = 3 /\ req_tls_mode >= 1`.
  - `W7e_wl_scan_and_ble_no_vault`: Roots 23 and 26 enforce `caller_dom not in {18, 19}` and `held & WC_HELD_MASK_VLT = 0`.
- **`W8` (AlienKey Vault Non-Disclosure & `vaultd` Isolation):**
  - `W8a_vault_space_vaultd_only`: Root 27 implies `target_space = 4`, `cap_space = 4`, `caller_dom = 18`, `obj_owner = 18`, `held & 2097152 = 2097152`, `held & WC_HELD_VLT_SPC_FORBID = 0`, `cap_meta = 0`, and `tier in {4, 5, 6, 10, 11}`.
  - `W8b_vault_read_to_egress_non_disclosure`: two-step scalar theorem over frozen `os.access`, under the Section 1.2 runtime invariant that the reader installs the decoded `os-acc-hwm-next` provenance before bytes become visible and supplies it to later egress checks:
    1. Root 27 enforces `conf_cls = 3`, `cap_sinks = 1`, `old_sinks = 1`, `new_sinks = 1`.
    2. For ANY well-formed pre-read provenance (`cur_hwm in 0..4`, `cur_fhwm in 0..4`, `cur_sinks in 0..63`, `origin_foreign in 0..1`, valid IDs `caller_dom` & `obj_owner`) and any `user_vault` read (`obj_cls = 3`, `obj_sinks = 1`), whenever `os_acc_hwm_next_typed` succeeds (`>= 0`, unconditional on well-formed inputs per `lib/os/access.aln:233-245`), its decoded `dom_sinks_ceil = cur_sinks & 1 <= 1`.
    3. Universally over ALL 19 arguments of `os_acc_egress_allowed_core_typed`, whenever `dom_sinks_ceil <= 1` and `req_sink in {2, 4, 8, 16, 32}`, `os_acc_egress_allowed_core_typed ... = false`.
  - `W8c_vault_zero_net_all_tiers`: `os_vlt_profile_matrix_ok_typed` forces `has_net_grant_vaultd = 0` on all profiles and `has_vault_mod = 0` on headless/Stage-1/Browser-Cold tiers (`0, 1, 2, 3, 7, 8, 9`).
  - `W8d_blind_agent_unprivileged_and_target_bound`: Roots 28 and 29 enforce `path = 6`, `os_wc_v2_path_sink(6) = 0`, `agent_dom in (4, 6..13) U (64..1048575) \ {5}`, `held & WC_HELD_V2_PRIV = 0`, `desktop_state = 1`, `vault_state = 1`, `qstate = 0`, `framed_ro = 0`.
    - Root 29 enforces `os_wc_blind_target_ok(lease_mode, target_dom, target_held_v2, agent_dom)` (`1..3 -> 5`, `4 -> 17`, `5 -> unprivileged non-agent target with target_held_v2 & (VLT_LEASE | V2_PRIV) = 0`; app-sink certification alongside by frozen `os-vlt-blind-app-ok`).
  - `W8e_vault_ui_and_os_separation`: Root 30 enforces `caller_dom = 19`, `held & 4194304 = 4194304`, `held & 12578879 = 0`, and forbids OS secrets (`1..4`) and Passkeys (`9`); Root 31 enforces `cred_kind in 1..4`, `caller_dom in {1, 3, 43, 18}`, and `held & 12845056 = 0`.
- **`W9` (Seven-Subsystem Coherence, Immediate State Denial, Epoch Revocation & Non-Vacuity):**
  - `W9a_seven_sub_epoch_revokes`: fix any capability tuple `C` and live states `L1 -> L2` for combined mask `(subs_v1 in 0..15, subs_ext in 0..3)` with `subs_v1 + subs_ext > 0`.
    - If `os_wc_coherent_p_typed(subs_v1, C_v1, L1_v1)` AND `os_wc_v2_ext_coherent_p_typed(subs_ext, C_ext, L1_ext)` hold, AND (`os_wc_epoch_revokes_p_typed(subs_v1, L1_v1, L2_v1)` OR `os_wc_v2_ext_epoch_revokes_p_typed(subs_ext, L1_ext, L2_ext)`), then `not (os_wc_coherent_p_typed(subs_v1, C_v1, L2_v1) /\ os_wc_v2_ext_coherent_p_typed(subs_ext, C_ext, L2_ext))`.
  - `W9a_per_root_live_revocation`: per root and phase, holding the minted authority fixed, advancing any listed live counter falsifies the root:
    - Root 22 `tx-phase = 0`: `live_reset_inc`, `live_att`. Root 22 `tx-phase in {1, 2}`: `live_att`, `live_rf_ep`, `live_link_gen`. Root 24 (WPAN): `live_att`, `live_rf_ep`. Root 25 (WWAN): `live_att`, `live_rf_ep`, `live_reg_gen`, `live_pdn_gen`. Root 26 (BLE ATT): `live_boot`, `live_att`, `live_rf_ep`.
    - Root 23 (Scan): any of the 8 scan epochs (`live_boot`, `live_radio`, `live_att`, `live_pgen`, `live_sess`, `live_sep`, `live_rpep`, `live_dep`).
    - Root 27 (Vault Space): `live_boot`, `caller_gen`, `live_obj_ep`, or `live_slot_ep` unconditionally (via frozen `os-acc-lifecycle-ok`); advancing `obj_pol_ep` past `cap_pol_ep` falsifies it on object-scoped operations where `os-acc-fs-allowed-core` checks `cap_pol_ep == obj_pol_ep` (stale-authority parity probes cover all five fields).
    - Root 28 (Blind lease): `live_boot`, `live_lock_ep`, `live_disp_ep`, `live_policy_ep`, `live_agent_gen`, `live_policy_ver`. Root 29 (Blind commit): those plus `live_broker_gen`, `live_target_gen`, `live_sink_ep`.
    - Root 30 (UI reveal): `live_boot`, `live_lock_ep`, or `live_disp_ep` revokes any fixed consumed receipt issued at the prior epoch. Root 31 (OS cred): the same three revoke any fixed consumed receipt on `cred-kind = 4` and reject stale session tuples on `cred-kind in {1..3}`.
  - `W9b_immediate_state_denial`: `wl_rfkill = 1 \/ wl_radio_state != 0 \/ wl_quar = 1 \/ wl_term = 1` (when `subs_ext & 1 = 1`) OR `vlt_desk_st != 1 \/ vlt_state != 1 \/ vlt_qstate != 0 \/ vlt_framed_ro != 0` (when `subs_ext & 2 = 2`) immediately forces `os_wc_v2_ext_coherent_p_typed = false`.
  - `W9c_v2_non_vacuity_and_malformed_reject`: constructive `decide` positive witnesses for EVERY root `21..33` and branch (including `req-wl-bit = 1` at `tx-phase in {0, 1, 2}`, combined `(Root 22 + Root 32)` active-radio witness, `REQUAL-INIT` `tx-phase = 0` witness, `lease-mode in {1, 4, 5}`, `subs-ext in {1, 2, 3}` with `subs-v1 = 0`) AND deny-by-default rejection witnesses for out-of-range `tier`, `held-v2`, `subs-ext`, and `path`.

## 6. Build-Time Zero-Lean Auditor (`tools/os_whole_audit.aln`) & `AOSW2`

### 6.1 `AOSW1` vs. Normative `AOSW2` Manifest Grammar & Inventory-Driven Validation

- **`AOSW1` (`version = 1`):** accepted unchanged for V1 compatibility; rejected under `--require-v2` (never authorizes Wireless or Vault deployments).
- **`AOSW2` (`version = 2`) header:** `AOSW2 <mode> <tier> <boot> <svn> <arch>` (`tier` in the 5 canonical repository tiers `1, 2, 4, 5, 6`; specialized `T2-TPM = 10` and `T2-Testbed = 11` are verified in `OsWholeSystemSafetyV2` and `bench/verify/vault/` rather than `--canonical` `AOSW2` emission).
- **V2 grant directives** (combined with V1 `FSCAP`, `NETCAP`, `UICAP`, `DEVCAP`, `KSCAP` to compute each domain's exact 24-bit derived `held-v2`):
  - `WLCAP <dom> <bit>`: one wireless bit `bit in {262144, 524288, 1048576}` (`WL-RADIO`, `WL-SCAN`, `WL-BLE-ATT`). Unknown bit, duplicate `(dom, bit)`, ANY `WLCAP` when `wl_flags == 0`, `WL-SCAN (524288)` when `(wl_flags & 1) == 0` (WLAN disabled), or `WL-BLE-ATT (1048576)` when `(wl_flags & 2) == 0` (BLE disabled) -> `ERR_WOS_WL_CAP`.
  - `VLTCAP <dom> <bit>`: one vault bit `bit in {2097152, 4194304, 8388608}` (`VAULT-SECRET`, `VLT-UI`, `VLT-LEASE`). Unknown bit, duplicate `(dom, bit)`, or ANY `VLTCAP` when `has_vault_mod == 0` -> `ERR_WOS_VLT_CAP`. Every holder of `WC-HELD-VLT-LEASE (8388608)` MUST satisfy `os-wc-blind-agent-dom-p(dom)` AND `(held-v2 & 6746144) == 0` (else `ERR_WOS_VLT_CAP`).
- **Unconditional reserved-Space & reserved-principal guard** (every `AOSW2` manifest, independent of `has_vault_mod`; all grant/ceiling tables scanned):
  - `has_vault_mod == 0`: ANY `FSCAP`/`FSCEIL` on reserved `space_id = 4` (`user_vault`) or ANY grant/ceiling targeting `dom = 18` (`held-v2(18) != 0` or any `dom = 18` row) fails `ERR_WOS_VLT_SPACE`; ANY grant/ceiling targeting `dom = 19` (`held-v2(19) != 0` or any `dom = 19` row) fails `ERR_WOS_VLT_UI`.
  - `has_vault_mod == 1`: ONLY `dom = 18` may reference `space_id = 4`, every `FSCAP`/`FSCEIL` on `dom = 18` must target ONLY `space_id = 4`, and any `KSCAP` on `dom = 18` must carry zero supervisor ops (`ops & 56 == 0`; else `ERR_WOS_VLT_SPACE`).
- **Hardened R1/R2 code-review invariants:**
  - **Declared-domain enforcement (`lib/os/whole_audit_v2.aln`):** every `WLCAP`, `VLTCAP`, `WL_DRIVER`, `VAULT_UI` domain MUST be declared in `(principals ...)` or `(apps ...)` (else `ERR_WOS_WL_CAP` / `ERR_WOS_VLT_CAP` / `ERR_WOS_WL_DRIVER` / `ERR_WOS_VLT_UI`); when `has_vault_mod == 1`, both `dom = 18` (`vaultd`) and `dom = 19` (`alien-key`) MUST be declared.
  - **Root 21 positive driver identity:** `os-wc-wl-driver-containment-ok` enforces `33 <= dom-id <= 48` with `dom-id != 43` (excluding apps/browser/TCB/daemons); `WLCAP` restricts `WL-RADIO (262144)` to that exact range.
  - **Root 27 `dom-sinks-ceil = 1` & Space-4 FS-CAP/FS-CEIL parity:** Root 27 directly pins `dom-sinks-ceil = 1` (discharging `W8b_root27_implies_zero_nonlocal_egress` directly from Root 27 = true); the auditor enforces Root 27 `(kind/kinds = 0/1, sinks = 1, meta = 0, max-cls = 3)` across BOTH `FSCAP` and `FS-CEIL` rows of `dom = 18`.
  - **Root 29 kernel call-site invariant:** on `lease-mode = 5` (blind app IPC), `os-wc-blind-target-ok` requires `target-untrusted = 0` and `target-sink-certified = 1` besides `target-dom != agent-dom` and zero `VLT-LEASE | V2-PRIV` on `target-dom`; both MUST come from the kernel call site's live domain table (never from the requesting agent).
- **Bind digests:**
  - `BIND aoswl1 <64-hex>`: required iff `wl_flags != 0`, forbidden iff `wl_flags == 0` (`ERR_WOS_WL_BIND`). `--canonical`: checked against the pinned `T3-HW` canonical `AOSWL1` SHA-256 (cross-test parity against `os.net_wl_profiles/os-wl-policy-digest-hex`); `--manifest` consistency mode: canonical lowercase non-zero 64-hex (matching V1 `AOSW1` bind semantics).
  - `BIND aosvp1 <64-hex>`: required iff `has_vault_mod == 1`, forbidden iff `has_vault_mod == 0` (`ERR_WOS_VLT_BIND`). `--canonical`: verified via crypto-free `os.vault_profiles/vlt-policy-digest-hex`.
- **Required V2 policy directives (inventory-driven):**
  - `WL_PROFILE <wl-flags>`: exactly one per manifest; `profile-id` derived via `os-wc-tier-wl-profile(tier)` and checked with `wl/os-wl-profile-matrix-ok`.
  - `WL_DRIVER <dom> <net-recv-ok> <single-iso-grp>`: forbidden when `wl_flags == 0`; no duplicates; every `WC-HELD-WL-RADIO (262144)` holder in `WLCAP` MUST have one (omitted -> `ERR_WOS_WL_DRIVER`); each is checked with Root 21 using the full derived `held-v2`.
  - Honest `WL_DRIVER` scope: `net-recv-ok = 0` and `single-iso-grp = 1` are manifest-declared platform attestations checked against the grant inventory (like V1 `AOSW1` launch admission declarations); per-radio `DEVCAP`-to-radio binding and PCIe/IOMMU topology stay with `AOSWL1` `WV1..WV12` and HW-HAL.
  - `VAULT_PROFILE <has-vault-mod> <has-net-grant-vaultd> <tpm-backed> <wasm-disclosed>`: exactly one per manifest; `profile-id` via `os-wc-tier-vlt-profile(tier)`; cross-checked against inventory (if `dom = 18` holds ANY `NETCAP`, `has-net-grant-vaultd = 1` is forced -> `ERR_WOS_VLT_MATRIX`).
  - `VAULT_SPACE <owner-dom> <space-id> <min-cls> <max-cls> <sinks-mask>`: required iff `has_vault_mod == 1`, forbidden iff `0`, at most one; enforces `owner-dom == 18`, `space-id == 4`, `min-cls == max-cls == 3`, `sinks-mask == 1`.
    - Also `dom = 18` derived `held-v2` has `WC-HELD-VAULT-SECRET` and `(held-v2 & 14614520) == 0`, every `dom = 18` `FSCAP`/`FSCEIL` targets ONLY `space_id = 4`, any `dom = 18` `KSCAP` carries only app key-use ops (`ops & 56 == 0`), AND no other domain holds `WC-HELD-VAULT-SECRET`.
  - `VAULT_UI <dom>`: required iff `has_vault_mod == 1`, forbidden iff `0`, at most one; enforces `dom == 19`, `dom = 19` derived `held-v2` has `WC-HELD-VLT-UI` and `(held-v2 & 12578879) == 0`, AND no other domain holds `WC-HELD-VLT-UI`.

### 6.2 Stable V2 Error Codes

- `ERR_WOS_WL_MATRIX`: `WL_PROFILE` missing, duplicated, or fails tier-bound `os-wl-profile-matrix-ok`.
- `ERR_WOS_WL_CAP`: unknown/duplicate `WLCAP` bit, or any `WLCAP` when `wl_flags == 0`.
- `ERR_WOS_WL_DRIVER`: `WL_DRIVER` fails Root 21 against full derived `held-v2`, is duplicated, is present when `wl_flags == 0`, or is omitted for a `WC-HELD-WL-RADIO` holder.
- `ERR_WOS_WL_BIND`: missing/malformed `BIND aoswl1` when `wl_flags != 0`, or unexpected when `wl_flags == 0`.
- `ERR_WOS_VLT_MATRIX`: `VAULT_PROFILE` missing, duplicated, violates tier-bound `os-vlt-profile-matrix-ok`, or contradicts actual `dom = 18` `NETCAP`.
- `ERR_WOS_VLT_CAP`: unknown/duplicate `VLTCAP` bit, or any `VLTCAP` when `has_vault_mod == 0`.
- `ERR_WOS_VLT_SPACE`: `VAULT_SPACE` missing/unexpected or violating `owner = 18`, `space_id = 4`, `cls = 3`, `sinks = 1`, or `dom = 18` `WC-HELD-VLT-SPC-FORBID` confinement; `dom = 18` holds any grant/ceiling when `has_vault_mod = 0`, an FS grant outside `space_id = 4`, or `KS-PRIV` ops; or another domain holds `WC-HELD-VAULT-SECRET` / an FS grant to `space_id = 4`.
- `ERR_WOS_VLT_UI`: `VAULT_UI` missing/unexpected or violating `dom = 19`; `dom = 19` holds any grant/ceiling when `has_vault_mod = 0`; `WC-HELD-VLT-UI-FORBID` violated; or another domain holds `WC-HELD-VLT-UI`.
- `ERR_WOS_VLT_BIND`: missing/malformed/mismatched `BIND aosvp1` when `has_vault_mod == 1`, or unexpected when `has_vault_mod == 0`.

## 7. Verification Gate and Enumerated Security Mutation Matrix

- **Extraction & Lean 4.36.0 gate:** `build/alien-lean` extracts all 33 roots of `lib/os/whole_access.aln` with zero drift into `OsWholeSystemExtracted.lean`; all five Lean modules compile under `lean -DwarningAsError=true` (`0 sorry`, no user-declared axioms, `0 native_decide`, 100% `#print axioms` audited).
- **Scalar parity (`Alien == Lean`):** positive witnesses for every branch of Roots `21..33` plus boundary negatives, compiled Alien `-O2` vs Lean `decide`.
- **Enumerated security mutations (each MUST fail the named gate):**
  - Drop `16453631` mask or `dom != 43` in Root 21 -> `W7a_wl_driver_isolation`. Drop `global-rfkill == 0` on `tx-phase = 0` in Root 22 -> `W7c_wl_rfkill_quarantine_latch_blocks_all`. Drop `ifc-wwan` / `ifc-owe` derivation in Root 22 -> `W7d_wl_owe_wwan_route_confined`. Widen `os-wc-tier-wl-profile(5)` from `4` to `5` -> `W7b_wl_wired_wasm_zero_ops`.
  - Change `12578879` back to `12554303` in Root 30 -> `W8e_vault_ui_and_os_separation` and `mask_vlt_ui_forbid_eq`. Allow `target-dom = 18` in Root 29 -> `W8d_blind_agent_unprivileged_and_target_bound`. Allow `cap-sinks = 33` or `caller-dom = 19` in Root 27 -> `W8a_vault_space_vaultd_only` / `W8b_vault_read_to_egress_non_disclosure`. Drop `live-lock-ep` equality in Root 32 -> `W9a_seven_sub_epoch_revokes`.
- **Negative `AOSW2` auditor probes (31+):** `AOSW1` under `--require-v2`; every V2 error code (`WL_MATRIX`, `WL_CAP`, `WL_DRIVER`, `WL_BIND`, `VLT_MATRIX`, `VLT_CAP`, `VLT_SPACE`, `VLT_UI`, `VLT_BIND`); omitted `WL_DRIVER` for a `WL-RADIO` holder; partial-flags grant (`wl_flags = 1` with `WLCAP <dom> 1048576` BLE ATT -> `ERR_WOS_WL_CAP`); omitted `VAULT_SPACE`/`VAULT_UI` when vault enabled; lingering `WLCAP`/`VLTCAP` when disabled.
  - Lease probes: `VLTCAP 17 8388608` (non-agent lease holder) and `VLT-LEASE` combined with `DEVCAP`.
  - Space probes: `FSCAP`/`FSCEIL` on reserved `space_id = 4` when `has_vault_mod = 0` AND from a non-18 domain when `has_vault_mod = 1`; `dom = 18` `FSCAP` on `space_id = 1` with `has_vault_mod` `0` and `1` -> `ERR_WOS_VLT_SPACE`; `dom = 19` grant when `has_vault_mod = 0` -> `ERR_WOS_VLT_UI`; `dom = 18` `KSCAP` with supervisor `KS-PRIV` ops -> `ERR_WOS_VLT_SPACE`.
  - Other probes: `NETCAP` on `dom = 18`; `DEVCAP` on `dom = 19`; duplicate grants and unknown bits; canonical header tier-to-profile parity (`tier 6 -> wl_profile 5`, `tier 5 -> wl_profile 4`).
- **Modularity & zero-crypto gate:** `tests/run_os_fs_modularity_test.aln` verifies `0 B` delta on `T0`, `T1`, `T1-Enc`, Stage-1; the transitive import closure of `tools/os_whole_audit.aln` has `0` `lib/crypto*` modules; `make verify-os-whole-access`, `make test-os-whole-access`, `make test-os-vault`, `make check-test-hygiene`, `tools/scripts/sync-doc-links.aln --check`, and `alien-test --only 0` all PASS.

## 8. Delivery Plan

- **Step 1 (3-Way Design Review):** unanimous `APPROVE` on Draft v3.7.
- **Step 2 (`wos-v2-kernel`):** V2 constants, tier maps, Roots `21..33` in `lib/os/whole_access.aln`; extract `OsWholeSystemExtracted.lean`; prove `W5-V2` bridges, mask lemmas, `W7..W9` in `bench/verify/os/OsWholeSystemSafetyV2.lean`; update `OsWholeSystemObligations.lean`, `docs/README.md`, `docs/verification-and-security.md`.
- **Step 3 (`wos-v2-audit`):** extend `lib/os/whole_ceilings.aln` and `tools/os_whole_audit.aln` (`AOSW1` + `AOSW2`, zero crypto); regenerate `AlienOsWholeSystemCert.lean`; extend `tests/run_os_whole_kernel_test.aln` and `tests/os/run_os_whole_*.aln` with 27+ negative/parity/mutation tests and `AOSWL1` digest parity; pass cross-family code review; run full gates and land on `origin/main`.
