# AlienOS Whole-OS Composed Proven Access: Cross-Subsystem Composition Layer and Formal Verification Design

- **Status**: draft v1.4, under design review (revised after the Round 1 through Round 5 reviews). Every new deliverable named in Sections 2 and 9 does not exist yet; every file cited as landed exists in the repository today and is read-only for this design.
- **Scope**: One opt-in, pure, mechanically extracted composition module over the five landed AlienOS decision kernels (AlienFS, AlienNet, Desktop, HW-HAL, Boot), its Lean 4 universal theorem suite, a build-time zero-Lean auditor with a generated certificate, and two opt-in runtime adapters. The delivered guarantees are verify-time and build-time guarantees about decision functions and certified profile tables; Section 4.11 lists exactly which runtime paths are and are not covered.
- **Builds On** (read-only; zero edits):
  - [`docs/designs/os/alien-fs-proven-access-design.md`](alien-fs-proven-access-design.md) and `lib/os/access.aln` (17 extracted roots, theorems `A1..A16`, witnesses `W1..W6c`)
  - [`docs/designs/os/alien-os-networking-design.md`](alien-os-networking-design.md) and `lib/os/net_access.aln` (theorems `N1..N19`, witnesses `NW1..NW19`, bridge `N17_prov_rule_matches_os_access`)
  - [`docs/designs/os/alien-os-desktop-shell-design.md`](alien-os-desktop-shell-design.md) and `lib/os/ui_access.aln` (18 roots, `U0..U16`, `UW1..UW11`)
  - [`docs/designs/os/alien-os-hw-hal-design.md`](alien-os-hw-hal-design.md) and `lib/os/dev_access.aln` (`H1..H27`)
  - [`docs/designs/os/alien-os-boot-pkg-keystore-design.md`](alien-os-boot-pkg-keystore-design.md) and `lib/os/boot_access.aln` (24 roots, `B0..B22`)
- **Core Invariants**: pure `--caps none --strict-types`; decision roots use only the binding-aware operator allowlist of Section 2.1; zero heap allocation in every decision root; `Init`-only Lean 4.36.0 (exact version token checked), `0 sorry`, `0 axiom` declarations, `0 opaque`, `0 native_decide`, every public theorem audited by `#print axioms` against exactly `propext`, `Classical.choice`, `Quot.sound`; hard cap `lib/os/whole_access.aln <= 900` LOC with every function `<= 150` LOC and an adjacent `;;` docblock (0 waivers); 0 B linked into `T0`, `T1` (including the UDP image), and `T1-Enc`.

---

## 1. Motivation, Architectural Thesis and Honest Threat Model

### 1.1 The Composition Gap

Each AlienOS subsystem owns one pure decision kernel whose code is extracted by `build/alien-lean` and proved in Lean 4 over the extracted `_typed` companions:

1. AlienFS: `bench/verify/os/OsAccessExtracted.lean` + `OsAccessSafety.lean`.
2. AlienNet: `bench/verify/os/OsNetAccessExtracted.lean` + `OsNetAccessSafety.lean` + `OsNetAccessBridge.lean`.
3. Desktop: `bench/verify/os/OsUiAccessExtracted.lean` + `OsUiAccessSafety.lean`.
4. HW-HAL: `bench/verify/os/OsDevAccessExtracted.lean` + `OsDevAccessSafety.lean`.
5. Boot, package and keystore: `bench/verify/os/OsBootAccessExtracted.lean` + `OsBootAccessSafety.lean`.

Every theorem family is local to one kernel. Two pairwise bridges exist and are the precedent this design generalizes:

- `OsNetAccessBridge.N17_prov_rule_matches_os_access` proves that AlienFS `os_acc_egress_allowed_core_typed` (live lifecycle, `cap_sinks = 63`) equals AlienNet `os_net_access_os_net_prov_ok_typed` on all 3,200 provenance tuples (`hwm, fhwm in 0..4`, `sinks in 0..63`, `req_sink in {8, 16}`).
- `OsUiAccessSafety.U0_lifecycle_equiv_alienfs` proves `os_ui_access_os_ui_lifecycle_ok_typed = os_acc_lifecycle_ok_typed`.

`bench/verify/os/OsCapstoneBridge.lean` (`capstone_c1_overlay_non_spoofing` through `capstone_c10b_classical_sig_frame_check`) also exists. It bridges the unified kernel extraction (`ExtractedUnified`), not these five decision kernels, so it is out of scope here and is neither imported nor edited.

No artifact today states, as one machine-checked judgment over the extracted code, what holds when data and authority cross subsystem boundaries. This design proves four judgments, each with an explicit scope:

1. **Data flow (Judgment 1)**: after an authorized read of an AlienFS object, the provenance the reading domain then carries never admits an FS egress sink that the object's sink mask, the read cap's sink mask, or the object's class forbids; a Desktop render requires the read cap and the object to permit `SINK-UI-RENDER`; a consented AlienNet export is admitted only when the supplied consent-ledger fields (a published ticket and its retained outcome entry) name the requester, the granting owner, the child cap slot and the exported `(space, object)`, and the `ONESHOT | SCOPED-OBJ` child cap pins that object. This is a scalar matching judgment over supplied fields: that the fields were read from one retained transaction is an adapter obligation (Section 1.4 item 3), and no such adapter is delivered (Section 4.11). What the destination broker (NetBroker, a future clipboard or AI broker) does afterwards is decided by that broker's own root, not by this judgment.
2. **Containment (Judgment 2)**: a domain outside the trusted set whose held-authority mask carries no privileged bit is denied every privileged composed operation, and each composed privileged root additionally requires the owning subsystem's own root on the presented capability.
3. **Revocation coherence (Judgment 3)**: for each participant tuple a Root 6 call checks (one capability per subsystem per call; an operation with two capabilities of one subsystem makes one call per capability, Section 4.5), a re-check at the commit point fails after any boot step, generation step, or epoch step of Root 8 that touches that participant. This is a check-at-commit property over the modeled tuples and transitions only; it does not cover effects already committed (Section 4.5).
4. **Ceilings (Judgment 4)**: every capability row of a certified manifest lies within that manifest's ceiling rows on the scalar fields Roots 17 to 20 model (plus the auditor's exact string checks), and every subsystem derivation root preserves those modeled scalar projections of the grantor's ceiling. Fields outside the roots are listed in Section 4.7 and are not claimed. The ceilings are the rows pinned by the certificate digest; Section 6.2 states their provenance (repository tables or a declared manifest, never a release-authenticated input).

### 1.2 Architectural Thesis

One new pure module, `lib/os/whole_access.aln` (module `os.whole_access`; the name deliberately avoids the `lib/os/access` prefix that `alienfs-owned-path-p` in `tests/run_os_fs_modularity_test.aln` claims for AlienFS), composes the five kernels by calling their exported roots, never by restating them. `build/alien-lean` extracts the composed roots and their transitive callees into `bench/verify/os/OsWholeSystemExtracted.lean`; `bench/verify/os/OsWholeSystemSafety.lean` proves `W1..W6` over that file and, where a per-kernel theorem is needed, either transports it through definitional bridge lemmas (`W5c`) or states the theorem directly over the per-kernel extracted module. A build-time auditor, `tools/os_whole_audit.aln`, evaluates the same composed roots over the canonical profile tables or an `AOSW1` manifest, rejects violations fail-closed with stable `ERR_WOS_*` codes, and emits `bench/verify/os/AlienOsWholeSystemCert.lean`.

Design rules:

1. **Compose, never fork**: a composed root that needs a subsystem rule calls that subsystem's exported root.
2. **Only restrict**: on every branch that admits, a composed root implies each constituent root it calls on that branch (`W5a`).
3. **Scalar equivalence where it predicts**: the flow-transfer root is proved equal to the scalar read-then-egress sequence of the AlienFS kernel (`W5b`). This is an equivalence between scalar decision functions, not a proof about the runtime wrappers.
4. **Scalar and bounded**: every root takes only `i64` arguments, returns `bool` or a closed `i64`, and evaluates its closed-range guards before or alongside every semantic condition so that an out-of-range argument yields `nil` (or `0`) regardless of the other arguments (`W6a`). `let`/`let*` bindings are pure scalar expressions and influence the result only through conjuncts that follow the guards.

### 1.3 Threat Model and TCB

**Trusted domain set**: `dom 1` (kernel), `dom 2` (init), `dom 14` (display, the only `HOLDER-DISPLAY` row), `dom 16` (media broker, the only `HOLDER-MEDIA` row), and the HW-HAL driver and broker domains `33..46` of the `os.dev_profiles` registry for device authority only.

`App(d)` of Section 5.2 excludes exactly `{1, 2, 14, 16}`. Driver and broker domains are not excluded from `App`, because they hold no supervisor or display role; their device authority is admitted only by the auditor's driver-role exemption (Section 6.3 item 7).

**Adversary**: any other domain, fully compromised: it issues arbitrary traps with arbitrary scalar arguments, presents any capability slot it can name, and colludes with other compromised domains over any channel the kernels allow (IPC, loopback, shared Spaces).

**Trusted Computing Base** (unchanged from the five subsystem designs, plus):

- `lib/os/whole_access.aln`, only on tiers that link it (`T2`, `T3-Wasm`, `T3-HW`; Section 8), and `lib/os/whole_ceilings.aln` (auditor data only, never linked into an image).
- The opt-in advisory adapters of Section 4.9 and any future single-scope owner-internal read/egress hook that invokes them (Section 4.11).
- `build/alien-lean`, Lean 4.36.0, `tools/os_whole_audit.aln`, and the `make verify-os-whole-access` gate.

### 1.4 Proof Boundary

1. **Machine-checked**: `W1..W6` hold for every input of the extracted `_typed` composed roots, under explicit `inFix61` hypotheses on every `Int` parameter (the convention of `OsNetAccessSafety.lean` and `OsUiAccessSafety.lean`).
2. **Checked on witnesses, not universally**: agreement between the boxed `AVal` entry points of `OsWholeSystemExtracted.lean` and their `_typed` companions is proved by `decide` on every Appendix C witness, and a non-integer argument is proved to yield an `AVal.err` on one root (`W6d`). General boxed/typed agreement is not proved, exactly as for the five existing kernels.
3. **Enforced by kernel invariants and adversarial tests, not by Lean**: that a runtime caller reads the authoritative live tables (`CapTable`, `UiCapTable`, the HW-HAL cap table, `DomainState`, the consent ledger's `ConsentTicket` and `UiOutcomeEntry` rows) and evaluates a decision root and the guarded effect under one lock; that `held` (Section 4.6) is computed from those tables; that a `ONESHOT` cap is burned (`os-acc-burn-oneshot`) before bytes leave; that capability tables are volatile across boots on tiers whose boot index is not persistent (Section 4.5).
4. **Static, build-time**: the auditor's verdicts and the certificate hold for the certified bytes pinned by the `AOSW1` digest and the present profile-blob digests (Section 6.2). Pinning identifies those bytes; it does not authenticate them against a signed release, and the certificate makes no release-authentication claim. The certificate never asserts that a signature was verified: launch rows record admission inputs, and the launch theorems state consistency of those inputs with `os-ba-launch-ok`.

### 1.5 Explicit Non-Goals

- Covert timing, microarchitectural, and shared-Space metadata channels (inherited).
- Compositor readback or screen capture: `SINK-UI-RENDER` stays a terminal human-facing sink. TCB-mediated rendering (picker tiles exported by `os-consent-picker-export-tile` in `lib/os/consent.aln`) is outside Root 3, which covers app-mediated rendering only.
- A trusted clipboard, drag-and-drop or AI-agent broker: none exists in the repository. Paths `CLIPBOARD`, `LOOPBACK` and `AI` are modeled only as the AlienFS egress sinks `SINK-IPC-LOCAL`, `SINK-NET-LOOPBACK`, `SINK-AI-AGENT`.
- Cross-domain delegation ceilings on `T0` and `T1`: there the bound is the grantor's ceiling through attenuation (Section 4.8).
- Runtime enforcement of composed roots other than the two adapters of Section 4.9.

---

## 2. Modularity, Import Boundaries and the Zero-Edit Set

### 2.1 Module Inventory and Caps

- **`lib/os/whole_access.aln`** (new; 20 composed decision roots, private helpers, three typed adapters):
  - **Allowed Imports**: `result`, `os.access`, `os.net_access`, `os.ui_access`, `os.dev_access`, `os.boot_access` (nothing else, enforced by the gate).
  - **Hard LOC Cap**: `<= 900`; every function `<= 150` LOC with an adjacent `;;` docblock.
  - **Operator allowlist (binding-aware, enforced by a parse-tree scan of every root and every `def-` helper)**: `fx=`, `fx<`, `fx<=`, `fx>`, `fx>=`, `fxand`, `fxshr`, `fx-`; `let` and `let*` whose bound expressions are themselves allowlisted scalar expressions; `and`, `or`, `not`, `if`, `cond`, `t`, `nil`; integer literals; calls to exported roots of the five kernels; calls to non-recursive `def-` helpers of this module that obey the same allowlist. Rejected inside roots and helpers: string literals, `cons`, `list`, `vec`, `map`, `str`, any recursion, any other head symbol.
- **`lib/os/whole_ceilings.aln`** (new; pure declarative data for the auditor: canonical ceiling rows, canonical launch rows, the canonical Desktop boot cap rows (reproduced from `mint-demo-roots`, Section 6.2) and the trusted-principal rows, per tier; imports `result` only; never imported by any kernel, adapter, or image).
- **`tools/os_whole_audit.aln`** (new; host tool, `#!/usr/bin/env alien-run`):
  - **Allowed Imports**: `result`, `str`, `os.access`, `os.net_access`, `os.ui_access`, `os.dev_access`, `os.boot_access`, `os.whole_access`, `os.whole_ceilings`, `os.access_profiles`, `os.access_cert`, `os.net_profiles`, `os.net_url`, `os.ui_profiles`, `os.dev_profiles`, `os.dev_cert`.
  - **Forbidden**: any `crypto*` import (SHA-256 uses the builtin `sha256` exactly as `lib/os/access_cert.aln` does); any invocation of `lean`.
  - **Hard LOC Cap**: `<= 2,000`.
- **`bench/verify/os/OsWholeSystemExtracted.lean`** (generated by `build/alien-lean`; never hand-edited).
- **`bench/verify/os/OsWholeSystemSafety.lean`** (hand-written proofs).
- **`bench/verify/os/OsWholeSystemObligations.lean`** (hand-written independent statement obligations, the pattern of `OsUiAccessObligations.lean`).
- **`bench/verify/os/AlienOsWholeSystemCert.lean`** (generated by `tools/os_whole_audit.aln`; never hand-edited).
- **Test drivers** (one per delivery track, Section 9): `tests/run_os_whole_kernel_test.aln`, `tests/os/run_os_whole_audit_test.aln`, `tests/os/run_os_whole_proof_test.aln`, and the umbrella `tests/os/run_os_whole_access_test.aln`; fixtures in `tests/fixtures/os_whole/`.

### 2.2 Zero-Edit Set

The gate checks, against the base ref passed with `--base-ref` (the convention of `ALIENFS_MODULARITY_BASE_ARGS`; under `--require-lean` a missing or unresolvable base ref fails closed, like `--require-git-base` of `tests/run_os_fs_modularity_test.aln`), the committed diff, the staged index, the working tree, and untracked files (`git status --porcelain=v1 -z --untracked-files=all` plus a NUL-delimited `--no-renames` diff), reusing the approach of `check-zero-crypto-git-core` in `tests/run_os_fs_modularity_test.aln`. Unchanged:

- `src/**`.
- Every path matched by `crypto-owned-path-p` or `alienfs-owned-path-p` of `tests/run_os_fs_modularity_test.aln`. No new file matches either predicate, so the AlienFS zero-crypto classification of this change set stays outside its `"fail-crypto"` branch.
- The five kernels `lib/os/access.aln`, `lib/os/net_access.aln`, `lib/os/ui_access.aln`, `lib/os/dev_access.aln`, `lib/os/boot_access.aln`, and every module in any existing `T0`/`T1`/`T1-Enc` import closure, including `examples/alien_os/embedded/{embedded_min,embedded_io,embedded_io_enc,embedded_net_udp}.aln`.
- Every existing `bench/verify/os/*Extracted.lean`, `*Safety.lean`, `*Obligations.lean`, `*Bridge.lean`, and `AlienOs*Cert.lean`.

### 2.3 Permitted Edits Outside New Files

- `Makefile`: targets `verify-os-whole-access` and `test-os-whole-access`, both `.PHONY` lines, the `check:` verify list (after `verify-alienfs`), and the `verify:` list.
- `bench/verify/run_verify.aln`: four entries in the module table `rv-crypto-modules` (after the `OsNetAccessBridge` entry), one roots function `rv-os-whole-access-roots` (the shape of `rv-os-ui-access-roots`), import-allowlist rows in `rv-alienfs-allowed-imports`, the required theorem names in `rv-required-theorems`, and one branch in `rv-os-proof-family` mapping labels starting `OsWhole` or `AlienOsWholeSystem` to the family name `"AlienOS whole-OS"`.
- `tests/run_os_formal_test.aln`: one list function `whole-os-lean-modules` (`"OsWholeSystemExtracted" "OsWholeSystemSafety" "OsWholeSystemObligations" "AlienOsWholeSystemCert"`) appended to the list `check-all-lean-covered` passes to `all-paths-covered-p`; without it `make check` fails on unregistered `bench/verify/os/*.lean` files.
- `docs/cli-and-tooling.md`: one entry for the auditor naming both `test-os-whole-access` and `verify-os-whole-access` (required by `[TEST-TARGET-DOC]` and `[VERIFY-TARGET-DOC]`) plus updating the `verify:` prerequisite summary and `verify-{...}` target list at `wos-4`.
- `docs/verification-and-security.md`: register the four new Lean proof files in the Lean inventory (new row, `Total` row, and prose summary, required by `[LEAN-INVENTORY]`) when they land at `wos-3`, and register `verify-os-whole-access` alongside `verify:` prerequisites (`[VERIFY-TARGET-DOC]`) at `wos-4`.
- `README.md`: update the AlienOS Lean proof public and total theorem counts alongside `docs/verification-and-security.md` when the four Lean proof files land at `wos-3` (required by `[LEAN-INVENTORY]`).

---

## 3. Verified Foundations Reused (Real Symbols Only)

### 3.1 Shared Conventions the Composition Relies On

- **Identifier range**: `ACC-MAX-ID = 4503599627370495` (2^52 - 1), restated as `UI-MAX-ID`, `os-dev-max`, `BA-MAX-ID`, and inlined in `os-net-valid-id-p`.
- **Lease rule**: `0` never expires in this boot; otherwise `1 <= now <= lease`; in every case both `now` and `lease` must be valid timestamps in `0..2^52-1` (`os-acc-lease-ok`, `os-net-lease-ok`, `os-ui-lease-ok`, the private `lease-ok` of `os.dev_access`). Device caps additionally require `lease-exp = 0` in every HW-HAL operation root (`os-dev-mmio-map-ok`, `os-dev-irq-allowed-core`, `os-dev-dma-map-allowed-core`).
- **Lifecycle shape**: active, ancestors alive, and `(boot, owner, gen, target-epoch, slot-epoch)` each valid and equal to the live value. `os-acc-lifecycle-ok` and `os-ui-lifecycle-ok` have identical arity and body (`U0`); `os-net-cap-live-nq-p` and `os-dev-lifecycle-ok` add the lease (and for HW-HAL the device-quarantine flag) in place of the target-dead flag.
- **Boot identity is per subsystem**: AlienFS caps compare against the AlienFS mount boot id derived by `os-fs-mount` in `lib/os/fs_store.aln` (guaranteed `prev-boot-id < live_boot`); Desktop caps compare against `uicaplive-boot-id`; the launch record compares against the kernel boot index of the Boot design ("Boot identity", Section 6.3 of the Boot design), which is persistent only on TPM boards with replay protection. The composition therefore never assumes one shared live boot value across subsystems.
- **Sink bits**: `SINK-LOCAL 1`, `SINK-UI-RENDER 2`, `SINK-IPC-LOCAL 4`, `SINK-NET-LOOPBACK 8`, `SINK-NET-EXTERNAL 16`, `SINK-AI-AGENT 32`. AlienNet maps zones to sinks through `os-net-zone-sink` (zone 1 -> 8, zones 2 and 3 -> 16).
- **Provenance tuple**: `(dom_hwm, dom_fhwm, dom_sinks_ceil)`, merged by `os-acc-hwm-next` (after a caller-visible delivery) and `os-acc-hwm-recv` (after an IPC or loopback receive), packed `hwm | fhwm << 4 | sinks << 8` (always `< 16384`), `-1` out of range. The real read path passes `obj.allowed_sinks & read_cap.sink_mask` as the object sinks (`os-acc-export-prov`, used by `os-acc-dom-after-read` and `os-acc-open-stream`).
- **Read precondition**: `os-acc-entry-visible-core` requires `SINK-LOCAL` on both the read cap and the object, so objects whose sinks lack bit `1` are never caller-visible.
- **Supervisor set `{1, 2}`**: required by `os-net-admin-allowed-core`; one admitting alternative (with the slot owner and a live `META-REVOKE` ancestor) in `os-net-revoke-allowed-core`; one admitting alternative (with the Space owner) in the private `space-admin-principal-p` of `os.access`; required for `req-op 8` and `16` and (with `dom 1` and presence) `req-op 32` in `os-ba-ks-use-ok`.

### 3.2 Kernel Roots Called by the Composition

- **AlienFS (`os.access`)**: `os-acc-hwm-next`, `os-acc-lifecycle-ok`, `os-acc-entry-visible-core` (34 args), `os-acc-egress-allowed-core` (19 args), `os-acc-flow-allowed-core` (38 args), `os-acc-valid-masks-p`. Auditor only: `os-acc-untrusted-grant-ok`, `os-acc-valid-id-p`.
- **AlienNet (`os.net_access`)**: `os-net-prov-ok` (4 args), `os-net-cap-live-nq-p` (14 args), `os-net-flow-pair-ok` (11 args), `os-net-ops-shape-p`, `os-net-sinks-shape-p`, `os-net-cap-scheme-tls-p`, `os-net-valid-ts-p`.
- **Desktop (`os.ui_access`)**: `os-ui-lifecycle-ok` (13 args), `os-ui-commit-allowed-core` (29 args), `os-ui-consent-complete-ok-core` (24 args, returns `0` reject, `1` mint, `2` close). Auditor only: `os-ui-layer-allowed-core`.
- **HW-HAL (`os.dev_access`)**: `os-dev-lifecycle-ok` (15 args), `os-dev-dma-map-allowed-core` (30 args), `os-flash-op-ok` (17 args; ops `1 READ`, `2 PROGRAM`, `3 ERASE`, `4 INVALIDATE-PROGRAM`). Device cap kinds `0 MMIO`, `2 IRQ`, `3 DMA`, `4 CLASS`; only `0`, `2`, `3` derive (`os-dev-derive-allowed-core`).
- **Boot (`os.boot_access`)**: `os-ba-valid-id-p`, `os-ba-valid-ctr-p`, `os-ba-launch-ok` (19 args; no caller exists in `lib/` or `examples/` today), `os-ba-update-admit-core` (23 args), `os-ba-ks-use-ok` (19 args). Keystore ops: `KS-OP-SEAL 1`, `KS-OP-UNSEAL 2`, `KS-OP-AEAD 4`, `KS-OP-COUNTER 8`, `KS-OP-ADMIN-PKG 16`, `KS-OP-ADMIN-RESET 32` (`lib/os/keystore.aln`); v1 mints a `KeystoreCap` only to `dom 2` with `KC-DEVICE` and `KS-COUNTER` (`ks-cap-mint`) and refuses ops `1, 2, 4, 16, 32` (`ks-reject-reserved-op`).

### 3.3 Existing Theorems the Proofs Use

- AlienFS: `A1_space_isolation`, `A2_sensitive_owner_only`, `A3_non_exfil_and_write_down`, `A7_derive_monotonic`, `A8_untrusted_and_oneshot_confinement`, `A12_scoped_obj_confinement`, `A13_scoped_obj_owner_and_temporal`, `A14_egress_hwm`, `A15a_hwm_next_exact`, `A15b_hwm_recv_exact`, `A15c_hwm_next_unpack_exact`, `A15d_hwm_recv_unpack_exact`, `A16_stream_chunk_revocation`, and the helpers `hwm_pack_eq`, `hwm_unpack_exact`, `unpackHwm`, `unpackFhwm`, `unpackSinks`.
- AlienNet: `N8_derive_attenuation`, `N10_stream_liveness_and_quota`, `N11_flow_pairing`, `N15_admin_supervisor_only`, `N17_prov_rule_matches_os_access`.
- Desktop: `U0_lifecycle_equiv_alienfs`, `U1_layer_confinement`, `U2_commit_sound`, `U9_completion_bound`, `U13_derive_monotonic_confined`.
- HW-HAL: `H1_dev_lifecycle_deny`, `H5_dma_frame_confinement`, `H7_dev_derive_monotonic`, `H21_flash_discipline`.
- Boot: `B1_release_admission`, `B2_update_newer_and_schema`, `B14_launch`, `B18_keystore_gate`.

---

<a id="4-libos_whole_accessaln-normative-module-design"></a>
## 4. `lib/os/whole_access.aln`: Normative Module Design

### 4.1 Module Header and Exports

```
(module os.whole_access
  (export
    ;; Closed encodings (4.2)
    WC-PATH-RENDER WC-PATH-CLIPBOARD WC-PATH-NET WC-PATH-AI WC-PATH-LOOPBACK
    WC-SUB-FS WC-SUB-NET WC-SUB-UI WC-SUB-DEV
    WC-HELD-FS-SPACE WC-HELD-FS-VIEW WC-HELD-FS-OBJECT
    WC-HELD-NET-ENDPOINT WC-HELD-NET-LISTEN WC-HELD-NET-ADMIN
    WC-HELD-UI-DESKTOP-ROOT WC-HELD-UI-SURFACE WC-HELD-UI-INPUT WC-HELD-UI-CAMERA WC-HELD-UI-MIC
    WC-HELD-UI-SPEAKER WC-HELD-DEV-MMIO WC-HELD-DEV-IRQ WC-HELD-DEV-DMA WC-HELD-DEV-CLASS
    WC-HELD-KS-USE WC-HELD-KS-PRIV WC-HELD-MAX WC-HELD-PRIV
    WC-OP-BOOT-POLICY WC-OP-KS-PRIV WC-OP-NET-ADMIN WC-OP-NET-DIAL WC-OP-UI-SECURE-LAYER
    WC-OP-DEV-MMIO WC-OP-DEV-DMA WC-OP-DEV-FLASH-WRITE WC-OP-FS-FOREIGN
    WC-ROOT-COUNT
    ;; The 20 mechanically extracted roots (4.3 to 4.7)
    os-wc-path-sink os-wc-flow-transfer-ok os-wc-render-ok os-wc-consent-mint-ok os-wc-consent-export-ok
    os-wc-coherent-p os-wc-epoch-step-ok os-wc-epoch-revokes-p os-wc-launch-record-ok
    os-wc-supervisor-p os-wc-held-gate-p os-wc-policy-update-ok os-wc-ks-priv-ok
    os-wc-dma-map-ok os-wc-flash-write-ok
    os-wc-kind-bit os-wc-fs-within-p os-wc-net-within-p os-wc-ui-within-p os-wc-dev-within-p
    ;; Typed adapters (4.9)
    os-wc-check-transfer os-wc-check-delegation os-wc-require)

  (import result :as res)
  (import os.access :as acc)
  (import os.net_access :as net)
  (import os.ui_access :as ui)
  (import os.dev_access :as dev)
  (import os.boot_access :as ba)
  ...)
```

### 4.2 Closed Encodings

1. **Flow paths** (`os-wc-path-sink`):
   - `WC-PATH-RENDER = 1` -> `2` (`SINK-UI-RENDER`). Decided by Root 3 only; Root 2 rejects path `1`.
   - `WC-PATH-CLIPBOARD = 2` -> `4` (`SINK-IPC-LOCAL`).
   - `WC-PATH-NET = 3` -> `16` (`SINK-NET-EXTERNAL`).
   - `WC-PATH-AI = 4` -> `32` (`SINK-AI-AGENT`).
   - `WC-PATH-LOOPBACK = 5` -> `8` (`SINK-NET-LOOPBACK`).
   - Any other value maps to `0`.
2. **Participant subsystems** (`subs` in `0..15` for Roots 6 and 8): `WC-SUB-FS = 1`, `WC-SUB-NET = 2`, `WC-SUB-UI = 4`, `WC-SUB-DEV = 8`. `subs` names the subsystems whose capability takes part in one composite operation; it is unrelated to the held-authority mask of item 3, and the two never share a parameter name.
3. **Held-authority bits** (`held` in `0..WC-HELD-MAX`, `WC-HELD-MAX = 262143`):
   - AlienFS kinds `CAP-KIND-SPACE/VIEW/OBJECT` -> `1`, `2`, `4`.
   - AlienNet kinds endpoint/listen/admin (`os-net-ops-shape-p` kinds `0/1/2`) -> `8`, `16`, `32`.
   - Desktop kinds `CAP-DESKTOP-ROOT .. CAP-SPEAKER` (`0..5`) -> `64`, `128`, `256`, `512`, `1024`, `2048`. `CAP-DESKTOP-ROOT` is an ordinary app capability: `os-ui-caps-mint-allowed-p` (`lib/os/ui_caps.aln`) mints desktop caps only into `HOLDER-APP` rows, and `mint-demo-roots` in `examples/alien_os/desktop/desktop_wasm.aln` mints it to apps `3, 5, 6, 11` at unlock.
   - HW-HAL kinds `0 MMIO`, `2 IRQ`, `3 DMA`, `4 CLASS` -> `4096`, `8192`, `16384`, `32768`.
   - Keystore: `WC-HELD-KS-USE = 65536` for a `KeystoreCap` with `cap-ops & 7 != 0` (app-owned key use, post-v1); `WC-HELD-KS-PRIV = 131072` for `cap-ops & 56 != 0` (`COUNTER`, `ADMIN-PKG`, `ADMIN-RESET`, each supervisor-only in `os-ba-ks-use-ok`).
   - `WC-HELD-PRIV = 192544` (`32 + 4096 + 8192 + 16384 + 32768 + 131072`): the bits no app outside the trusted set may hold.
4. **Privileged operation classes** (`os-wc-held-gate-p`):
   - `WC-OP-BOOT-POLICY = 1`: supervisor.
   - `WC-OP-KS-PRIV = 2`: supervisor and `WC-HELD-KS-PRIV`.
   - `WC-OP-NET-ADMIN = 3`: supervisor and `WC-HELD-NET-ADMIN`.
   - `WC-OP-NET-DIAL = 4`: `WC-HELD-NET-ENDPOINT`.
   - `WC-OP-UI-SECURE-LAYER = 5`: `caller-dom = 14` alone (the display holds no `UiCapRecord`; `os-ui-layer-allowed-core` admits `KIND-SECURE-OVERLAY` and `KIND-TCB-CHROME` only for `HOLDER-DISPLAY`, and `row-ok-p` of `lib/os/ui_profiles.aln` binds holder `0` to `dom 14`).
   - `WC-OP-DEV-MMIO = 6`, `WC-OP-DEV-DMA = 7`, `WC-OP-DEV-FLASH-WRITE = 8`: `WC-HELD-DEV-MMIO`, `WC-HELD-DEV-DMA`, `WC-HELD-DEV-CLASS` respectively.
   - `WC-OP-FS-FOREIGN = 9`: `WC-HELD-FS-OBJECT` (a necessary condition only; the AlienFS roots decide the actual access, `A2`, `A13`).
5. `WC-ROOT-COUNT = 20` (frozen by the gate, like `BA-ROOT-COUNT`).

### 4.3 Judgment 1: Cross-Subsystem Data Flow

The pipeline is: authorized AlienFS read through read cap `R` -> provenance merge exactly as the read wrapper performs it -> either an FS egress through egress cap `E` on a path (Root 2), or a Desktop frame commit through a SurfaceCap (Root 3); separately, a consented single-object AlienNet export through the minted child cap (Roots 4 and 5). Roots 2 and 3 share the read-and-merge prefix; Roots 4 and 5 do not use it.

**Root 1 `os-wc-path-sink ((path i64)) -> i64`**: constant ladder `1 -> 2`, `2 -> 4`, `3 -> 16`, `4 -> 32`, `5 -> 8`, else `0`.

**Root 2 `os-wc-flow-transfer-ok`** (49 args): may this domain read this object through `R` and then deliver the resulting provenance on `path` through `E`?

Signature, in order: `path`; the 33 arguments of `os-acc-entry-visible-core` for `R` without `req-ops-mask` (Root 2 passes `1`, READ): `r-active obj-erased r-anc-alive r-boot live-boot r-owner caller-dom r-gen caller-gen r-obj-ep live-obj-ep r-slot-ep live-r-slot-ep r-space target-space r-obj-id target-obj-id r-grantor r-pol-ep obj-pol-ep r-ops r-types r-sinks r-flags r-max-cls conf-cls sealed obj-owner obj-type obj-sinks scope-ok now-ms r-lease`; then `obj-foreign cur-hwm cur-fhwm cur-sinks`; then the egress cap `e-active e-anc-alive e-boot e-owner e-gen e-obj-ep live-e-obj-ep e-slot-ep live-e-slot-ep e-sinks e-lease` (it shares `live-boot`, `caller-dom`, `caller-gen`, `now-ms` with `R`, since both are AlienFS caps of the same domain).

```
  (let* ((sink (os-wc-path-sink path))
         (p (acc/os-acc-hwm-next cur-hwm cur-fhwm cur-sinks conf-cls obj-foreign (fxand obj-sinks r-sinks)
                                 caller-dom obj-owner)))
    (and (fx>= path 2) (fx<= path 5) (fx>= conf-cls 0) (fx<= conf-cls 3)
         (fx>= r-sinks 0) (fx<= r-sinks 63) (fx>= obj-sinks 0) (fx<= obj-sinks 63)
         (acc/os-acc-entry-visible-core r-active obj-erased r-anc-alive r-boot live-boot r-owner caller-dom
                                        r-gen caller-gen r-obj-ep live-obj-ep r-slot-ep live-r-slot-ep
                                        r-space target-space r-obj-id target-obj-id r-grantor r-pol-ep obj-pol-ep
                                        r-ops 1 r-types r-sinks r-flags r-max-cls conf-cls sealed
                                        obj-owner obj-type obj-sinks scope-ok now-ms r-lease)
         (fx>= p 0) (fx< p 16384)
         (acc/os-acc-egress-allowed-core e-active e-anc-alive e-boot live-boot e-owner caller-dom e-gen caller-gen
                                         e-obj-ep live-e-obj-ep e-slot-ep live-e-slot-ep e-sinks
                                         (fxand p 15) (fxand (fxshr p 4) 15) (fxshr p 8) sink now-ms e-lease)
         (or (not (or (fx= sink 8) (fx= sink 16)))
             (net/os-net-prov-ok (fxand p 15) (fxand (fxshr p 4) 15) (fxshr p 8) sink))))
```

- The merge uses `obj-sinks & r-sinks`, exactly the effective sinks `os-acc-export-prov` passes for a read, so a read cap that lacks a sink removes it from the reader's provenance.
- Read authorization is the landed `os-acc-entry-visible-core`, so UI-only objects (sinks without bit `1`) are never readable here, class `3` is owner-only, and non-owner class `2` needs an owner-granted `SCOPED-OBJ` cap at the live policy epoch.
- The AlienNet conjunct evaluates AlienNet's provenance rule at sinks `8` and `16`. It is implied by the AlienFS egress conjunct (the `N17` equivalence covers both sinks), so it never restricts further (`W5b`).
- Root 2 is the AlienFS release judgment only. Destination authority (a live NetCap, endpoint, zone and connection quota) is decided by `os-net-dial-allowed-core` or `os-net-flow-allowed-core` in the NetBroker and is not claimed here.

**Root 3 `os-wc-render-ok`** (60 args): may this domain read this object through `R` and commit a frame derived from it through its SurfaceCap? Signature: the same 33 read arguments, then `obj-foreign cur-hwm cur-fhwm cur-sinks`, then the 23 surface arguments `s-active s-tgt-dead s-anc-alive s-boot live-ui-boot s-owner s-gen s-tgt-ep live-s-tgt-ep s-slot-ep live-s-slot-ep s-cap-kind s-rights kind layer holder frame-seq last-seq frame-bytes max-frame-bytes s-sinks quarantined s-lease`. The Desktop live boot `live-ui-boot` is a separate argument because Desktop and AlienFS boot ids differ (Section 3.1).

```
  (let ((p (acc/os-acc-hwm-next cur-hwm cur-fhwm cur-sinks conf-cls obj-foreign (fxand obj-sinks r-sinks)
                                caller-dom obj-owner)))
    (and (fx>= conf-cls 0) (fx<= conf-cls 3)
         (fx>= r-sinks 0) (fx<= r-sinks 63) (fx>= obj-sinks 0) (fx<= obj-sinks 63)
         (acc/os-acc-entry-visible-core <the 33 read arguments with 1 inserted as req-ops-mask>)
         (fx>= p 0) (fx< p 16384)
         (ui/os-ui-commit-allowed-core s-active s-tgt-dead s-anc-alive s-boot live-ui-boot s-owner caller-dom
                                       s-gen caller-gen s-tgt-ep live-s-tgt-ep s-slot-ep live-s-slot-ep
                                       s-cap-kind s-rights kind layer holder frame-seq last-seq frame-bytes
                                       max-frame-bytes s-sinks (fxand p 15) (fxand (fxshr p 4) 15) (fxshr p 8)
                                       quarantined now-ms s-lease)))
```

FS authority comes from the real read cap `R` through `os-acc-entry-visible-core`, not from reusing Desktop lifecycle values as FS arguments.

**Root 4 `os-wc-consent-mint-ok`** (24 args, identical in order to `os-ui-consent-complete-ok-core`): the owner's PHOTO-PICK completion would mint.

```
  (and (fx= kind 1)
       (fx= (ui/os-ui-consent-complete-ok-core caller-dom owner-dom req-dom kind state decision req-live
                                               req-gen live-req-gen req-boot live-boot owner-gen
                                               live-owner-gen req-win-live obj-id bound-match eligible
                                               now-ms deadline-ms confirm-ms owner-limit-ms page-visible
                                               framed-ro quarantined)
            1))
```

A result of `1` means only that the supplied inputs permit minting. It is not evidence that a ticket was published; Root 5 checks the supplied ledger fields that would record it.

**Root 5 `os-wc-consent-export-ok`** (56 args): the consented single-object AlienNet export, matched against supplied consent-ledger fields. Root 5 is a scalar matching predicate: it proves relations among its arguments, not that they came from one retained transaction. Signature, in order:

1. The 35 arguments of `os-acc-flow-allowed-core` before `req-sink`, in that root's order (note `cap-ops cap-sinks cap-types`, unlike the read root): `cap-active obj-erased anc-alive cap-boot live-boot cap-owner caller-dom cap-gen caller-gen cap-obj-ep live-obj-ep cap-slot-ep live-slot-ep cap-space target-space cap-obj-id target-obj-id cap-grantor cap-pol-ep obj-pol-ep cap-ops cap-sinks cap-types cap-flags cap-max-cls conf-cls sealed obj-foreign dom-hwm dom-fhwm dom-sinks-ceil obj-owner obj-type obj-sinks scope-ok`, then `now-ms lease-exp` (37 in total; Root 5 inserts `16` as `req-sink`).
2. Pairing: `fs-cap-kind cid-pinned req-scheme obj-size max-req-bytes flow-method path-match max-redirects` (8).
3. Consent binding (11): `live-ui-boot`, `cap-slot-id` (the slot id of the FS child cap), `tk-state tk-boot tk-req-dom tk-req-gen tk-owner-dom tk-child-ref` (fields `state`, `boot-id`, `req-dom`, `req-gen`, `owner-dom`, `child-ref` of the `ConsentTicket` that `os-consent-ticket-publish` published), and `oc-space oc-obj-id oc-minted-slot` (fields `space-id`, `obj-id`, `minted-slot` of the requester's `UiOutcomeEntry`). Both row types are retained in `lib/os/consent.aln` after `os-consent-resolve`: its `close-active` clears the active `ConsentRecord`, and writes `space-id`, `obj-id` and `minted-slot` into the outcome entry only for `OUTCOME-GRANTED` (otherwise `0`, so a not-granted outcome never matches a valid target and slot). The ledger retains no policy epoch and no CID for the transaction, so Root 5 binds neither: the policy epoch is checked by `os-acc-flow-allowed-core` between the `SCOPED-OBJ` cap and the object (`A13`), and the CID by the existing export wrapper (below).

```
  (and (fx>= tk-state 0) (fx<= tk-state 2)
       (ba/os-ba-valid-id-p live-ui-boot) (ba/os-ba-valid-id-p cap-slot-id) (ba/os-ba-valid-id-p tk-boot)
       (ba/os-ba-valid-id-p tk-req-dom) (ba/os-ba-valid-id-p tk-req-gen) (ba/os-ba-valid-id-p tk-owner-dom)
       (ba/os-ba-valid-id-p tk-child-ref) (ba/os-ba-valid-id-p oc-space) (ba/os-ba-valid-id-p oc-obj-id)
       (ba/os-ba-valid-id-p oc-minted-slot)
       (fx= tk-state 1) (fx= tk-boot live-ui-boot) (fx= tk-req-dom caller-dom) (fx= tk-req-gen caller-gen)
       (fx= tk-owner-dom cap-grantor) (fx= tk-child-ref cap-slot-id)
       (fx= oc-space target-space) (fx= oc-obj-id target-obj-id) (fx= oc-minted-slot cap-slot-id)
       (acc/os-acc-flow-allowed-core <the 35-argument prefix> 16 now-ms lease-exp)
       (net/os-net-flow-pair-ok fs-cap-kind cap-flags cid-pinned 16 16 req-scheme obj-size max-req-bytes
                                flow-method path-match max-redirects))
```

- `tk-state = 1` is `TICKET-PUBLISHED`; an armed (`0`) or cancelled (`2`) ticket never admits.
- The requester incarnation `(tk-req-dom, tk-req-gen)` must be the caller; the granting owner must be the cap's grantor; the ticket's child reference and the outcome's minted slot must both be this cap's slot; the outcome's `(space, object)` must be the export target.
- Reading these 11 fields from the same retained ticket and outcome entry, under the ledger's lock, and checking them against the live child cap and the actual exported buffer at consumption is the obligation of a future export adapter. No such adapter is delivered by this design (Section 4.11); until one exists, Root 5 and `W1f` are scalar statements about supplied fields.
- The CID binding is carried by the cap's `pinned-cid` (`cid-pinned = 1`); the byte-level equality of the exported buffer with that CID, and the `ONESHOT` burn before bytes leave, are performed by the existing export wrapper (`os-acc-check-flow` and `os-acc-burn-oneshot`, and `lib/os/net_flow.aln`). They are kernel invariants (Section 1.4 item 3), not Lean theorems.
- The NetCap side of the same transfer stays decided by the unchanged `os-net-flow-allowed-core` in the NetBroker, which evaluates the same `os-net-flow-pair-ok` conjunct.

### 4.4 Judgment 2: Compromised-Domain Privilege Containment

Every privileged composed root is a conjunction of the held-authority gate and the owning subsystem's own root on the presented capability. The two conditions inspect different inputs; both rest on adapter truthfulness (Section 1.4 item 3), so this design claims two conditions, not two independent trust bases.

**Root 10 `os-wc-supervisor-p ((dom i64)) -> bool`**: `(or (fx= dom 1) (fx= dom 2))`.

**Root 11 `os-wc-held-gate-p ((op i64) (caller-dom i64) (held i64)) -> bool`**: `op in 1..9`, `caller-dom` a valid id, `held in 0..262143`, then the per-class rule of Section 4.2 item 4 with `fxand` bit tests.

**Root 12 `os-wc-policy-update-ok`** (25 args: `held caller-dom` followed by the 23 arguments of `os-ba-update-admit-core`): `(and (os-wc-held-gate-p 1 caller-dom held) (ba/os-ba-update-admit-core ...))`. The update root counts verified signatures (`n-valid` against `thr`) but takes no domain argument; the gate adds the principal rule. Trust rotation (`os-ba-rotate-ok`) and floor selection are not composed: `os-ba-floor-next` is numeric floor selection, not a signature check, and the boot control path keeps gating both.

**Root 13 `os-wc-ks-priv-ok`** (20 args: `held` followed by the 19 arguments of `os-ba-ks-use-ok`):

```
  (and (os-wc-held-gate-p 2 caller-dom held)
       (or (fx= req-op 8) (fx= req-op 16) (fx= req-op 32))
       (ba/os-ba-ks-use-ok key-class lock-state afu auth-ok caller-dom key-owner cap-active anc-alive
                           cap-boot live-boot cap-owner cap-gen caller-gen cap-slot-ep live-slot-ep
                           cap-classes cap-ops req-op presence))
```

Ops `8` (`COUNTER`), `16` (`ADMIN-PKG`), `32` (`ADMIN-RESET`) are the supervisor-only keystore operations. On v1 only `COUNTER` by `dom 2` is reachable at runtime (`ks-reject-reserved-op`, `ks-cap-mint`); app-owned key use (ops `1, 2, 4`) is ordinary authority and is not gated here.

**Root 14 `os-wc-dma-map-ok`** (31 args): `held` followed by the 30 arguments of `os-dev-dma-map-allowed-core`; body `(and (os-wc-held-gate-p 7 caller-dom held) (dev/os-dev-dma-map-allowed-core ...))`. The root decides one mapping request; whether that mapping is the one installed in the IOMMU, and draining of old mappings on revocation, are HW-HAL core obligations (`lib/os/hal_core.aln`), not claims of this design.

**Root 15 `os-wc-flash-write-ok`** (37 args): `held`; the 15 arguments of `os-dev-lifecycle-ok`; `cap-kind cap-ops cap-dev-id part-dev-id part-dom`; then `op off len erase-blk prog-unit ppage part-size part-off wp-lo wp-hi blank-cert reprog-ok erase-no-rev in-erase power-fail read-only`.

```
  (and (os-wc-held-gate-p 8 caller-dom held)
       (dev/os-dev-lifecycle-ok cap-active anc-alive cap-boot live-boot cap-owner caller-dom cap-gen caller-gen
                                cap-dev-ep live-dev-ep cap-slot-ep live-slot-ep now-ms lease-exp dev-quarantined)
       (fx= lease-exp 0) (fx= cap-kind 4) (fx>= cap-ops 0) (fx<= cap-ops 63) (fx= (fxand cap-ops 2) 2)
       (ba/os-ba-valid-id-p cap-dev-id) (fx= cap-dev-id part-dev-id)
       (ba/os-ba-valid-id-p part-dom) (fx= part-dom caller-dom)
       (or (fx= op 2) (fx= op 3) (fx= op 4))
       (dev/os-flash-op-ok op off len erase-blk prog-unit ppage part-size part-off wp-lo wp-hi blank-cert
                           reprog-ok erase-no-rev in-erase power-fail dev-quarantined read-only))
```

- `cap-dev-id` is the presented `DevCapRecord` device id; `part-dev-id` and `part-dom` are caller-supplied target facts. `part-dom` corresponds to `storepartspec-dom-id` of the `StorePartSpec` row in `lib/os/dev_profiles.aln`. `StorePartSpec` has no device-id field: it names its backing grant (`grant-id`), namespace (`nsid`) and media (`media-id`), and `DevGrantSpec` identifies a device only by its selector (`match-kind`, `match-str`, `match-a`, `match-b`). A future mutation port must therefore derive `part-dev-id` from the device instance that the selector of the `DevGrantSpec` named by `grant-id` resolves to. No landed code supplies either value today.
- Root 15 is a legality predicate, not flash authorization. A `CLASS` cap for another device id, or a partition of another domain, never admits; but Root 15 does not test the flash device class, the partition's grant or `role`, or that `off`/`len` lie inside a range the cap authorizes. Binding those to the grant is part of the future mutation contract, and `W2c` claims only the denials it lists.
- v1 raw flash is strictly read-only: `flash-fs-mutate-refuse` in `lib/os/hal_flash.aln` refuses every mutating op, and any v1 adapter passes `read-only = 1`, for which `os-flash-op-ok` (and therefore Root 15) is false (`W2c`).

Foreign private Space access needs no composed root: `os-acc-entry-visible-core`, `os-acc-fs-allowed-core` and `os-acc-flow-allowed-core` deny it (`A1`, `A2`, `A13`), and `W2d` restates those denials as conditions on the presented cap's fields.

### 4.5 Judgment 3: Revocation Coherence at the Commit Point

**Root 6 `os-wc-coherent-p`** (38 args): evaluated over one participant tuple (at most one capability per subsystem) at the commit point. An operation with two capabilities of one subsystem makes one Root 6 call per capability: a Root 2 transfer makes one call with `subs = 1` for the read cap `R` and one for the egress cap `E`. Each call detects a step only on its own participants, so a slot-epoch bump on `E` is caught by the `E` call (and by the egress conjunct of Root 2 itself), never by the `R` call.

Signature: `subs caller-dom caller-gen live-boot launch-boot launch-gen`, then for each subsystem in the order FS, NET, UI, DEV eight fields: five frozen snapshot fields of the participating cap `(x-boot x-owner x-gen x-ep x-slot-ep)` followed by three live fields `(live-x-boot live-x-ep live-x-slot-ep)`.

Body (normative):

1. `subs in 0..15`; `caller-dom`, `caller-gen`, `live-boot` valid ids; `launch-boot = live-boot`; `launch-gen = caller-gen`.
2. For each subsystem bit of `subs`:
   - **bit clear**: the five snapshot fields are the canonical `0` sentinel and the three live fields are valid ids (`os-ba-valid-id-p`);
   - **bit set**: the subsystem's own lifecycle root holds against that subsystem's live boot and epochs and the shared `(caller-dom, caller-gen)`, with the per-cap flags fixed live (per-cap activity, ancestry, lease and quarantine stay checked by the operation's own root at the same point):
     - FS: `(acc/os-acc-lifecycle-ok 1 0 1 fs-boot live-fs-boot fs-owner caller-dom fs-gen caller-gen fs-ep live-fs-ep fs-slot-ep live-fs-slot-ep)`
     - NET: `(net/os-net-cap-live-nq-p 1 1 net-boot live-net-boot net-owner caller-dom net-gen caller-gen net-ep live-net-ep net-slot-ep live-net-slot-ep 0 0)`
     - UI: `(ui/os-ui-lifecycle-ok 1 0 1 ui-boot live-ui-boot ui-owner caller-dom ui-gen caller-gen ui-ep live-ui-ep ui-slot-ep live-ui-slot-ep)`
     - DEV: `(dev/os-dev-lifecycle-ok 1 1 dev-boot live-dev-boot dev-owner caller-dom dev-gen caller-gen dev-ep live-dev-ep dev-slot-ep live-dev-slot-ep 0 0 0)`

The Desktop display epoch stays checked by `os-ui-caps-check` (`lib/os/ui_caps.aln`) at the same point; it is not modeled in Root 6.

**Root 7 `os-wc-epoch-step-ok`** (28 args): legal transition of the 14-counter live vector `L = (boot, gen, live-fs-boot, live-fs-ep, live-fs-slot-ep, live-net-boot, live-net-ep, live-net-slot-ep, live-ui-boot, live-ui-ep, live-ui-slot-ep, live-dev-boot, live-dev-ep, live-dev-slot-ep)`, old values then new values. All 28 values must be valid ids. Ordering is lexicographic per boot instance: `boot' >= boot`, and if `boot' = boot` then `gen' >= gen`; for each subsystem, `x-boot' >= x-boot`, and if `x-boot' = x-boot` then both epochs are monotone. A boot step may reset every counter of that instance (AlienFS stamps `slot-epoch 1` on each boot mint), so a reboot is a legal step when every subsystem either advances its own boot value or keeps its epochs monotone. A transition in which a subsystem resets an epoch without advancing its boot value is rejected by Root 7, and W3 makes no claim about it. Live counter sources: AlienFS the mount boot id of `os-fs-mount` and its object and slot epochs; Desktop `uicaplive-boot-id` and the `UiCapTable` epochs; AlienNet `netbrokerstate-boot-id` and its NetCap epochs; HW-HAL the boot id the HW-HAL core stamps into `devcaprecord-boot-id` at mint and the live device and slot epochs (`dev-epoch`, `slot-epoch`). A subsystem not linked on a tier supplies the constant sentinel triple `(1, 1, 1)` in every vector, so it never blocks a step and is never a participant.

**Root 8 `os-wc-epoch-revokes-p`** (29 args: `subs` then the 28 of Root 7): `subs in 0..15`, Root 7 holds, and either `boot` or `gen` strictly increases, or some participant's `(x-boot, x-ep, x-slot-ep)` has a strictly increasing component.

**Root 9 `os-wc-launch-record-ok`** (22 args: the 19 arguments of `os-ba-launch-ok`, then `live-boot prev-gen new-gen`): `os-ba-launch-ok` admits, `live-boot` and `new-gen` are valid ids, `prev-gen` is a valid counter (`os-ba-valid-ctr-p`), and `new-gen > prev-gen`. It mints the record `(launch-boot = live-boot, launch-gen = new-gen)`. Root 9 checks only these conjuncts. `os-ba-launch-ok` has no runtime caller today and takes no domain, generation, or manifest-digest argument, so this design makes no claim that every respawn passes through Root 9; it is the contract for a future launch path.

**What Judgment 3 does not cover** (each remains with its owner):

- Effects already committed: open AlienFS streams (`os-acc-stream-chunk-ok`, `A16`), AlienNet streams and connections (`os-net-tx-chunk-ok`, `os-net-rx-chunk-ok`, `N10`), media sample delivery (`os-ui-media-deliver-ok-core`), installed DMA mappings (HW-HAL core), keystore uses (each call gated by `os-ba-ks-use-ok`).
- Cross-boot staleness where a boot value can repeat: on tiers whose kernel boot index is not persistent, cross-boot safety rests on capability tables being rebuilt from boot mints at each boot (Section 1.4 item 3), not on Root 6.
- The held-authority inventory: Root 6 checks participants, never `held`.
- Transitions Root 7 rejects (an epoch reset without a boot advance in that subsystem), and capabilities not passed to some Root 6 call.

### 4.6 Held-Authority Mask Semantics

`held` is never supplied by an app. At runtime it is computed by an adapter as the bitwise OR of the kind bit (Section 4.2 item 3) of every live capability the domain owns in every subsystem table. Statically, the auditor computes the upper bound `held(app)` as the OR of the kind bits of every capability row and every ceiling-admissible kind of the app (Section 6.2), so a static containment verdict covers every capability the app could still be minted within its ceiling.

### 4.7 Judgment 4: Manifest Ceilings

"Within" means bitwise subset for every mask, `<=` for every numeric limit, equality for verbatim-copied fields, and window nesting for device windows. A capability may equal its ceiling.

Scope: Roots 17 to 20 model the scalar projections listed below, and Judgment 4 claims exactly those. Not modeled, and not claimed: FS `flags`, scope and an envelope's `req-flags` (checked by `os-wc-check-delegation` at mint, not by the auditor); the Net host pattern and flow path (the auditor checks exact string equality for certified rows, and host exactness for untrusted apps per Section 6.3 item 5, only; derivation may narrow a host through `os-net-host-narrow-ok-p` of `lib/os/net_url.aln`, for example `"*"` to `"collector.lan"`, and such a derived child is outside the auditor's relation and outside `W4c`), pin sets, resolvers and key-exchange policy; the HW-HAL device selector and window index; Desktop surface targets and media sink masks.

**Root 16 `os-wc-kind-bit ((k i64)) -> i64`**: `0..5 -> 1, 2, 4, 8, 16, 32`, else `0`.

**Root 17 `os-wc-fs-within-p`** (14 args): `cap-kind cap-space cap-ops cap-types cap-sinks cap-meta cap-max-cls ceil-space ceil-kinds ceil-ops ceil-types ceil-sinks ceil-meta ceil-max-cls`.

- Ranges: `cap-kind in 0..2`; `cap-space`, `ceil-space` valid ids; `ceil-kinds in 1..7`; masks and classes by `os-acc-valid-masks-p` (ops `0..63`, types `0..4095`, sinks `0..63`, meta `0..7`, class `0..3`).
- `cap-space = ceil-space`.
- Kind envelope, attenuation-ordered `SPACE >= VIEW >= OBJECT`: admitted iff `(ceil-kinds & 1) = 1`, or `(ceil-kinds & 2) = 2` and `cap-kind >= 1`, or `(ceil-kinds & 4) = 4` and `cap-kind = 2`. This deliberately differs from `os-ba-fs-grant-ok`, which matches the requested kind exactly; that root has no v1 caller and is not used by the auditor.
- `ops`, `types`, `sinks`, `meta` subsets; `cap-max-cls <= ceil-max-cls`.
- Flags and scope are not part of Root 17: derivation decides them (`A8`, `A12`), and the delegation adapter checks required envelope flags (Section 4.9).

**Root 18 `os-wc-net-within-p`** (27 args): `cap-kind`, then the cap's `ops sinks zones schemes tls meta pmin pmax conns redir req resp flow`, then the ceiling's same 13 fields. Rules: `cap-kind = 0` (app ceilings carry endpoint caps only); both op masks satisfy `os-net-ops-shape-p 0`; both sink masks satisfy `os-net-sinks-shape-p`; zones in `1..7`; `(schemes, tls)` pairs satisfy `os-net-cap-scheme-tls-p`; meta in `0..3`; `ceil-pmin >= 1`, `ceil-pmax <= 65535`, `cap-conns >= 1`, `ceil-conns <= 65535`, `cap-redir >= 0` and `ceil-redir <= 5` (so `0 <= cap-redir <= ceil-redir <= 5`, the domain of `lib/os/net_access.aln`), request and response limits of both rows valid timestamps (`os-net-valid-ts-p`, so `>= 0`), flow method of both rows in `0..2`; subsets on ops, sinks, zones, schemes, meta; `tls` and `flow` equal (both are copied verbatim by derivation); `ceil-pmin <= cap-pmin <= cap-pmax <= ceil-pmax`; `conns`, `redir`, `req`, `resp` each `<=` the ceiling. Host pattern and flow path are strings and are checked by the auditor as exact equality with the ceiling row, outside the scalar root.

**Root 19 `os-wc-ui-within-p`** (6 args): `cap-kind cap-rights ceil-kinds ceil-surf-rights ceil-in-mask ceil-cam-rights`. Ranges: `cap-kind in 0..5` (so `os-wc-kind-bit cap-kind > 0`), `ceil-kinds in 0..63`, `ceil-surf-rights in 0..15`, `ceil-in-mask in 0..31`, `ceil-cam-rights in 0..3`, and `cap-rights` in the range `os-ui-caps-kind-rights-ok-p` gives its kind (`DESKTOP-ROOT 0..1`, `SURFACE 0..15`, `INPUT 0..31`, `CAMERA 0..3`, `MIC` and `SPEAKER 0..1`). Rules: the kind bit is in `ceil-kinds`; `SURFACE` rights are a subset of `ceil-surf-rights`; `INPUT` rights (a `UiCapRecord` stores an InputCap's `in_mask` in `rights`) are a subset of `ceil-in-mask`; `CAMERA` rights a subset of `ceil-cam-rights`. Media sink masks are not part of the UI ceiling: `os-ui-caps-mint-surface` already bounds a CAMERA or MIC cap's sinks by `uidomrow-cam-sinks` or `uidomrow-mic-sinks` at mint.

**Root 20 `os-wc-dev-within-p`** (12 args): `cap-kind cap-class cap-ops cap-off cap-len cap-irqs ceil-kinds ceil-class ceil-ops ceil-off ceil-len ceil-irqs`. Ranges: `cap-kind in {0, 2, 3, 4}`; `ceil-kinds in 1..29` with `ceil-kinds & 2 = 0` (the device kinds map to bits `1, 4, 8, 16`); classes valid ids; ops `0..63`; `cap-off`, `cap-len`, `ceil-off`, `ceil-len` valid counters (`0..2^52-1`, so no subtraction below can wrap a fixnum); `0 <= cap-irqs <= ceil-irqs <= 2048`. Rules: kind bit in `ceil-kinds`; `cap-class = ceil-class`; ops subset; `cap-off >= ceil-off`, `cap-off - ceil-off <= ceil-len`, `cap-len <= ceil-len - (cap-off - ceil-off)` (the nesting form of the private `derive-bounds-ok` of `os.dev_access`). For a DMA cap the window is its IOVA window: `off = iova-lo`, `len = iova-hi - iova-lo`.

### 4.8 What the Ceiling Guarantees, Per Tier

1. **Certified rows (all tiers)**: the auditor proves every capability row within some ceiling row of the same app and subsystem (Roots 17 to 20).
2. **Derivation (all tiers, no composed runtime code)**: `W4b..W4e` prove that each subsystem's derivation root keeps a child within the grantor's ceiling on the scalar projections Roots 17 to 20 model (Section 4.7 lists the fields outside them). Derivations are often cross-domain (Desktop sub-surface derivation always is), so the guarantee is relative to the grantor's ceiling; it holds on `T0`/`T1` with no composed code.
3. **Delegation to another domain (`T2`, `T3`)**: the recipient's ceiling must contain an explicit envelope row (for the PHOTO-PICK requester, FS row `space 2, kinds 4, ops 1, types 32, sinks 16, meta 0, max-cls 1` with required flags `3`). `os-wc-check-delegation` checks the minted child against the recipient envelope at mint time, alongside the unchanged derivation root. Envelopes exist only for consent kind `1` (PHOTO-PICK); camera (`2`) and microphone (`4`) consents mint Desktop media caps, never FS objects.
4. **Delegation on `T0`/`T1`**: bounded by the grantor's ceiling through attenuation (`A7`, `N8`, `H7`); the auditor emits one `[INFO] WOS_DELEGATION_BOUND_BY_GRANTOR` line per grantor-recipient pair.

### 4.9 Typed Adapters (Not Extracted; Opt-In)

- **`os-wc-check-transfer ((rcap acc/CapRecord) (r-slot-ep i64) (r-ctx acc/AccCtx) (ecap acc/CapRecord) (e-slot-ep i64) (e-ctx acc/AccCtx) (dom acc/DomainState) (obj acc/AccObject) (path i64)) -> bool`**: requires `(accobject-erased obj) = 0`, `(accctx-live-boot r-ctx) = (accctx-live-boot e-ctx)`, `(accctx-now-ms r-ctx) = (accctx-now-ms e-ctx)` (one operation timestamp `T`, passed to Root 2 as `now-ms`), `(fxand (caprecord-flags rcap) 1) = 0` and `(fxand (caprecord-flags ecap) 1) = 0` (no `ONESHOT` cap on either side), and the structural guards of `os-acc-check-egress` on `ecap` (`cap-kind 0`, no `SCOPED-OBJ` flag, `obj-id 0`, empty `req-tag` and `pinned-cid`); then calls Root 2 with the record fields, `scope-ok = (acc/os-acc-scope-ok rcap obj)`, and the provenance triple of `dom`. Root 2 does not model the `ONESHOT` burn that `os-acc-open-stream` applies to the read slot before it returns, so with a `ONESHOT` cap (in particular one cap passed as both `rcap` and `ecap`) the pre-read check and the post-read egress could disagree. `ONESHOT` caps are therefore refused here; they stay consumed only by their own wrappers (`os-acc-open-stream`, `os-acc-check-flow` with `os-acc-burn-oneshot`). For durable caps neither the read nor the provenance update changes any field Root 2 reads from `ecap`. Time still does: the verdict is a judgment at `T` only (with `e-lease 100`, Root 2 admits at `T = 100` and denies at `T = 101`, every other argument unchanged), so it never authorizes a later effect by itself; Section 4.11 states the commit rule.
- **`os-wc-check-delegation ((child acc/CapRecord) (ceil-space i64) (ceil-kinds i64) (ceil-ops i64) (ceil-types i64) (ceil-sinks i64) (ceil-meta i64) (ceil-max-cls i64) (req-flags i64)) -> bool`**: Root 17 over the child's fields and `(fxand (caprecord-flags child) req-flags) = req-flags`.
- **`os-wc-require ((ok bool) (what str)) -> (res/Result bool str)`**: maps `nil` to `ERR_RIGHTS` exactly like `os-acc-require`.

The adapters allocate only the `Result` of `os-wc-require`; no decision root allocates.

### 4.10 Extraction Contract

1. The proof driver runs `build/alien --expand-macros --file lib/os/whole_access.aln --lib-dir lib --out <tmp>/os_whole_access.expanded.aln`, then `build/alien-lean --file <expanded> --roots <rv-os-whole-access-roots> --module OsWholeSystemExtracted --import-prelude --out <tmp>/OsWholeSystemExtracted.lean`, and byte-compares with the checked-in file (0 drift). The expander inlines the imported kernel modules and `--roots` prunes to the named roots and their transitive callees (confirmed by scratch extraction during review).
2. `rv-os-whole-access-roots` names the 20 roots, module-qualified (`os.whole_access/os-wc-path-sink,...`).
3. Naming is frozen: definitions are `<module>_<symbol>` with `-` mapped to `_`, so composed roots are `os_whole_access_os_wc_flow_transfer_ok_typed` and copied callees are, for example, `os_access_os_acc_egress_allowed_core_typed` and `os_net_access_os_net_prov_ok_typed`.
4. There is no fallback. If expansion or `--roots` extraction fails, or produces a different naming, the gate fails closed.
5. Kernel functions not reachable from the 20 roots (for example `os-acc-hwm-recv`, `os-acc-fs-allowed-core`, `os-acc-derive-allowed-core`, `os-net-admin-allowed-core`, `os-ui-layer-allowed-core`, `os-ui-derive-sub-ok-core`, `os-dev-derive-allowed-core`) are not in `OsWholeSystemExtracted.lean`; theorems that need them are stated over the per-kernel extracted modules directly (Section 5.1).

### 4.11 Runtime Integration Status

Delivered at runtime by this design: only the opt-in **advisory** adapters of Section 4.9, for `T2`/`T3` callers that choose to pre-check cross-subsystem transfer or delegation policy. Because `os-fs-read` (`lib/os/fs_core.aln`) acquires the non-reentrant `SpaceCommitBarrier` internally (`lib/os/fs_store.aln`), callers MUST NOT hold `SpaceCommitBarrier` externally around `os-fs-read` -- doing so fails with `ERR_STATE: SpaceCommitBarrier busy for Space`. Accordingly, in v1 `os-wc-check-transfer` is strictly an **advisory pre-check** at timestamp `T` and releases no bytes on any path:

- Paths `2`, `4`, `5`: actual delivery and egress remain enforced by the AlienFS owner through `os-fs-trusted-sink-export` (`lib/os/fs_core.aln`), which checks object-specific flow authority (`os-acc-check-flow`) and updates provenance under its own single guard scope before handoff; the generic domain-level `os-fs-check-egress` (`lib/os/fs_store.aln`) is a separate domain-only egress check (not an object-specific release path). Making the adapter itself authoritative rather than advisory requires a future owner-internal read-and-egress hook inside `lib/os/fs_core.aln` that acquires the read guards (`os-fs-enter-delivery-shared`, `os-fs-enter-space-barrier-id`, `os-fs-enter-dom-prov-id`) once around check, read delivery, provenance update and egress check without re-entering `SpaceCommitBarrier`.
- Path `3` (`SINK-NET-EXTERNAL`): `os-fs-check-egress` refuses sink `16` by construction, so for path `3` the adapter's verdict is advisory only and releases nothing. Bytes leave only through the existing reservation-backed FS path of `lib/os/fs_core.aln` (`os-fs-broker-open-export`, then `os-fs-broker-deliver-chunk`, which rechecks `os-fs-broker-resv-live-p` at each chunk's `now-ms`, then `os-fs-broker-close-export`). The adapter creates and consumes no `NetBrokerReservation`, and NetBroker destination admission (Section 4.3) is not a substitute for that FS release check.

Not delivered at runtime (no runtime claim is made; each operation stays enforced only by its owner):

- FS read and export: `os-acc-open-stream`, `os-acc-check-flow`, `os-acc-burn-oneshot` (`lib/os/access.aln`), over the AlienFS store.
- Network dial and flow: `os-net-dial-allowed-core`, `os-net-flow-allowed-core` in the NetBroker (`lib/os/net_flow.aln`).
- Desktop render: `os-ui-caps-check` and `os-ui-commit-allowed-core` in the desktop service.
- Consent: `os-consent-complete` and `os-consent-ticket-publish` (`lib/os/consent.aln`).
- MMIO and DMA: the HW-HAL core (`lib/os/hal_core.aln`).
- Flash: `lib/os/hal_flash.aln` (v1 refuses all mutation).
- Keystore: `lib/os/keystore.aln`.
- Boot policy: the boot control path over `os-ba-release-admit-core`, `os-ba-update-admit-core`, `os-ba-rotate-ok`, `os-ba-floor-next`.

Integrating Roots 3, 5, 6, 12 to 15 into those owners is a later opt-in track outside the protected embedded closures; it must name, per operation, the state owner, the authoritative input source, the check and commit point, and the revoke and drain behavior before claiming runtime coverage.

---

## 5. Lean 4 Verification Suite

### 5.1 `OsWholeSystemExtracted.lean` and Naming in This Section

- Generated, `import AlienPrelude` only, `namespace OsWholeSystemExtracted`.
- `WC.f` abbreviates `OsWholeSystemExtracted.os_whole_access_os_wc_f_typed`. `ACC.g`, `NET.g`, `UI.g`, `BA.g` abbreviate the in-file copies `os_access_os_acc_g_typed`, `os_net_access_os_net_g_typed`, `os_ui_access_os_ui_g_typed`, `os_boot_access_os_ba_g_typed`. HW-HAL names do not share one prefix, so the three `DEV` abbreviations are pinned individually: `DEV.lifecycle_ok` is `os_dev_access_os_dev_lifecycle_ok_typed`, `DEV.dma_map_allowed_core` is `os_dev_access_os_dev_dma_map_allowed_core_typed`, and `DEV.flash_op_ok` is `os_dev_access_os_flash_op_ok_typed` (the names `OsDevAccessExtracted.lean` uses for `os-dev-lifecycle-ok`, `os-dev-dma-map-allowed-core`, `os-flash-op-ok`). Functions absent from the composed file are written with their per-kernel names: `OsAccessExtracted.os_acc_g_typed`, `OsNetAccessExtracted.os_net_access_os_net_g_typed`, `OsUiAccessExtracted.os_ui_access_os_ui_g_typed`, `OsDevAccessExtracted.os_dev_access_os_dev_g_typed`. The Lean source always uses full names.
- Every theorem carries `inFix61` on every `Int` parameter, where `OsWholeSystemSafety.inFix61` is defined with the literal bounds of `OsNetAccessSafety.inFix61` and pinned in the obligations file. `sink(path)` denotes `WC.path_sink path`; `post(...)` denotes `(unpackHwm p, unpackFhwm p, unpackSinks p)` for `p = ACC.hwm_next cur_hwm cur_fhwm cur_sinks conf_cls obj_foreign (aFxAndInt obj_sinks r_sinks) caller_dom obj_owner`.

### 5.2 `OsWholeSystemSafety.lean`: Universal Theorems `W1..W6`

- **Header**: `Init`-only; imports `AlienPrelude`, `OsWholeSystemExtracted`, the five per-kernel `*Extracted` modules, and `OsAccessSafety`, `OsNetAccessSafety`, `OsNetAccessBridge`, `OsUiAccessSafety`, `OsDevAccessSafety`, `OsBootAccessSafety`; `namespace OsWholeSystemSafety` (so its `W*` names never collide with `OsAccessSafety.W1_positive_read` and siblings).
- **Supporting lemmas** (proved, audited, not counted as `W*`):
  - `wc_unpack_eq`: for `0 <= p < 16384`, `aFxAndInt p 15 = unpackHwm p`, `aFxAndInt (aFxShrInt p 4) 15 = unpackFhwm p`, `aFxShrInt p 8 = unpackSinks p`.
  - `mask_subset_trans`: for masks in `0..2^52-1`, `aFxAndInt c p = c` and `aFxAndInt p k = p` imply `aFxAndInt c k = c` (core `Nat` `&&&` on the `toNat` images, matching `aFxAndInt` in `AlienPrelude.lean`).
  - `mask_subset_of_and`: `aFxAndInt (aFxAndInt a b) s = s` implies `aFxAndInt a s = s` and `aFxAndInt b s = s`.

Hypotheses used below: `App(d)` is `os-ba-valid-id-p d` and `d not in {1, 2, 14, 16}`; `NoPriv(h)` is `0 <= h <= 262143` and `aFxAndInt h 192544 = 0`.

#### W1: Data-Flow Confinement

- **`W1a_sensitive_render_only`**: `conf_cls = 3` and `path in {2, 3, 4, 5}` imply `WC.flow_transfer_ok path ... = false`. Proof: post `hwm >= 3` (`A15c`); `A14` confines to sinks `<= 2`.
- **`W1b_private_never_off_device`**: (i) `conf_cls = 2` and `path in {3, 4}` imply `false`; (ii) `conf_cls = 2`, (`caller_dom != obj_owner` or `obj_foreign = 1`) and `path in {2, 5}` imply `false`. Proof: post `hwm >= 2` bans `16` and `32`; in (ii) post `fhwm >= 2` (`A15c`) confines to `{1, 2}`.
- **`W1c_sink_mask_monotone`**: `WC.flow_transfer_ok ... = true` with `s = sink(path)` implies `s in {4, 8, 16, 32}`, `aFxAndInt obj_sinks s = s`, `aFxAndInt r_sinks s = s`, `aFxAndInt cur_sinks s = s`, `aFxAndInt e_sinks s = s`, `conf_cls <= 3`, and `OsAccessExtracted.os_acc_entry_visible_core_typed` holds for `R` with `req_ops_mask = 1`; if `s in {16, 32}` then `max(cur_hwm, conf_cls) <= 1` and post `fhwm <= 1`; if `s in {4, 8}` then `max(cur_hwm, conf_cls) <= 2` and post `fhwm <= 1`.
- **`W1d_render_respects_sinks`**: `WC.render_ok ... = true` implies the read authorization of `W1c`, `aFxAndInt obj_sinks 2 = 2`, `aFxAndInt r_sinks 2 = 2`, `aFxAndInt cur_sinks 2 = 2`, `aFxAndInt s_sinks 2 = 2`, `conf_cls <= 3`, and `UI.commit_allowed_core` on the post-read triple. An object, read cap, or provenance without `SINK-UI-RENDER` cannot reach the compositor through Root 3.
- **`W1e_ipc_loopback_no_laundering`**: let sender `a` satisfy `WC.flow_transfer_ok path ... = true` with `path in {2, 5}` and `conf_cls = 2`, let `(nh, nf, ns) = post(...)`, and let receiver `b != a` with a valid receive triple obtain `q = OsAccessExtracted.os_acc_hwm_recv_typed rh rf rs nh nf ns a b` with `0 <= q < 16384`. Then for every lifecycle tuple, every `cap_sinks` and every `req_sink in {4, 8, 16, 32}`, `OsAccessExtracted.os_acc_egress_allowed_core_typed ... (unpackHwm q) (unpackFhwm q) (unpackSinks q) req_sink ... = false`; and every later `os_acc_hwm_next_typed` or `os_acc_hwm_recv_typed` of `b` whose result is `>= 0` keeps `fhwm >= 2` (`A15a`, `A15b`). This is conditional on the receiver merge being applied atomically within the receiver's incarnation (Section 1.4 item 3).
- **`W1f_consent_export_bound`**: `WC.consent_export_ok ... = true` implies `conf_cls <= 1`, `fs_cap_kind = 2`, `aFxAndInt cap_flags 3 = 3`, `cid_pinned = 1`, `cap_obj_id = target_obj_id`, `cap_pol_ep = obj_pol_ep`, `req_scheme = 1`, `max_redirects = 0`, `obj_size <= max_req_bytes`, `tk_state = 1`, `tk_boot = live_ui_boot`, `(tk_req_dom, tk_req_gen) = (caller_dom, caller_gen)`, `tk_owner_dom = cap_grantor`, `tk_child_ref = cap_slot_id`, `oc_minted_slot = cap_slot_id`, and `(oc_space, oc_obj_id) = (target_space, target_obj_id)` (`A3`, `A12`, `A13`, `N11`). The export concerns exactly the object named by the supplied outcome fields and pinned in the scoped cap, for the requester incarnation the supplied ticket fields name. This is a statement about Root 5's arguments: that they were read from one retained ticket and outcome entry is the adapter obligation of Section 4.3. Single use is the `ONESHOT` burn of the wrapper, not part of this theorem.
- **`W1g_mint_export_roles`**: `WC.consent_mint_ok caller owner req 1 ... obj_id ... = true` implies `caller = owner`, `owner != req`, `obj_id >= 1`, `bound_match = 1`, `eligible = 1`, `confirm_ms <= now_ms <= deadline_ms` and `now_ms <= confirm_ms + owner_limit_ms` (`U9_completion_bound`); and if additionally `WC.consent_export_ok` holds with `tk_req_dom = req` and `tk_owner_dom = owner`, then the export caller is `req`, its cap grantor is `owner`, and the two differ.

#### W2: Compromised-Domain Privilege Containment

- **`W2a_gate_denies_privileged`**: `App(caller_dom)` implies `WC.held_gate_p op caller_dom held = false` for `op in {1, 2, 3, 5}` and every `held`; `NoPriv(held)` implies `false` for `op in {2, 3, 6, 7, 8}` and every caller; `aFxAndInt held 4 = 0` implies `false` for `op = 9`; `aFxAndInt held 8 = 0` implies `false` for `op = 4`.
- **`W2b_boot_and_keystore_contained`**: `App(caller_dom)` implies `WC.policy_update_ok held caller_dom ... = false` and `WC.ks_priv_ok held ... caller_dom ... = false` for all other arguments. Separately, `thr > n_valid` implies `BA.update_admit_core ... = false` (`B1_release_admission`, `B2_update_newer_and_schema`); `caller_dom not in {1, 2}` and `req_op in {8, 16}` imply `BA.ks_use_ok ... = false`, and `caller_dom != 1` with `req_op = 32` implies `false` (`B18_keystore_gate`).
- **`W2c_device_contained`**: `NoPriv(held)` implies `WC.dma_map_ok held ... = false` and `WC.flash_write_ok held ... = false`. Separately, for every `held`: a presented cap with `cap_owner != caller_dom` makes `DEV.dma_map_allowed_core` and `WC.flash_write_ok` false (`H1_dev_lifecycle_deny`); `cap_kind != 3` makes `DEV.dma_map_allowed_core` false; `read_only = 1`, `cap_dev_id != part_dev_id`, or `part_dom != caller_dom` makes `WC.flash_write_ok` false.
- **`W2d_foreign_space_contained`**: over `OsAccessExtracted`, for the presented cap's fields: `conf_cls = 3` and `caller_dom != obj_owner`, or `conf_cls = 2`, `caller_dom != obj_owner` and not (`aFxAndInt cap_flags 2 = 2` and `cap_grantor = obj_owner` and `cap_pol_ep = obj_pol_ep`), make `os_acc_entry_visible_core_typed`, `os_acc_fs_allowed_core_typed` and `os_acc_flow_allowed_core_typed` false for every other argument (`A2`, `A13`); `cap_space != target_space` makes all three false (`A1`).
- **`W2e_net_admin_and_secure_layer_contained`**: `caller_dom not in {1, 2}` implies `OsNetAccessExtracted.os_net_access_os_net_admin_allowed_core_typed ... = false` (`N15`); `holder in {3, 4}` and `kind in {4, 5}` imply `OsUiAccessExtracted.os_ui_access_os_ui_layer_allowed_core_typed kind layer holder q = false` (`U1`); `caller_dom != 14` implies `WC.held_gate_p 5 caller_dom held = false`. The holder value is the `uidomrow-holder` of the canonical or declared AOSD1 row (Section 6.2).

Roots 2 and 3 take no `held` argument, so `W1a..W1d` hold for every domain regardless of its held authority; no separate theorem restates this.

#### W3: Revocation Coherence at the Commit Point

Every W3 theorem is about one Root 6 call, that is, one participant tuple (Section 4.5). Let `S` be a snapshot (the 20 participant snapshot fields plus `launch_boot`, `launch_gen`) and `L` a live vector (the 14 counters of Root 7). `coh(S, L)` abbreviates `WC.coherent_p subs caller_dom L.gen L.boot launch_boot launch_gen ...` with each subsystem's live fields taken from `L`.

- **`W3a_shared_identity`**: `coh(S, L) = true` implies `launch_boot = L.boot` and `launch_gen = L.gen`; for every bit in `subs`, the participant's `(boot, owner, gen) = (L.x_boot, caller_dom, L.gen)` and both epochs equal their live values; for every bit not in `subs`, its five snapshot fields are `0` and its live fields are valid ids.
- **`W3b_stale_stamp_denied`**: `L.boot != launch_boot`, or `L.gen != launch_gen`, or a participant whose snapshot boot differs from its subsystem's live boot, implies `coh(S, L) = false` for every other field.
- **`W3c_no_resurrection`**: `WC.epoch_step_ok L L' = true`, every participant snapshot counter `<=` its `L` counterpart, `launch_boot <= L.boot`, `launch_gen <= L.gen`, and `coh(S, L') = true` imply `coh(S, L) = true`. The premise is satisfiable for every `subs` (witness: `L = L'`, Appendix C items 12 and 14).
- **`W3d_recheck_after_revocation_fails`**: `coh(S, L) = true` and `WC.epoch_revokes_p subs L L' = true` imply `coh(S, L') = false`. A check that passed before a revoking step fails when re-evaluated at commit after it.
- **`W3e_step_preorder`**: `WC.epoch_step_ok L L` holds for every valid `L`; `epoch_step_ok L L'` and `epoch_step_ok L' L''` imply `epoch_step_ok L L''`.
- **`W3f_respawn_denies_old_stamp`**: `WC.launch_record_ok ... live_boot prev_gen new_gen = true`, `launch_gen <= prev_gen` and `L.gen = new_gen` imply `coh(S, L) = false`.
- **`W3g_reboot_revokes`**: if all 28 values are valid ids, `L'.boot > L.boot`, and each subsystem either advances its boot (`L'.x_boot > L.x_boot`, any new epochs) or keeps it (`L'.x_boot = L.x_boot`) with both epochs monotone, then `WC.epoch_step_ok L L' = true` whatever the new `gen` (counter resets are legal in advancing subsystems), and `WC.epoch_revokes_p subs L L' = true` for every `subs in 0..15` (Appendix C items 15 and 15b; a constant sentinel subsystem is the second case).

#### W4: Manifest Ceilings

`W4b..W4f` are stated over the scalar projections of Roots 17 to 20 only (Section 4.7 lists the unmodeled fields).

- **`W4a_within_exact`**: each of `WC.fs_within_p`, `WC.net_within_p`, `WC.ui_within_p`, `WC.dev_within_p` is `true` if and only if its range conditions and its subset, bound, equality and nesting conjuncts (Section 4.7) all hold.
- **`W4b_fs_derive_preserves_ceiling`**: `WC.fs_within_p p_kind p_space ... C = true` and `OsAccessExtracted.os_acc_derive_allowed_core_typed ... = true` imply `WC.fs_within_p c_kind c_space ... C = true` (`A7`: same Space, `c_kind >= p_kind`, mask subsets, `c_max_cls <= p_max_cls`; `mask_subset_trans`).
- **`W4c_net_derive_preserves_ceiling`**: same over `OsNetAccessExtracted.os_net_access_os_net_derive_allowed_core_typed` (`N8`), with the child's `tls` and `flow` instantiated to the parent's (the derive wrapper copies both verbatim; the root validates `c_schemes` against `p_tls`).
- **`W4d_ui_derive_preserves_ceiling`**: over `OsUiAccessExtracted.os_ui_access_os_ui_derive_sub_ok_core_typed` (`U13`): if the parent `SURFACE` cap (`p_rights`) and the parent input mask `p_in_mask` (as an `INPUT` row) are within `C`, then the child `SURFACE` cap (`c_rights`) and, when `c_in_mask > 0`, the paired child `INPUT` cap (`c_in_mask`, minted atomically by `os-ui-caps-derive-sub`) are within `C`.
- **`W4e_dev_derive_preserves_ceiling`**: over `OsDevAccessExtracted.os_dev_access_os_dev_derive_allowed_core_typed` (`H7`: equal kind, ops subset, nested window, `c_irqs <= p_irqs`), with the child's device class instantiated to the parent's.
- **`W4f_chain_preserves_ceiling`**: per subsystem, for a list `m0 :: m1 :: ... :: mk` in which each adjacent pair satisfies the derivation root for some lifecycle and auxiliary arguments (stated existentially per step), `within(m0, C)` implies `within(mk, C)` (list induction). Depth is bounded by the kernels (`8` for AlienFS and AlienNet, `7` parent depth for HW-HAL, `2` for Desktop).

#### W5: Composition Soundness and Scalar Equivalence

- **`W5a_composed_implies_constituents`** (on the admitting branch of each root): `WC.flow_transfer_ok = true` implies `ACC.entry_visible_core` (READ), `ACC.egress_allowed_core` on the post-read triple, and, at sinks `8` and `16`, `NET.prov_ok`; `WC.render_ok` implies `ACC.entry_visible_core` and `UI.commit_allowed_core` on the post-read triple; `WC.consent_mint_ok` implies `UI.consent_complete_ok_core = 1`; `WC.consent_export_ok` implies `ACC.flow_allowed_core` at sink `16` and `NET.flow_pair_ok`; `WC.coherent_p` implies the lifecycle root of each subsystem whose bit is in `subs`; `WC.policy_update_ok` implies `BA.update_admit_core`; `WC.ks_priv_ok` implies `BA.ks_use_ok`; `WC.dma_map_ok` implies `DEV.dma_map_allowed_core`; `WC.flash_write_ok` implies `DEV.lifecycle_ok` and `DEV.flash_op_ok`; `WC.launch_record_ok` implies `BA.launch_ok`.
- **`W5b_transfer_scalar_equiv`**: for every argument, `WC.flow_transfer_ok path ... = (2 <= path <= 5 && 0 <= conf_cls <= 3 && 0 <= r_sinks <= 63 && 0 <= obj_sinks <= 63 && ACC.entry_visible_core ... 1 ... && 0 <= p < 16384 && ACC.egress_allowed_core ... post(...) sink(path) ...)`. The AlienNet conjunct is implied (`N17` at sinks `8` and `16`). This is equivalence with the scalar read-then-egress sequence of the AlienFS kernel, not a statement about the runtime wrappers.
- **`W5c_bridges`**: for every `_typed` definition of `OsWholeSystemExtracted` whose prefix is one of the five kernel modules, one `rfl` (by unfolding) lemma equating it with its namesake in the per-kernel module (for example `OsWholeSystemExtracted.os_access_os_acc_egress_allowed_core_typed = OsAccessExtracted.os_acc_egress_allowed_core_typed` and `OsWholeSystemExtracted.os_net_access_os_net_prov_ok_typed = OsNetAccessExtracted.os_net_access_os_net_prov_ok_typed`). Non-`_typed` definitions (boxed `AVal` entry points, struct and accessor definitions, the `ResultOption`/`ResultResult` inductives the expander emits) are on a frozen allowlist and carry no bridge. The gate fails if a copied `_typed` definition has no namesake and no bridge, or if an allowlisted name changes.

#### W6: Deny-by-Default and Non-Vacuity

- **`W6a_deny_by_default`**: `path not in 2..5`, `conf_cls not in 0..3`, `r_sinks` or `obj_sinks` outside `0..63`, or a merge result outside `0..16383`, implies `WC.flow_transfer_ok = false`; the same class, sink and merge conditions imply `WC.render_ok = false`; `tk_state not in 0..2` or any invalid consent id implies `WC.consent_export_ok = false`; `op not in 1..9`, an invalid `caller_dom`, or `held not in 0..262143` implies `WC.held_gate_p = false`; `subs not in 0..15`, or a clear `subs` bit with a non-zero snapshot field or an invalid live field, implies `WC.coherent_p = false`; any of the 28 counters invalid implies `WC.epoch_step_ok = false`; `subs not in 0..15` implies `WC.epoch_revokes_p = false`; any out-of-range ceiling or cap field (including `cap_redir < 0`) implies the corresponding `within` root is `false`; `WC.path_sink` and `WC.kind_bit` return `0` outside their ladders.
- **`W6b_positive_witnesses`** (each by `decide` over literals; vectors in Appendix C): transfer `NET` of a class-1 photo (item 1); transfer `CLIPBOARD` and `LOOPBACK` of an owned class-2 object (items 3, 4); render of an owned class-3 object (item 7); consent mint (item 9); consent export of photo `7` (item 10); coherence with `subs = 7` (item 12); epoch reflexive step, full and partial reboot steps, and FS-epoch revocation (items 14, 15, 15b, 17); gate `NET-DIAL` and `UI-SECURE-LAYER` (item 18); FS, UI, Dev and Net `within` (items 19 to 22); launch record (item 23).
- **`W6c_paired_negative_witnesses`**: exactly the one-field mutations listed here and in Appendix C, each flipping its positive (the claim is this list, not every rejection condition): AI path on sinks `27`; foreign-origin bit on the class-2 clipboard object; path `1` on Root 2; a stale egress-cap slot epoch and, separately, a stale read-cap slot epoch on the transfer; object sinks `1`, current sinks `1`, and read-cap sinks `1` on the render; consent export with outcome-only `oc_obj_id = 8`, with `tk_state = 0`, with `tk_owner_dom = 5`, with `tk_child_ref = 10`, with a stale `tk_req_gen = 2`, with `oc_space = 3`, with `oc_minted_slot = 10`, with `obj_pol_ep = 2`; launch record with `signer_ok = 0` and with `new_gen = prev_gen`; coherence with `live_boot` advanced, with a non-zero snapshot field on a clear bit, with the FS live epoch advanced, with the FS live slot epoch advanced, with the NET live epoch advanced, with the UI live slot epoch advanced, with `launch_gen` stale; a same-boot step with `gen` decreasing; a boot step in which NET resets its epoch without advancing its boot; gate `DEV-DMA` and `BOOT-POLICY` for `dom 5`, `UI-SECURE-LAYER` for `dom 3`; FS ceiling with `ops` widened, with a kind-only mismatch, with another Space; UI ceiling with `DERIVE-SUB` added and with `MIC`; Dev window shifted out; Net zone widened; Net `cap_redir = -1` against ceilings with `redir` `0` and `-1`; Net cap kind `2`.
- **`W6d_boxed_agreement_on_witnesses`**: for every Appendix C witness, the boxed entry point applied to `AVal.int` literals equals exactly the boxed form of the `_typed` result (`decide`): `aBool b` for the 18 `bool` roots and `AVal.int n` for `os-wc-path-sink` and `os-wc-kind-bit` (`aTruth` is not used, because it is true for `AVal.int 0` and for `AVal.err`). Separately, `aIsErr (os_whole_access_os_wc_path_sink (AVal.sym "x")) = true` (non-integer input) and `aIsErr (os_whole_access_os_wc_path_sink (AVal.int 1152921504606846976)) = true` (out-of-fixnum input; `aIn61` in `AlienPrelude.lean` bounds `2^60`), and the same two for `os_whole_access_os_wc_kind_bit`.

### 5.3 `OsWholeSystemObligations.lean`

- **Header**: `Init`-only; imports exactly the Section 5.2 allowlist plus `OsWholeSystemSafety`; `namespace OsWholeSystemObligations`.

Independent restatements of every `W1a..W6d` statement and of `Obl_inFix61_pin`, each proved only by the corresponding `OsWholeSystemSafety` theorem, following `OsUiAccessObligations.lean`. Weakening, renaming or deleting a theorem fails Lean. `rv-required-theorems` lists every `W*` and `Obl_*` name.

### 5.4 `AlienOsWholeSystemCert.lean`: Generated Certificate

- **Generator**: `tools/os_whole_audit.aln --canonical --emit-lean bench/verify/os/AlienOsWholeSystemCert.lean`. Byte-exact freshness is checked by the gate.
- **Header**: `Init`-only; imports `AlienPrelude`, `OsWholeSystemExtracted`, `OsWholeSystemSafety`, and the five per-kernel `*Extracted` modules; `namespace AlienOsWholeSystemCert` with one sub-namespace per canonical tier (`T1`, `T1Enc`, `T2`, `T3Wasm`, `T3Hw`). A header comment states the mode (`canonical`: repository tables, not release-authenticated) and that launch theorems certify consistency of declared admission inputs, not signature validity.
- **Emitted data**: `structure WosAppRec` (`dom_id`, `name`, `trust_class`, `untrusted`, `holder`, `held`, `tier_code`), `structure WosUiRow` (`dom_id`, `consent_mask`, `owner_mask`, `media_mask`, `cam_sinks`, `mic_sinks`, `sub_mode`; the `UiDomRow` fields of each Desktop app), capability rows (each with its stable `id`) and ceiling rows per app and subsystem, trusted-principal rows, launch rows, `aosw1_digest : String`, and `aosp1_digest`, `aosn1_digest`, `aosd1_digest`, `aosh1_digest : Option String` (`none` when the tier has no such table in the repository; Lean never evaluates SHA-256; the gate recomputes every digest).
- **Proof style**: concrete theorems by `decide` over `_typed` functions at literal arguments; table-universal theorems by `List.Mem` case splits, as `AlienOsAccessCert.lean` does.
- **Mandatory theorems**:
  - **AlienFiles** (`dom 3`, name `files`, `T3Wasm`): `wos_files_system_view_never_leaves` (its Space-1 VIEW cap has sinks `3`; for every argument with `r_sinks = 3`, `WC.flow_transfer_ok` is false on paths `2..5`, an instance of `W1c`); `wos_files_picker_mint` (a conjunction: the table fact that the emitted `WosUiRow` of `dom 3` has `aFxAndInt owner_mask 1 = 1`, by `List.Mem` over the emitted rows; and the witness fact that `WC.consent_mint_ok` with `caller = owner = 3`, `req = 6`, kind `1`, object `7` and the other Appendix C item 9 literals is true. The second part is labeled a witness: Root 4 takes no `owner-mask` argument).
  - **AlienPic** (`dom 6`): `wos_alienpic_upload_bound_photo_only` (a scalar witness theorem, emitted under `T2` because `os-net-demo-policy-t2h` carries AlienPic's FLOW grant; `T2` has no Desktop consent ledger, so this is not a reachable consented flow on that tier. Its Net pairing arguments `req-scheme 1`, `max-req-bytes 16777216`, `flow-method 1`, `max-redirects 0` are read from the emitted `dom 6` FLOW grant row and stated as equalities with that row's fields; the FS prefix and the consent binding are the Appendix C item 10 literals. `WC.consent_export_ok` is true for item 10 and false for items 11a and 11e); `wos_alienpic_photos_never_to_ai` (for every argument with `aFxAndInt obj_sinks 32 = 0` or `aFxAndInt r_sinks 32 = 0`, path `4` is false); `wos_alienpic_contained` (its computed `held` satisfies `NoPriv`, so `WC.dma_map_ok`, `WC.flash_write_ok`, `WC.policy_update_ok`, `WC.ks_priv_ok` are false and gate classes `1, 2, 3, 5, 6, 7, 8` are false; class `9` is legitimately true because its PHOTO-PICK envelope admits an OBJECT cap).
  - **AlienBrowser** (`dom 5`, `T3Wasm`): `wos_browser_contained` (`held = 2504`: `NoPriv`, no OBJECT bit; gate classes `1, 2, 3, 5, 6, 7, 8, 9` false, class `4` true); `wos_browser_no_boot_fs_grant` (no FS boot row for `dom 5` in the emitted table; this is boot-table absence, not proof that it can never receive an FS cap by delegation).
  - **MicFixture**: certified from the checked-in fixture `tests/fixtures/os_whole/mic_fixture.aosw1` in consistency mode, not from the canonical tables (its row `dom 64, holder 3, consent-mask 4, media-mask 6, mic-sinks 3` exists only in the Desktop test harness `examples/alien_os/desktop/apps/test_desktop_apps.aln`, and `dom 64` lies outside the `3..63` range `row-ok-p` accepts; it is the first installed-app id `BA-DOM-APP-BASE`). The gate emits `AlienOsWholeSystemCert_mic_fixture.lean` into its temporary directory and compiles it. The fixture declares the row's `UiDomRow` fields in its `ui-row` entry (Section 6.2), so `mic_sinks = 3` is an emitted field. Theorem `wos_micfixture_audio_stays_local`: for every argument with `r_sinks` or `obj_sinks` a subset of the emitted `mic_sinks` (the theorem reads the field from the emitted `WosUiRow`, it does not restate `3`), Root 2 is false on paths `2..5`; Root 3 is true on the paired witness. That recorded microphone data carries sinks within `mic-sinks` is the Desktop kernel's mint bound (`os-ui-caps-mint-surface` bounds a MIC cap's sinks by `uidomrow-mic-sinks`) and is a hypothesis of this theorem, not a consequence of it.
  - **SecInspector** (`dom 11`, `sec-inspector`, `T3Wasm`): `wos_inspector_no_network_no_devices` (`held = 448`; gate classes `4, 6, 7, 8` false).
  - **Counter** (`dom 9`, the `T1` UDP principal): `wos_counter_t1_within_manifest` (its `os-net-demo-policy-t1` grant satisfies `WC.net_within_p` against its ceiling); `wos_counter_no_ui_no_devices` (no `UI-*` or `DEV-*` bit in `held = 8`).
  - **Global, per tier**: `wos_aosw1_digest_pinned`, `wos_profile_digests_pinned`, `wos_all_launch_rows_consistent` (`os_boot_access_os_ba_launch_ok_typed` true on every emitted launch row), `wos_all_caps_within_ceilings`, `wos_no_app_holds_priv_authority` (every row outside the trusted set has `aFxAndInt held 192544 = 0`; HW-HAL registry domains are checked for `aFxAndInt held (32 + 131072) = 0` only).
- **Audit**: one `#print axioms` line per theorem, every reported set within `propext`, `Classical.choice`, `Quot.sound` (`rv-allowed-axiom-p`).

### 5.5 Verifier Registration and Audit Discipline

- `bench/verify/run_verify.aln` gains, after the `OsNetAccessBridge` entry of `rv-crypto-modules`:
  - `(vec "OsWholeSystemExtracted" 'extracted "bench/verify/os/OsWholeSystemExtracted.lean" "lib/os/whole_access.aln" (rv-os-whole-access-roots))`
  - `(vec "OsWholeSystemSafety" 'proof "bench/verify/os/OsWholeSystemSafety.lean" nil nil)`
  - `(vec "OsWholeSystemObligations" 'proof "bench/verify/os/OsWholeSystemObligations.lean" nil nil)`
  - `(vec "AlienOsWholeSystemCert" 'proof "bench/verify/os/AlienOsWholeSystemCert.lean" nil nil)`
  - plus `rv-os-whole-access-roots`, the `rv-alienfs-allowed-imports` rows (one row per module; the headers of Sections 5.1, 5.2, 5.3 and 5.4 are the complete allowlists, so `rv-check-module-imports` enforces all four files), the `rv-required-theorems` names, and the `rv-os-proof-family` branch (Section 2.3).
- Static gate: no `sorry`, `admit`, `axiom`, `opaque`, `native_decide`, `implemented_by`, `extern`, `unsafe`; `lean -DwarningAsError=true`; 100% `#print axioms` coverage of public theorems.
- Lean version: the drivers require the exact `4.36.0` version token with the check `exact-lean-4360-p` of `tests/run_os_ui_access_test.aln`, and build every module and its dependencies fresh under a controlled `LEAN_PATH` in a temporary directory.

---

## 6. Build-Time Zero-Lean Auditor: `tools/os_whole_audit.aln`

### 6.1 Command Line

- `build/alien-run --lib-dir lib tools/os_whole_audit.aln --canonical [--tier t1|t1-enc|t2|t3-wasm|t3-hw]`: audit the canonical tables of one tier (all five when `--tier` is omitted).
- `... --manifest PATH`: audit an `AOSW1` manifest in consistency mode.
- `... --app NAME`: restrict output and emission to one app. Global validation (Section 6.3 items 1 to 3, and identity and digest checks over all apps) always runs on the complete manifest first; `--app` only filters what is printed and emitted.
- `... --emit-lean PATH`: write the certificate, or with `--app` a per-app certificate `AlienOsWholeSystemCert_<app>.lean` (with `-` in the app name mapped to `_`) with the same structure.
- `... --check PATH`: regenerate in memory and byte-compare with `PATH` (`ERR_WOS_CERT` on mismatch).
- `... --snapshot PATH`: additionally evaluate an `AOSWS1` snapshot file (Section 6.3 item 9).
- Exit status: `0` all checks pass; `1` at least one violation; `2` usage or I/O error. Output is one line per finding, sorted by `(dom_id, check, row)`: `[FAIL] ERR_WOS_<CODE> app=<name> dom=<id> row=<n> <detail>`, then `[PASS] ...` summaries. The tool never invokes Lean.

### 6.2 Inputs, Provenance and the `AOSW1` Manifest

**Tier encoding**: Boot tier codes everywhere (`0 T0`, `1 T1`, `2 T1-Enc`, `3 T1-TLS` deferred, `4 T2`, `5 T3-Wasm`, `6 T3-HW`). The auditor maps them to the AlienNet profile code the Boot design requires (`T0 -> 0`, `T1 -> 1`, `T1-Enc -> 1`, `T2 -> 3`, `T3-Wasm -> 4`, `T3-HW -> 5`; `PROFILE-*` of `lib/os/net_profiles.aln`) and to the Desktop platform tier (`T3-Wasm -> 0`, `T3-HW -> 1`; `uiplatform-tier`). Desktop rows on any other tier are `ERR_WOS_ARG`.

**Canonical mode** (repository tables; not release-authenticated): every row derives from the landed profile tables in the repository. The auditor reads no signed release manifest and compares against no independently authenticated release digest; the Boot design's requirement that a loader bind blobs to a signed release (`docs/designs/os/alien-os-boot-pkg-keystore-design.md`, Section 6.4 "Policy-Digest Binding") is not evidence that this auditor did so, and the certificate claims nothing about any release. The auditor first runs the landed validators (`os-prof-validate-profile`, `os-net-policy-validate`, `os-ui-prof-validate`, and `os-dev-prof-validate` with the complete trust map below), then computes the blob digests with the landed encoders (`os-cert-aosp1-bytes`, `os-net-policy-encode`, `os-ui-aosd1-bytes`, `os-dev-cert-aosh1-bytes`), pins them in the certificate, and calls `os-net-policy-validate-with-aosp1` with the AOSP1 digest it computed for the same tier (the canonical AlienNet policies embed exactly those digests). That call is a consistency join between two repository tables, not authentication. A table absent for a tier is recorded as absent (`none`), never as an all-zero digest: the Boot design rejects an all-zero `AOSH1` outside `T0`/`T1`, so the certificate makes no statement about what a `T2` or `T3-Wasm` release would carry. Per tier:

- `t1`: FS `os-prof-alienpic-spaces-t1` + `os-prof-alienpic-grants`; Net `os-net-demo-policy-t1`; no Desktop rows; no device grants.
- `t1-enc`: FS as `t1`; Dev `os-dev-prof-demo-t1enc` (broker grants only, no device grants); no Net or Desktop rows.
- `t2`: FS `os-prof-alienpic-spaces-t3` + grants; Net `os-net-demo-policy-t2h`; no Desktop rows.
- `t3-wasm`: FS as `t2`; Net `os-net-demo-policy-t3w`; Desktop `os-ui-prof-demo-params`, `os-ui-prof-demo-rows`, `os-ui-prof-demo-ceils`, `os-ui-prof-demo-platform`; no device grants.
- `t3-hw`: FS as `t2`; Dev `os-dev-prof-demo-t3hw`; no canonical Net or Desktop policy exists for this tier in the repository, so none is emitted.

**HW-HAL trust map** (normative): `os-dev-prof-validate` is called with `aosp1-present = t` and a map with one entry for every domain any row of the `HalProfile` names (V2 requires it). The value is the `devgrantspec-untrusted` value of that domain's device grants when it has any, and otherwise the `untrusted` value of its AOSP1 DomainState row (`nil` for the system and FS-registered domains). For the two canonical profiles this yields exactly the maps the landed HW-HAL tests pass (`aosp1-t3` and `aosp1-t1` of `tests/os/run_os_dev_access_test.aln`): `t3-hw` `{2, 3, 5, 6, 14, 33, 34, 35, 36 -> nil; 40, 41 -> t}`, `t1-enc` `{2, 6 -> nil}`. The audit test checks both literal maps. A map built only from the FS grant domains is rejected by V2 and is never used.

Ceiling rows and launch rows come from `lib/os/whole_ceilings.aln` (functions `os-whole-ceil-fs`, `os-whole-ceil-net`, `os-whole-ceil-dev`, `os-whole-ceil-ks`, `os-whole-launch-rows`, each taking the tier code). These rows are an independently authored, reviewed policy declaration, never computed from the capability rows; equality with today's least-privilege grants is expected and is not reflexive, because every widening is caught (fixtures of Section 7 item 7, and `W6c`). UI ceilings are derived from the canonical `UiDomRow` policy fields by the formula below, independently of which caps were actually minted. The formula reproduces the mint allowlist of `os-ui-caps-mint-allowed-p` (`lib/os/ui_caps.aln`); the auditor does not import `os.ui_caps` and never calls it, and the audit test checks the formula against that function on every canonical row. Launch rows record admission inputs (`digest-ok`, `cid-ok`, `signer-ok`, ...) as declared constants; no verification of a signature is implied.

**Consistency mode** (`--manifest`): every row comes from the manifest. The output and any emitted certificate are labeled a consistency report: they show that the manifest's rows are mutually consistent under the composed roots, not that any signer authorized them.

**Canonical mapping** (normative):

- `name` is always `os-prof-dom-name` for registered ids (so `dom 3` is `files`; the Desktop `app-id` `alien-files` is recorded as an alias, never compared). HW-HAL ids `33..46` not refused by `os-dev-prof-dom-refused-p` are accepted with their registry names; ids `64..1048575` (`BA-DOM-APP-BASE..BA-DOM-APP-MAX`) are accepted with a name passing `os-ui-prof-name-valid-p`.
- FS caps: the `CapRecord`s `os-prof-mint-boot-caps` mints for the tier's Spaces and grants (fields `cap-kind`, `space-id`, `op-mask`, `type-mask`, `sink-mask`, `meta-mask`, `max-cls`, `flags`).
- Net caps: `netpolicy-grants` rows (`netgrantspec-cap-kind`, `-op-mask`, `-sink-mask`, `-zone-mask`, `-scheme-mask`, `-tls-mode`, `-meta-mask`, `-port-min`, `-port-max`, `-max-conns`, `-max-redirects`, `-max-req-bytes`, `-max-resp-bytes`, `-flow-method`, `-flow-path`, `-host-pattern`).
- UI caps: function `os-whole-ui-caps` of `lib/os/whole_ceilings.aln`, a reviewed reproduction of the boot mints of `mint-demo-roots` in `examples/alien_os/desktop/desktop_wasm.aln` (which the auditor cannot import): one `CAP-DESKTOP-ROOT` with rights `1` for doms `3`, `5`, `6`, and rights `0` for `dom 11`. UI ceiling of a `holder 3`, non-untrusted row other than `dom 17`: kinds `DESKTOP-ROOT | SURFACE | INPUT` plus `CAMERA`, `MIC`, `SPEAKER` per `uidomrow-media-mask` bits `1, 2, 4` (none for `dom 11`); `ceil-surf-rights = 1 | 4 | (2 if uidomrow-sub-mode = 1) | (8 if uidomrow-consent-mask & 2 = 2)`; `ceil-in-mask = 31`; `ceil-cam-rights = 3`. Every other holder has UI ceiling kinds `0` (holder-4 tab principals receive caps only through Root 17 of the Desktop kernel, and `dom 14` and `dom 16` hold no `UiCapRecord`). `UiCeilRow` (post-v1 install amendment) is not used.
- Dev caps: `halprofile-grants` rows (`devgrantspec-cap-kind`, `-dev-class`, `-op-mask`, `-irq-count`; window `-win-off`, `-win-len` for MMIO; `off = devgrantspec-iova-lo`, `len = devgrantspec-iova-hi - devgrantspec-iova-lo` for DMA).
- Trusted principals: doms `1`, `2`, `14`, `16` never appear as apps. Their rows are emitted as principal rows from function `os-whole-principals` of `lib/os/whole_ceilings.aln`. In v1 the only principal cap row is the `dom 2` keystore cap `classes 1` (`KS-CLASS-DEVICE`), ops `8` (`ks-cap-mint`), checked against the `dom 2` KS ceiling of `os-whole-ceil-ks`. No app holds a keystore cap. Principal rows take part in identity, range and KS ceiling checks only, never in `held` or containment.
- `held(app)`: OR of the kind bits of every cap row, plus every kind each ceiling row admits (FS ceiling kinds `1 -> 1|2|4`, `2 -> 2|4`, `4 -> 4`; Net ceiling -> `8`; UI ceiling kinds `k -> k * 64`; Dev ceiling kind bits `1, 4, 8, 16 -> 4096, 8192, 16384, 32768`; KS ceiling ops `& 7 -> 65536`, `& 56 -> 131072`). Canonical values: `dom 3` `2503` (`T3Wasm`); `dom 5` `2504` (`T3Wasm`); `dom 6` `3015` (`T3Wasm`) and `15` (`T2`: FS ceilings `7` plus its FLOW endpoint `8`); `dom 9` `8` (`T1`); `dom 11` `448` (`T3Wasm`).

**Source grammar** (S-expression read with `parse-lisp`; unknown or duplicate keys are `ERR_WOS_ARG`). Lexical rules: every integer is an optionally signed decimal literal that must fit its closed range; every string, including every digest, is a double-quoted literal (a bare token where a string is expected is `ERR_WOS_ARG`, so a digest such as 64 zeros is never read as the integer `0`); a digest is exactly 64 lowercase hex characters; `mode`, `allow`, `deny`, `pass` are bare symbols. Each `bind` key is optional and marks a table as present.

```
(aosw1
  (version 1)
  (mode consistency)
  (tier-code T)
  (live (boot B) (os-svn N) (arch-bit A))
  (bind (aosp1 "HEX64") (aosn1 "HEX64") (aosd1 "HEX64") (aosh1 "HEX64"))
  (principal (dom D) (caps (ks (id N) (classes C) (ops O)) ...) (ceil (ks (ops O)) ...)) ...
  (app (name "alien-pic") (dom 6) (trust-class 2) (untrusted 0) (holder 3)
       (ui-row (consent-mask C) (owner-mask O) (media-mask M) (cam-sinks S) (mic-sinks T) (sub-mode B))
       (launch (digest-ok 1) (cid-ok 1) (signer-ok 1) (reg-state 2) (app-svn 1) (app-floor 0)
               (min-os-svn 0) (entry-mask 1) (iso 1) (sip-verified 0) (quarantined 0) (scope 0)
               (lock-state 1) (tier-mask 127) (install-classes 15))
       (ceil (fs (space S) (kinds K) (ops O) (types T) (sinks S) (meta M) (max-cls C) (req-flags F)) ...
             (net (ops O) (sinks S) (zones Z) (schemes H) (tls L) (meta M) (pmin P) (pmax Q) (conns N)
                  (redir R) (req Q) (resp P) (flow W) (host "H") (path "P")) ...
             (ui (kinds K) (surf-rights R) (in-mask I) (cam-rights C))
             (dev (kinds K) (class D) (ops O) (off F) (len L) (irqs Q)) ...
             (ks (ops O)) ...)
       (caps (fs (id N) (kind K) (space S) (ops O) (types T) (sinks S) (meta M) (max-cls C) (flags F)) ...
             (net (id N) (kind K) (ops O) (sinks S) (zones Z) (schemes H) (tls L) (meta M) (flags F) (pmin P)
                  (pmax Q) (conns N) (redir R) (req Q) (resp P) (flow W) (host "H") (path "P")) ...
             (ui (id N) (cap-kind K) (rights R) (surf-kind S) (layer Y)) ...
             (dev (id N) (kind K) (class D) (ops O) (off F) (len L) (irqs Q)) ...
             (ks (id N) (classes C) (ops O)) ...)
       (flows (flow (path P) (read-cap I) (egress-cap J) (surface-cap U)
                    (obj (space S) (id N) (type T) (cls C) (sinks K) (foreign F) (owner D) (sealed 0))
                    (cur (hwm H) (fhwm G) (sinks K)) (expect allow | deny)) ...))
  ...)
```

- Net cap rows accept `kind 0..2` with `os-net-ops-shape-p` so that containment fixtures can represent LISTEN and ADMIN caps; Root 18 admits only `kind 0` into an app ceiling.
- `surf-kind` and `layer` are meaningful only for `cap-kind 1` (SURFACE) rows and are `0` otherwise; the layer check uses `(surf-kind, layer, holder)`, never the cap kind. `INPUT` rows carry their `in_mask` in `rights` (`0..31`).
- Every cap row carries a stable `id` (a valid id, unique per app and subsystem; `ERR_WOS_ARG` otherwise). Flow rows reference caps by that `id`, never by position (`read-cap`, `egress-cap` name `fs` cap ids; `surface-cap` names a `ui` cap id, used only by path `1`), so sorting rows for the canonical bytes cannot change which cap a flow uses.
- `ui-row` is optional; when present it is emitted as `WosUiRow`, and the auditor checks that every declared UI ceiling row is within the ceiling the canonical formula derives from it.
- Root 2 and Root 3 arguments not present in the manifest take these normative defaults. Lifecycle: `active 1`, ancestors alive `1`, `obj-erased 0`, `boot = live.boot` (AlienFS and Desktop alike), `owner = dom`, `gen 1`, every epoch `1`, `policy-epoch 1` on both cap and object, `scope-ok 1`, `now-ms 1`, `lease 0`. Read cap: `r-space`, `r-ops`, `r-types`, `r-sinks`, `r-flags`, `r-max-cls` from its `fs` row; `r-obj-id = obj.id` and `grantor = obj.owner` when the row's `flags & 2 = 2` (`SCOPED-OBJ`), else `r-obj-id 0` and `grantor = dom` (the rule of `os-acc-obj-common-ok` in `lib/os/access.aln`). Egress cap: `e-sinks` from its `fs` row. Surface cap: `s-cap-kind`, `s-rights`, `kind = surf-kind`, `layer` from its `ui` row, `holder` from the app, `s-tgt-dead 0`, `s-sinks = 6` for a `SURFACE` row whose `rights & 2 = 2` (`DERIVE-SUB`) and `2` otherwise (`desktop-sinks` of `lib/os/ui_caps.aln`), `frame-seq 2`, `last-seq 1`, `frame-bytes 1`, `max-frame-bytes 4096000`, `quarantined 0`.
- An empty manifest (`n_apps = 0`) is `ERR_WOS_ARG`.

**Canonical bytes** (digest input; little-endian primitives and `u32`-length-prefixed strings as `os-cert-aosp1-bytes` in `lib/os/access_cert.aln`): `"AOSW1" || 0x00 || u8(version) || u8(mode) || u8(tier-code) || u64(live.boot) || u32(os-svn) || u8(arch-bit)`, then for each of aosp1, aosn1, aosd1, aosh1 in that order `u8(present)` followed by its 32 raw bytes only when `present = 1`, then `u32(n_principals)` and principals ascending by `dom` (each `u64(dom) || u32(n) and rows for ks-cap then ks-ceil`), then `u32(n_apps)` and apps ascending by `dom`, each `u64(dom) || str(name) || u8(trust-class) || u8(untrusted) || u8(holder) || u32(held) || u8(has-ui-row) and, when 1, the six `ui-row` fields || launch row (15 x u32 in grammar order; the remaining four `os-ba-launch-ok` arguments are `os-svn`, `arch-bit`, `tier-code` and `trust-class` from the header and the app) || u32(n) and rows per section in the order fs-ceil, net-ceil, ui-ceil, dev-ceil, ks-ceil, fs-cap, net-cap, ui-cap, dev-cap, ks-cap, flow`; cap rows ascending by `id` with the `id` serialized first, ceiling and flow rows ascending by their field tuple (a flow's cap references are ids); every integer field `u64` (two's complement), every string field `str`. Because the `id` is part of each cap row's bytes, exchanging the fields of two cap rows while a flow keeps its reference changes the digest. `aosw1_digest = hex(sha256(bytes))`. `mode` is `0` canonical, `1` consistency.

### 6.3 Validation Pipeline and Stable Error Codes

Checks run in this order; every failure within the active stage is reported, and any failure makes the exit status `1`. Routing rule (so one violation yields one code without cascading noise): item 1 runs first over the complete manifest; if item 1 reports ANY `ERR_WOS_ARG` failure (malformed/empty/unparsable manifest, unknown/duplicate key, Desktop rows on a non-Desktop tier, or any cap, ceiling, app or principal field outside its closed per-field range), the pipeline **stops immediately after item 1** and skips items 2 to 9 (preventing a skipped ceiling row from causing a cascading `ERR_WOS_NET_CEIL` on an otherwise valid cap row). Otherwise items 2 to 9 run; a cap row of an app outside the trusted set whose kind bit (Section 4.2 item 3) lies in `WC-HELD-PRIV` (for a HW-HAL registry domain: `WC-HELD-NET-ADMIN` or `WC-HELD-KS-PRIV`) is reported only under item 7 and is skipped by item 6. Cross-field relations (for example `cap-redir <= ceil-redir`, or window nesting) are not item 1 ranges; they are decided by item 6. Net cap rows of kind `1` (LISTEN) are reported under item 6 (`ERR_WOS_NET_CEIL`, since Root 18 admits only kind `0`), and of kind `2` (ADMIN) under item 7 only.

1. **`ERR_WOS_ARG`**: malformed manifest, unknown or duplicate key, empty manifest, Desktop rows on a non-Desktop tier, or a scalar outside its closed per-field range (checked with `os-acc-valid-id-p`, `os-acc-valid-masks-p`, `os-ui-valid-id-p`, `os-net-valid-id-p`, `os-ba-valid-id-p`, and the per-field ranges of Section 4.7, including `0 <= redir <= 5` on Net cap and ceiling rows); a landed validator rejecting a canonical table.
2. **`ERR_WOS_BIND`**: in canonical mode, `os-net-policy-validate-with-aosp1` rejecting the tier's Net policy against the AOSP1 digest computed for the same tier (a stale pinned digest in a checked-in certificate is `ERR_WOS_CERT` under `--check`); in consistency mode, a `bind` value that is not 64 lowercase hex characters. A well-formed but wrong digest is accepted in consistency mode: that mode never compares a digest with any table.
3. **`ERR_WOS_DOM`**: duplicate `dom`; a registered id whose `name` differs from `os-prof-dom-name`; an id refused by `os-dev-prof-dom-refused-p` (including the retired `15`); an `(app ...)` entry claiming `dom 1`, `2`, `14` or `16`; a `(principal ...)` entry for any other dom. Trusted principals are represented only by `principal` entries, so canonical rows such as the `dom 2` keystore cap never meet the app rule.
4. **`ERR_WOS_LAUNCH`**: `os-ba-launch-ok` false on the launch row, or `os-wc-launch-record-ok` false with `prev-gen 0`, `new-gen 1`.
5. **`ERR_WOS_UNTRUSTED`**: `os-acc-untrusted-grant-ok` false for an FS cap of an untrusted app; an untrusted UI cap other than `SURFACE` with rights `1`; an untrusted Net cap outside the untrusted child shape of `os-net-derive-allowed-core` (flags `& 4 = 4`, meta `0`, ops `1`, zones `4`, sinks `16`, `tls >= 1`, and `c-host-exact = 1`, which the auditor computes from the cap row's `host` with `os-net-host-pattern-exact-p` of `lib/os/net_url.aln` exactly as the landed derivation wrapper does, so `"*"` and `"*.<suffix>"` are refused even when the ceiling row carries the same pattern).
6. **`ERR_WOS_FS_CEIL`**, **`ERR_WOS_NET_CEIL`**, **`ERR_WOS_UI_CEIL`**, **`ERR_WOS_DEV_CEIL`**, **`ERR_WOS_KS_CEIL`**: a cap row not within any ceiling row of its subsystem (Roots 17 to 20; Net additionally exact `host` and `path`; KS ops subset); a SURFACE row whose `(surf-kind, layer, holder)` fails `os-ui-layer-allowed-core` with `quarantined 0`; a declared UI ceiling row wider than the ceiling derived from the app's `ui-row`; a principal KS cap row outside its principal KS ceiling. Install-request rows (`os-ba-fs-grant-ok`, `os-ba-net-grant-ok`) are out of scope for v1: both roots have no v1 caller.
7. **`ERR_WOS_CONTAIN`**: an app outside the trusted set whose `held` intersects `WC-HELD-PRIV`; a HW-HAL registry domain whose `held` carries `WC-HELD-NET-ADMIN` or `WC-HELD-KS-PRIV`; an app outside the trusted set holding any `NET-*` or `UI-*` bit together with any `DEV-*` bit (separation of duties; HW-HAL driver and broker domains are audited by the HW-HAL design's own driver-role rules `V4`, `V4c` instead). For every app outside the trusted set the auditor also evaluates `os-wc-held-gate-p` for classes `1`, `2`, `3`, `5` and requires `nil`.
8. **`ERR_WOS_FLOW`**: a declared flow whose verdict from `os-wc-flow-transfer-ok` (or `os-wc-render-ok` for path `1`) differs from its `expect`; plus the automatic sweep: for every app holding `NET-ENDPOINT` and an FS cap with `max-cls >= 2`, Root 2 on paths `3` and `4` with that cap as read and egress cap and `obj-cls = max-cls` must be `nil` (scalar parity with `W1b`, not runtime coverage).
9. **`ERR_WOS_EPOCH`** (with `--snapshot`): an `AOSWS1` file (`(aosws1 (version 1) (snap (subs N) (frozen ...20 fields... (launch-boot B) (launch-gen G)) (live ...14 counters...) (caller-dom D) (expect pass | deny)) ... (step (old ...14...) (new ...14...) (expect pass | deny)) ...)`) in which a `snap` verdict of `os-wc-coherent-p` or a `step` verdict of `os-wc-epoch-step-ok` differs from its `expect`; both expected passes and expected denials are required to be present.
10. **`ERR_WOS_CERT`** (with `--check`): emitted certificate bytes differ from the file, or a theorem's runtime verdict disagrees with its statement.

`[INFO] WOS_DELEGATION_BOUND_BY_GRANTOR` lines (Section 4.8 item 4) do not change the exit status.

### 6.4 Certificate Emission

- Deterministic: rows sorted as in the canonical bytes, decimal literals, fixed theorem order, `\n` line endings, ASCII only.
- Every concrete property is a theorem over the extracted `_typed` function with literal arguments closed by `decide`; every table-universal property uses `List.Mem` case analysis. The tool computes each expected Boolean with the same Alien roots before emitting and refuses to emit (`ERR_WOS_CERT`) a theorem whose runtime verdict disagrees with its statement.

### 6.5 Make Wiring

```
# Verify the AlienOS whole-OS composed Proven Access layer (bench/verify/os/{OsWholeSystemExtracted,
# OsWholeSystemSafety,OsWholeSystemObligations,AlienOsWholeSystemCert}.lean: 0-drift re-extraction from
# lib/os/whole_access.aln, byte-exact cert freshness, static gate, exact Lean 4.36.0, -DwarningAsError=true,
# 100% #print axioms, mutation tests, scalar parity, AOSW1 negative manifests, T0/T1/T1-Enc 0 B modularity).
# FAILS, exit 1, if lean is missing.
verify-os-whole-access: build/alien-compiler build/alien build/alien-lean build/alien-run
	@set -eu; $(SCRIPT_CACHE_SH); PATH="$(TOOL_PATH)"; \
	command -v lean >/dev/null 2>&1 || { echo "ERROR: lean not found in PATH" >&2; exit 1; }; \
	build/alien-run --lib-dir lib tests/os/run_os_whole_access_test.aln --require-lean $(ALIENFS_MODULARITY_BASE_ARGS); \
	build/alien-run --lib-dir lib tools/os_whole_audit.aln --canonical --check bench/verify/os/AlienOsWholeSystemCert.lean

# Lean-free subset: kernel discipline, auditor canonical passes, negative manifests, scalar parity, modularity.
test-os-whole-access: build/alien-compiler build/alien build/alien-run
	@set -eu; $(SCRIPT_CACHE_SH); PATH="$(TOOL_PATH)"; \
	build/alien-run --lib-dir lib tests/os/run_os_whole_access_test.aln $(ALIENFS_MODULARITY_BASE_ARGS)
```

Both targets are added to the two `.PHONY` lines; `verify-os-whole-access` is appended to the `check:` verify list after `verify-alienfs` and to the `verify:` list.

---

## 7. Verification Gate and Red-Team Matrix

Items are owned by the track drivers of Section 9 and re-run by `tests/os/run_os_whole_access_test.aln`.

1. **Module discipline** (`run_os_whole_kernel_test.aln`): `lib/os/whole_access.aln <= 900` LOC; every function `<= 150` LOC with a `;;` docblock; import list exactly `result` plus the five kernels; the binding-aware operator scan of Section 2.1 over all 20 roots and every `def-` helper; `WC-ROOT-COUNT = 20`; `lib/os/whole_ceilings.aln` imports only `result`; `os-wc-check-transfer` returns `nil` when `rcap` or `ecap` carries `ONESHOT`, including one `ONESHOT` unscoped Space cap passed as both (the alias Root 2 alone admits), and `t` for the same call with durable caps; `nil` when `(accctx-now-ms r-ctx) != (accctx-now-ms e-ctx)`; with `ecap` lease `100`, `t` at `T = 100` and `nil` at `T = 101`; and, over an `FsStore` fixture, `os-fs-check-egress` returns `nil` for sink `16` on the same egress slot the adapter admits on path `3` (the advisory case of Section 4.11).
2. **Zero-edit check**: the Section 2.2 set over committed, staged, working and untracked inputs against `--base-ref`.
3. **Extraction** (`run_os_whole_proof_test.aln`): 0-drift re-extraction (Section 4.10); every composed root has a `_typed` companion; the frozen `W5c` bridge set and allowlist match the file exactly.
4. **Lean**: the four Lean files compile under `-DwarningAsError=true` with the Section 5.1 to 5.4 import allowlists; exact version `4.36.0`; static scan; 100% `#print axioms` within `rv-allowed-axiom-p`; no `axiom` declarations; obligations present for every `W*`.
5. **Mutation tests** (each mutant must make `lean` fail on the named theorem with an error that names it; the original must pass):
   - drop `(fx>= path 2)` from Root 2 -> `W6a_deny_by_default` (path `1` would admit through sink `2`);
   - replace `(fxand obj-sinks r-sinks)` by `obj-sinks` in the `os-acc-hwm-next` call of Root 2 -> `W1c_sink_mask_monotone`;
   - replace the `(fxshr p 8)` passed as `dom-sinks-ceil` to `os-acc-egress-allowed-core` in Root 2 (not the one passed to `os-net-prov-ok`) by `(fxshr p 4)` -> `W1c_sink_mask_monotone` (the AI path then admits a provenance whose sinks lack bit `32`);
   - replace `cur-sinks` by `63` in the `os-acc-hwm-next` call of Root 3 -> `W1d_render_respects_sinks`;
   - drop `(fx= oc-obj-id target-obj-id)` from Root 5 -> `W1f_consent_export_bound`;
   - drop `(fx= tk-child-ref cap-slot-id)` from Root 5 -> `W1f_consent_export_bound`;
   - drop `(fx= launch-gen caller-gen)` from Root 6 -> `W3b_stale_stamp_denied`;
   - in Root 7 replace the same-boot condition `gen' >= gen` by `t` -> `W3c_no_resurrection`;
   - drop the held gate from Root 14 -> `W2c_device_contained`;
   - drop the held gate from Root 12 -> `W2b_boot_and_keystore_contained`;
   - drop `(fx<= cap-max-cls ceil-max-cls)` from Root 17 -> `W4a_within_exact` (this bound appears on both sides of `W4b`, so `W4b` would still prove);
   - replace `(fx>= cap-kind 1)` by `(fx<= cap-kind 1)` in the kind rule of Root 17 -> `W4b_fs_derive_preserves_ceiling` (a VIEW parent could derive an OBJECT child outside a VIEW envelope).
6. **Scalar parity** (no Lean): over the grid `path in 0..6`, `conf-cls in 0..4`, `cur-hwm, cur-fhwm in 0..4`, `obj-foreign in {0, 1}`, `caller-dom = obj-owner` and `!=`, and the masks `{0, 1, 3, 27, 31, 63}` for `cur-sinks`, `obj-sinks`, `r-sinks`, `e-sinks`, Root 2 equals the conjunction of exactly the `W5b` terms: `2 <= path <= 5`, `0 <= conf-cls <= 3`, `0 <= r-sinks <= 63`, `0 <= obj-sinks <= 63`, `os-acc-entry-visible-core` (READ), `0 <= p < 16384` for `p` the `os-acc-hwm-next` result with `obj-sinks & r-sinks`, and `os-acc-egress-allowed-core` on the unpacked `p` at `os-wc-path-sink path` (the executable mirror of `W5b`, with the same path and class guards); and every `W1a`/`W1b` denial holds pointwise. The oracle is evaluated by `build/alien-run` over the landed kernels. Labeled scalar parity, not runtime coverage.
7. **Auditor** (`run_os_whole_audit_test.aln`): `--canonical` passes for all five tiers. Every fixture below is the passing base manifest `tests/fixtures/os_whole/base.aosw1` with the smallest edit that violates exactly one check (for example `untrusted_write.aosw1` adds `OP-WRITE` to the cap row and to its ceiling row, so only `ERR_WOS_UNTRUSTED` can fire), and the gate requires the set of reported codes to equal exactly the listed singleton (the routing rule of Section 6.3 makes privileged rows single-code):
   - `ERR_WOS_ARG`: `bad_scalar.aosw1`, `empty.aosw1`, `bare_digest.aosw1` (a `bind` digest written as a bare token), `dup_cap_id.aosw1`, `net_redir_negative.aosw1` (`cap-redir -1` against a ceiling with `redir 0`; pipeline stops after item 1 with singleton `ERR_WOS_ARG`; Root 18's own `cap-redir >= 0` denial is tested on the extracted root by `W6a`, `W6c` and Appendix C item 22), `net_ceil_redir_negative.aosw1` (app's only Net ceiling row with `redir -1`; pipeline stops after item 1 with singleton `ERR_WOS_ARG` and zero cascading `ERR_WOS_NET_CEIL`).
   - `ERR_WOS_BIND`: `bind_mismatch.aosw1` (consistency mode: an `aosp1` value of 63 lowercase hex characters); separately, the audit test calls the auditor's canonical bind check with `os-net-demo-policy-t2h` against the AOSP1 digest computed for `t1` and requires `ERR_WOS_BIND`.
   - `ERR_WOS_DOM`: `dup_dom.aosw1`, `claims_dom2.aosw1` (an `app` entry with `dom 2`), `principal_dom5.aosw1` (a `principal` entry with `dom 5`), `refused_dom.aosw1`.
   - `ERR_WOS_LAUNCH`: `unsigned_launch.aosw1`.
   - `ERR_WOS_UNTRUSTED`: `untrusted_write.aosw1`, `untrusted_net_zone.aosw1`, `untrusted_net_wildcard.aosw1` (an untrusted Net cap with `host "*"` under a ceiling row with `host "*"`, every scalar of the untrusted shape satisfied).
   - Ceiling codes: `fs_over_ceiling.aosw1`, `fs_wrong_space.aosw1` (`ERR_WOS_FS_CEIL`); `net_zone_widen.aosw1`, `net_tls_change.aosw1`, `net_listen_cap.aosw1` (`ERR_WOS_NET_CEIL`); `ui_derive_sub_right.aosw1`, `ui_secure_layer.aosw1`, `ui_ceil_wider_than_row.aosw1` (`ERR_WOS_UI_CEIL`); `dev_window_escape.aosw1`, `dev_wrong_class.aosw1`, both on the HW-HAL registry `dom 40` (`ERR_WOS_DEV_CEIL`); `principal_ks_admin.aosw1` (the `dom 2` principal KS cap with ops `16` against KS ceiling ops `8`; `ERR_WOS_KS_CEIL`).
   - `ERR_WOS_CONTAIN`: `browser_holds_dma.aosw1`, `app_holds_ks_priv.aosw1`, `app_holds_net_admin.aosw1`.
   - `ERR_WOS_FLOW`: `sensitive_to_net_expected_allow.aosw1`, `loopback_foreign_expected_allow.aosw1`, and `flow_cap_permute.aosw1`: the base manifest declares read-capable `fs` caps `id 1` (sinks `3`) and `id 2` (sinks `27`), an egress cap `id 3` (sinks `27`), and a NET flow of a class-1 object with sinks `27` with `read-cap 2`, `egress-cap 3`, `expect allow`; the fixture exchanges the fields of rows `1` and `2` and keeps the references. The gate requires that its `aosw1_digest` differs from the base digest and that it reports `ERR_WOS_FLOW` (the read cap now lacks bit `16`).
   - `ERR_WOS_EPOCH`: `stale_gen_snapshot.aosws1`; `reboot_reset_step.aosws1` expects `pass` and must pass.
   - `ERR_WOS_CERT`: a one-byte-mutated certificate.
   - `mic_fixture.aosw1` passes in consistency mode. Output ordering is byte-stable across two runs.
8. **Modularity**: Section 8.

---

## 8. Modularity Guarantee: 0 B Impact on `T0`, `T1`, `T1-Enc`

1. **Import closure**: the recursive closures of `examples/alien_os/embedded/embedded_min.aln` (`T0`), `embedded_io.aln` and `embedded_net_udp.aln` (`T1`, the latter tracked by `tests/os/net/run_os_net_modularity_test.aln`), and `embedded_io_enc.aln` (`T1-Enc`), computed with the compiler-exact closure walker of `tests/run_os_fs_modularity_test.aln`, contain none of `os.whole_access`, `os.whole_ceilings`, `os_whole_audit`. A deliberate negative probe (a scratch entry importing `os.whole_access` under a `T1` profile) must be reported as a forbidden import. Every root is mandatory; none is skipped.
2. **Reverse closure**: no existing module imports `os.whole_access` or `os.whole_ceilings`. They are imported only by `tools/os_whole_audit.aln`, the Section 2.1 test drivers, and, for `os.whole_access` only, any later opt-in `T2`/`T3` broker module; each such importer is checked to lie outside every `T0`/`T1`/`T1-Enc` closure.
3. **Linked bytes**: `examples/alien_os/embedded/build_embedded.aln` builds only the baseline, `T0` (`embedded_min.aln`), `T1` (`embedded_io.aln`) and the optional `T1-Enc` entry; it has no UDP entry and is not edited. The measurement is therefore done by `tests/os/run_os_whole_access_test.aln` itself, for all four entries including `embedded_net_udp.aln`, with the commands `build-one` of `build_embedded.aln` runs. Capability profile: `--caps none` for `embedded_min.aln`, `embedded_io.aln` and `embedded_io_enc.aln` (as `build-one` passes), and `--caps io` for `embedded_net_udp.aln` (its entry declares `!io`, so `--caps none` is rejected by the compiler with `declared !io not allowed by module --caps`). For each entry `E` with profile `C`, artifacts are built twice in a temporary directory: once with `L = lib` and once with `L` a copy of `lib/` from which `os/whole_access.aln` and `os/whole_ceilings.aln` are removed. Per entry, the required artifacts are: the stripped native binary (`build/alien --caps C --no-macro-cache -O2 --lib-dir L --file E --out-elf ...`), the embedded Wasm (`--target wasm32-web --wasm-embedded --caps C --no-macro-cache -O2 ... --out-obj ...`), the named Wasm (`--target wasm32-web --wasm-min-pages 1 --wasm-no-eh --wasm-no-simd --wasm-no-tail-call --wasm-compact --caps C --no-macro-cache -O2 ... --out-obj ...`), and on Linux ELF hosts additionally the `-g` ELF (the stripped command with `-g`; omitted on macOS Mach-O hosts because the CLI rejects `-g` on `aarch64-apple-darwin` `--link-exe`). Pass criteria, per entry:
   - Native binary (host-aware, matching `build_embedded.aln`'s host OS dispatch): the stripped native binaries (`--out-elf`, which emits ELF on Linux and Mach-O on macOS) of the two builds are byte-identical; on Linux ELF hosts, for each `L`, the stripped ELF and `-g` ELF additionally pass `verify-elf-load-match` (`PT_LOAD` match) and `nm --defined-only -S` on the `-g` ELF shows equal text-symbol size totals, equal symbol tables, and no `os_whole_` or `os-wc-` symbol; on macOS Mach-O hosts, no `-g` Mach-O build is run and stripped Mach-O byte-identity (plus `nm -gU` showing zero `os_whole_` or `os-wc-` symbols) is required.
   - Wasm: `nm` reports no symbols for the embedded Wasm, so no symbol measurement is applied to it. The embedded Wasm of the two builds is byte-identical, and so is the named Wasm; the named Wasm bytes contain neither `os_whole_` nor `os-wc-`.
   All required builds (32 on Linux ELF hosts: 4 entries x 4 artifacts x 2 `L`; 24 on macOS Mach-O hosts: 4 entries x 3 artifacts x 2 `L`), `T1-Enc` included, are mandatory: a failed or missing build or measurement fails the gate and is never counted as zero growth. The builds are deterministic today (two builds of the UDP entry with the same `L` are byte-identical for all four Linux artifacts, checked during this revision).
4. **Embedded certification without embedded code**: the `Counter` (`T1`) properties of Section 5.4 are proved on the host; nothing of the composition is linked into the image. `W4b..W4e` rest only on the kernels' own derivation roots, so the derivation half of the ceiling guarantee holds on `T0`/`T1` with zero added bytes.
5. **`T2`/`T3` cost model**: every composed root is a fixed-depth conjunction of kernel roots with no allocation; linking adds only the 20 roots, their private helpers and three adapters to profiles that opt in.

---

## 9. Delivery Plan (Zero File Overlap, No Broken Window)

1. **`wos-1` kernel**: `lib/os/whole_access.aln`, `tests/run_os_whole_kernel_test.aln`. Acceptance: Section 7 items 1, 2, 6, and every Appendix C verdict at runtime.
2. **`wos-2` auditor**: `tools/os_whole_audit.aln`, `lib/os/whole_ceilings.aln`, `tests/fixtures/os_whole/*`, `tests/os/run_os_whole_audit_test.aln`. Acceptance: Section 7 item 7; certificate text emitted twice into a temporary directory is byte-identical. No `.lean` file is checked in. Gate: `wos-1` API frozen.
3. **`wos-3` proofs and registration**: `bench/verify/os/OsWholeSystemExtracted.lean`, `OsWholeSystemSafety.lean`, `OsWholeSystemObligations.lean`, the generated `AlienOsWholeSystemCert.lean` (produced by the `wos-2` tool), `tests/os/run_os_whole_proof_test.aln`, `bench/verify/run_verify.aln`, `tests/run_os_formal_test.aln`, the Lean inventory update (new row, `Total` row, and prose summary) in `docs/verification-and-security.md`, and the AlienOS Lean proof public and total theorem counts in top-level `README.md` (`[LEAN-INVENTORY]`). All four Lean files, both registrations, and both inventory updates land together, so neither `check-all-lean-covered` nor `[LEAN-INVENTORY]` sees an unregistered file or stale total. Acceptance: Section 7 items 3, 4, 5. Gate: `wos-2`.
4. **`wos-4` gate and wiring**: `tests/os/run_os_whole_access_test.aln`, `Makefile`, `docs/cli-and-tooling.md` (auditor entry naming both `test-os-whole-access` and `verify-os-whole-access` + `verify:` prerequisite summary + `verify-{...}` list), `docs/verification-and-security.md` (`verify-os-whole-access` target doc). Acceptance: `make verify-os-whole-access` and `make check` pass; Section 8 checks pass; `[TEST-TARGET-DOC]` and `[VERIFY-TARGET-DOC]` pass. Gate: `wos-3`.

---

## Appendix A: Root Signature Summary

1. `os-wc-path-sink (path) -> i64`
2. `os-wc-flow-transfer-ok` (49: `path`, 33 read-cap arguments of `os-acc-entry-visible-core` without `req-ops-mask`, `obj-foreign cur-hwm cur-fhwm cur-sinks`, 11 egress-cap arguments) `-> bool`
3. `os-wc-render-ok` (60: the 33 read-cap arguments, `obj-foreign cur-hwm cur-fhwm cur-sinks`, 23 surface arguments including `live-ui-boot`) `-> bool`
4. `os-wc-consent-mint-ok` (24: `os-ui-consent-complete-ok-core` arguments) `-> bool`
5. `os-wc-consent-export-ok` (56: 35-argument `os-acc-flow-allowed-core` prefix, `now-ms lease-exp`, 8 pairing arguments, 11 consent-binding arguments) `-> bool`
6. `os-wc-coherent-p` (38: `subs caller-dom caller-gen live-boot launch-boot launch-gen`, then 4 x (5 snapshot + 3 live)) `-> bool`
7. `os-wc-epoch-step-ok` (28: 14 old, 14 new counters) `-> bool`
8. `os-wc-epoch-revokes-p` (29: `subs`, Root 7 arguments) `-> bool`
9. `os-wc-launch-record-ok` (22: `os-ba-launch-ok` arguments, `live-boot prev-gen new-gen`) `-> bool`
10. `os-wc-supervisor-p (dom) -> bool`
11. `os-wc-held-gate-p (op caller-dom held) -> bool`
12. `os-wc-policy-update-ok` (25: `held caller-dom`, `os-ba-update-admit-core` arguments) `-> bool`
13. `os-wc-ks-priv-ok` (20: `held`, `os-ba-ks-use-ok` arguments) `-> bool`
14. `os-wc-dma-map-ok` (31: `held`, `os-dev-dma-map-allowed-core` arguments) `-> bool`
15. `os-wc-flash-write-ok` (37: `held`, 15 `os-dev-lifecycle-ok` arguments, `cap-kind cap-ops cap-dev-id part-dev-id part-dom`, 16 flash arguments) `-> bool`
16. `os-wc-kind-bit (k) -> i64`
17. `os-wc-fs-within-p` (14) `-> bool`
18. `os-wc-net-within-p` (27) `-> bool`
19. `os-wc-ui-within-p` (6) `-> bool`
20. `os-wc-dev-within-p` (12) `-> bool`

## Appendix B: Error Registry

- `ERR_WOS_ARG`: malformed or empty manifest, out-of-range scalar, or a landed validator rejecting a canonical table.
- `ERR_WOS_BIND`: Net policy not bound to the tier's computed AOSP1 digest (canonical), or a malformed `bind` digest (consistency).
- `ERR_WOS_DOM`: duplicate, misnamed, refused, or retired domain id; a trusted-set id in an `app` entry; a non-trusted id in a `principal` entry.
- `ERR_WOS_LAUNCH`: launch row rejected by `os-ba-launch-ok` or `os-wc-launch-record-ok`.
- `ERR_WOS_UNTRUSTED`: untrusted confinement violated in any subsystem.
- `ERR_WOS_FS_CEIL`, `ERR_WOS_NET_CEIL`, `ERR_WOS_UI_CEIL`, `ERR_WOS_DEV_CEIL`, `ERR_WOS_KS_CEIL`: non-privileged cap row outside its ceiling, a SURFACE row in a forbidden layer, a UI ceiling wider than its `ui-row`, or a principal KS cap outside its ceiling.
- `ERR_WOS_CONTAIN`: privileged authority held or admissible outside the trusted set, or NET/UI authority combined with device authority.
- `ERR_WOS_FLOW`: declared or swept flow verdict disagrees with the composed judgment.
- `ERR_WOS_EPOCH`: snapshot or step verdict disagrees with its recorded expectation.
- `ERR_WOS_CERT`: certificate stale, or a theorem whose runtime verdict disagrees with its statement.
- Runtime adapters return `ERR_RIGHTS` (through `os-wc-require`).

## Appendix C: Canonical Witness Vectors

Every verdict below was executed against the landed kernels through a scratch implementation of the roots during this revision; the gate re-checks each at runtime and in Lean. Read-cap blocks list the 33 Root 2 read arguments in order.

Witnesses 1x, 1y, 11g to 11i, 13d to 13g, 15b, 15c and the Net redirect and kind negatives of item 22 were added in this revision and executed the same way, with Root 5 using the `oc-*` binding.

1. **Transfer NET, class-1 photo (true)**: `os-wc-flow-transfer-ok 3`, read `1 0 1 7 7 3 3 1 1 1 1 1 1  2 2 0 7  1 1 1  63 4095 27 0 1  1 0 3 32 27  1 100 0`, then `0  0 0 63`, egress `1 1 7 3 1 1 1 1 1 27 0`. Merge `os-acc-hwm-next 0 0 63 1 0 27 3 3 = 6913`, unpack `(1, 0, 27)`; egress at `16`: `27 & 16 = 16`, `hwm 1 < 3`, `fhwm 0 < 2`; `os-net-prov-ok 1 0 27 16` true.
1x. **Transfer, stale egress slot epoch (false)**: item 1 with egress `live-e-slot-ep 2`.
1y. **Transfer, stale read slot epoch (false)**: item 1 with read `live-r-slot-ep 2`.
2. **Transfer AI, same photo (false)**: item 1 with `path 4`: `27 & 32 = 0`.
3. **Transfer CLIPBOARD, owned class-2 object (true)**: item 1 with `path 2`, read-cap `r-sinks 31` and `r-max-cls 2`, `conf-cls 2`, `obj-sinks 31`, egress `e-sinks 31`. Merge `7938`, unpack `(2, 0, 31)`; `31 & 4 = 4`; `hwm = 2` allows `req <= 8`.
4. **Transfer LOOPBACK, same object (true)**: item 3 with `path 5`; `os-net-prov-ok 2 0 31 8` true. With `path 3` the result is false (`hwm = 2` bans `16`).
5. **Transfer CLIPBOARD, foreign-origin class-2 object (false)**: item 3 with `obj-foreign 1`: `fc = 2`, unpack `fhwm = 2`, sink gate requires `req <= 2`.
6. **Root 2 on path 1 (false)**: item 1 with `path 1`.
7. **Render, owned class-3 object (true)**: `os-wc-render-ok`, read `1 0 1 7 7 3 3 1 1 1 1 1 1  2 2 0 7  1 1 1  63 4095 3 0 3  3 0 3 32 3  1 100 0`, then `0  0 0 63`, surface `1 0 1 5 5 3 1 1 1 1 1  1 1 0 1 3  2 1 4096 4096000 2  0 0` (Desktop live boot `5` differs from AlienFS live boot `7`). Merge `771`, unpack `(3, 0, 3)`; `os-ui-layer-allowed-core 0 1 3 0` true; `s-sinks 2 & 2 = 2` and merged sinks `3 & 2 = 2`.
8. **Render negatives (false)**: item 7 with `obj-sinks 1` (merged sinks `1`); with `cur-sinks 1`; with read-cap `r-sinks 1`.
9. **Consent mint (true)**: `os-wc-consent-mint-ok 3 3 6 1  3 1 1 1  1 1 1  1 1 1  7 1 1 100  200 50 1000  1 0 0`.
10. **Consent export, photo 7 (true)**: the 35-argument prefix of the existing certified witness `manifest_alienpic_oneshot_photo_upload_auth_witness` (`1 0 1 1 1 6 6 1 1 1 1 1 1 2 2 7 7 3 1 1 1 16 32 3 1 1 0 0 1 0 27 3 32 27 1`), then `100 60100`, pairing `2 1 1 260 16777216 1 1 0` (`req-scheme`, `max-req-bytes`, `flow-method`, `max-redirects` equal to the `dom 6` FLOW grant of `os-net-demo-policy-t2h`), consent binding `1 9 1 1 6 1 3 9 2 7 9` (`live-ui-boot 1`, `cap-slot-id 9`, ticket `1 1 6 1 3 9`, outcome `oc-space 2`, `oc-obj-id 7`, `oc-minted-slot 9`). The prefix has pairwise-distinct `cap-ops 1`, `cap-sinks 16`, `cap-types 32`, so it doubles as the positional test of the Root 5 argument order.
11. **Consent export negatives (false)**: (a) item 10 with outcome-only `oc-obj-id 8`; (b) `tk-state 0`; (c) `tk-owner-dom 5`; (d) `tk-child-ref 10`; (e) `target-obj-id 8` with `oc-obj-id 8` (the unselected-photo case `manifest_alienpic_oneshot_unselected_photo_denied` already certifies for the flow root); (f) stale requester generation `tk-req-gen 2`; (g) `oc-space 3`; (h) `oc-minted-slot 10`; (i) `obj-pol-ep 2` in the prefix (the `SCOPED-OBJ` policy-epoch rule of `os-acc-flow-allowed-core`).
12. **Coherence (true)**: `os-wc-coherent-p 7 6 3 7 7 3`, FS `9 6 3 5 1  9 5 1` (AlienFS live boot `9`), NET `7 6 3 2 1  7 2 1`, UI `7 6 3 4 1  7 4 1`, DEV `0 0 0 0 0  7 1 1`.
13. **Coherence negatives (false)**: item 12 with `live-boot 8`; with DEV snapshot boot `7` on the clear bit; with FS live epoch `6`; (13d) with NET live epoch `3`; (13e) with UI live slot epoch `2`; (13f) with FS live slot epoch `2`; (13g) with `launch-gen 2`.
14. **Epoch step, reflexive (true)**: `os-wc-epoch-step-ok` with old and new both `7 3 9 5 1 7 2 1 7 4 1 7 1 1`; `os-wc-epoch-revokes-p 7` on the same pair is false.
15. **Epoch step, reboot with counter reset (true)**: old `7 3 9 5 1 7 2 1 7 4 1 7 1 1`, new `8 1 10 1 1 8 1 1 8 1 1 8 1 1`; `os-wc-epoch-revokes-p 0` on the same pair is true.
15b. **Epoch step, partial reboot (true)**: old as item 15, new `8 1 10 1 1 7 2 1 8 1 1 7 1 1` (FS and UI advance their boots and reset; NET and DEV keep their boots and epochs); 15c: `os-wc-epoch-revokes-p 0` on that pair is true; 15d: the same with NET epoch reset to `7 1 1` without a NET boot advance is false.
16. **Epoch step negative (false)**: same boot, `gen` from `3` to `2`.
17. **Epoch revoke on an FS epoch (true)**: `os-wc-epoch-revokes-p 1` with only `live-fs-ep` from `5` to `6`.
18. **Held gate**: `os-wc-held-gate-p 4 5 2504` true; `os-wc-held-gate-p 5 14 0` true; `os-wc-held-gate-p 7 5 2504` false (`2504 & 16384 = 0`); `os-wc-held-gate-p 1 5 2504` false; `os-wc-held-gate-p 5 3 64` false.
19. **FS within**: AlienPic boot grant `(0 2 4 32 27 0 1)` within ceiling `(2 1 4 32 27 0 1)` true; picker child `(2 2 1 32 16 0 1)` within that ceiling false (the SPACE envelope admits OBJECT, but `ops 1` is not a subset of `ops 4`); within the envelope `(2 4 1 32 16 0 1)` true; kind-only negative `(1 2 1 32 16 0 1)` within the envelope false; Space negative `(2 3 1 32 16 0 1)` false.
20. **UI within** (AlienPic ceiling `kinds 47, surf-rights 13, in-mask 31, cam-rights 3`): SURFACE rights `13` true; SURFACE rights `15` false (`DERIVE-SUB` needs `sub-mode 1`); MIC false; INPUT `31` true.
21. **Dev within** (`dom 40` DMA grant of `os-dev-prof-demo-t3hw`): `(3 1 7 268435456 67108864 0)` within `(8 1 7 268435456 67108864 0)` true; window shifted by `4096` false.
22. **Net within**: `dom 9` `T1` grant `(0, 1 16 2 32 0 0 9000 9000 1 0 65536 65536 0)` within the identical ceiling true; zones widened to `6` false; `cap-redir -1` against that ceiling false, and against a ceiling with `redir -1` also false; the same row as cap kind `2` false; `dom 6` `T2` FLOW grant `(0, 2 16 4 1 1 0 443 443 2 0 16777216 65536 1)` and `dom 5` endpoint `(0, 1 16 4 1 1 3 443 443 16 0 4194304 33554432 0)` within their identical ceilings true.
23. **Launch record (true / false)**: `os-ba-launch-ok 1 1 1 2 1 0 0 0 1 1 1 0 0 0 1 5 127 2 15` is true, so `os-wc-launch-record-ok` with that row and `7 0 1` is true; with `signer-ok 0` it is false; with `prev-gen 1`, `new-gen 1` it is false.
