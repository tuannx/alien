# Lean 4 Proof Provenance Audit & 3-Tier Ratchet

This document defines Alien's canonical 3-tier Lean 4 proof provenance policy, toolchain pin, reusable `.pins` compatibility checker, and audit across all 318 `.lean` files in [`bench/verify/`](../../../bench/verify/) and [`lib/`](../../../lib/) (all 210 audited proof files enumerated individually; the 108 exempt generated/negative-fixture files summarized by category and explicit manifest).

## Toolchain Pin & Enforcement Tooling

- **Repo-wide Lean 4 toolchain pin**: [`lean-toolchain`](../../../lean-toolchain) pins the default Elan toolchain to `leanprover/lean4:v4.36.0` (exact commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`), unifying default `make verify-*` runs under Lean 4.36.0; `LEAN=` overrides stay optional in `Makefile`.
- **Reusable `.pins` verifier**: [`bench/verify/check-lean-pins.aln`](../../../bench/verify/check-lean-pins.aln) verifies Wave 7/8 prefix-SHA-256 manifests (`AlienWebWave7Safety.pins`, `AlienWebWave8Safety.pins`), `(ml-mobile-pin ...)` manifests (`MlMobile{Layout,Plan,Quant}Proofs.pins`), `(db-mobile-pin ...)` manifests (`DbMobileProofs.pins`), and structured `(lean-pins ...)` (`AlienOSModel.pins`) or `key = value` manifests.
  - Pins live constants, struct offsets, enum tags, whole-prefix SHA-256 digests, and wired differential harnesses across `.aln`, `.h`, `.c`, `.cu`, `.cuh`, and `.lean` files.
  - Enforces repo containment, C whole-file `#ifndef` include guards, lexical comment/string/char/guillemet/raw-string masking, C octal/unsigned/width rules, Lean balanced expressions and inner/declared integer width bounds, `O(N+K)` cached per-file symbol indexing, strict clause kinds, and proof-binding `--expect-lean-file`; fails closed on any 1-value mismatch or missing symbol.
  - Run all repo `.pins` checks (`DbMobileProofs.pins` + `MlMobile{Layout,Plan,Quant}Proofs.pins` + `AlienOSModel.pins` + `verify_touch_theorems.pins` + `AlienWebWave{7,8}Safety.pins`, 8/8 verified): `build/alien-run --lib-dir lib bench/verify/check-lean-pins.aln --all --require-lean`
  - Run built-in 137-case positive and negative tamper tests: `build/alien-run --lib-dir lib bench/verify/check-lean-pins.aln --self-test`
  - Fail closed when no `lean` binary is installed: pass `--require-lean` (default emits an explicit `[SKIP]` line when `lean` is absent while still verifying `lean-toolchain`)
- **3-tier provenance checker, auditor, and ratchet**: [`bench/verify/run_verify.aln`](../../../bench/verify/run_verify.aln) (implemented in [`bench/verify/rv_provenance.aln`](../../../bench/verify/rv_provenance.aln)) provides:
  - Single-file fail-closed check: `build/alien-run --lib-dir lib bench/verify/run_verify.aln --provenance-check <file.lean>`
  - Full repo human + JSON audit: `build/alien-run --lib-dir lib bench/verify/run_verify.aln --provenance-audit`
  - Git-diff ratchet with raw-blob `GIT_DIR/info/attributes` + `git read-tree` / `checkout-index` `--head` snapshot, global wiring invalidation (including deleted extraction scripts), and complete `O(P + F)` reverse dependency index: `build/alien-run --lib-dir lib bench/verify/run_verify.aln --provenance-ratchet origin/main [--head HEAD]`
  - Built-in 213-case positive and negative unit test suite: `build/alien-run --lib-dir lib bench/verify/run_verify.aln --provenance-selftest`
  - Dedicated Make gate: `make verify-provenance` (runs `check-lean-pins --all --require-lean`, `--provenance-audit`, and [`tests/tooling/lean_provenance_test.aln`](../../../tests/tooling/lean_provenance_test.aln))

## 3-Tier Proof Provenance Specification

Every non-generated, non-negative-fixture `.lean` proof file under `bench/verify/` or `lib/` must carry exactly one `-- @alien-proof:` header in lines 1..30 (outside block comments, guillemets, and string/raw-string/char literals, with zero duplicate or late tags anywhere in the file).

Once wired into `check_pre_push.aln` via `--provenance-ratchet`, all newly added `.lean` files (including renames/copies/type-changes), modified tagged proofs, and modified/deleted evidence or pinned source files (`.pins`, diff harnesses, extraction checks, pinned `.h`/`.aln` sources, and imported `*Extracted*.lean` modules) are gated fail-closed while domains burn down legacy untagged files:

- **`-- @alien-proof: extracted` (Tier 1: Mechanically Extracted Code Proofs)**
  - Must import at least one existing `*Extracted*.lean` module in Lean's top import section (resolved strictly within the proof's subsystem root) OR carry balanced top-level `-- BEGIN EXTRACTED` / `-- END EXTRACTED` markers outside strings and block comments.
  - Must be covered by a live extraction freshness check (`check-*-extraction.aln`, `os_spec_extract.aln`, `run_verify.aln`, or an explicit repo-contained wired `-- @alien-extraction-check: <path>` `.aln` script referencing the module by exact repo-relative path).
- **`-- @alien-proof: pinned-model` (Tier 2: Live-Pinned & Differentially Checked Model Proofs)**
  - Used for runtime, hardware, C11, or GPU models where pure `.aln` extraction is not applicable.
  - Must pass live execution of trusted [`check-lean-pins.aln`](../../../bench/verify/check-lean-pins.aln) on every referenced (`-- @alien-pins: <path>`) or sibling `<stem>.pins` manifest (verifying `--expect-lean-file <this-proof>` with `>= 1` non-tautological proof-binding clause beyond `lean-version`), and/or:
  - reference a dedicated repo-contained `.aln`/`.lean` differential harness (`-- @alien-diff-harness: <path>`, never self, `Makefile`, or `run_verify.aln`) wired in `Makefile` / `run_verify.aln` / `verif_targets.aln` that references this proof by exact repo-relative path (for `.aln` harnesses) or resides in the same directory and executes `import <Stem>` (for `.lean` harnesses).
- **`-- @alien-proof: design-spec` (Tier 3: Abstract Protocol, Math, or Architecture Specifications)**
  - Used for abstract protocol theorems, mathematical reference specs imported by extracted proofs, or machine-model comparison benchmarks.
  - Must never contain `-- BEGIN EXTRACTED` blocks or mechanical extraction generator headers (negated prose explaining a model is not extracted is allowed).
- **Strict exemption rules (zero basename wildcards)**:
  - Generated files (`94` files): either in the explicit static prelude/contract manifest (`AlienPrelude.lean`, `AlienSModel.lean`, `alien_extracted.lean`, `contracts_demo.lean`, `AdspCertificates.lean`, `MlMobile*Contracts.lean`) OR carrying a verified mechanical generator header in lines 1..10 (never hybrid files with inline `-- BEGIN EXTRACTED`) AND wired in live extraction runners.
  - Negative fixtures (`14` files): strictly enumerated by exact repo-relative path in the 14-file negative-fixture manifest inside [`bench/verify/rv_provenance.aln`](../../../bench/verify/rv_provenance.aln) (new files named `*Neg.lean` or `*_neg_*.lean` cannot bypass provenance checks).
  - Invalid, duplicate, or misplaced (`> line 30`) `-- @alien-proof:` headers fail closed even on exempt files.

## Snapshot Inventory Summary

- **Current repo-wide `--provenance-audit` snapshot** (`build/alien-run --lib-dir lib bench/verify/run_verify.aln --provenance-audit`): `404` total `.lean` files (`134` generated/preludes, `2` support libs/tactics, `14` negative fixtures, `254` proof files audited: `103` tagged `extracted`, `7` tagged `pinned-model`, `16` tagged `design-spec`, `128` untagged-legacy, `0` invalid tags).
- **AlienOS `--typed` Extracted Proof Migration (Waves 1 & 2)**:
  - **Wave 1** added 3 `--typed` generated modules (`OsRefKernelTypedExtracted.lean`, `OsSpecTypedExtracted.lean`, `OsFsFlashJournalTypedExtracted.lean`; 36 generated public theorems) and 3 `-- @alien-proof: extracted` suites (`OsRefKernelTypedProofs` `RK1..RK13`, `OsSpecTypedProofs` `OSP1..OSP15`, `OsFsFlashJournalTypedProofs` `FJE1..FJE15`; 79 public / 136 total), plus fixed `OsAccessSafety.lean`'s `[AValModel]` synthesis.
  - **Wave 2** added 4 `--typed` generated modules (`OsFsWireTypedExtracted.lean`, `OsBootKeystoreTypedExtracted.lean`, `OsIpcCapTypedExtracted.lean`, `OsNetHardeningTypedExtracted.lean`; 136 auto `*_aval_bridge` theorems) and 4 `-- @alien-proof: extracted` suites (`OsFsWireTypedProofs` `FSW1..FSW14`, `OsBootKeystoreTypedProofs` `BK1..BK15`, `OsIpcCapTypedProofs` `IC1..IC15`, `OsNetHardeningTypedProofs` `NHT1..NHT14`; 194 public / 309 total, `0 sorry`, 100% `#print axioms` audited).
  - Combined `bench/verify/os/typed_extract/` totals: 14 files (7 generated + 7 proof suites), 273 public theorems (172 generated + 101 handwritten) / 445 total theorems across 14 canonical `lib/os/*.aln` production modules + `os_spec_extract.aln`.
  - Audited the 9 targeted Layer-0, SMP, Flash-Journal, and Vault modules: `AlienOSModel.lean` stays `pinned-model`; `CapProofs`/`FrameProofs`/`IpcProofs`/`MovePageProofs`/`KernelInvariants`/`OsFsFlashJournalSafety`/`ConcurrentSmpProofs`/`OsVaultLockDag` stay `design-spec` (abstract state-machine/weak-memory/DAG specs; `ConcurrentSmpProofs.lean` blocked on `alien-lean --alien-s` `fence-rw` lowering).
- **Original 318-file baseline breakdown** (kept below for per-domain burn-down tracking): `318` `.lean` files (`94` exempt generated outputs/preludes, `14` negative fixtures, `210` audited proof files).
  - **OS/XR domain totals after Wave 2**: `64` extracted (`63` tagged `-- @alien-proof: extracted`, including all 7 `bench/verify/os/typed_extract/*TypedProofs.lean` suites, + `1` untagged `EmbeddedKitProofs.lean`), `1` tagged `pinned-model` (`AlienOSModel.lean`), `14` tagged `design-spec`, `1` untagged (`InterlockFsm.lean`); **0 untagged** in `os/`, `os/typed_extract/`, `os_net_extract/`, `vault/`, `whole_v2..4/`, and `audio_rt/`.

## Currently Extracted Proof Files (103 in Baseline Breakdown)

The original 318-file baseline's extracted proofs plus the 7 AlienOS `--typed` suites (Waves 1 & 2): `69` tagged `-- @alien-proof: extracted` + `34` untagged legacy (the live `--provenance-audit` snapshot adds newer checked-codec and typed-pilot suites: `103` tagged + `34` untagged-legacy = `137` extracted proof files). During burn-down, each domain tags its remaining untagged files. Entries read proof file (imported extracted module), with the extraction check per group.

- **Core/ACR & Compiler** (10 files)
  - `bench/verify/alien_proofs.lean` (`alien_extracted`); check: [`bench/verify/run_verify.aln`](../../../bench/verify/run_verify.aln) (live `alien-lean` Workload 5 extraction)
  - `bench/verify/alien_s/A64HalRefinementProofs.lean` (`ExtractedA64Hal`), `bench/verify/alien_s/AlienFsS2Proofs.lean` (`ExtractedAlienFsS2`), `bench/verify/alien_s/IsrAtomicsProofs.lean` (`ExtractedIsrAtomics`), `bench/verify/alien_s/RuntimeLeavesProofs.lean` (`ExtractedRuntimeLeaves`); check: `bench/verify/run_verify.aln` (`--alien-s-extract`)
  - `bench/verify/codec/CodecEmitProof.lean` (`CodecEmitExtracted`; check `bench/verify/codec/check-codec-extraction.aln`), `bench/verify/f32_math/F32MathProof.lean` (`F32MathExtracted`; check `bench/verify/f32_math/check-f32-math-extraction.aln`); `bench/verify/swiss_map/SwissMapProof.lean` (`SwissMapExtracted`; check `bench/verify/swiss_map/check-swiss-extraction.aln`)
  - `bench/verify/zstd/ZstdFseHuffProof.lean` (`ZstdFseExtracted`), `bench/verify/zstd/ZstdSeqFrameProof.lean` (`ZstdFrameExtracted`); check: `bench/verify/zstd/check-zstd-extraction.aln`
- **Quality/Crypto** (22 files; tagged `-- @alien-proof: extracted`: `JwtCheckedProof.lean`, `MsgpackCheckedProof.lean`)
  - Each `*_checked` proof is checked by the sibling `check-<name>-extraction.aln`: `bench/verify/asn1_checked/Asn1CheckedProof.lean` (`Asn1CheckedExtracted`; `bench/verify/asn1_checked/check-asn1-extraction.aln`), `bench/verify/cbor_checked/CborCheckedProof.lean` (`CborCheckedExtracted`; `bench/verify/cbor_checked/check-cbor-extraction.aln`)
  - `bench/verify/dns_checked/DnsCheckedProof.lean` (`DnsCheckedExtracted`; `bench/verify/dns_checked/check-dns-extraction.aln`), `bench/verify/http2_checked/Http2CheckedProof.lean` (`Http2CheckedExtracted`; `bench/verify/http2_checked/check-http2-extraction.aln`)
  - `bench/verify/jwt_checked/JwtCheckedProof.lean` (`JwtCheckedExtracted`; `bench/verify/jwt_checked/check-jwt-extraction.aln`), `bench/verify/msgpack_checked/MsgpackCheckedProof.lean` (`MsgpackCheckedExtracted`; `bench/verify/msgpack_checked/check-msgpack-extraction.aln`)
  - `bench/verify/proto_checked/ProtoCheckedProof.lean` (`ProtoCheckedExtracted`; `bench/verify/proto_checked/check-proto-extraction.aln`), `bench/verify/quic_checked/QuicCheckedProof.lean` (`QuicCheckedExtracted`; `bench/verify/quic_checked/check-quic-extraction.aln`)
  - `bench/verify/tls13_checked/Tls13CheckedProof.lean` (`Tls13CheckedExtracted`; `bench/verify/tls13_checked/check-tls13-extraction.aln`), `bench/verify/wire_checked/WireCheckedProof.lean` (`WireCheckedExtracted`; `bench/verify/wire_checked/check-wire-extraction.aln`); `bench/verify/ws_checked/WsCheckedProof.lean` (`WsCheckedExtracted`; `bench/verify/ws_checked/check-ws-extraction.aln`)
  - Checked by `bench/verify/crypto/check-*-extraction.aln` (8 scripts): `bench/verify/crypto/AesCtExtractedProof.lean` (`AesCtExtracted`), `bench/verify/crypto/ChaChaGhashExtractedProof.lean` (`ChaChaGhashExtracted`), `bench/verify/crypto/Field25519ExtractedProof.lean` (`Field25519Extracted`), `bench/verify/crypto/MlDsaNttExtractedProof.lean` (`MlDsaNttExtracted`)
  - `bench/verify/crypto/MlKemNttExtractedProof.lean` (`MlKemNttExtracted`), `bench/verify/crypto/NoiseExtractedProof.lean` (`NoiseExtracted`), `bench/verify/crypto/P256ExtractedProof.lean` (`P256Extracted`), `bench/verify/crypto/Poly1305ExtractedProof.lean` (`Poly1305Extracted`)
  - `bench/verify/crypto/Scalar25519ExtractedProof.lean` (`Scalar25519Extracted`), `bench/verify/crypto/TlsQuicKeyScheduleExtractedProof.lean` (`TlsQuicKeyScheduleExtracted`), `bench/verify/crypto/TlsSansIoExtractedProof.lean` (`TlsSansIoExtracted`)
- **OS/XR** (64 files: 63 tagged `-- @alien-proof: extracted`, 1 untagged in `interlock`)
  - `bench/verify/audio_rt/AdspHelpers.lean`: inline `-- BEGIN EXTRACTED` / `-- END EXTRACTED` block; check: `Makefile` `verify-audio-rt` (`alien-lean --roots` byte-check)
  - `bench/verify/interlock/EmbeddedKitProofs.lean` (untagged; `DspSignalExtracted`, `InterlockExtracted`, `Crc8FrameExtracted`, `PowerBudgetExtracted`); check: `Makefile` `verify-interlock` (`tests/os/run_interlock_verify_test.aln`)
  - Checked by [`bench/verify/os/os_spec_extract.aln`](../../../bench/verify/os/os_spec_extract.aln) + `bench/verify/run_verify.aln` (38 files):
    - `bench/verify/os/AlienOsDesktopEndToEnd.lean` (`OsUiAccessExtracted`, `OsUiHwSmExtracted`, `OsUiProtoSmExtracted`, `OsUiMediaSmExtracted`, `OsUiCompositorExtracted`, `OsUiSessionSmExtracted`), `bench/verify/os/AlienOsWlCert.lean` (`OsNetWlExtracted`)
    - `bench/verify/os/OsAccessObligations.lean`, `bench/verify/os/OsAccessSafety.lean` (`OsAccessExtracted`); `bench/verify/os/OsBootAccessObligations.lean`, `bench/verify/os/OsBootAccessSafety.lean` (`OsBootAccessExtracted`)
    - `bench/verify/os/OsBootCommitSafety.lean`, `bench/verify/os/OsBootCtlSafety.lean`, `bench/verify/os/OsInitSafety.lean`, `bench/verify/os/OsKeystoreSafety.lean` (`OsBootSmExtracted`); `bench/verify/os/OsBootM5Safety.lean` (`OsBootM5SmExtracted`)
    - `bench/verify/os/OsDevAccessObligations.lean`, `bench/verify/os/OsDevAccessSafety.lean` (`OsDevAccessExtracted`); `bench/verify/os/OsNetAccessBridge.lean` (`OsAccessExtracted`, `OsNetAccessExtracted`)
    - `bench/verify/os/OsNetAccessObligations.lean`, `bench/verify/os/OsNetAccessSafety.lean` (`OsNetAccessExtracted`); `bench/verify/os/OsNetBrowserTabSafety.lean` (`OsNetBrowserTabExtracted`)
    - `bench/verify/os/OsNetFreestandingBridge.lean` (`OsNetAccessExtracted`, `ExtractedOsNetFreestanding`); `bench/verify/os/OsNetH3Safety.lean` (`OsNetH3Extracted`); `bench/verify/os/OsNetIpv6Safety.lean` (`OsNetIpv6Extracted`)
    - `bench/verify/os/OsNetQuicSafety.lean` (`OsNetQuicExtracted`), `bench/verify/os/OsNetTcpSafety.lean` (`OsNetTcpExtracted`), `bench/verify/os/OsNetTcpSrvSafety.lean` (`OsNetTcpSrvExtracted`), `bench/verify/os/OsNetTlsNativeSafety.lean` (`OsNetTlsNativeExtracted`)
    - `bench/verify/os/OsNetWlObligations.lean`, `bench/verify/os/OsNetWlSafety.lean` (`OsNetWlExtracted`); `bench/verify/os/OsNetWlV4CompSafety.lean` (`OsNetWlV4CompExtracted`); `bench/verify/os/OsNetWlV4Safety.lean` (`OsNetWlExtracted`, `OsNetWlV4Extracted`)
    - `bench/verify/os/OsUiAccessObligations.lean`, `bench/verify/os/OsUiAccessSafety.lean` (`OsUiAccessExtracted`, `OsAccessExtracted`); `bench/verify/os/OsUiCompositorSafety.lean` (`OsUiCompositorExtracted`); `bench/verify/os/OsUiHwSmSafety.lean` (`OsUiHwSmExtracted`)
    - `bench/verify/os/OsUiMediaSmSafety.lean` (`OsUiMediaSmExtracted`), `bench/verify/os/OsUiProtoSmSafety.lean` (`OsUiProtoSmExtracted`), `bench/verify/os/OsUiSessionSmSafety.lean` (`OsUiSessionSmExtracted`); `bench/verify/os/OsUiV2SmSafety.lean` (`OsUiV2SmExtracted`, `OsBootAccessExtracted`, `OsUiAccessExtracted`, `OsAccessExtracted`)
    - `bench/verify/os/OsWholeSystemObligations.lean`, `bench/verify/os/OsWholeSystemSafety.lean` (`OsWholeSystemExtracted`, `OsAccessExtracted`, `OsNetAccessExtracted`, `OsUiAccessExtracted`, `OsDevAccessExtracted`, `OsBootAccessExtracted`)
  - Checked by `bench/verify/run_verify.aln` + [`bench/verify/check-lean-extraction.aln`](../../../bench/verify/check-lean-extraction.aln):
    - `bench/verify/os_net_extract/OsNetHardeningExtractionProofs.lean` (`OsNetHardeningExtracted`; `NHE1..NHE4`), `bench/verify/os_net_extract/OsNetWlSmExtractionProofs.lean` (`OsNetWlSmExtracted`; `WSME1..WSME4`); `bench/verify/os_net_extract/OsNetWlV4SmExtractionProofs.lean` (`OsNetWlV4SmExtracted`; `WSM4E1..WSM4E4`)
  - `bench/verify/os/OsCapstoneBridge.lean` (`ExtractedUnified`); check: `tests/os/run_os_capstone_verify_test.aln` (`tools/os_unified_extract.aln --check`)
  - `bench/verify/os/extract/S1RefinementProofs.lean` (`ExtractedS1`; check `tests/run_os_extract_lean_test.aln`, `Makefile` `verify-os-extract`), `bench/verify/os/extract/UnifiedRefinementProofs.lean` (`ExtractedUnified`; check `tests/os/run_os_unified_extract_test.aln`, `Makefile` `verify-os-unified-extract`)
  - `--typed` suites, checked by `bench/verify/run_verify.aln` (`Makefile` `verify-os-typed-extract`):
    - `bench/verify/os/typed_extract/OsBootKeystoreTypedProofs.lean`: `OsBootKeystoreTypedExtracted` (`--typed` from `lib/os/keystore.aln` + `lib/os/boot_commit.aln` + `lib/os/vault_sm.aln`; `verify-alienboot`, `BK1..BK15`)
    - `bench/verify/os/typed_extract/OsFsFlashJournalTypedProofs.lean`: `OsFsFlashJournalTypedExtracted` (`--typed` from `lib/os/hal_flash_ej.aln`) + `OsFsFlashJournalSafety` (`verify-alienfs`, `FJE1..FJE15`)
    - `bench/verify/os/typed_extract/OsFsWireTypedProofs.lean`: `OsFsWireTypedExtracted` (`--typed` from `lib/os/fs_wire.aln`; `verify-alienfs`, `FSW1..FSW14`)
    - `bench/verify/os/typed_extract/OsIpcCapTypedProofs.lean`: `OsIpcCapTypedExtracted` (`--typed` from `lib/os/access.aln` + `lib/os/ref_ipc.aln`) + `AlienOSModel` (`verify-os`, `IC1..IC15`)
    - `bench/verify/os/typed_extract/OsNetHardeningTypedProofs.lean`: `OsNetHardeningTypedExtracted` (`--typed` from `lib/os/net_quic_reasm.aln` + `lib/os/net_h2.aln` + `lib/os/net_wl_abi.aln` + `lib/os/net_wpan.aln` + `lib/os/net_wl_failover.aln`) + `OsNet{Hardening,WlSm,WlV4Sm}Safety` (`verify-aliennet`, `NHT1..NHT14`)
    - `bench/verify/os/typed_extract/OsRefKernelTypedProofs.lean`: `OsRefKernelTypedExtracted` (`--typed` from `lib/os/sys.aln` + `lib/os/vfs.aln`) + `AlienOSModel` (`verify-os`, `RK1..RK13`)
    - `bench/verify/os/typed_extract/OsSpecTypedProofs.lean`: `OsSpecTypedExtracted` (`--typed` from `bench/verify/os/os_spec_extract.aln`) + `AlienOSModel` (`verify-os`, `OSP1..OSP15`)
  - Checked by `Makefile` `verify-os-extract` / `verify-os-whole` (11 files):
    - `bench/verify/vault/AlienOsVaultCert.lean`, `bench/verify/vault/OsVaultObligations.lean`, `bench/verify/vault/OsVaultSafety.lean` (`OsVaultExtracted`); `bench/verify/vault/OsVaultExtSafety.lean` (`OsVaultExtExtracted`); `bench/verify/vault/OsVaultPqSafety.lean` (`OsVaultPqExtracted`)
    - `bench/verify/vault/OsVaultStateSafety.lean` (`OsVaultSmExtracted`), `bench/verify/vault/OsVaultV2Safety.lean` (`OsVaultV2Extracted`), `bench/verify/vault/OsVaultV2StateSafety.lean` (`OsVaultV2SmExtracted`); `bench/verify/whole_v2/OsWholeSystemSafetyV2.lean` (`OsWholeSystemExtracted`, `OsAccessExtracted`, `OsNetWlExtracted`, `OsVaultExtracted`)
    - `bench/verify/whole_v3/OsWholeSystemSafetyV3.lean` (`OsWholeSystemExtracted`, `OsAccessExtracted`, `OsNetIpv6Extracted`, `OsNetTcpSrvExtracted`, `OsVaultV2Extracted`, `OsUiV2SmExtracted`)
    - `bench/verify/whole_v4/OsWholeSystemSafetyV4.lean` (`OsWholeSystemV4Extracted`, `OsNetAccessExtracted`, `OsDevAccessExtracted`, `OsVaultPqExtracted`, `OsNetWlV4Extracted`, `OsNetTcpExtracted`, `OsNetTlsNativeExtracted`, `OsNetQuicExtracted`, `OsNetH3Extracted`, `OsBootM5SmExtracted`, `OsUiMediaSmExtracted`, `OsUiSessionSmExtracted`)
- **Mobile/Web/DB** (7 files; tagged `-- @alien-proof: extracted`: `DbMobileExtractedProof.lean`, `MediaProofs.lean`, `TouchExtractedProof.lean`, `TouchKitExtractedProof.lean`)
  - `bench/verify/db/AlienDbExtractedProof.lean` (`AlienDbExtracted`; check `bench/verify/db/check-db-extraction.aln`), `bench/verify/db_mobile/DbMobileExtractedProof.lean` (`DbMobileExtracted`; check `bench/verify/db_mobile/check-db-mobile-extraction.aln`)
  - `bench/verify/game/GameProofs.lean` (`GameExtracted`; check `bench/verify/game/check-game-extraction.aln`), `bench/verify/media/MediaProofs.lean` (`MediaExtracted`; check `bench/verify/media/check-media-extraction.aln`); `bench/verify/privacy/PrivacySafety.lean` (`PrivacyPolicyExtracted`; check `Makefile` `verify-mvc`, live privacy cert re-emission)
  - `bench/verify/touch/TouchExtractedProof.lean` (`TouchExtracted`; check `bench/verify/run_verify.aln` `--touch-extract`), `bench/verify/touch_kit/TouchKitExtractedProof.lean` (`TouchKitExtracted`; check `bench/verify/run_verify.aln` `--touch-kit-extract`)

## Currently Pinned-Model Proof Files (16)

These proof files pair hand-written models with a live `.pins` file, elaborated obligation manifest, or differential planner/conformance harness (6 tagged `-- @alien-proof: pinned-model`, 10 untagged legacy). During legacy header burn-down, each domain adds `-- @alien-proof: pinned-model` plus explicit `-- @alien-pins:` / `-- @alien-diff-harness:` tags.

- **ML/GPU** (11 files)
  - `bench/verify/dw_gpu/DwArenaProofs.lean`: covered by `bench/verify/dw_gpu/diff_planner_check.lean` (itself a live differential planner check, `rfl`)
  - `bench/verify/ml_mobile/MlMobileLayoutProofs.lean`, `bench/verify/ml_mobile/MlMobilePlanProofs.lean`, `bench/verify/ml_mobile/MlMobileQuantProofs.lean`: elaborated obligation SHA-256 manifest via `bench/verify/ml_mobile/check_manifest.aln`
  - `bench/verify/train/TrainArenaProofs.lean`, `bench/verify/train/TrainLoraGrpoProofs.lean`: covered by `bench/verify/train/diff_planner_check.lean` (itself a live differential planner check, `rfl`)
  - `bench/verify/vlm/VlmArenaProofs.lean`, `bench/verify/vlm/VlmGeometryProofs.lean`: 3-way live conformance via `bench/verify/vlm/check_vlm_conformance.aln` + `bench/verify/vlm/diff_planner_check.lean` (itself a live differential planner check, `rfl`, + `check_vlm_conformance.aln`)
- **OS/XR** (1 file: tagged `-- @alien-proof: pinned-model`)
  - `bench/verify/os/AlienOSModel.lean`: `bench/verify/os/AlienOSModel.pins` (8 live `lib/os/sys.aln` `os-right-*` constants + whole-prefix SHA-256) + `tests/run_os_formal_test.aln` (40-case live `lib/os/ref.aln` `ref-cap-derive`/`ref-cap-revoke` <-> Lean 4 `AlienOSModel.lean` `#eval` differential parity + real `cap_derive` escalation source-mutant kill)
- **Mobile/Web/DB** (4 files; `DbMobileProofs.lean` and `verify_touch_theorems.lean` tagged `-- @alien-proof: pinned-model`)
  - `bench/verify/db_mobile/DbMobileProofs.lean`: `bench/verify/db_mobile/DbMobileProofs.pins` + `bench/verify/db_mobile/check-db-mobile-vectors.aln`; `lib/touch/verify_touch_theorems.lean`: `lib/touch/verify_touch_theorems.pins` + `tests/touch/test_wave1c_verify.aln`
  - `bench/verify/web/AlienWebWave7Safety.lean`, `bench/verify/web/AlienWebWave8Safety.lean`: `bench/verify/web/AlienWebWave7Safety.pins` / `bench/verify/web/AlienWebWave8Safety.pins` + generated differential vectors

## Tagged Design-Spec Proof Files (16)

Explicitly tagged `-- @alien-proof: design-spec`: they formalize abstract protocol, architecture, or model-level security specifications rather than extracted `.aln` implementations or runtime-pinned hardware models.

- **OS/XR** (14 files)
  - Abstract specs over pinned `AlienOSModel`, with guards extracted in `OsRefKernelTypedProofs.lean` (live `lib/os/sys.aln` + `lib/os/vfs.aln`) and `OsSpecTypedProofs.lean` (Layer-0 spec-mirror from `bench/verify/os/os_spec_extract.aln`):
    - `bench/verify/os/CapProofs.lean`: capability attenuation, revocation, confinement (T1/T2); rights/counter guards (live) + epoch/clamping guards (spec-mirror)
    - `bench/verify/os/FrameProofs.lean`: physical-frame ownership and W^X exclusivity (T4/T5); spec-mirror bitmap/conservation/W^X guards
    - `bench/verify/os/IpcProofs.lean`: IPC channel capability and message delivery (T6/T7); spec-mirror SPSC ring/slot guards
    - `bench/verify/os/MovePageProofs.lean`: zero-copy move-page atomic transfer and detachment (T8..T14); spec-mirror `access_page` 5-way dispatch
    - `bench/verify/os/KernelInvariants.lean`: whole-kernel inductive safety, partition isolation, runtime invariants (T3, T15..T38); rights/path guards (live) + generation/reclaim guards (spec-mirror)
  - `bench/verify/os/extract/ConcurrentSmpProofs.lean`: concurrent SMP spinlock, IPI TLB shootdown, page-table invariants (`examples/alien_os/smp_net_x64/net_emit.aln` uses `fence-rw`, pending `alien-lean --alien-s` fence lowering)
  - `bench/verify/os/OsFsFlashJournalSafety.lean`: AOSEJ2 v2.6 restart-closure, torn-write budget, commit-order protocol (EJ1..EJ8; companion BFS model check in `run_flash_journal_model_check.aln`; live `lib/os/hal_flash_ej.aln` geometry/record/fence/error-selector guards extracted and bridged to `PoolInv`/`keyBlockWriteAdmit`/terminal-RO selector in `OsFsFlashJournalTypedProofs.lean`)
  - Protocol-level state-machine specs whose extracted runtime constant/helper correspondence is proved separately:
    - `bench/verify/os/OsNetHardeningSafety.lean`: QUIC OOO reassembly, HPACK Huffman/header/dynamic-table, SYN-cookie (NH1..NH18; `OsNetHardeningExtractionProofs.lean`)
    - `bench/verify/os/OsNetWlSmSafety.lean`: wireless v3 RadioGate, BLE handle/TX-gate, WPAN counter, WWAN sequence (WSM1..WSM20; `OsNetWlSmExtractionProofs.lean`)
    - `bench/verify/os/OsNetWlV4SmSafety.lean`: wireless v4 multi-peripheral BLE, vault bond, failover (WSM4_1..WSM4_10; `OsNetWlV4SmExtractionProofs.lean`)
  - `bench/verify/vault/OsVaultLockDag.lean`: Vault 5-lock DAG acyclicity and deadlock-freedom theorem
  - Standalone parametric contract proofs: `bench/verify/audio_rt/AdspPhase2.lean` (RT audio ring, DSP scheduler), `bench/verify/audio_rt/AdspPhase3.lean` (RNNoise, Opus, Win64, CLAP, MPE, GEMV ABI), `bench/verify/audio_rt/AdspWave345.lean` (RT audio Wave 3-5 scheduler, lock-free)
- **Mobile/Web/DB** (1 file): `lib/browser/verify_sec_theorems.lean`: model-level AlienBrowser security proofs (capability lattice, pixel budget, BIPC stream bounds, V12 admission invariants)
- **Core/ACR** (1 file): `bench/verify/acr/LifecycleWave2Safety.lean`: Issue #7 Wave 2 ACR lifecycle design models with negative controls (atomic spawn-link no-orphan and exit-reason propagation, amortized dead-watcher monitor sweep bound with descriptor-keyed registration identity, node creation epoch non-aliasing, packed (epoch, id) allocation with check-and-insert publication, per-actor node overflow isolation without byte-budget reservation)

## Currently Unpinned Legacy Hand-Written Models & Design-Specs (83)

Grouped by owning Domain Sub-Orchestrator with each file's target burn-down tier (`extracted` for pure `.aln` logic, `pinned-model` for runtime/C11/hardware/GPU models, `design-spec` for abstract protocol/math/architecture theorems); parentheses give the rationale.

### Core/ACR & Compiler (45 files: 7 `extracted`, 28 `pinned-model`, 10 `design-spec`)

- **`extracted`**: `bench/verify/acr/CrdtSec.lean` (pure `.aln` CRDT strong eventual consistency in `lib/store/crdt.aln`), `bench/verify/acr/QuicH2Safety.lean` (QUIC/HTTP2 state logic; wire codecs already extracted), `bench/verify/acr/RaftSafety.lean` (Raft election/log-matching in `lib/store/raft.aln`), `bench/verify/acr/RaftWalMembershipSafety.lean` (Raft WAL, joint membership)
  - `bench/verify/otel/OtelContextProofs.lean` (W3C Trace Context and Baggage in `lib/otel/core.aln`), `bench/verify/otel/OtelProtoProofs.lean` (OTLP v1.3.2 wire encoding in `lib/otel/`), `bench/verify/otel/OtelSamplerProofs.lean` (OTel sampler decisions in `lib/otel/`)
- **`pinned-model`** (runtime constants unless noted): `bench/verify/acr/A64PreemptSafe.lean` (AArch64 preemption safepoint ABI, register frame), `bench/verify/acr/AdaptiveNurseryEpollH3Safety.lean` (nursery, epoll, H3 pool), `bench/verify/acr/ChaseLevDequeSafety.lean` (work-stealing deque layout, capacity)
  - `bench/verify/acr/DirectHandoff.lean` (ACR direct handoff scheduler invariants), `bench/verify/acr/DirtyIoOffloadSafety.lean` (dirty I/O pool queue, state tags), `bench/verify/acr/GcSemiSpaceSafety.lean` (two-generation semi-space GC layout), `bench/verify/acr/PreemptSafe.lean` (x86-64 preemption safepoint ABI, stack)
  - `bench/verify/acr/SlabDetachment.lean` (slab allocator detachment), `bench/verify/acr/TemplateDeltaLaneSafety.lean` (template/delta lane framing), `bench/verify/acr/TreeShakePoolSafety.lean` (pool tree-shaking layout), `bench/verify/acr/UringPbufSafety.lean` (Linux `io_uring` provided-buffer ring layout)
  - `bench/verify/acr/UringSendZcSafety.lean` (Linux `io_uring` zero-copy send ring lifecycle), `bench/verify/alien_actor_sandbox_proofs.lean` (Linux seccomp-bpf, FD-table isolation), `bench/verify/alien_gc_hamt_proofs.lean` (GC and HAMT bitmask/layout)
  - `bench/verify/alien_opt_rules.lean` (E-graph algebraic rewrite laws cross-checked via `opt_law_obligations.aln`), `bench/verify/alien_security_invariants.lean` (W^X, capability bitmasks, security constants), `bench/verify/otel/OtelRingModel.lean` (wait-free SPSC span ring ABI, capacity)
  - `bench/verify/tv/TvCheckAlloc.lean` (Rideau-Leroy register-allocation validator + TV differential suite), `bench/verify/tv/TvCheckReshape.lean` (origin-map CFG-reshaping validator + TV differential suite), `bench/verify/tv/TvWasmDecode.lean` (Wasm32 opcode, LEB128 decoder)
  - Pinned to `tests/tv/tv_diff_fidelity_test.aln`: `bench/verify/tv/TvStage1.lean` (Stage-1 AIR-H to AIR-L validator), `bench/verify/tv/TvStage2.lean` (Stage-2 AIR-L to MIR), `bench/verify/tv/TvStage3Wasm.lean` (Stage-3 Wasm32)
  - `bench/verify/tv/x86/X64Bridge.lean` (MIR-to-x86-64 bridge pinned to live TV encoder differential vectors), `bench/verify/tv/x86/X64Decode.lean` (x86-64 decoder opcodes), `bench/verify/tv/x86/X64Elf.lean` (packed ELF64 header, program-header layout); `bench/verify/tv/x86/X64Encode.lean` (x86-64 encoder), `bench/verify/tv/x86/X64Mir.lean` (concrete x86-64 MIR lowering)
- **`design-spec`** (abstract): `bench/verify/acr/AcrProtocols.lean` (ACR actor protocol safety), `bench/verify/acr/SessionSafety.lean` (session-type protocol safety), `bench/verify/alien_compiler_proofs.lean` (compiler pass translation validation)
  - `bench/verify/alien_macro_proofs.lean` (hygienic `defmacro` staging soundness), `bench/verify/alien_s/DualBodyLeafContract.lean` (dual-body verified hardware leaf refinement contract), `bench/verify/c_model_proofs.lean` (C11 machine-model Workload 5 benchmark spec)
  - `bench/verify/tv/TvCompose.lean` (end-to-end TV stage composition), `bench/verify/tv/TvSemantics.lean` (AIR/MIR/Wasm operational semantics), `bench/verify/tv/x86/X64Sem.lean` (x86-64 ISA subset semantics), `bench/verify/tv/x86/X64Syntax.lean` (x86-64 instruction AST)

### Quality/Crypto (10 files: 5 `extracted`, 0 `pinned-model`, 5 `design-spec`)

- **`extracted`** (pure `.aln`): `bench/verify/crypto/MlDsaProofs.lean` (ML-DSA sign/verify beyond `MlDsaNttExtracted`), `bench/verify/crypto/QuicTlsStateProofs.lean` (QUIC/TLS handshake state machine; key schedule already extracted), `bench/verify/crypto/SlhDsaProofs.lean` (SLH-DSA)
  - `bench/verify/crypto/TlsAndAsn1Proofs.lean` (TLS/ASN.1 logic; wire parsers already extracted in `tls13_checked`/`asn1_checked`), `bench/verify/playground/PlaygroundGuardProofs.lean` (playground guard, resource-cap policy)
- **`design-spec`** (mathematical reference spec imported by the named extracted proof): `bench/verify/crypto/ChaChaGhashAesProofs.lean` (`AesCtExtractedProof.lean`, `ChaChaGhashExtractedProof.lean`), `bench/verify/crypto/Ed25519Proofs.lean` (`Scalar25519ExtractedProof.lean`)
  - `bench/verify/crypto/Field25519Proofs.lean` (`Field25519ExtractedProof.lean`), `bench/verify/crypto/MlKemProofs.lean` (`MlKemNttExtractedProof.lean`), `bench/verify/crypto/Poly1305Proofs.lean` (`Poly1305ExtractedProof.lean`)

### ML/GPU (21 files: 2 `extracted`, 14 `pinned-model`, 5 `design-spec`)

- **`extracted`**: `bench/verify/fsm/AlienFSM/Bitmask.lean` (pure `.aln` hybrid sparse/dense bitmask engine in `ext/ml/fsm/`), `bench/verify/fsm/AlienFSM/RollbackSpeculative.lean` (UndoJournal, speculative tree verifier in `ext/ml/fsm/`)
- **`pinned-model`** (constants): `bench/verify/diffusion/DiffusionProofs.lean` (CUDA DiT/FLUX schedule, static VRAM slab), `bench/verify/dw_gpu/DwHashJoinProofs.lean` (partitioned hash-join bucket, layout), `bench/verify/dw_gpu/DwPqQuantProofs.lean` (IVF-PQ codebook, LUT)
  - `bench/verify/dw_gpu/DwRadixBoundsProofs.lean` (8-bit/11-bit onesweep radix sort histogram bounds), `bench/verify/ml/ArenaPlanProofs.lean` (ML static VRAM arena alignment, offsets), `bench/verify/ml/PureAlnGpuProofs.lean` (Pure-Alien GPU P2-W1 GIR v2 ISA matrix, SMEM swizzle, ptxas route)
  - `bench/verify/ml/QuantBoundProofs.lean` (INT4/INT8/FP8 scale, range), `bench/verify/ml/RecSysProofs.lean` (RecSys/HSTU/DLRM tiling, batching), `bench/verify/ml/ServingSafetyProofs.lean` (AlienServe radix cache, KV page table, admission)
  - `bench/verify/moe/MoeDispatchProofs.lean` (MoE zero-atomic dispatch buffer bounds, offsets), `bench/verify/moe/MoeRouterProofs.lean` (MoE top-K router, expert capacity), `bench/verify/moe/MoeTileProofs.lean` (Ampere/Hopper GEMM/WGMMA tile, SMEM layout)
  - `bench/verify/moe/MoeWorkspaceProofs.lean` (MoE static workspace slab layout), `bench/verify/serve_scale/TpShardArenaProofs.lean` (multi-GPU TP shard VRAM arena partitioning)
- **`design-spec`** (abstract): `bench/verify/dw_gpu/DwRelSemanticsProofs.lean` (relational operator equivalence), `bench/verify/fsm/AlienFSM/Audit.lean` (axiom-audit aggregator over `AlienFSM.{Spec,Bitmask,RollbackSpeculative}`), `bench/verify/fsm/AlienFSM/Spec.lean` (DPDA, VocabTrie)
  - `bench/verify/ml/SpecDecodeProofs.lean` (speculative decoding acceptance distribution), `bench/verify/serve_scale/TpCollectiveProtocolProofs.lean` (multi-GPU TP collective protocol safety)

### OS/XR Remaining Legacy Backlog (1 file in `interlock`; 0 untagged in `os/`, `os_net_extract/`, `vault/`, `whole_v2..4/`, `audio_rt/`)

- All 67 proof files across `bench/verify/os/` (52), `bench/verify/os_net_extract/` (3), `bench/verify/vault/` (9), and `bench/verify/whole_v2..4/` (3) are explicitly tagged with `-- @alien-proof:`:
  - 55 `extracted` (incl. `bench/verify/os_net_extract/OsNet{Hardening,WlSm,WlV4Sm}ExtractionProofs.lean`); 1 `pinned-model` (`AlienOSModel.lean` + `AlienOSModel.pins`).
  - 11 `design-spec`: `CapProofs.lean`, `FrameProofs.lean`, `IpcProofs.lean`, `MovePageProofs.lean`, `KernelInvariants.lean`, `ConcurrentSmpProofs.lean`, `OsFsFlashJournalSafety.lean`, `OsNetHardeningSafety.lean`, `OsNetWlSmSafety.lean`, `OsNetWlV4SmSafety.lean`, `OsVaultLockDag.lean`.; `OsAccessSafety.lean` has a pre-existing `AValModel` synthesis error on `main` tracked separately.
- The 4 `audio_rt` files are explicitly tagged (`AdspHelpers.lean` `extracted`; `Adsp{Phase2,Phase3,Wave345}.lean` `design-spec`).
- Only untagged unpinned OS/XR file: `bench/verify/interlock/InterlockFsm.lean`, target `design-spec` (abstract sensor-interlock FSM reference spec refined by `EmbeddedKitProofs.lean`).

### Mobile/Web/DB Remaining Legacy Backlog (6 files: 5 `extracted`, 1 `pinned-model`, 0 `design-spec`)

- `lib/browser/verify_sec_theorems.lean` (tagged `design-spec`) and `lib/touch/verify_touch_theorems.lean` (tagged `pinned-model`) are listed above.
- **`extracted`** (pure `.aln`): `bench/verify/db/AlienDbSafety.lean` (AlienDB MVCC/WAL/AQL; partial extraction in `AlienDbExtractedProof.lean`), `bench/verify/dw/DwOptProofs.lean` (AlienDW query optimizer, pushdown rules)
  - `bench/verify/mvc/AlienMvcSafety.lean` (AlienMVC routing, auth, sync), `bench/verify/web/AlienWebSafety.lean` (AlienWeb HTTP, SafeHtml, RPC), `bench/verify/web/AlienWebWave6Safety.lean` (AlienWeb Wave 6 session, CSRF, stream guards)
- **`pinned-model`**: `bench/verify/web/AlienWebWave75Safety.lean` (AlienWeb Wave 7.5 protocol guards; align with Wave 7/8 `.pins` + vector harness)
