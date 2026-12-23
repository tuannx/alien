# AlienOS Desktop Shell Persistent AlienFS and Cross-Node Merkle Space Sync over AlienNet

- **Status:** Shipped / Archived Historical Design Record (implemented in `51eeefd1a` and extended by [Desktop AlienFS Interactive UI & Live Sync V2](alien-os-desktop-fs-sync-v2-design.md); see canonical live docs in [`docs/os-desktop.md`](../../os-desktop.md) and [`docs/os.md`](../../os.md)).
- **Target Project:** AlienOS (`T3-Wasm` Desktop Shell + `T2`/`T3-HW` Verified Sync).
- **Companion Specifications:** [AlienFS & Proven Access](alien-fs-proven-access-design.md), [AlienOS Desktop Shell](alien-os-desktop-shell-design.md), [AlienOS Networking & Proven Egress](alien-os-networking-design.md).

---

## 1. Scope, Goals, and Non-Negotiable Constraints

Defines two cleanly separated layers:
1. **Kernel-side persistent AlienFS for `T3-Wasm` Desktop Shell:** `lib/os/fs_desktop.aln`, `examples/alien_os/desktop/desktop_wasm.aln`, and browser persistence bridge `desktop_fs_bridge.mjs` reusing `examples/alien_os/web_fs_persist.mjs`.
2. **Pure sans-I/O cross-node authenticated Merkle Space sync over AlienNet (`AOSYNC1`):** `lib/os/fs_net_sync.aln` composing `lib/os/fs_sync.aln` with `lib/os/net_*` on `T2` / `T3-HW`.

Hard constraints: zero `src/` edits, `CRYPTO_HITS = 0`, zero edits to `lib/os/ui_svc.aln` or `lib/os/ui_service.aln`, zero `os.fs_*`/`os.net_*` imports in the 6 production desktop apps, `0` Wasm imports and pinned 18-export ABI on `alien_os_desktop.wasm`, and full preservation of AlienFS/AlienNet/Desktop modularity and E2E gates.

---

## 2. Layered Architecture, Trust Boundaries, and Storage Threat Model

Four concentric layers:
1. Six pure `--caps none` production apps (`examples/alien_os/desktop/apps/`) talking strictly via `os-trap`.
2. Pure kernel-side `lib/os/fs_desktop.aln` (`<= 1,000` LOC) owning `FsStore` + `SimMedia` and emitting `DesktopCatalogProjection`.
3. Browser host shim (`desktop_host.mjs` holding ES-private `#hostToken` + `desktop_fs_bridge.mjs` over OPFS `AOSOPFS1` A/B / IndexedDB strict / Memory fallback).
4. Opt-in pure `lib/os/fs_net_sync.aln` (`<= 1,200` LOC, `T2`/`T3-HW` only, excluded from `T0`/`T1`/`T3-Wasm`).

### 2.1 Browser Storage Threat Model (v1 Plaintext `T3-Wasm`)

Plaintext browser origin storage is trusted for confidentiality and anti-rollback freshness (whole-image replay by a hostile browser storage actor is an explicit v1 non-goal); the kernel and bridge protect against torn frames, corruption, truncation, policy drift, and cross-session handle replay, with durability established only after `backend.save()` resolves and `host_fs_mark_persisted` confirms `(store_uuid, fs_boot_id, dirty_seq, image_sha256)`.

---

<a id="3-kernel-side-desktop-alienfs-adapter-libos_fs_desktopaln"></a>
## 3. Kernel-Side Desktop AlienFS Adapter (`lib/os/fs_desktop.aln`)

### 3.1 Module Header, Direct Imports, and LOC Budget

Pure `--caps none --strict-types` (`<= 1,000` LOC); exact 10-module direct/transitive import closure (`result`, `str`, `os.sys`, `os.access`, `os.access_profiles`, `os.fs_wire`, `os.fs_log`, `os.fs_store`, `os.fs_core`, `os.fs_query`), forbidding all `os.ui*`, `os.fs_{sync,crypto*,compat}`, `crypto*`, `os.net_*`, media, browser, and POSIX modules.

### 3.2 Persistent Desktop Spaces, Boot Profile, and Proven Access Policy

Registers all 7 desktop domains (`1, 2, 3, 5, 6, 11, 14`) and provisions 3 persistent plaintext `SimMedia` Spaces (`4 KiB` erase block, `256 KiB..1 MiB` usable image) via one unified profile (`os-fs-desktop-boot-spaces` + `os-fs-desktop-boot-grants`):
- Space 1 `user_photos` (`owner = 3 files`, `min_cls = 3`, `allowed_sinks = 7`, `sync_enabled = nil`, `max_bytes = 96 KiB`).
- Space 2 `user_notes` (`owner = 3 files`, `min_cls = 3`, `allowed_sinks = 7`, `sync_enabled = nil`, `max_bytes = 48 KiB`).
- Space 3 `app_state` (`owner = 2 init`, `conf_cls = 2`, `allowed_sinks = 7`, `sync_enabled = nil`, `max_bytes = 48 KiB`).
Least-privilege boot grants (`sink_mask = 7`, zero `sink_mask = 63` caps) are discovered dynamically from `(fsstore-cap-table st)` after mount rather than hardcoding slot indices.

### 3.3 Adapter State Model (`DesktopFsState`) and `media_changed` Tracking

Immutable `DesktopFsState` stored in kernel map `g["fs"]` tracking `store`, `quarantine-sb`, `be`, `usable-bytes`, `store-uuid`, `dirty-seq`, `media-changed`, and mount phase (`awaiting_restore`, `mounted_pending_persist`, `writable`, `degraded_ro`, `quarantined_ro`).

### 3.4 Boot, Cold-Reload, First-Boot Seeding, and `DesktopCatalogProjection`

Supports fresh format + seeding (`os-fs-desktop-boot-fresh`), cold reload mount (`os-fs-mount`) with monotonic `fs_boot_id`, replay-only `force_ro_quarantine`, and pure `DesktopCatalogProjection` snapshots synced into `UiKernelState` by `desktop_wasm.aln`.

### 3.5 AlienFiles Operations and Exact Semantics

Provides `afs_query`, `afs_read` (windowed raw slices), `afs_put` (hex-decoded bounded payloads), atomic CoW `afs_rename`, `afs_tag`, `afs_del`, snapshots/rollbacks, and bounded log compaction within Space quotas.

### 3.6 Security Inspector Metadata Inspection and TCB-Confirmed Revocation

Exposes read-only metadata/provenance telemetry to `sec-inspector` (`dom = 11`) and executes challenge-confirmed `os-fs-cap-revoke` / `os-fs-revoke-space` via kernel supervisor caps (`dom = 1`).

### 3.7 Canonical Error Taxonomy and Translation

Maps every AlienFS failure deterministically onto canonical `lib/os/sys.aln` error codes (`ERR_PERM`, `ERR_RIGHTS`, `ERR_RO`, `ERR_STALE`, `ERR_REVOKED`, `ERR_CORRUPT`, `ERR_LIMIT`, `ERR_ARG`, `ERR_STATE`).

---

## 4. Desktop Kernel ABI (`desktop_wasm.aln`) and Host Persistence Bridge

### 4.1 Wasm Exports, Boot/Clock Lifecycle, and Re-Boot Invariants

- Preserves exact Wasm32 ABI: `0` imports, `1` memory (`128..4096` pages), exact 18-export allowlist (`memory`, `os_k_boot`, `os_k_exec`, `os_k_read`, plus 14 runtime support exports).
- Enforces separate CSPRNG `host_nonce` and `fs_nonce` (64 lowercase hex chars), four separated clocks/IDs (`ui_boot_id`, `fs_boot_id`, monotonic `now_ms`, display `wall_ms`), and mutually exclusive `fs_mode = "live"` vs legacy `"demo_fixture"` (never mixing fixture and live persistent state).

### 4.2 Strictly Separated App-Endpoint `afs_*` Ops vs Host-Control Persistence Ops

- App ops use `afs_*` (never lock-exempt, zero caller-supplied `caller_dom`/`slot`, mandatory scheduling-gap watchdog prelude, `SINK-LOCAL = 1` delivery) with dedicated even-handle `fs_app_resps` records re-checking live mount phase, unlock state, `space_gen` / `policy_epoch` / `cid`, and cap epochs at `os_k_read` delivery time (cleared immediately on lock, SAK, quarantine, revocation, or reboot).
- Host-control persistence ops (`host_fs_*`) are strictly host-authenticated via `#hostToken` and odd-handle `fs_slice_resps`.

### 4.3 Atomic Catalog Replacement, Tile-Job Authority Pinning, and Cross-Subsystem Provenance Sync

`desktop_wasm.aln` atomically replaces `fs-catalog`, invalidates stale `tile_job_auth` entries on Space mutations/revocations, and synchronizes `FsStore` <-> `UiKernelState` provenance tuples without modifying `lib/os/ui_svc.aln`.

### 4.4 Host Persistence Bridge (`desktop_fs_bridge.mjs`, `desktop_host.mjs`, `web_fs_persist.mjs`)

Streams dirty image slices out via `WasmDesktopKernel.readFsSlice()` (never exposing `#hostToken`), persists atomically through `OpfsPersistBackend` (`AOSOPFS1` A/B with CRC-32C) / `IdbPersistBackend` (`durability: "strict"`) / `MemoryPersistBackend`, writes crash-safe write-ahead quarantine intent before quarantine transitions, and confirms receipts via `host_fs_mark_persisted`.

### 4.5 v1 Endpoint Producer/Consumer Scope vs Deferred Worker Compilation

Main-thread browser v1 runs over IndexedDB strict (with OPFS A/B tested on worker/host fixtures); dedicated Storage Worker OPFS sync-handle execution is tracked as follow-up work.

---

<a id="5-cross-node-authenticated-merkle-space-sync-over-aliennet-libos_fs_net_syncaln"></a>
## 5. Cross-Node Authenticated Merkle Space Sync over AlienNet (`lib/os/fs_net_sync.aln`)

### 5.1 Module Header, Direct Imports, and LOC Budget

Pure sans-I/O `--caps none --strict-types` (`<= 1,200` LOC); exact 13-module direct import allowlist (`result`, `str`, `ct`, `os.access`, `os.fs_{wire,store,core,sync}`, `os.net_{abi,access,core_state,core,core_pipe}`), forbidding `os.sys`, `crypto*`, `os.fs_desktop`, `os.ui*`, and effectful net adapters.

### 5.2 `AOSYNC1` Length-Framed Versioned Wire Protocol

Each frame is a 36-byte header (`"AOSYNC1"`, `ver = 1`, `msg_type in 1..8`, `flags`, `reserved = 0`, 16-byte `session_nonce` checked via `ct/ct-eq`, per-direction monotonic `frame_seq`, `payload_len <= 262,104 B`),
followed by a typed payload (`MSG-HELLO`, `MSG-HELLO-ACK`, `MSG-MANIFEST-REQ`, `MSG-MANIFEST-RESP`, `MSG-CID-DIFF-REQ`, `MSG-BLOB-CHUNK <= 65,536 B`, `MSG-SYNC-ACK`, `MSG-ERROR`) + 4-byte Castagnoli CRC-32C trailer.
Strict lockstep round progression, partial-frame EOF failure (`ERR_NET_RESET`/`ERR_NET_PROTO`), and fresh `session_nonce` reset on reconnect.

### 5.3 Peer Authentication, Authoritative Broker Gates, and Joint Provenance Lattice

Establishes peer identity via supervisor-owned `SyncPairedChannelFixture` / `SyncChannelBinding` (`auth_verified == t`, `net-source-live-p`, refusing `OP-KIND-FLOW` handles and loopback sync in v1) and derives authoritative `sink_bit` strictly from `connrecord-sink` (never peer `MSG-HELLO`).
Enforces `tls_mode == 2` and `SINK-NET-EXTERNAL = 16` on external zones (refusing `CLS-SENSITIVE` external sync across four independent defense layers) and propagates provenance monotonically through `os-acc-hwm-recv`.

### 5.4 Protocol State Machine, Canonical Manifest Decoding, Iterative Merkle Walk, and Crash-Safe ACK Recovery

Decodes canonical `AOSSYNC1` manifests, performs bounded iterative top-down Merkle CID diff rounds (`16..256` CIDs/round), stages verified content-addressed blobs before atomic Space import, and commits `MSG-SYNC-ACK` watermarks crash-safely.

### 5.5 Hard Caps, Supported Envelope, and Constant-Time Scope

Bounds frame payloads (`262,104 B`), blob chunks (`65,536 B`), manifest fragments, rounds, and error details (`<= 256 B`); compares `session_nonce` and digests via `ct/ct-eq`.

### 5.6 Transport Scope (v1 Verified In-Process Channel vs Deferred Live Transports)

Verified in v1 over deterministic paired in-process AlienNet broker channels; live external duplex TLS transport wiring builds on AlienNet v2/v3.

---

## 6. Profile, Modularity, and Footprint Invariants

### 6.1 AlienFS Profile & Composed Root Audits (`tests/run_os_fs_modularity_test.aln`)

Enforces `lib/os/fs_desktop.aln <= 1,000` LOC, `lib/os/fs_net_sync.aln <= 1,200` LOC, exact import allowlists, and `0 B` leakage into `T0`/`T1`/`T1-Enc`.

### 6.2 AlienNet Profile Closure Compliance (`tests/os/net/run_os_net_modularity_test.aln`)

Preserves all AlienNet closure manifests unchanged with zero `os.fs_net_sync` leakage into base profiles.

### 6.3 Desktop TCB and Production App Purity Compliance

Enforces zero `os.fs_*`/`os.net_*` imports in all six production desktop apps and zero edits to `os.ui_svc`/`os.ui_service`.

### 6.4 Footprint Budget and Pre-Build Estimates

Keeps `alien_os_desktop.wasm` within its pinned Wasm32 memory/size envelope and `desktop_host.mjs <= 1,500` LOC.

### 6.5 Pinned Golden Artifacts and Zero-Drift Checklist

Preserves legacy `"demo_fixture"` golden digests (`EXPECTED_AOSD1`, `EXPECTED_LOCK_512X300_SHA`, `EXPECTED_UNLOCK_512X300_SHA`) bit-for-bit alongside live-mode tests.

---

## 7. End-to-End Verification and Test Plan (`tests/run_alienfs_desktop_sync_test.aln`)

### 7.1 Test Harness Structure, Gate Wiring, and No-Skip Browser Release Gate

Wired into `tests/run_alienfs_desktop_sync_test.aln` and `tests/web/desktop_fs_sync_e2e.aln` covering Groups A through G.

### 7.2 Group A: Wasm32 Persistence Reload, Clock/Boot Monotonicity, Mode Isolation, and End-to-End Handle Fencing

Verifies 0-import / 18-export Wasm ABI, monotonic `ui_boot_id`/`fs_boot_id`/`now_ms`, `"live"` vs `"demo_fixture"` isolation, and delivery-time `fs_app_resps` reauthorization.

### 7.3 Group B: Crash-Safe Write-Ahead Quarantine Intent, OPFS A/B & Media-Level AOSB/AOSLOG1 Recovery Fixtures, and Corrupt Fallback

Verifies A/B CRC-32C torn-write fallback, AOSB mirror recovery, and quarantine-intent durability.

### 7.4 Group C: AlienFiles Mutations, Atomic CoW Replacement Rename, Compaction Headroom (256 KiB & 1 MiB), Snapshots & Rollback

Verifies `afs_*` CRUD, atomic rename, compaction headroom, snapshots, and rollback.

### 7.5 Group D: Security Inspector Inspection, Provenance Transfer, Challenge-Confirmed Revocation, and Tile-Job Authority Retirement

Verifies inspector telemetry, provenance sync, confirmed revocation, and stale tile-job rejection.

### 7.6 Group E: `CLS-SENSITIVE` External Sync Refusal and Post-Staging / Post-Queue Revocation (4-Layer Defense-in-Depth)

Verifies 4-layer refusal of `CLS-SENSITIVE` external sync and immediate revocation abort across staged/queued transfers.

### 7.7 Group F: 2-Node Authenticated Merkle Space Sync, Separate Zero-Taint Dedup vs Mixed-Class Clamping, Two-Phase ACK & Protocol Tamper Fixtures

Verifies 2-node `AOSYNC1` Merkle sync, deduplication, mixed-class provenance clamping, crash-safe ACK, and malformed/replayed/truncated frame rejection.

### 7.8 Group G: Static Modularity, Pure App Closure, and Full Diff Gate Commands

Verifies all modularity, purity, format, and doc-link checks.

---

## 8. Implementation Wave Plan and Verification Checklist

Landed in `51eeefd1a` on `main` and extended by [Desktop AlienFS Interactive UI & Live Sync V2](alien-os-desktop-fs-sync-v2-design.md).
