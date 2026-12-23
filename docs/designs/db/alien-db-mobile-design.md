<p>
<picture>
<source media="(prefers-color-scheme: dark)" srcset="../../assets/alien-db-icon-dark.svg">
<source media="(prefers-color-scheme: light)" srcset="../../assets/alien-db-icon.svg">
<img src="../../assets/alien-db-icon.svg" alt="AlienDB icon" width="44">
</picture>
</p>

# AlienDB Mobile: Local-First Database and Instant Search SDK (Design)

- **Status**: Approved (v33, maintainer decision per [`docs/design-review.md`](../../design-review.md), with post-v33 `ADML` trailing-CRC and `none`-mode amendments). Gate G-ADAPTER is closed in [`alien-db-mobile-storage-design.md`](alien-db-mobile-storage-design.md).
- **Scope**: `lib/db_mobile/`, `ext/db_mobile/`, `tests/db_mobile/`, `bench/db_mobile/`, `bench/verify/db_mobile/`.
- **Reuses (read-only)**: [`lib/db/`](../../../lib/db/) (`db.types`, `db.store`, `db.aql` operators, `db.vector` ), [`lib/db/embed_wasm_wal.aln`](../../../lib/db/embed_wasm_wal.aln) frame rules, [`lib/db/backup_enc.aln`](../../../lib/db/backup_enc.aln) (`ADBE`). Oracles only: `db.fts`, [`lib/store/crdt.aln`](../../../lib/store/crdt.aln) , [`lib/store/crdt_rga.aln`](../../../lib/store/crdt_rga.aln) ,
  [`lib/touch/offline_sync.aln`](../../../lib/touch/offline_sync.aln) .
- **Owner gates (Section 15)**: Runtime handles (`R1`) and external byte views (`R2`); Cryptography (`Section 10`); AlienDB HNSW snapshot codec and AQL row-source interface. Untouched without owners: `lib/db/`, `lib/touch/`, `lib/store/crdt*`, `src/`, `lib/crypto*`.

## Contents

1. Summary
2. Goals and Non-Goals
3. Baseline: What Exists Today (Measured)
4. Architecture Overview
5. Embedding: Keeping State Across the C ABI and Wasm
6. Engine and Storage
7. Instant Search (Search-as-You-Type)
8. Vector Search (Opt-In, Local Only)
9. Local-First Sync
10. Encryption (Requirements and Questions for the Cryptography Owners)
11. Size Plan
12. Performance Targets and Benchmark Methodology
13. Verification and Testing
14. Module Plan and Repository Layout
15. Delivery Plan, Owner Gates and Fallbacks
16. Risks
17. Open Questions
18. Appendix: Reproducing the Baseline Measurements

## 1. Summary

AlienDB Mobile is one embedded local-first database SDK for iOS, Android, and Web: typed tables, transactions, instant BM25 search-as-you-type over 100,000+ records, opt-in local HNSW vector search, and state-based LWW-register CRDT sync. Five core decisions govern the design:

- **Pure engine core (`--caps none`) + thin shells:** Single state machine `step : (EngineState, Request) -> (EngineState, Response)`; C/Swift/Kotlin/TS shells own I/O, threads, clock, and CSPRNG.
- **Stage, persist, publish:** Each transaction is one `ADML` frame; readers, live queries, and sync peers observe commits only after persistence.
- **Thread-confined library handles (`R1`):** Native `--lib` keeps live heap state in a per-thread GC-rooted table; Web uses `ffi-state-get/set` until `R1` lands.
- **Immutable segments + small mutable delta:** Checkpoints write immutable `ADMS` segments at one durable cut; later writes live in logs and bounded deltas (`bytes-*-at` ready for `R2`).
- **HLC LWW-register CRDT sync:** State-against-state reconciliation via per-table 120-bit fingerprint radix trees.

## 2. Goals and Non-Goals

- **Goals:**
  - Platforms: iOS 17+ (arm64), Android API 26+ (arm64-v8a, 16 KiB pages), Web (`wasm32` dedicated Worker with OPFS `FileSystemSyncAccessHandle`, `--wasm-no-eh`, Wasm tail calls required per [multi-target guide](../../multi-target.md)).
  - Features & quality: typed tables (`i64` PK, secondary indexes, single-writer snapshot txns, single-table AQL pipelines), instant BM25 prefix search, opt-in local HNSW + hybrid RRF, transport-agnostic sync, live queries, **150 KiB** gzip `full` target, parity/leadership vs SQLite FTS5/GRDB/Room/Realm, fail-closed crash recovery.
- **Non-Goals:** SQL execution (`db.sql_render`), new crypto, sync servers/auth/BFT, partial replication, replicated vectors, concurrent opens (`locked`), cross-thread handle sharing, joins/`aql-run`, IndexedDB, collaborative RGA text, stemming/stopwords, or full Unicode segmentation in v1.

## 3. Baseline: What Exists Today (Measured)

Measured at commit `69b03b567` (GNU `gzip -9 -n`; Wasm32 `--wasm-strip`, arm64 `.text+.data` proxy):

- **Module closures (Wasm32 / arm64):** floor `30.3 / 24.0 KiB`; `db.store` `78.3 / 78.6 KiB`; `db.store + aql-run` `117.0 / 106.2 KiB`; `db.store + embed_wasm_wal` `159.3 / 141.2 KiB`; `db.fts` `98.7 / 94.0 KiB`; `db.vector` `73.2 / 73.8 KiB`; `db.backup_enc` `102.3 / 89.8 KiB`; `crdt*` `113.8 / 103.0 KiB`; `full` reuse proxy `219.0 / 193.4 KiB`.
- **Existing profiles:** `embed_lite_wasm` `84.2 KiB`, `embed_wasm` `167.6 KiB`, `embed_lite_c` arm64 `152.2 KiB` (`190.8 KiB` Darwin `.o` in [`results_lite_sizes_w12.json`](../../../bench/db/results_lite_sizes_w12.json) via [`bench_lite_sizes_w12.aln`](../../../bench/db/bench_lite_sizes_w12.aln)). Runtime routines account for `53%-82%` of uncompressed code bytes.
- **ABI & reuse constraints:**
  - `--lib` forbids mutable `defvar` ([`src/xa_ffi_abi.aln`](../../../src/xa_ffi_abi.aln)); per-thread private GC heaps ([Multi-Target Design](../compiler/multi-target-design.md)); `ffi-state-get/set` ([`src/xa_air_rt_pal_ffi.aln`](../../../src/xa_air_rt_pal_ffi.aln)) works on Wasm32 ([`os_wasm_live.aln`](../../../examples/alien_os/os_wasm_live.aln)) but traps natively.
  - Reused [`db.store`](../../../lib/db/store.aln)/[`db.types`](../../../lib/db/types.aln) lacks column-type/nullability checks; [`db.aql`](../../../lib/db/aql.aln) takes concrete `DbSnap`; [`db.fts`](../../../lib/db/fts.aln) linearly scans prefix terms.
  - [`db.vector`](../../../lib/db/vector.aln) copies slabs on `hnsw-insert` (`16,777,216`-lane cap, no HNSW codec; [`vector_quant.aln`](../../../lib/db/vector_quant.aln) has BQ1/PQ8); `crdt` timestamps cap at `2^36-1`; Wasm32 linear memory caps at `256 MiB` ([`src/xa_be_wasm.aln`](../../../src/xa_be_wasm.aln)).

## 4. Architecture Overview

App code (Swift/Kotlin/TS) calls an async typed API -> platform shell (`ext/db_mobile/{core,ios,android,web}`) owning the single DB thread/Worker, storage adapter, CSPRNG, and wall clock -> thin `!ffi` shim (`lib/db_mobile/ffi_lib.aln`) -> pure `--caps none` engine (`lib/db_mobile/`). Native Alien apps import `lib/db_mobile` directly.

## 5. Embedding: Keeping State Across the C ABI and Wasm

- **Runtime request `R1` (library handles):** Per-thread GC-rooted slot table (`lib-handle-{new,take,put,free}`), 60-bit token `(20b slot, 24b gen, 16b ctx-serial)`, nominal struct/ADT tag checks, rejected inside `with-arena`, allocation-free unwind hook marking busy slots *poisoned*, and `alien_lib_thread_detach()` returning `-1` while handles live. Web uses `ffi-state-get/set` until `R1` lands; native contingency is a blocking
  serve-loop.
- **Raw ABI (`adm_open`, `adm_exec`, `adm_read_response`, `adm_close`):** Per-handle state machine (`Idle` -> `ResponsePending` -> `Idle`, or `Poisoned`). ABI errors `-1..-15` are distinct from `-len` buffer-size queries; 61-bit `i64` fixnums bound keys (`ERR_RANGE` outside `[-2^60, 2^60-1]`).
- **`ADMQ`/`ADMR` binary codec & hard limits:** Versioned LE + CRC32C. Request `<= 16 MiB`, response `<= 4 MiB`, write batch `<= 10,000` rows & `<= 3.5 MiB` log frame, row `<= 1 MiB`, `ADMC` sync message `<= 3.5 MiB` (`<= 2.5 MiB` / `10,000` rows), `<= 256` synced tables, query default `10,000` / hard max `1,000,000` examined rows (`<= 3 MiB` results).
- **Platform shells:** C11 `ext/db_mobile/core/` (`-Werror`, ASan/UBSan, trap detection via zero return + `alien_last_error()`), Swift `actor` XCFramework (`AsyncSequence`), Kotlin single-thread `CoroutineDispatcher` JNI `.so` (`Flow`, 16 KiB page alignment), TypeScript ESM Worker (`alien_wasm_alloc/free`, fresh instance after trap).

## 6. Engine and Storage

- **Data model & queries:**
  - `db.types` schemas (`i64`/`f64`/`bool`/`str`/`bytes`, nullable/limits, UTF-8 check, canonical `-0.0 -> +0.0`, `<= 2^31-1` rows/table, 61-bit PKs with `new-id`).
  - Single-table `db.aql` pipelines (`aql-pk`, `aql-pk-range`, `aql-idx-eq`, `aql-idx-range`, `aql-scan`, `filter`, `order-by`, `top-k`, `project`, finite aggregates) with pre-materialization byte-weighted work/heap budgets (`work-limit`), PK cursor pagination, and direct operator calls (avoiding `aql-run`).
- **In-memory state & commit protocol:** Persistent `DbSnap` (visible rows), synced register store, immutable segments + deltas. Each transaction is exactly one `ADML` frame: stage (next LSN; beyond one transaction, staging is capped at 64 transactions or 4 MiB of frames, else `persist-backlog`) -> persist (append + mode-required flush) -> publish (`persisted(lsn)`). `flushed(f)` reports a contiguous durable frontier in boundary order; the engine holds `flushed(f)` until `f` is published.
  Append/flush errors poison the handle (`unknown-outcome`); reopen recovers a legal prefix, then the app reads back before writing again.
- **Durability modes (fixed at creation):**
  - `full`: `persisted` and `flushed` arrive as one report after the group-commit flush covering the frame, so publication and durability advance atomically.
  - `normal`: `persisted` follows the append, before the flush; the shell flushes at least every 50 ms or 256 KiB of appended frames and before any indivisible step that can outlast that window (shard build, rebuild migration). The 50 ms interval is a scheduling target, not part of the loss bound.
  - `normal` publish-before-flush is allowed only for a frame `<= 256 KiB` when all frames above the durable frontier before it (published or staged) total `< 1 MiB` and `< 256` transactions, decided at staging. Any other frame is marked flush-before-publish: it and every later frame get `persisted` only with `flushed` after the covering flush completes (as in `full`).
  - So a crash covered by the durability class (S8) loses at most the frames published since the last completed flush: `< 1 MiB + 256 KiB` and `< 257` transactions. A later failed flush poisons the handle and emits `durability-lost` with the LSN range of unknown durability; LSNs of published-but-unflushed frames may be reused after a crash.
  - `none`: ephemeral (tests/caches), zero flushes including metadata flushes, checkpoints cut at the last appended LSN, no crash guarantee, and no sync.
- **6.5 Files & formats:** Fixed 64 KiB `manifest.{0,1}` (`ADMN`), immutable `seg-<c>-<n>.adms` (`ADMS`), `log-<k>.adml` (`ADML`), and `genesis.adms`.
  A manifest slot is structurally valid iff it has length 64 KiB, valid `ADMN` magic and version, generation `>= 1`, valid fixed-offset durability mode/class header fields, and a valid trailing CRC32C (matching the [storage adapter predicate](alien-db-mobile-storage-design.md)); the structurally valid slot with the highest generation is current, and a publish writes the inactive slot.
  Each `ADML` log starts with a salted header (`seq`, 64-bit salt, `first-lsn`, header CRC32C); each frame's header CRC32C covers `salt || header fields`, and its trailing frame CRC32C covers `salt || header fields || payload` while **excluding the stored header CRC** (avoiding fixed-residue cancellation; reference: [`lib/db_mobile/log.aln`](../../../lib/db_mobile/log.aln)).
- **6.6 Log rotation & checkpoints:** Every manifest publication carries a new generation `g`. In durable modes (`full`/`normal`), the shell flushes every new checkpoint segment before writing the inactive manifest slot, and flushes that slot before acknowledging `manifest-published(g)` (`none` skips all flushes).
  The engine switches logs, installs layouts, and authorizes deletions **only** after `manifest-published(g)` for the exact generation it is waiting for (ignoring other generations and poisoning on `manifest-failed(g)`).
  Serialized rotation at `8 MiB` (fence -> flush -> create/flush `log-<k+1>` -> publish manifest -> resume) and checkpoints at durable cut `L` (`<= 12` listed logs, `<= 448` segments; obsolete files deleted only post-manifest).
  With 12 logs listed, rotation is deferred and the active log may grow to a hard `16 MiB` (refusing larger frames with `maintenance-required` before staging) while a checkpoint drops old logs; the 4 spare of 16 manifest log entries are reserved for opening.
- **6.7 Recovery & crash models:** Crash models `F1` (lost tail), `F2` (torn/zero unflushed), `F3` (flushed bytes survive). Recovery never mutates recovered logs in place and fails closed on missing/corrupt listed files or required frames.
- **6.8 Opening a database (bounded I/O):** `open-select` (using the Section 6.5 structural validity predicate) -> `open-begin` -> chunked `inspect` -> chunked `load` -> `open-end` (7-step stabilization: flush manifest/logs -> fresh salted log -> publish manifest -> rebuild-fence checkpoint -> open-time migrations -> vector rebuild -> delete obsolete). Clean stable checkpointed reopens support `PHASE-READY-DEFERRED`.
  Read-only fallback outcomes (returned as typed failures if caller requires writable): non-mutating open on degraded durability (`durability-degraded`) or exceeded open budget; low-storage open (flushes selected manifest slot before deleting obsolete files, falling back to read-only if free space still cannot cover the reserve); and read-only fallback after a failed writable open step (or no-write reopen on steps 3-5 failure).
- **Schema migrations:** Open-time only (`add table`, `add nullable column` reading as bottom-version `null`, `add/drop index`); rebuild fence + sync schema-fingerprint fence.
- **Storage contract (`S1..S10`, closed in [`alien-db-mobile-storage-design.md`](alien-db-mobile-storage-design.md)):** Named files, ordered appends/flushes, independent manifest slots, atomic creation, exclusive lock (`locked`), obsolete-only deletion, handshake/admission, fixed durability class (`power-safe` vs `termination-safe`), guarded destruction, OS backup exclusion (`NSURLIsExcludedFromBackupKey` / `no_backup/`).
- **Maintenance, admission, live queries & `R2`:** Budgeted `maintain` steps; single storage-reserve & heap ledger (`maintenance-required` vs `capacity-exceeded` / `storage-full`); conservative table-level live-query invalidation deduplicated by SHA-256 (`poll`, clean close fence); Wave 6 cold segment-backed rows via external read-only byte views (`R2`).

## 7. Instant Search (Search-as-You-Type)

- **Normalization (`fold-v1`):** Valid UTF-8 -> drop `U+0300..U+036F` -> fold ASCII + Latin-1 (`U+00C0..U+00FF`) + Latin Extended-A (`U+0100..U+017F`) -> split on separator set -> measure lengths in folded code points.
- **Scoring & queries:** Pure deterministic `f64` Lucene-form BM25 (`k1 = 1.2`, `b = 0.75`, positive `idf`, integer-exact 1-byte norm codec, field weights `[0, 1000]`), ordered by `(score desc, static_rank, pk asc)`. Exact tokens score `score(t, d)`; `>= 3`-cp trailing prefixes take max over matching terms; `1-2`-cp prefixes filter with score `0` (ordered by static rank). `search-matches(query, k)` returns ascending unranked PKs.
- **Index structures (`ADMF` v1 / `ADMD` v1):**
  - Immutable search segments (`88 B` header, 16-term front-coded dict, delta-varint postings, doc table + reverse PK index, 1-/2-cp prefix postings + top-200 static-rank lists) + mutable delta (`4,096` docs / `4 MiB`) + deleted-ordinal bitmaps and live `n_t` adjustments.
  - Incarnation-tagged deletes ensure sound tiered merges and definition-change re-indexing (`index-unavailable` during rebuild); keystroke cache reuses `(table, def_ver, snap, index_gen)` prefix extensions; exact brute-force oracle verifies every query.

## 8. Vector Search (Opt-In, Local Only)

- **Scope & representation:** Strictly replica-local (never synced). Dims `1..4,096`, finite lanes `|x| <= 2^30`, deterministic write-time normalization for cosine (`vector-degenerate` below `2^-100` ). Per-column sidecar: PK -> `(location, incarnation_token)`, `HnswIndex` shards (`hnsw-build-batch`, bitmap-filtered search), and 64-vector persistent flat delta chunks (`O(64 * dim)` write). Vector ops commit atomically in `ADML`;
  incarnation end drops stale vectors.
- **Search, persistence & Wave 5 budgets:**
  - Exact flat delta + approximate HNSW (`efSearch = 64`) merged by `(distance, pk)`; hybrid BM25+vector via `aql-rrf`; v1 persists canonical lanes in `ADMS` and rebuilds shards at open (`G-HNSW` requests persisted snapshot codec).
  - Default caps: `4 MiB` Wasm32 (`VEC-DEFAULT-WASM32-CAP`), `128 MiB` native (`VEC-DEFAULT-NATIVE-CAP`); per-shard cap `min(8,192, floor(262,144 / padded_row_width(dim)))` (`<= 1 MiB` canonical lanes/shard), admitting up to `36k x 128` / `17k x 384` natively and `1,125 x 128` / `535 x 384` on Wasm32.

## 9. Local-First Sync

- **Trust, groups & HLC:** Trusted sync group (`60`-bit random group id via `sync-create-group`/`sync-join` on empty unbound DB; `60`-bit random replica id in `genesis.adms`). HLC packs 44-bit ms + 16-bit counter into 60 bits with single validity ceiling `C = 2^44 - 2^36` (`clock-exhausted` locally, far-future `> 24h` skew quarantined without advancing local clock).
- **Row model & merge:** `cell` granularity (liveness register + per-column registers, `delete` writes `deleted` + `ERASED`) or `row` granularity (whole tuple). Total order `(version, rank, canonical_value)` makes deletes win ties; visible rows are complete and valid; v1 retains tombstones permanently.
- **Reconciliation (`ADMC` v1):**
  - 120-bit SHA-256 row digests ordered by bijective `mix(pk)` inside a persistent radix fingerprint tree (leaf cap `64`). Stateless responder answers `roots`, `children`, `keys`, `rows`, `rows-for`, `push` (merging pushes atomically via `sync-merge` + `again` until published).
  - Requester reconciles depth-first (`<= 16` batched prefixes, `<= 4` concurrent peer passes), converging in `<= 2 + E + K + T` exchanges (`E + K <= 17 * d`); rejects schema mismatches and invalid rows atomically. ([`touch.offline_sync`](../../../lib/touch/offline_sync.aln) stays a separate server-cursor outbox; `crdt_rga` is future work.)

## 10. Encryption (Requirements and Questions for the Cryptography Owners)

Requirements only (zero new primitives designed here):

- At-rest confidentiality/authenticity/anti-splicing and opaque-relay sync sealing, recognizable without key, noting `ADBE` v1 overhead (`64 + 16 * chunks` B, `+72 KiB` Wasm32), GC heap key copies ([`cryptography.md`](../../cryptography.md), [`lib/crypto_secret.aln`](../../../lib/crypto_secret.aln)), and non-exportable platform keystores.
- Eight owner questions govern sealed object scope, manifest/position AAD binding, rollback anchors, nonce sourcing, default suites, key custody/separation, and suite-pinned builds. All encryption docs carry the audit disclosure linking [`crypto-audit-scope.md`](../crypto/crypto-audit-scope.md).

## 11. Size Plan

- **Profiles (gzip `-9 -n` Wasm32 / stripped native; primary / fallback):**
  - `local` (ABI `0`, zero-sync, `profile_local.aln`): `72 / 96 KiB` (measured `144.3 KiB` Wasm32, `184.2 KiB` smaller than `sql.js` `328.5 KiB` per [AlienDB guide](../../db.md)).
  - `core` (`local` + CRDT sync): `96 / 128 KiB` (measured `184.1 KiB`).
  - `search` (`core` + instant search): `128 / 160 KiB`.
  - `full` (`search` + vector search): `150 / 192 KiB`.
- **Levers & gates:** Fixnum hot paths & narrow direct operators (`L1/L2`), compiler `--lib` size mode (`L3`), per-profile import gates (`L4`), Wave 0 reachability decision point, and automated `bench/db_mobile/size_report.aln` ratchet (`results_sizes.json`).

## 12. Performance Targets and Benchmark Methodology

- **Rivals:** SQLite (WAL + FTS5), GRDB (iOS), Room (Android), Realm, `wa-sqlite` (OPFS) / `sql.js`, `cr-sqlite`, SQLCipher.
- **Workloads (`W1..W6`):** Seeded Zipf 50k-vocab corpus (`100k` records): `W1` bulk load, `W2` search-as-you-type (1-2 cp vs `>= 3` cp, cache hit/miss; physical phone targets **p50 < 1 ms**, **p99 < 4 ms**), `W3` OLTP, `W4` 10k-row sync, `W5` cold open, `W6` isolated-process peak RSS/`phys_footprint`.
- **Fairness & reporting:** Matched equal-work arms (`fold-v1` == `unicode61` lowercase ASCII, exact result parity pre-check) separate from product arms; matched durability barriers (`F_FULLFSYNC` vs `fdatasync`); `>= 5` quiet runs; expected `W5`/`W6` losses until Wave 6 `R2` reported openly; Light/Dark SVGs per [`docs/writing-style-guide.md`](../../writing-style-guide.md).

## 13. Verification and Testing

- **Suites (`tests/db_mobile/run_db_mobile_tests.aln` -> `make test-db-mobile`, `make check`, [`cli-and-tooling.md`](../../cli-and-tooling.md)):**
  - Parallel fail-closed runner covering engine oracles (`db.store`/`db.aql`), work/heap admission, commit/poison protocol, `F1..F3` crash injection at every write/flush, and bounded-I/O chunking.
  - Search brute-force oracle, vector promotion/reopen parity, 3-5 replica hostile sync schedules, `ADMQ`/`ADMN`/`ADMS`/`ADML`/`ADMC` fuzzers, Web Worker + R1/slot tests, profile gating, Swift/Kotlin/browser smoke (`[SKIP]` if absent), and C glue sanitizers (`make test-sanitizers`).
- **Lean 4 proofs (`P1..P6` in [`DbMobileProofs.lean`](../../../bench/verify/db_mobile/DbMobileProofs.lean), `make verify-db-mobile`, [`verification-and-security.md`](../../verification-and-security.md)):**
  - Init-only `0 sorry` executable model proofs audited by `#print axioms`: `P1` merge join laws (both granularities), `P2` merge monotonicity, `P3` reconciliation coverage/termination (`<= 34 * d` / `<= 17 * d`), `P4` HLC monotonicity & ceiling `C`, `P5` total bounds-safe decoders, `P6` crash recovery invariant `M` over `S1..S9`.

## 14. Module Plan and Repository Layout

All files obey `<= 2,000` LOC / `<= 150` LOC/fn with zero ratchet entries:

- `lib/db_mobile/`: `proto`, `engine`, `validate`, `query`, `live`, `admit`, `schema`, `log`, `segment`, `recover`, `search_norm`, `search`, `search_seg`, `vector`, `registers`, `sync`, `sync_recon`, `sync_codec`, `seal` (post `G-CRYPTO`), `ffi_lib` (sole `!ffi` module), `profile_{local,core,search,full}[_native].aln`.
- `ext/db_mobile/{core,ios,android,web}/`, `tests/db_mobile/`, `bench/db_mobile/`, `bench/verify/db_mobile/`, and `docs/db-mobile.md`.

## 15. Delivery Plan, Owner Gates and Fallbacks

- **15.1 Waves 0-6:** Wave 0 (size/memory spikes, owner proposals), Wave 1 (pure engine + `P5`/`P6` + WASI tests), Wave 2 (`R1`/shells/adapters), Wave 3 (instant search + `W1`/`W2`), Wave 4 (sync + `P1..P4` + `W4`), Wave 5 (local vector search), Wave 6 (segment-backed rows/`R2` + `W5`/`W6` + size levers + docs).
- **15.2 Owner gates & fallbacks:** `G-R1` (fallback: Web FFI slot + native serve-loop), `G-ADAPTER` (closed via [`alien-db-mobile-storage-design.md`](alien-db-mobile-storage-design.md)), `G-CRYPTO` (fallback: no `seal`), `G-HNSW` (fallback: rebuild at open), `G-R2`/`G-AQL` (fallback: heap segments + mobile access paths), Web vector gate (fallback: omit Web `full`).

## 16. Risks

`R1` schedule slip; platform storage-adapter crash mechanics (addressed in `G-ADAPTER`); profile gzip budgets; GC pauses under large live sets; cold-open/RSS losses prior to Wave 6 `R2`; persistent HNSW insert/slab caps; HLC clock-skew tie-breaking; reconciliation round trips (`<= 17` prefixes/key); uncollected v1 tombstones; browser OPFS eviction; physical-device hardware access.

## 17. Open Questions

1. `R1` API/effect/capacity limits (runtime owners).
2. `R2` external byte-view contract on Apple/Android (runtime owners).
3. AQL row-source interface (AlienDB owners).
4. HNSW snapshot codec & in-place insert (AlienDB owners).
5. Encryption composition: the eight owner questions of Section 10 (cryptography owners).
6. Potential `touch.offline_sync` reconciliation adoption (AlienTouch owners).
7. `crdt_rga` collaborative-text bridge.
8. `check-test-hygiene.aln` coverage for `tests/db_mobile/` & `bench/verify/db_mobile/`.
9. Storage-adapter mechanics (closed in `G-ADAPTER`).

## 18. Appendix: Reproducing the Baseline Measurements

All Section 3 sizes reproduce at commit `69b03b567` using GNU `gzip -9 -n` (`1.12`) and GNU `objcopy` (`2.37`):

- **Wasm32 recipe:** `build/alien --target wasm32 --caps none --strict-types -O2 --lib --wasm-strip --wasm-min-pages 16 --lib-dir lib --file probe.aln --out-obj probe.wasm && gzip -9 -n -c probe.wasm | wc -c`.
- **Android arm64 proxy:** `--target aarch64-linux-android` -> `objcopy -O binary --only-section=.text/.data` concatenated -> `gzip -9 -n`.
- **Raw gzip byte counts (Wasm32 / arm64):** floor `30,977 / 24,601`; `store_only` `80,148 / 80,481`; `aql_store` `119,830 / 108,761`; `wal_store` `163,082 / 144,574`; `fts_only` `101,094 / 96,307`; `hnsw_only` `74,953 / 75,580`; `seal_only` `104,758 / 91,928`; `crdt_only` `116,499 / 105,507`; `full_reuse` `224,297 / 198,049`; `embed_lite_wasm` `86,271` (`205,254` raw); `embed_wasm` `171,626` (`400,891` raw); `embed_lite_c`
  `155,812`; unused-import delta `+262 B`.
- **Web tail-call & state-slot probes (Node 24.19):** `hnsw-build-batch` overflows stack at `n = 80` with `--wasm-no-tail-call`, passes `n = 1000` default and `n = 3000` with `--wasm-no-eh`; `ffi-state-get/set` persists across Wasm32 exports (`-1n 37n 37n`) but traps natively (`requires main thread`). Automated in `bench/db_mobile/size_report.aln`.
