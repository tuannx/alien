/-
  AlienDbSafety.lean
  Kernel-checked Lean 4 safety proofs for AlienDB (lib/db/).

  Proves core database invariants in sections 1-13 and 16-43 (356 sealed public model theorems
  in this file, plus 68 extracted-code proofs in `AlienDbExtractedProof.lean` across 11 shipped
  `lib/db/*.aln` modules, plus 10 `--verify` contract proofs = 434 total, 0 `sorry`) using only
  Lean 4 core Init (zero Mathlib, zero sorry, zero native_decide, standard kernel axioms only):
    1. Secondary Index Coherence (index_coherent_empty, index_coherent_put,
       index_coherent_del, index_coherent_apply_ops)
    2. WAL Crash-Recovery Atomicity (wal_recovery_atomic, wal_torn_tail_preserves_committed,
       wal_strict_fails_on_corrupt, wal_fsm_rejects_nested_begin, plus non-vacuity witness)
    3. MVCC Snapshot Isolation & First-Committer-Wins SI (mvcc_snapshot_immutable,
       mvcc_read_monotonic, si_fcw_overlap_rejected, si_missing_lease_rejected,
       si_schema_mismatch_rejected, si_fcw_disjoint_preserves_both)
    4. Relational Query Optimizer Rewrite Soundness (filter_fusion_sound,
       filter_commute_sound, index_seek_sound)
    5. AlienGraph Entity-Link Safety (graph_count_exact_add_new, graph_count_exact_overwrite,
       graph_count_exact_del, graph_inverse_symmetric_same_shard, graph_inverse_symmetric_self,
       graph_follower_invalidation_fresh, graph_refill_fence_prevents_stale_cache,
       graph_refill_fence_accepts_fresh, graph_flush_all_clears_cache)
    6. Cross-Shard 2PC Atomicity & Crash-Recovery Safety: full CoordLog / multi-participant
       PartState map model with coordRecover, inductive proofs over arbitrary logs showing
       commit-decision convergence, no-decision abort, applyPartCmd idempotency, concrete
       TwoPcBankState transition function (runTwoPcTransfer) proving total balance conservation
       across both Commit and Abort outcomes of recoverCohort.
    7. rt_mmap_tab Handle ABA Immunity & fstat EOF Bounds Safety: stateful MmapSlot /
       MmapTable model with concrete allocSlot, beginClose, finishMunmap, acquireReader,
       releaseReader transition functions, encodeHandle/decodeGen/decodeSlot bijection,
       gen-monotonicity through alloc/close/reuse lifecycle, validRead bounds, and
       reader/close mutual exclusion proofs over arbitrary table states.
    8. Delta Checkpoint + WAL Replay Equivalence & LZ4 Fail-Closed Safety: multi-key
       snapshots, multi-entry deltas, applyDelta/replayWal by structural induction on
       arbitrary lists, diffKeys round-trip, identity, and LZ4 frame validation proofs.
    9. Abstract Serializable Snapshot Isolation (SSI, Cahill et al. 2009) Model: formal
       concurrency, point/range/table SIREAD predicate locks (`SsiPred`), rw-antidependency,
       First-Committer-Wins ww-conflict rejection, dangerous-structure (pivot) abort,
       2-txn write-skew and phantom range/table write-skew impossibility, 2-doctor on-call
       invariant, 3-txn read-only anomaly prevention, zero false aborts on disjoint and
       one-way rw histories, arbitrary-length serializability acyclicity over (wr, ww, rw)
       dependency paths via a strict potential function, and explicit summarized-flag SIREAD
       GC (`ssiGcStep`) preserving sticky `hasOutConflict`/`hasInConflict` across pruning.
   10. B*-Tree Sibling Redistribution (`pager.aln`): strict sortedness and separator
       preservation under right/left sibling shifts, exact entry-count and membership
       conservation, and key-lookup equivalence across the redistributed leaf pair.
   11. PITR WAL-Prefix Monotonicity & Recovery Soundness (`pitr.aln`): prefix monotonicity
       of LSN-bounded replay, zero post-disaster contamination, exact target recovery
       equivalence, contiguous archive segment gap-freedom, and fail-closed CRC rejection.
   12. Online Shard-Split Dual-Write Linearizability (surviving multi-process TCP/mTLS `ALNR`
       shard-split protocol in `acr_dist_alnr*.aln`): disjoint total keyspace partitioning,
       dual-write catchup mirror preservation across arbitrary write sequences, cutover read
       equivalence, stale-epoch fencing, and strict epoch monotonicity.
   13. Transactional `LISTEN`/`NOTIFY` Commit Atomicity (surviving multi-process TCP/mTLS `ALNR`
       reactive change-stream protocol in `acr_dist_stream.aln`): silent rollback, FIFO delivery
       of committed notifications on subscribed channels, `UNLISTEN` delivery stop, channel
       isolation, and zero premature visibility before commit.
   16. Distributed Scatter-Gather Top-k Merge Equivalence (surviving multi-process TCP/mTLS `ALNR`
       distributed AQL protocol in `acr_dist_aql_{alnr,push}.aln`): merged per-shard top-k equals
       the global top-k of the union, deterministic (score, pk) tie-break and re-sharding
       invariance, empty-shard identity, exact `min k N` cardinality.
   17. Multi-Shard Co-Located & Broadcast Join Equivalence (surviving multi-process TCP/mTLS `ALNR`
       distributed join protocol in `acr_dist_aql_{alnr,join,push}.aln`): lossless shard
       partitioning, co-located per-shard joins equal the global INNER join, broadcast INNER and
       LEFT joins equal the global joins, and exact LEFT JOIN NULL padding.
   18. Distributed Cross-Shard SSI Safety (`SsiSt` certifier for surviving multi-process TCP/mTLS
       `ALNR` distributed transactions in `acr_dist_alnr*.aln` & `acr_dist_aql_alnr.aln`): local
       rw-edges lift to the global graph, cross-shard dangerous structures abort the pivot,
       cross-shard write skew is impossible, disjoint footprints give zero false aborts, and a
       witness that per-shard checks alone miss a cross-shard dangerous structure.
   19. Elastic Shard Merge & Auto-Rebalance Linearizability (surviving multi-process TCP/mTLS
       `ALNR` merge protocol in `acr_dist_alnr*.aln`): merge conserves every key across dual-write
       drain, cutover read equivalence, epoch strict monotonicity with stale-epoch rejection,
       split-then-merge round trip, and auto-rebalance bounds/cooldown.
   20. Composite Index (`cidx.aln`) Order-Preserving Encoding & Range Soundness: tag-prefix
       ordering (`NULL < BOOL < INT < REAL < TEXT < BYTES`), strict monotonicity, 15-hex-digit
       bounds, and injectivity of `cidx.aln`'s sign-split integer encoding (`"20" + biased` for
       negatives, `"21" + val` for non-negatives), NUL-free byte escaping (`0x00 -> 0x02 0x01`,
       `0x01 -> 0x02 0x02`, `0x02 -> 0x02 0x03`) injectivity and lexicographic order
       preservation (including field-terminator `0x01`), IEEE-754 64-bit sign-bit-flip float
       order preservation (negative, `-0.0 == +0.0`, positive, finite < NaN), and inclusive
       prefix-range bounds inclusion/exclusion.
   21. AlienQL Relational Algebra & Join Soundness (`aql.aln`): genuine hash-bucket map build
       (`hjBuild`) and probe (`hjProbe`) equivalence to Nested-Loop INNER and LEFT outer joins
       (proved inductively, with NULL-key exclusion/preservation), Sort-Merge Join == Nested-Loop
       Join equivalence on sorted inputs, filter conjunction/projection algebraic laws, columnar
       `colSumGe` pushdown soundness, `AqlAgg` (COUNT/SUM/MIN/MAX) associativity/commutativity/
       shard homomorphism, and Materialized View stale-version detection & refresh idempotence.
   22. ADBW v1 Group-Commit WAL Framing, Torn-Tail Prefix Recovery & Atomic Transfer Conservation
       (`wal.aln`): ADBW v1 file-header fail-closed validation, ADBF frame magic + header/payload
       CRC32C gating, batch execution serializability, all-or-nothing group-commit durability,
       torn-tail prefix recovery, append homomorphism, and atomic transfer balance conservation
       across batches and crash recovery.
   23. 4 KiB Fixed-Slot APG1 Leaf & Variable-Schema Heap+Index Invariants (`pager.aln`):
       4 KiB APG1 page `w4` free-start/free-end/first-slot packing over 252 fixed 16-byte slots,
       cascading neighbor redistribution preserving well-formedness, total entry count, and
       sorted parent separators, variable-schema heap page insert/delete/compaction accounting,
       and distinct heap+index `.update` (delete old key + insert new key) coherence.
   24. Coalesced `ALNR` v1 Group-Commit & `OP_PIPELINE` Fencing (`acr_alnr_srv.aln`):
       `stage-group` -> `write-group` -> `publish-group` linearizability, strict-mode durable
       prefix safety, fail-closed fencing on `-2` with zero partial batch publication, encode
       error isolation on `-1`, sticky fence rejection of subsequent writes, and `OP_PIPELINE`
       per-entry 6-byte reply budget reservation preventing post-commit 1 MiB frame overflow.
   25. Generation-Tagged `WalWriter` Token Fencing & O(N) Bulk `OrdTree` Ingest (`wal.aln` &
       `store.aln`): one-shot `wal-writer-close-fd-once` invalidation of all handle copies,
       stale-token rejection across slot reuse, 3-tier `WalSyncMode` durability hierarchy,
       positional offset conservation, `build-ord-pk-range` exact inorder/BST/logarithmic-height
       soundness, and `db-snap-bulk-put-rows` duplicate-PK rejection & metadata invariance.
   26. Multi-Process Distributed `ALNR` 2PC Recovery & Quorum Safety (`acr_dist_alnr.aln` &
       `acr_dist_alnr_node.aln`): 2PC `resolve` atomicity (unreachable/uncertain primary never
       aborts a secondary), strict-majority quorum intersection via pigeonhole, isolated-primary
       `PlanReply 0` fencing, online split/merge row-count and balance-sum conservation, and
       `dist-alnr-hybrid` RRF preservation when one modality returns zero hits.
   27. Cost-Based AQL Optimizer Plan Equivalence (`aql_opt.aln`): top-level `AqlAnd` bound
       extraction soundness, residual filter equivalence over any sound superset access path,
       `pk-aligned` seek exactness, `HashJoin` build-side swap + `FROM` projection restoration,
       `SortMergeJoin` == nested-loop join equivalence, and equi-depth histogram bucket count
       conservation.
   28. O(1) CoW DB Branching, 3-Way Merge & Reactive Stream Delta Soundness (`branch.aln` &
       surviving multi-process TCP/mTLS `ALNR` change-stream protocol in `acr_dist_stream.aln`):
       O(1) persistent fork isolation, monotonic LSN commits, exact `branch-as-of` maximal-LSN
       lookup, 3-way `branch-merge` commutativity on disjoint writes, convergent-edit idempotence,
       zero partial mutation on conflict, reactive `COUNT`/`SUM` incremental delta conservation,
       and `UNSUBSCRIBE` LSN barrier ordering.
   29. Fast KV WAL Durability, Fencing & Torn-Tail Recovery (`wal_fast.aln`): 24-byte header
       and 48-byte positional CRC32C frames (`offset = 24 + n * 48`), `WalFastMode` strict
       `sync=true` durable-before-visible invariant, I/O error fencing with zero publication,
       one-shot generation-tagged mmap token retirement preventing fd-reuse aliasing, `<= 48 B`
       torn-tail prefix truncation vs mid-log/checkpoint fail-closed corruption, and atomic
       temp-file + rename + dir-fsync checkpoint crash equivalence.
   30. Opt-In `JsonbGinIdx` & Covering-Tuple Exactness (`jsonb_gin.aln`): leaf path-value and
       container-type posting extraction monotonicity, zero false negatives, fast-path scalar
       verification soundness, zero false positives (fast-path + fallback), exact containment
       iff, persistent snapshot isolation on put and delete, covering-tuple key injectivity
       up to numeric canonicalization, and integral-float equivalence (`1 == 1.0`).
   31. Distributed Pipelined Group Commit, Paged Split/Merge, Follower Rejoin & Zero-Leak mTLS
       (`acr_dist_alnr*.aln`, `acr_alnr_client.aln`): `serve-pipe` durable read boundary,
       `pipe-held` deferred write reply release gated by `NSynced`, fail-stop status `4`,
       `COMMIT_LA` fencing by table-4 abort tombstones and late-abort rejection, cursor-paginated
       copy + dirty-delta exactness and `(rows, sum)` conservation, `INSTALL` phase `0..1`
       `seq = 0` promotion safety, and `read-loop`/`drop` exact-once TLS close invariant.
   32. Pure-AQL `ai_memory.aln` Hybrid Ranking & `dw_live_bridge.aln` Incremental HTAP Parity:
       per-namespace/per-metadata `GraphScope` 2-hop isolation, future-timestamp age clamping,
       monotone recency decay, deterministic `(score desc, pk asc)` strict total order, O(1)
       episode fork isolation and conflict-free merge, signed 512-PK partition cover and
       disjointness, `validate-next` strict LSN/tx-id monotonicity, and incremental dirty
       partition rebuild exact `COUNT`/`SUM` parity with full snapshot ingest.
   33. Pay-For-What-You-Use Modular Import-Graph Allowlist & Affine Wasm Staging
       (`w12_lite_import_gate_test.aln`, `embed_lite_wasm.aln`, `embed_wasm_host_rows.aln`):
       transitive closure soundness of closed allowlists, unreachability of heavy optional
       modules, `acr_net` isolation from embedded modules, 200k-row staging overflow poisoning,
       duplicate-PK atomic abort, rollback bit-identity, and `alndb_stage_row` null/alignment/
       4 GiB bounds and 24-byte span disjointness.
   34. Pager Write-Buffer, No-WAL Crash Barrier, Mmap Error Fencing & 16 MiB Pool Budget
       (`pager.aln`, `pager_wb.aln`, `pager_mmap.aln`): read-your-writes, key isolation, flush
       equivalence, `pager-mmap-get` error fencing, `nowal-group` sync-before-WAL barrier, and
       bounded write-buffer frame borrowing (`stage-size` / `stage-fit`).
   35. Portable Wasm WAL Codec & Accounts Fast-Path Fallback (`embed_wasm_wal.aln`,
       `embed_wasm_accounts.aln`): ADBW v2/v3 frame header/length/checksum validation, torn-tail
       truncation, ordered fast-path vs unordered fallback snapshot equivalence, and balance
       conservation.
   36. Async `direct-items` Fast-Path Guard, Rolling Membership & Snapshot-Chunk Rejoin
       (`acr_dist_alnr_node.aln`, `acr_dist_alnr.aln`): async direct-read eligibility fencing,
       rolling membership epoch monotonicity, quorum preservation during add/remove, and
       chunked snapshot rejoin completeness.
   37. Distributed AQL Scatter-Gather Pushdown Merge Soundness (`acr_dist_aql_alnr.aln`,
       `acr_dist_aql_push.aln`): `lo < 0` scan-state clamp, `DaqPart` partial aggregate
       associativity/commutativity/identity, per-shard pushdown filter/limit equivalence, and
       `dist-aql-rrf` rank fusion determinism.
   38. Live Zero-ETL HTAP Delta Table (`dw_htap_delta.aln`): delta-log append/compact
       equivalence, point-lookup shadowing of base stripes, LSN watermark monotonicity, and
       exact aggregate parity with materialized snapshots.
   39. Online Vacuum & EIO Safety (`pager_vacuum.aln`, `pager_wb.aln`, `pager.aln`): vacuum
       live-key preservation, dead-slot reclamation, error-code fencing on EIO, and zero
       corruption on aborted swap.
   40. Wasm Release Stripping & Zero-Alloc Fast Paths (`--wasm-strip`, `embed_wasm_accounts.aln`,
       `store.aln`): custom-section strip semantic invariance, zero-alloc bulk-load sortedness
       and duplicate-PK rejection, and store snapshot immutability.
   41. Distributed AQL Joins, Secondary Index `SIDX` & 2PC Coalescing (`acr_dist_aql_join.aln`,
       `acr_dist_aql_push.aln`): 2-way PK-ordered merge join equivalence, secondary-index
       covering/lookup soundness, and coalesced 2PC batch atomicity.
   42. Live Multi-Shard Reactive Change Streams & Leaderless-Window Rediscovery
       (`acr_dist_stream.aln`, `acr_dist_alnr_node.aln`): cross-shard LSN cursor monotonicity,
       duplicate-free redelivery across leader failover, and leaderless-window route rediscovery.
   43. Multi-Shard HTAP Vector Watermarks & `ADBE` v1 AEAD/GCM-SIV Encryption (`dw_dist_htap.aln`,
       `backup_enc.aln`): per-shard vector watermark dominance, disjoint shard-range coverage,
       and `ADBE` v1 chunk-count/nonce/AAD uniqueness & fail-closed decryption.

  Abstraction boundary (matches docs/ALIEN-DB-DESIGN.md Section 5):
    * DbSnap is modeled as an abstract finite map `Nat -> Option Row` (Alien's 32-way HAMT
      is assumed to implement finite-map semantics and checked via differential tests).
    * WAL frames are abstract typed records parameterized on an integrity predicate `valid`
      (covering both CRC32C and HMAC); byte-level LE framing is tested by ChaosDisk.
    * Section 3 proves First-Committer-Wins Snapshot Isolation (SI); Section 9 proves
      abstract SSI serializability, predicate-lock phantom detection, and sticky-flag GC
      soundness over an abstract history model (imperative map/HAMT implementation details
      in lib/db/ssi.aln are checked via tests/db/ssi_test.aln).
    * Relational rewrites cover pure total predicates without ORDER BY / LIMIT / float NaN.
-/

namespace AlienDbSafety

/-! ## 1. Abstract Table & Secondary Index Coherence -/

structure Row where
  pk : Nat
  idxKey : Nat
  payload : Nat
  deriving DecidableEq, Repr

abbrev Table := Nat → Option Row
abbrev SecIdx := Nat → Nat → Bool

def emptyTable : Table := fun _ => none
def emptyIdx : SecIdx := fun _ _ => false

def tblPut (tbl : Table) (r : Row) : Table :=
  fun pk => if pk == r.pk then some r else tbl pk

def tblDel (tbl : Table) (pk : Nat) : Table :=
  fun k => if k == pk then none else tbl k

def idxUnindex (idx : SecIdx) (old : Option Row) : SecIdx :=
  match old with
  | none => idx
  | some r => fun k pk => if k == r.idxKey && pk == r.pk then false else idx k pk

def idxInsert (idx : SecIdx) (r : Row) : SecIdx :=
  fun k pk => if k == r.idxKey && pk == r.pk then true else idx k pk

def idxPut (tbl : Table) (idx : SecIdx) (r : Row) : SecIdx :=
  idxInsert (idxUnindex idx (tbl r.pk)) r

def idxDel (tbl : Table) (idx : SecIdx) (pk : Nat) : SecIdx :=
  idxUnindex idx (tbl pk)

/-- Bidirectional coherence invariant: `(k, pk)` is in `idx` iff `tbl pk = some r` with `r.idxKey = k`. -/
def IndexCoherent (tbl : Table) (idx : SecIdx) : Prop :=
  ∀ k pk, idx k pk = true ↔ ∃ r, tbl pk = some r ∧ r.idxKey = k ∧ r.pk = pk

/-- All rows stored in `tbl` carry their own storage key as `r.pk`. -/
def WellKeyed (tbl : Table) : Prop :=
  ∀ pk r, tbl pk = some r → r.pk = pk

theorem empty_wellKeyed : WellKeyed emptyTable := by
  intro pk r h; simp [emptyTable] at h

theorem put_wellKeyed (tbl : Table) (r : Row) (hw : WellKeyed tbl) :
    WellKeyed (tblPut tbl r) := by
  intro pk r' h; simp only [tblPut] at h; by_cases heq : pk = r.pk
  . simp [heq] at h; subst h; exact heq.symm
  . simp [beq_iff_eq, heq] at h; exact hw pk r' h

theorem del_wellKeyed (tbl : Table) (dpk : Nat) (hw : WellKeyed tbl) :
    WellKeyed (tblDel tbl dpk) := by
  intro pk r h; simp only [tblDel] at h; by_cases heq : pk = dpk
  · simp [heq] at h
  . simp [beq_iff_eq, heq] at h; exact hw pk r h

theorem index_coherent_empty : IndexCoherent emptyTable emptyIdx := by
  intro k pk; simp [emptyTable, emptyIdx]

theorem index_coherent_del (tbl : Table) (idx : SecIdx) (dpk : Nat)
    (hw : WellKeyed tbl) (hc : IndexCoherent tbl idx) :
    IndexCoherent (tblDel tbl dpk) (idxDel tbl idx dpk) := by
  intro k pk; unfold idxDel idxUnindex tblDel
  cases hold : tbl dpk with
  | none =>
    constructor
    . intro hidx; cases ((hc k pk).mp hidx); rename_i r h1_; cases h1_; rename_i hr h2_; cases h2_; rename_i hk hpk
      have hne : pk ≠ dpk := by
        intro heq; subst heq; rw [hold] at hr; cases hr
      exact ⟨r, by simp [beq_iff_eq, hne, hr], hk, hpk⟩
    · rintro ⟨r, hr, hk, hpk⟩
      by_cases heq : pk = dpk
      · simp [heq] at hr
      . simp [beq_iff_eq, heq] at hr; exact (hc k pk).mpr (.intro r (.intro hr (.intro hk hpk)))
  | some oldr =>
    have holdpk : oldr.pk = dpk := hw dpk oldr hold; constructor
    . intro hidx; by_cases hmatch : k = oldr.idxKey /\ pk = oldr.pk
      . cases hmatch; rename_i hk hpk; simp [hk, hpk] at hidx
      · have hcond : (k == oldr.idxKey && pk == oldr.pk) = false := by
          cases h1 : (k == oldr.idxKey) <;> cases h2 : (pk == oldr.pk) <;> simp_all
        simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hidx
        obtain ⟨r, hr, hrk, hrpk⟩ := (hc k pk).mp hidx
        have hne : pk ≠ dpk := by
          intro heq; subst heq; rw [hold] at hr; injection hr with hreq; subst hreq
          exact hmatch (.intro hrk.symm holdpk.symm)
        exact ⟨r, by simp [beq_iff_eq, hne, hr], hrk, hrpk⟩
    · rintro ⟨r, hr, hrk, hrpk⟩
      by_cases heq : pk = dpk
      · simp [heq] at hr
      · simp [beq_iff_eq, heq] at hr
        have hnepk : pk ≠ oldr.pk := by rw [holdpk]; exact heq
        have hcond : (k == oldr.idxKey && pk == oldr.pk) = false := by
          have : (pk == oldr.pk) = false := beq_false_of_ne hnepk; simp [this]
        simp [hcond]; exact (hc k pk).mpr (.intro r (.intro hr (.intro hrk hrpk)))

theorem index_coherent_put (tbl : Table) (idx : SecIdx) (nr : Row)
    (hw : WellKeyed tbl) (hc : IndexCoherent tbl idx) :
    IndexCoherent (tblPut tbl nr) (idxPut tbl idx nr) := by
  intro k pk; have hdel := index_coherent_del tbl idx nr.pk hw hc; unfold idxPut idxInsert tblPut
  by_cases hpk : pk = nr.pk
  . subst hpk; by_cases hk : k = nr.idxKey
    . subst hk; simp
    . simp [hk]; constructor
      . intro hidx; have hdel' : idxDel tbl idx nr.pk k nr.pk = true := hidx
        cases ((hdel k nr.pk).mp hdel'); rename_i r h1_; cases h1_; rename_i hr h2_; cases h2_; rename_i _ _
        simp [tblDel] at hr
      . intro heq; exact False.elim (hk heq.symm)
  . have hbeq : (pk == nr.pk) = false := beq_false_of_ne hpk; simp [hbeq]; have hdel' := hdel k pk
    unfold tblDel idxDel at hdel'; simp [hbeq] at hdel'; exact hdel'

/-! ## 2. WAL Crash-Recovery Atomicity -/

inductive TxnOp where
  | put (r : Row)
  | del (pk : Nat)
  deriving DecidableEq, Repr

def applyOp (tbl : Table) : TxnOp → Table
  | .put r => tblPut tbl r
  | .del pk => tblDel tbl pk

def applyOps (tbl : Table) : List TxnOp → Table
  | [] => tbl
  | op :: rest => applyOps (applyOp tbl op) rest

theorem index_coherent_apply_ops (tbl : Table) (idx : SecIdx) (ops : List TxnOp)
    (hw : WellKeyed tbl) (hc : IndexCoherent tbl idx) :
    ∃ idx', WellKeyed (applyOps tbl ops) ∧ IndexCoherent (applyOps tbl ops) idx' := by
  induction ops generalizing tbl idx with
  | nil => exact ⟨idx, hw, hc⟩
  | cons op rest ih =>
    cases op with
    | put r => exact ih (tblPut tbl r) (idxPut tbl idx r) (put_wellKeyed tbl r hw) (index_coherent_put tbl idx r hw hc)
    | del pk =>
      exact ih (tblDel tbl pk) (idxDel tbl idx pk) (del_wellKeyed tbl pk hw) (index_coherent_del tbl idx pk hw hc)

inductive WalFrame where
  | beginTx (txId : Nat)
  | opFrame (txId : Nat) (op : TxnOp)
  | commitTx (txId : Nat)
  deriving DecidableEq, Repr

structure ReplayAcc where
  committed : Table
  inTxn : Bool
  curTx : Nat
  staged : List TxnOp

/-- Non-interleaved single-writer WAL replay FSM (uncommitted tail discarded cleanly on EOF). -/
def replayStep (acc : ReplayAcc) (f : WalFrame) : ReplayAcc :=
  match f with
  | .beginTx tid =>
    if acc.inTxn then acc
    else { acc with inTxn := true, curTx := tid, staged := [] }
  | .opFrame tid op =>
    if acc.inTxn && acc.curTx == tid then
      { acc with staged := acc.staged ++ [op] }
    else acc
  | .commitTx tid =>
    if acc.inTxn && acc.curTx == tid then
      { committed := applyOps acc.committed acc.staged, inTxn := false, curTx := 0, staged := [] }
    else acc

def replayFrames (acc : ReplayAcc) : List WalFrame → ReplayAcc
  | [] => acc
  | f :: rest => replayFrames (replayStep acc f) rest

def recover (base : Table) (wal : List WalFrame) : Table :=
  (replayFrames { committed := base, inTxn := false, curTx := 0, staged := [] } wal).committed

/-- Encode a single transaction as `[beginTx, opFrame ..., commitTx]`. -/
def encodeTxn (tid : Nat) (ops : List TxnOp) : List WalFrame :=
  [.beginTx tid] ++ ops.map (.opFrame tid) ++ [.commitTx tid]

theorem replayFrames_append (acc : ReplayAcc) (xs ys : List WalFrame) :
    replayFrames acc (xs ++ ys) = replayFrames (replayFrames acc xs) ys := by
  induction xs generalizing acc with | nil => rfl | cons x rest ih => exact ih (replayStep acc x)

theorem replay_opFrames_accum (base : Table) (tid : Nat) (pre ops : List TxnOp) :
    replayFrames { committed := base, inTxn := true, curTx := tid, staged := pre }
                 (ops.map (.opFrame tid)) =
    { committed := base, inTxn := true, curTx := tid, staged := pre ++ ops } := by
  induction ops generalizing pre with
  | nil => simp [replayFrames]
  | cons op rest ih =>
    simp only [List.map_cons, replayFrames, replayStep, beq_self_eq_true, Bool.and_self, reduceIte]
    rw [ih (pre ++ [op])]; simp [List.append_assoc]

/-- Replaying one complete encoded transaction applies all its ops atomically and returns to IDLE. -/
theorem replay_encodeTxn_idle (base : Table) (tid : Nat) (ops : List TxnOp) :
    replayFrames { committed := base, inTxn := false, curTx := 0, staged := [] }
                 (encodeTxn tid ops) =
    { committed := applyOps base ops, inTxn := false, curTx := 0, staged := [] } := by
  unfold encodeTxn; rw [replayFrames_append, replayFrames_append]
  simp only [replayFrames, replayStep, Bool.false_eq_true, reduceIte]; rw [replay_opFrames_accum]; simp

/-- Any uncommitted tail (Begin + arbitrary ops, no Commit) leaves committed state unchanged. -/
theorem wal_uncommitted_tail_preserves_committed (base : Table) (tid : Nat) (ops : List TxnOp) :
    recover base ([.beginTx tid] ++ ops.map (.opFrame tid)) = base := by
  unfold recover; rw [replayFrames_append]; simp only [replayFrames, replayStep, Bool.false_eq_true, reduceIte]
  rw [replay_opFrames_accum]

/-- WAL Crash-Recovery Atomicity: committed prefix followed by any torn uncommitted tail recovers exact committed state. -/
theorem wal_torn_tail_preserves_committed (base : Table) (tid1 tid2 : Nat)
    (ops1 tornOps : List TxnOp) :
    recover base (encodeTxn tid1 ops1 ++ ([.beginTx tid2] ++ tornOps.map (.opFrame tid2))) =
    applyOps base ops1 := by
  unfold recover; rw [replayFrames_append, replay_encodeTxn_idle]; rw [replayFrames_append]
  simp only [replayFrames, replayStep, Bool.false_eq_true, reduceIte]; rw [replay_opFrames_accum]

/-- Strict replay parameterized on an opaque integrity predicate `valid` (CRC32C or HMAC): fails closed on any invalid frame. -/
def replayStrict (valid : WalFrame → Bool) (acc : ReplayAcc) : List WalFrame → Option ReplayAcc
  | [] => some acc
  | f :: rest =>
    if valid f then replayStrict valid (replayStep acc f) rest
    else none

theorem wal_strict_fails_on_corrupt (valid : WalFrame → Bool) (acc : ReplayAcc)
    (pre suf : List WalFrame) (bad : WalFrame) (hbad : valid bad = false) :
    replayStrict valid acc (pre ++ bad :: suf) = none := by
  induction pre generalizing acc with
  | nil => simp [replayStrict, hbad]
  | cons f rest ih =>
    simp only [List.cons_append, replayStrict]
    cases hv : valid f with | false => rfl | true => exact ih (replayStep acc f)

/-- Fail-closed WAL FSM step matching wal.aln (rejects nested BEGIN, mismatched tx_id, and orphan COMMIT). -/
def replayStepFailClosed (acc : ReplayAcc) (f : WalFrame) : Option ReplayAcc :=
  match f with
  | .beginTx tid =>
    if acc.inTxn then none
    else some { acc with inTxn := true, curTx := tid, staged := [] }
  | .opFrame tid op =>
    if acc.inTxn && acc.curTx == tid then
      some { acc with staged := acc.staged ++ [op] }
    else none
  | .commitTx tid =>
    if acc.inTxn && acc.curTx == tid then
      some { committed := applyOps acc.committed acc.staged, inTxn := false, curTx := 0, staged := [] }
    else none

theorem wal_fsm_rejects_nested_begin (acc : ReplayAcc) (tid : Nat) (hin : acc.inTxn = true) :
    replayStepFailClosed acc (.beginTx tid) = none := by
  simp [replayStepFailClosed, hin]

/-- Multi-transaction WAL Crash-Recovery Atomicity by induction over an arbitrary list of committed transactions followed by any torn uncommitted tail. -/
def encodeTxns : List (Nat × List TxnOp) → List WalFrame
  | [] => []
  | (tid, ops) :: rest => encodeTxn tid ops ++ encodeTxns rest

def applyTxns (base : Table) : List (Nat × List TxnOp) → Table
  | [] => base
  | (_, ops) :: rest => applyTxns (applyOps base ops) rest

theorem replay_encodeTxns_idle (base : Table) (txns : List (Nat × List TxnOp)) :
    replayFrames { committed := base, inTxn := false, curTx := 0, staged := [] }
                 (encodeTxns txns) =
    { committed := applyTxns base txns, inTxn := false, curTx := 0, staged := [] } := by
  induction txns generalizing base with
  | nil => rfl
  | cons tx rest ih =>
    cases tx; rename_i tid ops; simp only [encodeTxns, applyTxns]; rw [replayFrames_append, replay_encodeTxn_idle]
    exact ih (applyOps base ops)

theorem wal_recovery_atomic (base : Table) (committed : List (Nat × List TxnOp))
    (tornTid : Nat) (tornOps : List TxnOp) :
    recover base (encodeTxns committed ++ ([.beginTx tornTid] ++ tornOps.map (.opFrame tornTid))) =
    applyTxns base committed := by
  unfold recover; rw [replayFrames_append, replay_encodeTxns_idle]; rw [replayFrames_append]
  simp only [replayFrames, replayStep, Bool.false_eq_true, reduceIte]; rw [replay_opFrames_accum]

/-- Non-vacuity witness: committed tx1 (pk=1 -> 100) + torn uncommitted tx2 (pk=1 -> 999) recovers 100. -/
theorem wal_nonvacuity_torn_tail :
    let r1 : Row := ⟨1, 10, 100⟩
    let r2 : Row := ⟨1, 20, 999⟩
    let wal := encodeTxn 1 [.put r1] ++ ([.beginTx 2] ++ [TxnOp.put r2].map (.opFrame 2))
    recover emptyTable wal 1 = some r1 := by
  dsimp only; rw [wal_torn_tail_preserves_committed]; simp [applyOps, applyOp, tblPut]

/-! ## 3. MVCC Snapshot Isolation & First-Committer-Wins SI -/

structure VersionedEntry where
  txId : Nat
  row : Option Row
  deriving DecidableEq, Repr

/-- History log of versioned writes for a key, newest first (`txId` strictly decreasing). -/
abbrev VersionChain := List VersionedEntry

def readAtVersion (snapTx : Nat) : VersionChain → Option Row
  | [] => none
  | e :: rest => if e.txId ≤ snapTx then e.row else readAtVersion snapTx rest

/-- MVCC Snapshot Immutability: appending any write with `newTx > snapTx` never alters reads at `snapTx`. -/
theorem mvcc_snapshot_immutable (snapTx newTx : Nat) (val : Option Row) (chain : VersionChain)
    (hgt : snapTx < newTx) :
    readAtVersion snapTx ({ txId := newTx, row := val } :: chain) =
    readAtVersion snapTx chain := by
  have hnotle : Not (newTx <= snapTx) := Nat.not_le_of_gt hgt; simp [readAtVersion, hnotle]

/-- MVCC Monotonic Visibility: a snapshot at `snapTx >= writeTx` immediately sees a prepended write at `writeTx`. -/
theorem mvcc_read_monotonic (snapTx writeTx : Nat) (val : Option Row) (chain : VersionChain)
    (hle : writeTx ≤ snapTx) :
    readAtVersion snapTx ({ txId := writeTx, row := val } :: chain) = val := by
  simp [readAtVersion, hle]

/-- First-Committer-Wins SI write-write conflict predicate between two key write sets. -/
def setsOverlap (ws1 ws2 : List Nat) : Bool :=
  ws1.any (fun k => ws2.contains k)

def siCanCommit (baseTx : Nat) (hist : List (Nat × List Nat)) (stagedKeys : List Nat) : Bool :=
  !(hist.any (fun e => decide (baseTx < e.1) && setsOverlap stagedKeys e.2))

/-- FCW Conflict Soundness: if any later committed txn (`e.1 > baseTx`) wrote a key in `stagedKeys`, SI rejects commit. -/
theorem si_fcw_overlap_rejected (baseTx commitTx : Nat) (hist : List (Nat × List Nat))
    (stagedKeys otherKeys : List Nat) (k : Nat)
    (hmem : (commitTx, otherKeys) ∈ hist)
    (hgt : baseTx < commitTx)
    (hk1 : k ∈ stagedKeys)
    (hk2 : k ∈ otherKeys) :
    siCanCommit baseTx hist stagedKeys = false := by
  unfold siCanCommit
  have hov : setsOverlap stagedKeys otherKeys = true := by
    unfold setsOverlap; rw [List.any_eq_true]; exact .intro k (.intro hk1 (List.contains_iff_mem.mpr hk2))
  have hany : hist.any (fun e => decide (baseTx < e.1) && setsOverlap stagedKeys e.2) = true := by
    rw [List.any_eq_true]; exact .intro (commitTx, otherKeys) (.intro hmem (by simp [hgt, hov]))
  simp [hany]

/-- Full SI commit guard checking active lease existence, schema version equality, and FCW key overlap. -/
def siCommitGuard (leaseActive : Bool) (schemaOk : Bool) (baseTx : Nat)
    (hist : List (Nat × List Nat)) (stagedKeys : List Nat) : Bool :=
  leaseActive && schemaOk && siCanCommit baseTx hist stagedKeys

theorem si_missing_lease_rejected (schemaOk : Bool) (baseTx : Nat)
    (hist : List (Nat × List Nat)) (stagedKeys : List Nat) :
    siCommitGuard false schemaOk baseTx hist stagedKeys = false := by
  rfl

theorem si_schema_mismatch_rejected (leaseActive : Bool) (baseTx : Nat)
    (hist : List (Nat × List Nat)) (stagedKeys : List Nat) :
    siCommitGuard leaseActive false baseTx hist stagedKeys = false := by
  cases leaseActive <;> rfl

/-- Disjoint row updates preserve both writes identically under SI merge. -/
theorem si_fcw_disjoint_preserves_both (tbl : Table) (r1 r2 : Row) (hne : r1.pk ≠ r2.pk) :
    tblPut (tblPut tbl r1) r2 r1.pk = some r1 ∧
    tblPut (tblPut tbl r1) r2 r2.pk = some r2 := by
  constructor
  · simp [tblPut, beq_iff_eq, hne]
  · simp [tblPut]

/-! ## 4. Relational Query Optimizer Rewrite Soundness -/

/-- Filter Fusion: cascading two pure total predicates equals a single fused conjunction filter. -/
theorem filter_fusion_sound (p1 p2 : Row → Bool) (rows : List Row) :
    (rows.filter p2).filter p1 = rows.filter (fun r => p2 r && p1 r) := by
  induction rows with
  | nil => rfl
  | cons r rest ih => simp only [List.filter_cons]; cases h2 : p2 r <;> cases h1 : p1 r <;> simp [h1, ih]

/-- Filter Commutation: two pure total predicates commute over any finite row list. -/
theorem filter_commute_sound (p1 p2 : Row → Bool) (rows : List Row) :
    (rows.filter p2).filter p1 = (rows.filter p1).filter p2 := by
  rw [filter_fusion_sound, filter_fusion_sound]; congr 1; funext r; exact Bool.and_comm (p2 r) (p1 r)

/-- Index Seek Equivalence: given `IndexCoherent tbl idx`, probing `idx val pk` matches scanning `tbl pk` for `idxKey == val`. -/
theorem index_seek_sound (tbl : Table) (idx : SecIdx) (val pk : Nat)
    (hc : IndexCoherent tbl idx) :
    idx val pk = true ↔
    (match tbl pk with | some r => r.idxKey == val && r.pk == pk | none => false) = true := by
  rw [hc val pk]; cases h : tbl pk with | none => simp | some r => simp [beq_iff_eq]

/-! ## 5. AlienGraph Entity-Link Safety (Count Exactness, Inverse Symmetry & Follower Freshness) -/

/-- Abstract AlienGraph edge list storing distinct `(id2, time)` pairs (no duplicate `id2`). -/
def graphDelEdge (id2 : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | e :: rest => if e.1 == id2 then graphDelEdge id2 rest else e :: graphDelEdge id2 rest

def graphAddEdge (id2 time : Nat) (edges : List (Nat × Nat)) : List (Nat × Nat) :=
  (id2, time) :: graphDelEdge id2 edges

def graphHasId2 (id2 : Nat) (edges : List (Nat × Nat)) : Bool :=
  edges.any (fun e => e.1 == id2)

theorem graphDelEdge_not_mem (id2 : Nat) (edges : List (Nat × Nat)) :
    graphHasId2 id2 (graphDelEdge id2 edges) = false := by
  induction edges with
  | nil => rfl
  | cons e rest ih =>
    simp only [graphDelEdge, graphHasId2] at *
    cases h : (e.1 == id2) <;> simp [h, ih]

theorem graphDelEdge_len_absent (id2 : Nat) (edges : List (Nat × Nat))
    (habs : graphHasId2 id2 edges = false) :
    (graphDelEdge id2 edges).length = edges.length := by
  induction edges with
  | nil => rfl
  | cons e rest ih =>
    simp only [graphHasId2, List.any_cons, Bool.or_eq_false_iff] at habs
    simp only [graphDelEdge, habs.1, Bool.false_eq_true, ↓reduceIte, List.length_cons]
    exact congrArg Nat.succ (ih habs.2)

/-- AlienGraph O(1) Count Exactness on Add: adding a brand-new `id2` increments count by exactly 1. -/
theorem graph_count_exact_add_new (id2 time : Nat) (edges : List (Nat × Nat))
    (habs : graphHasId2 id2 edges = false) :
    (graphAddEdge id2 time edges).length = edges.length + 1 := by
  unfold graphAddEdge; simp [graphDelEdge_len_absent id2 edges habs]

/-- AlienGraph uniqueness invariant: no duplicate `id2` entries in an association list. -/
def graphNoDup : List (Nat × Nat) → Prop
  | [] => True
  | e :: rest => graphHasId2 e.1 rest = false ∧ graphNoDup rest

/-- AlienGraph O(1) Count Exactness on Delete: deleting a present `id2` from a unique list decrements count by 1. -/
theorem graph_count_exact_del (id2 : Nat) (edges : List (Nat × Nat))
    (hnd : graphNoDup edges) (hmem : graphHasId2 id2 edges = true) :
    (graphDelEdge id2 edges).length + 1 = edges.length := by
  induction edges with
  | nil => simp [graphHasId2] at hmem
  | cons e rest ih =>
    cases hnd; rename_i hnot hndRest; simp only [graphDelEdge, List.length_cons]
    cases h : (e.1 == id2) with
    | true => have heq : e.1 = id2 := beq_iff_eq.mp h; subst heq; simp [graphDelEdge_len_absent e.1 rest hnot]
    | false =>
      simp only [graphHasId2, List.any_cons, h, Bool.false_or] at hmem
      simp only [Bool.false_eq_true, reduceIte, List.length_cons]; have hsub := ih hndRest hmem; omega

/-- AlienGraph O(1) Count Exactness on Overwrite: overwriting an existing `id2` preserves exact count. -/
theorem graph_count_exact_overwrite (id2 time : Nat) (edges : List (Nat × Nat))
    (hnd : graphNoDup edges) (hmem : graphHasId2 id2 edges = true) :
    (graphAddEdge id2 time edges).length = edges.length := by
  unfold graphAddEdge; simp only [List.length_cons]; exact graph_count_exact_del id2 edges hnd hmem

/-- Abstract same-shard AlienGraph relation `(id1, atype, id2) -> Bool` with atomic inverse maintenance. -/
abbrev EntityGraph := Nat → Nat → Nat → Bool

def graphAddSingle (g : EntityGraph) (a atype b : Nat) : EntityGraph :=
  fun x t y => if x == a && t == atype && y == b then true else g x t y

def graphAddBidi (g : EntityGraph) (a atype inv b : Nat) : EntityGraph :=
  graphAddSingle (graphAddSingle g a atype b) b inv a

def GraphSymmetric (g : EntityGraph) (atype inv : Nat) : Prop :=
  ∀ x y, g x atype y = g y inv x

/-- Same-Shard Bidirectional Symmetry (distinct types): atomic `assoc_add` preserves `g x atype y = g y inv x`. -/
theorem graph_inverse_symmetric_same_shard (g : EntityGraph) (atype inv a b : Nat)
    (hneq : atype ≠ inv) (hsym : GraphSymmetric g atype inv) :
    GraphSymmetric (graphAddBidi g a atype inv b) atype inv := by
  intro x y; unfold graphAddBidi graphAddSingle; have h1 : (inv == atype) = false := beq_false_of_ne hneq.symm
  have h2 : (atype == inv) = false := beq_false_of_ne hneq; simp [h1, h2, hsym x y, Bool.and_comm]

/-- Same-Shard Self-Inverse Symmetry (e.g. FRIEND <-> FRIEND): atomic `assoc_add` preserves `g x t y = g y t x`. -/
theorem graph_inverse_symmetric_self (g : EntityGraph) (atype a b : Nat)
    (hsym : GraphSymmetric g atype atype) :
    GraphSymmetric (graphAddBidi g a atype atype b) atype atype := by
  intro x y; unfold graphAddBidi graphAddSingle; simp only [beq_self_eq_true, Bool.and_true]
  cases hxa : (x == a) <;> cases hyb : (y == b) <;> cases hxb : (x == b) <;> cases hya : (y == a) <;> simp [hsym x y]

/-- Follower Cache Freshness: after leader write `v` + follower invalidation, read-through returns `v`. -/
def followerRead (leader : Nat → Option Nat) (cache : Nat → Option Nat) (k : Nat) : Option Nat :=
  match cache k with
  | some v => some v
  | none => leader k

def followerInvalidate (cache : Nat → Option Nat) (k : Nat) : Nat → Option Nat :=
  fun x => if x == k then none else cache x

def leaderWrite (leader : Nat → Option Nat) (k v : Nat) : Nat → Option Nat :=
  fun x => if x == k then some v else leader x

theorem graph_follower_invalidation_fresh (leader cache : Nat → Option Nat) (k v : Nat) :
    followerRead (leaderWrite leader k v) (followerInvalidate cache k) k = some v := by
  simp [followerRead, followerInvalidate, leaderWrite]

/-- Version-fenced follower cache state tracking cached `(ver, val)` and monotonic per-key `invVer`. -/
structure FencedFollowerCache where
  entries : Nat → Option (Nat × Nat)
  invVer : Nat → Nat

def fencedInvalidate (st : FencedFollowerCache) (k ver : Nat) : FencedFollowerCache :=
  { entries := fun x => if x == k then none else st.entries x
    invVer := fun x => if x == k then max (st.invVer k) ver else st.invVer x }

def fencedRefill (st : FencedFollowerCache) (k ver payload : Nat) : FencedFollowerCache :=
  if st.invVer k ≤ ver then
    { st with entries := fun x => if x == k then some (ver, payload) else st.entries x }
  else
    st

def fencedFlushAll (st : FencedFollowerCache) : FencedFollowerCache :=
  { entries := fun _ => none, invVer := st.invVer }

/-- Refill-Version Fencing Safety: any stale refill carrying `refillVer < invVer` is rejected and never poisons the cache. -/
theorem graph_refill_fence_prevents_stale_cache (st : FencedFollowerCache)
    (k invV refillV staleVal : Nat) (hlt : refillV < invV) :
    (fencedRefill (fencedInvalidate st k invV) k refillV staleVal).entries k = none := by
  unfold fencedRefill fencedInvalidate; have hle : invV <= max (st.invVer k) invV := Nat.le_max_right (st.invVer k) invV
  have hnotle : Not (max (st.invVer k) invV <= refillV) := by omega
  simp [hnotle]

/-- Refill-Version Fencing Liveness: a fresh refill carrying `refillVer >= max(prevInv, invV)` populates the cache cleanly. -/
theorem graph_refill_fence_accepts_fresh (st : FencedFollowerCache)
    (k invV refillV freshVal : Nat) (hge : max (st.invVer k) invV ≤ refillV) :
    (fencedRefill (fencedInvalidate st k invV) k refillV freshVal).entries k =
    some (refillV, freshVal) := by
  unfold fencedRefill fencedInvalidate; simp [hge]

/-- Flush-All Determinism: `GraphFFlushAll` clears every cached key to `none` while preserving monotonic `invVer` fences. -/
theorem graph_flush_all_clears_cache (st : FencedFollowerCache) (k : Nat) :
    (fencedFlushAll st).entries k = none := by
  rfl

/-- Post-Flush Refill Safety: a stale in-flight refill arriving after `GraphFFlushAll` is still rejected by preserved `invVer`. -/
theorem graph_post_flush_refill_fence_safe (st : FencedFollowerCache)
    (k invV refillV staleVal : Nat) (hlt : refillV < invV) :
    (fencedRefill (fencedFlushAll (fencedInvalidate st k invV)) k refillV staleVal).entries k = none := by
  unfold fencedRefill fencedFlushAll fencedInvalidate
  have hle : invV ≤ max (st.invVer k) invV := Nat.le_max_right (st.invVer k) invV
  have hnotle : ¬ (max (st.invVer k) invV ≤ refillV) := by omega
  simp [hnotle]

/-! ## 6. Cross-Shard 2PC Atomicity & Crash-Recovery Safety -/

inductive TwoPcVote where
  | yes
  | no
  deriving DecidableEq, Repr

inductive TwoPcDecision where
  | commit
  | abort
  deriving DecidableEq, Repr

/-- Coordinator decides `commit` iff every participant voted `yes`. -/
def twoPcDecide (votes : List TwoPcVote) : TwoPcDecision :=
  if votes.all (· == .yes) then .commit else .abort

/-- 2PC coordinator writes COMMIT_DECISION iff every participant voted YES. -/
theorem twopc_all_yes_required_for_commit (votes : List TwoPcVote)
    (hd : twoPcDecide votes = .commit) :
    votes.all (· == .yes) = true := by
  unfold twoPcDecide at hd
  cases h : votes.all (· == .yes) <;> simp_all

/-- A single VOTE_NO from any participant forces the coordinator decision to ABORT. -/
theorem twopc_any_no_forces_abort (votes : List TwoPcVote)
    (hmem : TwoPcVote.no ∈ votes) :
    twoPcDecide votes = .abort := by
  unfold twoPcDecide
  have hf : votes.all (· == .yes) = false := by
    induction votes with
    | nil => cases hmem
    | cons v rest ih => simp only [List.all_cons]; cases hmem with | head => simp | tail _ hrest => simp [ih hrest]
  simp [hf]


/-- Participant state machine states for 2PC protocol model. -/
inductive PartStatus where
  | idle
  | prepared
  | committed
  | aborted
  deriving DecidableEq, Repr

/-- Apply a coordinator directive to one participant state machine (idempotent transitions). -/
def applyPartCmd (st : PartStatus) (dir : TwoPcDecision) : PartStatus :=
  match st, dir with
  | .prepared, .commit => .committed
  | .prepared, .abort  => .aborted
  | .committed, _      => .committed
  | .aborted, _        => .aborted
  | .idle, _           => .idle

/-- Coordinator log entry type for the recovery model. -/
inductive CoordLogEntry where
  | prepareStart (txId : Nat) (cohort : List Nat)
  | commitDecision (txId : Nat)
  | abortDecision (txId : Nat)
  | complete (txId : Nat)
  deriving DecidableEq, Repr

/-- Check if a CoordLog contains a CommitDecision for txId. -/
def hasCommitDecision (txId : Nat) : List CoordLogEntry → Bool
  | [] => false
  | .commitDecision tid :: rest => tid == txId || hasCommitDecision txId rest
  | _ :: rest => hasCommitDecision txId rest

/-- Check if a CoordLog contains a Complete entry for txId. -/
def hasComplete (txId : Nat) : List CoordLogEntry → Bool
  | [] => false
  | .complete tid :: rest => tid == txId || hasComplete txId rest
  | _ :: rest => hasComplete txId rest

/-- Apply a directive to each participant in a list, returning the updated list of statuses. -/
def applyDirToAll (parts : List PartStatus) (dir : TwoPcDecision) : List PartStatus :=
  parts.map (fun st => applyPartCmd st dir)

/-- Recover one transaction for a cohort given the log. -/
def recoverCohort (log : List CoordLogEntry) (txId : Nat) (parts : List PartStatus)
    : List PartStatus :=
  if hasComplete txId log then parts
  else if hasCommitDecision txId log then applyDirToAll parts .commit
  else applyDirToAll parts .abort

/-- applyPartCmd sends prepared to committed under commit directive. -/
theorem applyPartCmd_prepared_commit :
    applyPartCmd .prepared .commit = PartStatus.committed := by rfl

/-- applyPartCmd sends prepared to aborted under abort directive. -/
theorem applyPartCmd_prepared_abort :
    applyPartCmd .prepared .abort = PartStatus.aborted := by rfl

/-- (a) If CommitDecision in log, recoverCohort maps every prepared participant to committed (induction on parts). -/
theorem recoverCohort_commit_all_prepared (log : List CoordLogEntry) (txId : Nat)
    (parts : List PartStatus)
    (hcd : hasCommitDecision txId log = true)
    (hnc : hasComplete txId log = false)
    (hall : ∀ p ∈ parts, p = .prepared) :
    ∀ p ∈ recoverCohort log txId parts, p = .committed := by
  simp only [recoverCohort, hnc, hcd, applyDirToAll, Bool.false_eq_true, ↓reduceIte, List.mem_map]
  rintro _ ⟨st, hmem, rfl⟩
  rw [hall st hmem]; rfl

/-- (b) If no CommitDecision in log, recoverCohort maps every prepared participant to aborted (induction on parts). -/
theorem recoverCohort_no_decision_aborts (log : List CoordLogEntry) (txId : Nat)
    (parts : List PartStatus)
    (hncd : hasCommitDecision txId log = false)
    (hnc : hasComplete txId log = false)
    (hall : ∀ p ∈ parts, p = .prepared) :
    ∀ p ∈ recoverCohort log txId parts, p = .aborted := by
  simp only [recoverCohort, hnc, hncd, applyDirToAll, Bool.false_eq_true, reduceIte, List.mem_map]
  rintro _ ⟨st, hmem, rfl⟩
  rw [hall st hmem]; rfl

/-- (c) applyPartCmd is idempotent: applying any directive twice gives the same result as once. -/
theorem applyPartCmd_idempotent (st : PartStatus) (dir : TwoPcDecision) :
    applyPartCmd (applyPartCmd st dir) dir = applyPartCmd st dir := by
  cases st <;> cases dir <;> rfl

/-- (c') Folding applyDirToAll is idempotent over arbitrary lists (by List.map_map + pointwise idempotency). -/
theorem applyDirToAll_idempotent (parts : List PartStatus) (dir : TwoPcDecision) :
    applyDirToAll (applyDirToAll parts dir) dir = applyDirToAll parts dir := by
  simp only [applyDirToAll, List.map_map]; congr 1; funext st; exact applyPartCmd_idempotent st dir

/-- Concrete 2PC bank state for a cross-shard transfer. -/
structure TwoPcBankState where
  bal1 : Int
  bal2 : Int
  deriving DecidableEq, Repr

/-- Run a 2PC transfer: commit applies debit+credit, abort is identity. -/
def runTwoPcTransfer (st : TwoPcBankState) (amount : Int) (decision : TwoPcDecision)
    : TwoPcBankState :=
  match decision with
  | .commit => { bal1 := st.bal1 - amount, bal2 := st.bal2 + amount }
  | .abort => st

/-- (d) Cross-shard 2PC transfer conserves total balance across both outcomes, over concrete state. -/
theorem twopc_conservation_all_outcomes (st : TwoPcBankState) (amount : Int)
    (decision : TwoPcDecision) :
    let st' := runTwoPcTransfer st amount decision
    st'.bal1 + st'.bal2 = st.bal1 + st.bal2 := by
  cases decision <;> simp [runTwoPcTransfer] <;> omega

/-- Recovery also conserves: recoverCohort + runTwoPcTransfer preserves total. -/
theorem twopc_recovery_conservation (st : TwoPcBankState) (amount : Int)
    (log : List CoordLogEntry) (txId : Nat) (_parts : List PartStatus) :
    let decision := if hasCommitDecision txId log && !hasComplete txId log
                    then TwoPcDecision.commit else TwoPcDecision.abort
    let st' := runTwoPcTransfer st amount decision
    st'.bal1 + st'.bal2 = st.bal1 + st.bal2 := by
  simp only; cases h : (hasCommitDecision txId log && !hasComplete txId log) <;> simp [runTwoPcTransfer] <;> omega

/-- Recovery of a completed transaction is a no-op. -/
theorem recoverCohort_complete_noop (log : List CoordLogEntry) (txId : Nat)
    (parts : List PartStatus)
    (hc : hasComplete txId log = true) :
    recoverCohort log txId parts = parts := by
  simp [recoverCohort, hc]

/-- Length preservation: recovery preserves the number of participants (by induction). -/
theorem recoverCohort_preserves_length (log : List CoordLogEntry) (txId : Nat)
    (parts : List PartStatus) :
    (recoverCohort log txId parts).length = parts.length := by
  unfold recoverCohort; split
  · rfl
  · split
    · simp [applyDirToAll]
    · simp [applyDirToAll]

/-! ## 7. `rt_mmap_tab` Handle ABA Immunity & `fstat` EOF Bounds Safety -/

/-- Mmap slot lifecycle states. -/
inductive MmapSlotState where
  | Free
  | Live
  | Closing
  deriving DecidableEq, Repr

/-- One slot in the mmap table. -/
structure MmapSlot where
  state : MmapSlotState
  gen : Nat
  readers : Nat
  off : Nat
  mlen : Nat
  stSize : Nat
  deriving DecidableEq, Repr

/-- A free slot with generation 0. -/
def freeMmapSlot : MmapSlot :=
  { state := .Free, gen := 0, readers := 0, off := 0, mlen := 0, stSize := 0 }

/-- Table of 256 mmap slots indexed by Nat (default Free). -/
abbrev MmapTable := Nat → MmapSlot

/-- Empty mmap table: all slots free. -/
def emptyMmapTable : MmapTable := fun _ => freeMmapSlot

/-- Encode a handle from (gen, slot). -/
def encodeHandle (gen slot : Nat) : Nat := gen * 256 + slot

/-- Decode gen from handle. -/
def decodeGen (h : Nat) : Nat := h / 256

/-- Decode slot index from handle. -/
def decodeSlot (h : Nat) : Nat := h % 256

/-- Allocate a slot: requires idx < 256, slot is Free, off + mlen <= stSize. -/
def allocSlot (tbl : MmapTable) (idx stSize off mlen : Nat) : Option (MmapTable × Nat) :=
  let slot := tbl idx
  match slot.state with
  | .Free =>
    if idx < 256 ∧ off + mlen ≤ stSize then
      let newGen := slot.gen + 1
      let newSlot : MmapSlot := { state := .Live, gen := newGen, readers := 0,
                                   off := off, mlen := mlen, stSize := stSize }
      some (fun i => if i == idx then newSlot else tbl i, encodeHandle newGen idx)
    else none
  | _ => none

/-- Acquire a reader: decode handle, require Live and matching gen, increment readers. -/
def acquireReader (tbl : MmapTable) (h : Nat) : Option (MmapTable × MmapSlot) :=
  let idx := decodeSlot h
  let hGen := decodeGen h
  let slot := tbl idx
  match slot.state with
  | .Live =>
    if slot.gen = hGen then
      let newSlot := { slot with readers := slot.readers + 1 }
      some (fun i => if i == idx then newSlot else tbl i, newSlot)
    else none
  | _ => none

/-- Release one reader on a slot. -/
def releaseReader (tbl : MmapTable) (idx : Nat) : MmapTable :=
  let slot := tbl idx
  fun i => if i == idx then { slot with readers := slot.readers - 1 } else tbl i

/-- Begin closing a slot: set state to Closing. -/
def beginClose (tbl : MmapTable) (h : Nat) : Option MmapTable :=
  let idx := decodeSlot h
  let hGen := decodeGen h
  let slot := tbl idx
  match slot.state with
  | .Live =>
    if slot.gen = hGen then
      some (fun i => if i == idx then { slot with state := .Closing } else tbl i)
    else none
  | _ => none

/-- Finish munmap: requires state = Closing and readers = 0, sets state to Free preserving gen. -/
def finishMunmap (tbl : MmapTable) (idx : Nat) : Option MmapTable :=
  let slot := tbl idx
  match slot.state, slot.readers with
  | .Closing, 0 =>
    some (fun i => if i == idx then { slot with state := .Free } else tbl i)
  | _, _ => none

/-- A read of rOff..rOff+rLen is valid if the mapping covers it within stSize. -/
def validRead (s : MmapSlot) (rOff rLen : Nat) : Prop :=
  s.off + s.mlen ≤ s.stSize ∧ rOff + rLen ≤ s.mlen

/-- Helper: finishMunmap returns none when the slot's state is Live. -/
private theorem finishMunmap_of_live (tbl : MmapTable) (idx : Nat) (h : (tbl idx).state = .Live) :
    finishMunmap tbl idx = none := by
  unfold finishMunmap; simp [h]

/-- Helper: acquireReader returns none when the slot's state is Closing. -/
private theorem acquireReader_of_closing (tbl : MmapTable) (h : Nat) (hst : (tbl (h % 256)).state = .Closing) :
    acquireReader tbl h = none := by
  unfold acquireReader; simp [decodeSlot, hst]

/-- (a) Encode/decode roundtrip for slot < 256. -/
theorem mmap_handle_encode_decode_roundtrip (gen slot : Nat) (hs : slot < 256) :
    decodeGen (encodeHandle gen slot) = gen ∧
    decodeSlot (encodeHandle gen slot) = slot := by
  unfold encodeHandle decodeGen decodeSlot; constructor <;> omega

/-- (b) Alloc -> beginClose -> finishMunmap -> re-alloc causes acquireReader on old handle to fail
    (strict gen monotonicity through lifecycle). -/
theorem mmap_alloc_close_reuse_rejects_stale_handle
    (idx stSize off mlen off2 mlen2 : Nat)
    (hIdx : idx < 256) (hBound : off + mlen ≤ stSize) (hBound2 : off2 + mlen2 ≤ stSize) :
    ∀ tbl1 h1 tbl2 tbl3 tbl4 h2,
      allocSlot emptyMmapTable idx stSize off mlen = some (tbl1, h1) →
      beginClose tbl1 h1 = some tbl2 →
      finishMunmap tbl2 idx = some tbl3 →
      allocSlot tbl3 idx stSize off2 mlen2 = some (tbl4, h2) →
      acquireReader tbl4 h1 = none := by
  intro tbl1 h1 tbl2 tbl3 tbl4 h2 ha hbc hfm ha2; have hidx_mod : idx % 256 = idx := Nat.mod_eq_of_lt hIdx
  have hidx_enc : (1 * 256 + idx) % 256 = idx := by omega
  have hgen1 : (1 * 256 + idx) / 256 = 1 := by omega
  simp only [allocSlot, emptyMmapTable, freeMmapSlot, hIdx, hBound, and_self, ↓reduceIte,
    Option.some.injEq, Prod.mk.injEq] at ha
  obtain ⟨rfl, rfl⟩ := ha
  simp only [beginClose, encodeHandle, decodeSlot, decodeGen, hidx_enc, beq_self_eq_true,
    ↓reduceIte, hgen1, Option.some.injEq] at hbc
  subst hbc; simp only [finishMunmap, beq_self_eq_true, reduceIte, Option.some.injEq] at hfm; subst hfm
  simp only [allocSlot, beq_self_eq_true, reduceIte, hIdx, hBound2, and_self, Option.some.injEq, Prod.mk.injEq] at ha2
  cases ha2; rename_i h1_ h2_; subst h1_; subst h2_
  simp only [acquireReader, encodeHandle, decodeSlot, decodeGen, hidx_enc, beq_self_eq_true, reduceIte, hgen1]; simp

/-- (c) validRead implies every accessed byte is within stSize. -/
theorem mmap_valid_read_within_st_size (s : MmapSlot) (rOff rLen : Nat)
    (hv : validRead s rOff rLen) (i : Nat) (hi : i < rLen) :
    s.off + rOff + i < s.stSize := by
  unfold validRead at hv; omega

/-- (d) After acquireReader succeeds, finishMunmap on that slot returns none
    (acquireReader yields a Live slot with readers > 0). -/
theorem mmap_finish_munmap_blocked_by_active_reader
    (tbl : MmapTable) (h : Nat) (tbl2 : MmapTable) (s2 : MmapSlot) :
    acquireReader tbl h = some (tbl2, s2) →
    finishMunmap tbl2 (decodeSlot h) = none := by
  intro hacq; simp only [decodeSlot]; simp only [acquireReader, decodeSlot, decodeGen] at hacq
  match hst : (tbl (h % 256)).state with
  | .Free => simp [hst] at hacq
  | .Closing => simp [hst] at hacq
  | .Live =>
    simp only [hst] at hacq; by_cases hg : (tbl (h % 256)).gen = h / 256
    . simp only [hg, reduceIte, Option.some.injEq, Prod.mk.injEq] at hacq; cases hacq; rename_i h1_ _; subst h1_
      apply finishMunmap_of_live; simp
    · simp [hg] at hacq

/-- (e) After beginClose, acquireReader on the same handle returns none
    (slot state is Closing, not Live). -/
theorem mmap_begin_close_blocks_acquire_reader
    (tbl : MmapTable) (h : Nat) (tbl2 : MmapTable) :
    beginClose tbl h = some tbl2 →
    acquireReader tbl2 h = none := by
  intro hbc; simp only [beginClose, decodeSlot, decodeGen] at hbc
  match hst : (tbl (h % 256)).state with
  | .Free => simp [hst] at hbc
  | .Closing => simp [hst] at hbc
  | .Live =>
    simp only [hst] at hbc; by_cases hg : (tbl (h % 256)).gen = h / 256
    . simp only [hg, reduceIte, Option.some.injEq] at hbc; subst hbc; apply acquireReader_of_closing; simp
    · simp [hg] at hbc

/-- (f) Release after acquire restores munmap eligibility (readers back to original). -/
theorem mmap_release_restores_munmap_eligibility
    (tbl : MmapTable) (h : Nat) (tbl2 : MmapTable) (s2 : MmapSlot)
    (hSlot : (tbl (decodeSlot h)).readers = 0)
    (hLive : (tbl (decodeSlot h)).state = .Live)
    (hGen : (tbl (decodeSlot h)).gen = decodeGen h) :
    acquireReader tbl h = some (tbl2, s2) →
    (releaseReader tbl2 (decodeSlot h) (decodeSlot h)).readers =
    (tbl (decodeSlot h)).readers := by
  intro hacq
  simp only [acquireReader, decodeSlot, decodeGen] at hacq hSlot hLive hGen ⊢
  simp only [hLive] at hacq
  simp only [hGen, reduceIte, Option.some.injEq, Prod.mk.injEq] at hacq
  cases hacq; rename_i h1_ h2_; subst h1_; subst h2_; simp only [releaseReader, beq_self_eq_true, reduceIte, hSlot]

/-! ## 8. Delta Checkpoint + WAL Replay Equivalence & LZ4 Fail-Closed Safety -/

/-- A delta is a list of (key, Option value) pairs applied to a snapshot. -/
def applyDelta (base : Table) : List (Nat × Option Row) → Table
  | [] => base
  | (k, v) :: rest => applyDelta (fun pk => if pk == k then v else base pk) rest

/-- (c) Applying an empty delta is the exact identity function on the base snapshot. -/
theorem delta_empty_identity (base : Table) :
    applyDelta base [] = base := by
  rfl

def diffKeys (keys : List Nat) (_base target : Table) : List (Nat × Option Row) :=
  keys.map (fun k => (k, target k))

/-- (a') applyDelta preserves base outside the delta's key set (by induction on the delta list). -/
theorem delta_apply_preserves_outside (base : Table) (delta : List (Nat × Option Row)) (k : Nat)
    (hout : ∀ p ∈ delta, p.fst ≠ k) :
    applyDelta base delta k = base k := by
  induction delta generalizing base with
  | nil => rfl
  | cons entry rest ih =>
    unfold applyDelta
    have hne : entry.fst ≠ k := hout entry (List.mem_cons_self ..)
    have hrest : ∀ p ∈ rest, p.fst ≠ k := fun p hp => hout p (List.mem_cons_of_mem _ hp)
    rw [ih _ hrest]; simp [beq_false_of_ne (Ne.symm hne)]

/-- Single-key delta application directly substitutes the value for that key. -/
theorem delta_apply_single (base : Table) (k : Nat) (v : Option Row) :
    applyDelta base [(k, v)] k = v := by
  simp [applyDelta]

/-- (a) applyDelta base (diffKeys [k] base target) k = target k for any single key. -/
theorem delta_apply_single_key (base target : Table) (k : Nat) :
    applyDelta base (diffKeys [k] base target) k = target k := by
  simp [diffKeys, applyDelta]

/-- diffKeys maps to corresponding keys. -/
theorem diffKeys_fst_eq (keys : List Nat) (base target : Table) :
    (diffKeys keys base target).map Prod.fst = keys := by
  unfold diffKeys; induction keys with | nil => rfl | cons k rest ih => simp [List.map_cons, ih]

/-- diffKeys membership: entries have first component in keys. -/
theorem diffKeys_mem_fst (keys : List Nat) (base target : Table) (p : Nat × Option Row)
    (hp : p ∈ diffKeys keys base target) : p.fst ∈ keys := by
  unfold diffKeys at hp; rw [List.mem_map] at hp; cases hp; rename_i kk h2_; cases h2_; rename_i hkk_mem h1_; subst h1_
  exact hkk_mem

/-- (a'') For non-duplicate keys, applyDelta base (diffKeys keys base target) agrees with target on each key (structural induction). -/
theorem delta_apply_covers_all_keys (base target : Table) (keys : List Nat)
    (hnodup : keys.Nodup) :
    ∀ k ∈ keys, applyDelta base (diffKeys keys base target) k = target k := by
  induction keys generalizing base with
  | nil => intro k hk; contradiction
  | cons key rest ih =>
    intro k hmem; simp only [List.nodup_cons] at hnodup; cases hnodup; rename_i hnotmem hnodup_rest; unfold diffKeys
    simp only [List.map_cons]; unfold applyDelta; simp only [List.mem_cons] at hmem; rcases hmem with rfl | hrest
    · -- k = key: remaining deltas (for rest) don't touch k since k ∉ rest
      have hpres := delta_apply_preserves_outside
        (fun pk => if pk == k then target k else base pk)
        (List.map (fun k => (k, target k)) rest) k
        (fun p hp h => hnotmem (h ▸ diffKeys_mem_fst rest base target p hp))
      rw [hpres]; simp
    · -- k ∈ rest: recurse
      exact ih (fun pk => if pk == key then target key else base pk) hnodup_rest k hrest

/-- (b) If base and target agree outside keys and keys has no duplicates, applying delta + WAL = target + WAL. -/
theorem delta_plus_wal_replay_eq (base target : Table) (keys : List Nat) (wal : List TxnOp)
    (hnodup : keys.Nodup)
    (hunchanged : ∀ k, k ∉ keys → base k = target k) :
    applyOps (applyDelta base (diffKeys keys base target)) wal =
    applyOps target wal := by
  congr 1; funext pk
  by_cases hmem : pk ∈ keys
  · exact delta_apply_covers_all_keys base target keys hnodup pk hmem
  · rw [delta_apply_preserves_outside base (diffKeys keys base target) pk]
    · exact hunchanged pk hmem
    · intro p hp
      exact fun h => hmem (h ▸ diffKeys_mem_fst keys base target p hp)

/-- LZ4 frame validation pipeline model. -/
structure Lz4Frame where
  uncompLen : Nat
  crc : Nat
  xxh : Nat
  payload : List Nat

/-- Decode an LZ4 frame, failing if cap exceeded or integrity check fails. -/
def decodeLz4Frame (f : Lz4Frame) (cap : Nat) (expectedCrc expectedXxh : Nat)
    : Option (List Nat) :=
  if f.uncompLen > cap then none
  else if f.crc ≠ expectedCrc then none
  else if f.xxh ≠ expectedXxh then none
  else some f.payload

/-- (d) LZ4 rejects when uncompLen > cap. -/
theorem lz4_rejects_overcap (f : Lz4Frame) (cap crc xxh : Nat) (hover : f.uncompLen > cap) :
    decodeLz4Frame f cap crc xxh = none := by
  simp [decodeLz4Frame, hover]

/-- (d') LZ4 rejects when CRC mismatches. -/
theorem lz4_rejects_bad_crc (f : Lz4Frame) (cap crc xxh : Nat)
    (hcap : ¬(f.uncompLen > cap)) (hcrc : f.crc ≠ crc) :
    decodeLz4Frame f cap crc xxh = none := by
  simp [decodeLz4Frame, hcap, hcrc]

/-- (d'') LZ4 rejects when XXH mismatches. -/
theorem lz4_rejects_bad_xxh (f : Lz4Frame) (cap crc xxh : Nat)
    (hcap : ¬(f.uncompLen > cap)) (hcrc : f.crc = crc) (hxxh : f.xxh ≠ xxh) :
    decodeLz4Frame f cap crc xxh = none := by
  simp [decodeLz4Frame, hcap, hcrc, hxxh]

/-- LZ4 accepts only when all three checks pass. -/
theorem lz4_accepts_valid (f : Lz4Frame) (cap : Nat)
    (hcap : ¬(f.uncompLen > cap)) :
    decodeLz4Frame f cap f.crc f.xxh = some f.payload := by
  simp [decodeLz4Frame, hcap]

/-! ## 9. Abstract Serializable Snapshot Isolation (SSI, Cahill et al. 2009) Model -/

/-- SIREAD predicate lock covering a point key, inclusive PK range, or full table scan. -/
inductive SsiPred where
  | key (tableId : Nat) (pk : Nat)
  | range (tableId : Nat) (loPk : Nat) (hiPk : Nat)
  | table (tableId : Nat)
  deriving DecidableEq, Repr

/-- Predicate match between a SIREAD lock and a write target `(tableId, pk)`. -/
def predMatches (p : SsiPred) (tableId pk : Nat) : Bool :=
  match p with
  | .key t k => t == tableId && k == pk
  | .range t lo hi => t == tableId && decide (lo ≤ pk) && decide (pk ≤ hi)
  | .table t => t == tableId

/-- True when any SIREAD predicate lock in `ps` matches write target `(tableId, pk)`. -/
def predsMatchKey (ps : List SsiPred) (tableId pk : Nat) : Bool :=
  ps.any (fun p => predMatches p tableId pk)

/-- Abstract SSI transaction descriptor with predicate locks and sticky summarized conflict flags. -/
structure SsiTxnRec where
  txid : Nat
  snapVer : Nat
  commitVer : Nat
  committed : Bool
  readPreds : List SsiPred
  writeKeys : Nat → Nat → Bool
  hasInConflict : Bool
  hasOutConflict : Bool

/-- Two distinct transactions are concurrent iff neither committed before the other started. -/
def ssiConcurrent (t1 t2 : SsiTxnRec) : Prop :=
  t1.txid ≠ t2.txid ∧
  (t2.committed = false ∨ t1.snapVer < t2.commitVer) ∧
  (t1.committed = false ∨ t2.snapVer < t1.commitVer)

/-- Read-write antidependency edge `t1 --rw--> t2`: concurrent `t1` holds a SIREAD predicate
    matching a `(tableId, pk)` written by `t2`. -/
def ssiRwEdge (t1 t2 : SsiTxnRec) : Prop :=
  ssiConcurrent t1 t2 ∧
  ∃ tid pk, predsMatchKey t1.readPreds tid pk = true ∧ t2.writeKeys tid pk = true

/-- Write-write dependency edge `t1 --ww--> t2`: committed `t1` commits before committed `t2` on a shared key. -/
def ssiWwEdge (t1 t2 : SsiTxnRec) : Prop :=
  t1.txid ≠ t2.txid ∧ t1.committed = true ∧ t2.committed = true ∧
  t1.commitVer < t2.commitVer ∧ ∃ tid pk, t1.writeKeys tid pk = true ∧ t2.writeKeys tid pk = true

/-- Write-read dependency edge `t1 --wr--> t2`: `t2` reads from a snapshot at or after `t1`'s commit. -/
def ssiWrEdge (t1 t2 : SsiTxnRec) : Prop :=
  t1.txid ≠ t2.txid ∧ t1.committed = true ∧ t1.commitVer ≤ t2.snapVer ∧
  ∃ tid pk, t1.writeKeys tid pk = true ∧ predsMatchKey t2.readPreds tid pk = true

/-- Combined serialization graph edge over `wr`, `ww`, and `rw` dependencies. -/
def ssiDepEdge (t1 t2 : SsiTxnRec) : Prop :=
  ssiWrEdge t1 t2 ∨ ssiWwEdge t1 t2 ∨ ssiRwEdge t1 t2

/-- A dangerous structure is two consecutive rw-edges `t1 --rw--> t2 --rw--> t3` among committed txns. -/
def ssiHasDangerousStructure (H : List SsiTxnRec) : Prop :=
  ∃ t1 t2 t3, t1 ∈ H ∧ t2 ∈ H ∧ t3 ∈ H ∧
    t1.committed = true ∧ t2.committed = true ∧ t3.committed = true ∧
    ssiRwEdge t1 t2 ∧ ssiRwEdge t2 t3

/-- A First-Committer-Wins ww-conflict is two concurrent committed txns writing a shared key. -/
def ssiHasWwConflict (H : List SsiTxnRec) : Prop :=
  ∃ t1 t2, t1 ∈ H ∧ t2 ∈ H ∧ t1.committed = true ∧ t2.committed = true ∧
    ssiConcurrent t1 t2 ∧ ∃ tid pk, t1.writeKeys tid pk = true ∧ t2.writeKeys tid pk = true

/-- Validity invariant enforced on every committed SSI history. -/
def SsiValidHistory (H : List SsiTxnRec) : Prop :=
  (∀ t ∈ H, t.committed = true → t.snapVer < t.commitVer) ∧
  ¬ ssiHasWwConflict H ∧
  ¬ ssiHasDangerousStructure H

/-- Non-empty directed path in the serialization graph restricted to committed transactions in H. -/
inductive SsiDepPath (H : List SsiTxnRec) : SsiTxnRec → SsiTxnRec → Prop where
  | single {a b : SsiTxnRec} :
      a ∈ H → b ∈ H → a.committed = true → b.committed = true →
      ssiDepEdge a b → SsiDepPath H a b
  | step {a b c : SsiTxnRec} :
      a ∈ H → b ∈ H → a.committed = true → b.committed = true →
      ssiDepEdge a b → SsiDepPath H b c → SsiDepPath H a c

/-- Strict potential function proving global serializability (acyclicity) of every valid SSI history. -/
noncomputable def ssiPotential (H : List SsiTxnRec) (t : SsiTxnRec) : Nat :=
  letI := Classical.propDecidable (∃ u ∈ H, u.committed = true ∧ ssiRwEdge t u)
  if ∃ u ∈ H, u.committed = true ∧ ssiRwEdge t u then
    2 * t.snapVer + 1
  else
    2 * t.commitVer

/-- Prunable predicate matching lib/db/ssi.aln `gc-prunable-p`. -/
def ssiGcPrunable (minActiveSnap : Nat) (t : SsiTxnRec) : Bool :=
  t.committed && decide (t.commitVer ≤ minActiveSnap)

/-- Retain `t` across SIREAD GC, keeping summarized conflict flags monotonically sticky. -/
def ssiGcRetain (t : SsiTxnRec) (prunedIn prunedOut : Bool) : SsiTxnRec :=
  { t with
    hasInConflict := t.hasInConflict || prunedIn
    hasOutConflict := t.hasOutConflict || prunedOut }

/-- Explicit SIREAD GC transition: removes committed txns with `commitVer <= minActiveSnap`
    while preserving sticky `hasInConflict` / `hasOutConflict` flags on all retained txns. -/
def ssiGcStep (minActiveSnap : Nat) (H : List SsiTxnRec) : List SsiTxnRec :=
  H.filterMap (fun t =>
    if ssiGcPrunable minActiveSnap t then none
    else some (ssiGcRetain t false false))

/-- Record an incoming rw-edge onto `t` (sets `hasInConflict := true`, preserves `hasOutConflict`). -/
def ssiRecordInConflict (t : SsiTxnRec) : SsiTxnRec :=
  { t with hasInConflict := true }

/-- Dangerous-structure pivot check using sticky summarized conflict flags. -/
def ssiIsPivotFlag (t : SsiTxnRec) : Bool :=
  t.hasInConflict && t.hasOutConflict

/-- 1. Concurrency is symmetric. -/
theorem ssi_concurrent_symm (t1 t2 : SsiTxnRec) (h : ssiConcurrent t1 t2) :
    ssiConcurrent t2 t1 := by
  cases h; rename_i hne h1_; cases h1_; rename_i h1 h2; exact .intro hne.symm (.intro h2 h1)

/-- 2. A transaction is never concurrent with itself. -/
theorem ssi_no_self_concurrent (t : SsiTxnRec) : ¬ ssiConcurrent t t := by
  intro h; exact h.1 rfl

/-- 3. A transaction that committed at or before t2's snapshot is not concurrent with t2. -/
theorem ssi_committed_before_snap_not_concurrent (t1 t2 : SsiTxnRec)
    (hc1 : t1.committed = true) (hle : t1.commitVer ≤ t2.snapVer) :
    ¬ ssiConcurrent t1 t2 := by
  intro h; cases h; rename_i _ h1_; cases h1_; rename_i _ h2; rcases h2 with hfalse | hlt
  . rw [hc1] at hfalse; cases hfalse
  · exact Nat.not_lt_of_ge hle hlt

/-- 4. Every rw-antidependency requires the two transactions to be concurrent. -/
theorem ssi_rw_requires_concurrent (t1 t2 : SsiTxnRec) (hrw : ssiRwEdge t1 t2) :
    ssiConcurrent t1 t2 := hrw.1

/-- 5. In a valid SSI history, no committed transaction can be a pivot with committed rw-in and rw-out neighbors. -/
theorem ssi_dangerous_structure_aborts_pivot (H : List SsiTxnRec) (hval : SsiValidHistory H)
    (t1 p t3 : SsiTxnRec) (hm1 : t1 ∈ H) (hmp : p ∈ H) (hm3 : t3 ∈ H)
    (hc1 : t1.committed = true) (hcp : p.committed = true) (hc3 : t3.committed = true)
    (hin : ssiRwEdge t1 p) (hout : ssiRwEdge p t3) : False :=
  hval.2.2 ⟨t1, p, t3, hm1, hmp, hm3, hc1, hcp, hc3, hin, hout⟩

/-- 6. Classic 2-txn write skew (`t1 --rw--> t2 --rw--> t1`) is impossible in any valid SSI history. -/
theorem ssi_write_skew_2txn_impossible (H : List SsiTxnRec) (hval : SsiValidHistory H)
    (t1 t2 : SsiTxnRec) (hm1 : t1 ∈ H) (hm2 : t2 ∈ H)
    (hc1 : t1.committed = true) (hc2 : t2.committed = true)
    (hrw12 : ssiRwEdge t1 t2) (hrw21 : ssiRwEdge t2 t1) : False :=
  hval.2.2 ⟨t1, t2, t1, hm1, hm2, hm1, hc1, hc2, hc1, hrw12, hrw21⟩

/-- Concrete 2-doctor on-call state: doctor 1 and doctor 2 on-call booleans. -/
def doctorOnCallAfter (c1 c2 : Bool) : Bool × Bool :=
  (!c1, !c2)

/-- 7. Under SSI, both concurrent doctors trying to go off-call cannot both commit, preserving >= 1 on call. -/
theorem ssi_doctor_oncall_invariant_preserved (H : List SsiTxnRec) (hval : SsiValidHistory H)
    (t1 t2 : SsiTxnRec) (hm1 : t1 ∈ H) (hm2 : t2 ∈ H)
    (hconc : ssiConcurrent t1 t2) (tid : Nat)
    (hr1 : SsiPred.key tid 2 ∈ t1.readPreds) (hw1 : t1.writeKeys tid 1 = true)
    (hr2 : SsiPred.key tid 1 ∈ t2.readPreds) (hw2 : t2.writeKeys tid 2 = true) :
    (doctorOnCallAfter t1.committed t2.committed).1 = true ∨
    (doctorOnCallAfter t1.committed t2.committed).2 = true := by
  cases hc1 : t1.committed with
  | false => left; simp [doctorOnCallAfter]
  | true =>
    cases hc2 : t2.committed with
    | false => right; simp [doctorOnCallAfter]
    | true =>
      exfalso
      have hm12 : predsMatchKey t1.readPreds tid 2 = true := by
        unfold predsMatchKey; rw [List.any_eq_true]
        exact .intro (SsiPred.key tid 2) (.intro hr1 (by simp [predMatches]))
      have hm21 : predsMatchKey t2.readPreds tid 1 = true := by
        unfold predsMatchKey; rw [List.any_eq_true]
        exact .intro (SsiPred.key tid 1) (.intro hr2 (by simp [predMatches]))
      have hrw12 : ssiRwEdge t1 t2 := ⟨hconc, tid, 2, hm12, hw2⟩
      have hrw21 : ssiRwEdge t2 t1 := ⟨ssi_concurrent_symm t1 t2 hconc, tid, 1, hm21, hw1⟩
      exact ssi_write_skew_2txn_impossible H hval t1 t2 hm1 hm2 hc1 hc2 hrw12 hrw21

/-- 8. Phantom range write skew: inserting a new key inside a concurrent `PredRange` scan
    creates an rw-edge and prevents both concurrent transactions from committing. -/
theorem ssi_pred_range_phantom_detected (H : List SsiTxnRec) (hval : SsiValidHistory H)
    (t1 t2 : SsiTxnRec) (hm1 : t1 ∈ H) (hm2 : t2 ∈ H)
    (hc1 : t1.committed = true) (hc2 : t2.committed = true)
    (hconc : ssiConcurrent t1 t2) (tid lo hi pk1 pk2 : Nat)
    (hr1 : SsiPred.range tid lo hi ∈ t1.readPreds)
    (hr2 : SsiPred.range tid lo hi ∈ t2.readPreds)
    (hb1 : lo ≤ pk1 ∧ pk1 ≤ hi) (hb2 : lo ≤ pk2 ∧ pk2 ≤ hi)
    (hw1 : t1.writeKeys tid pk1 = true) (hw2 : t2.writeKeys tid pk2 = true) : False := by
  have hm12 : predsMatchKey t1.readPreds tid pk2 = true := by
    unfold predsMatchKey; rw [List.any_eq_true]
    exact .intro (SsiPred.range tid lo hi) (.intro hr1 (by simp [predMatches, hb2.1, hb2.2]))
  have hm21 : predsMatchKey t2.readPreds tid pk1 = true := by
    unfold predsMatchKey; rw [List.any_eq_true]
    exact .intro (SsiPred.range tid lo hi) (.intro hr2 (by simp [predMatches, hb1.1, hb1.2]))
  have hrw12 : ssiRwEdge t1 t2 := ⟨hconc, tid, pk2, hm12, hw2⟩
  have hrw21 : ssiRwEdge t2 t1 := ⟨ssi_concurrent_symm t1 t2 hconc, tid, pk1, hm21, hw1⟩
  exact ssi_write_skew_2txn_impossible H hval t1 t2 hm1 hm2 hc1 hc2 hrw12 hrw21

/-- 8b. Phantom table write skew: inserting any key into a table scanned with `PredTable`
    creates an rw-edge and prevents both concurrent transactions from committing. -/
theorem ssi_pred_table_phantom_detected (H : List SsiTxnRec) (hval : SsiValidHistory H)
    (t1 t2 : SsiTxnRec) (hm1 : t1 ∈ H) (hm2 : t2 ∈ H)
    (hc1 : t1.committed = true) (hc2 : t2.committed = true)
    (hconc : ssiConcurrent t1 t2) (tid pk1 pk2 : Nat)
    (hr1 : SsiPred.table tid ∈ t1.readPreds)
    (hr2 : SsiPred.table tid ∈ t2.readPreds)
    (hw1 : t1.writeKeys tid pk1 = true) (hw2 : t2.writeKeys tid pk2 = true) : False := by
  have hm12 : predsMatchKey t1.readPreds tid pk2 = true := by
    unfold predsMatchKey; rw [List.any_eq_true]; exact .intro (SsiPred.table tid) (.intro hr1 (by simp [predMatches]))
  have hm21 : predsMatchKey t2.readPreds tid pk1 = true := by
    unfold predsMatchKey; rw [List.any_eq_true]; exact .intro (SsiPred.table tid) (.intro hr2 (by simp [predMatches]))
  have hrw12 : ssiRwEdge t1 t2 := ⟨hconc, tid, pk2, hm12, hw2⟩
  have hrw21 : ssiRwEdge t2 t1 := ⟨ssi_concurrent_symm t1 t2 hconc, tid, pk1, hm21, hw1⟩
  exact ssi_write_skew_2txn_impossible H hval t1 t2 hm1 hm2 hc1 hc2 hrw12 hrw21

/-- 9. Fekete et al. 3-txn read-only anomaly (`t3 --rw--> t2 --rw--> t1`, with `t3` read-only) is prevented. -/
theorem ssi_read_only_anomaly_prevented (H : List SsiTxnRec) (hval : SsiValidHistory H)
    (t1 t2 t3 : SsiTxnRec) (hm1 : t1 ∈ H) (hm2 : t2 ∈ H) (hm3 : t3 ∈ H)
    (hc1 : t1.committed = true) (hc2 : t2.committed = true) (hc3 : t3.committed = true)
    (_hro3 : ∀ tid k, t3.writeKeys tid k = false)
    (hrw32 : ssiRwEdge t3 t2) (hrw21 : ssiRwEdge t2 t1) : False :=
  hval.2.2 ⟨t3, t2, t1, hm3, hm2, hm1, hc3, hc2, hc1, hrw32, hrw21⟩

/-- 10. First-Committer-Wins ww-conflict is rejected in every valid SSI history. -/
theorem ssi_fcw_ww_conflict_rejected (H : List SsiTxnRec) (hval : SsiValidHistory H)
    (t1 t2 : SsiTxnRec) (hm1 : t1 ∈ H) (hm2 : t2 ∈ H)
    (hc1 : t1.committed = true) (hc2 : t2.committed = true)
    (hconc : ssiConcurrent t1 t2) (tid pk : Nat)
    (hw1 : t1.writeKeys tid pk = true) (hw2 : t2.writeKeys tid pk = true) : False :=
  hval.2.1 ⟨t1, t2, hm1, hm2, hc1, hc2, hconc, tid, pk, hw1, hw2⟩

/-- 11. Two disjoint single-key transactions form a valid SSI history (zero false aborts, equivalent to SI). -/
theorem ssi_disjoint_single_key_zero_false_abort (t1 t2 : SsiTxnRec)
    (h1 : t1.snapVer < t1.commitVer) (h2 : t2.snapVer < t2.commitVer)
    (hdisj_rw12 : ∀ tid k, predsMatchKey t1.readPreds tid k = true → t2.writeKeys tid k = false)
    (hdisj_rw21 : ∀ tid k, predsMatchKey t2.readPreds tid k = true → t1.writeKeys tid k = false)
    (hdisj_ww : ∀ tid k, t1.writeKeys tid k = true → t2.writeKeys tid k = false) :
    SsiValidHistory [t1, t2] := by
  refine ⟨?_, ?_, ?_⟩
  . intro t ht _; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl <;> assumption
  · rintro ⟨a, b, ha, hb, _, _, hconc, tid, k, hwa, hwb⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact hconc.1 rfl
    · have := hdisj_ww tid k hwa; rw [hwb] at this; cases this
    · have := hdisj_ww tid k hwb; rw [hwa] at this; cases this
    · exact hconc.1 rfl
  · rintro ⟨a, b, c, ha, hb, _, _, _, _, hab, _⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases hab with ⟨hconc, tid, k, hra, hwb⟩
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact hconc.1 rfl
    · have := hdisj_rw12 tid k hra; rw [hwb] at this; cases this
    · have := hdisj_rw21 tid k hra; rw [hwb] at this; cases this
    · exact hconc.1 rfl

/-- 12. Two concurrent txns with only a one-way rw-edge (`t1 --rw--> t2`) commit with zero false aborts. -/
theorem ssi_one_way_rw_no_false_abort (t1 t2 : SsiTxnRec)
    (h1 : t1.snapVer < t1.commitVer) (h2 : t2.snapVer < t2.commitVer)
    (hno_rw21 : ∀ tid k, predsMatchKey t2.readPreds tid k = true → t1.writeKeys tid k = false)
    (hno_ww : ∀ tid k, t1.writeKeys tid k = true → t2.writeKeys tid k = false) :
    SsiValidHistory [t1, t2] := by
  refine ⟨?_, ?_, ?_⟩
  . intro t ht _; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl <;> assumption
  · rintro ⟨a, b, ha, hb, _, _, hconc, tid, k, hwa, hwb⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact hconc.1 rfl
    · have := hno_ww tid k hwa; rw [hwb] at this; cases this
    · have := hno_ww tid k hwb; rw [hwa] at this; cases this
    · exact hconc.1 rfl
  · rintro ⟨a, b, c, ha, hb, hc, _, _, _, hab, hbc⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb hc
    rcases hab with ⟨hconc1, tid1, k1, hra, hwb⟩
    rcases hbc with ⟨hconc2, tid2, k2, hrb, hwc⟩
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
    · exact hconc1.1 rfl
    · exact hconc1.1 rfl
    · have := hno_rw21 tid2 k2 hrb; rw [hwc] at this; cases this
    · exact hconc2.1 rfl
    · exact hconc2.1 rfl
    · have := hno_rw21 tid1 k1 hra; rw [hwb] at this; cases this
    · exact hconc1.1 rfl
    · exact hconc1.1 rfl

/-- 13. No three committed transactions in a valid SSI history can form a 3-cycle of rw-edges. -/
theorem ssi_committed_rw_graph_no_3cycle (H : List SsiTxnRec) (hval : SsiValidHistory H)
    (t1 t2 t3 : SsiTxnRec) (hm1 : t1 ∈ H) (hm2 : t2 ∈ H) (hm3 : t3 ∈ H)
    (hc1 : t1.committed = true) (hc2 : t2.committed = true) (hc3 : t3.committed = true)
    (h12 : ssiRwEdge t1 t2) (h23 : ssiRwEdge t2 t3) (_h31 : ssiRwEdge t3 t1) : False :=
  hval.2.2 ⟨t1, t2, t3, hm1, hm2, hm3, hc1, hc2, hc3, h12, h23⟩

/-- 14. Every dependency edge (`wr`, `ww`, or `rw`) in a valid SSI history strictly increases `ssiPotential`. -/
theorem ssi_potential_strict_mono (H : List SsiTxnRec) (hval : SsiValidHistory H)
    (a b : SsiTxnRec) (hma : a ∈ H) (hmb : b ∈ H)
    (hca : a.committed = true) (hcb : b.committed = true)
    (hedge : ssiDepEdge a b) :
    ssiPotential H a < ssiPotential H b := by
  have hsa : a.snapVer < a.commitVer := hval.1 a hma hca; have hsb : b.snapVer < b.commitVer := hval.1 b hmb hcb
  unfold ssiPotential; rcases hedge with hwr | hww | hrw
  . have hle : a.commitVer <= b.snapVer := hwr.2.2.1; split <;> split <;> omega
  · rcases hww with ⟨hne, _, _, hlt, tid, k, hwa, hwb⟩
    have hle : a.commitVer ≤ b.snapVer := by
      by_cases hcmp : a.commitVer ≤ b.snapVer
      · exact hcmp
      · exfalso
        have hgt : b.snapVer < a.commitVer := Nat.lt_of_not_ge hcmp
        have hconc : ssiConcurrent a b := .intro hne (.intro (Or.inr (Nat.lt_trans hsa hlt)) (Or.inr hgt))
        exact hval.2.1 ⟨a, b, hma, hmb, hca, hcb, hconc, tid, k, hwa, hwb⟩
    split <;> split <;> omega
  · have ha_out : ∃ u ∈ H, u.committed = true ∧ ssiRwEdge a u := ⟨b, hmb, hcb, hrw⟩
    have hb_no_out : ¬ ∃ u ∈ H, u.committed = true ∧ ssiRwEdge b u := by
      rintro ⟨u, hmu, hcu, hbu⟩
      exact hval.2.2 ⟨a, b, u, hma, hmb, hmu, hca, hcb, hcu, hrw, hbu⟩
    have hlt : a.snapVer < b.commitVer := by
      rcases hrw.1.2.1 with hfalse | hlt'
      · rw [hcb] at hfalse; cases hfalse
      · exact hlt'
    simp only [ha_out, hb_no_out, reduceIte]; omega

/-- 15. Global Serializability (Acyclicity): no valid SSI history contains any directed cycle over (wr, ww, rw). -/
theorem ssi_serializability_acyclic (H : List SsiTxnRec) (hval : SsiValidHistory H)
    (a : SsiTxnRec) (hpath : SsiDepPath H a a) : False := by
  have hmono : ∀ x y, SsiDepPath H x y → ssiPotential H x < ssiPotential H y := by
    intro x y hp
    induction hp with
    | single hx hy hcx hcy hedge => exact ssi_potential_strict_mono H hval _ _ hx hy hcx hcy hedge
    | step hx hy hcx hcy hedge _ ih => exact Nat.lt_trans (ssi_potential_strict_mono H hval _ _ hx hy hcx hcy hedge) ih
  exact Nat.lt_irrefl (ssiPotential H a) (hmono a a hpath)

/-- 16. Safe SIREAD GC: any committed txn with `commitVer <= minActiveSnap` has zero concurrency with active/future txns. -/
theorem ssi_gc_safe_no_concurrent_active (tc ta : SsiTxnRec) (minActiveSnap : Nat)
    (hcc : tc.committed = true) (hold : tc.commitVer ≤ minActiveSnap)
    (hactive : minActiveSnap ≤ ta.snapVer) :
    ¬ ssiConcurrent tc ta ∧ ¬ ssiConcurrent ta tc := by
  have hle : tc.commitVer ≤ ta.snapVer := Nat.le_trans hold hactive
  have h1 : ¬ ssiConcurrent tc ta :=
    ssi_committed_before_snap_not_concurrent tc ta hcc hle
  have h2 : ¬ ssiConcurrent ta tc := fun h => h1 (ssi_concurrent_symm ta tc h)
  exact ⟨h1, h2⟩

/-- 17. Summarized-flag SIREAD GC soundness: pruning `T3` with `commitVer <= minActiveSnap`
    drops `T3` from `ssiGcStep` while NEVER clearing `T2.hasOutConflict`, so any subsequent
    active `T1` forming `T1 --rw--> T2` still triggers pivot detection and aborts. -/
theorem ssi_gc_preserves_sticky_out_conflict (H : List SsiTxnRec) (minActiveSnap : Nat)
    (t2 t3 : SsiTxnRec) (hm2 : t2 ∈ H)
    (hc3 : t3.committed = true) (hold3 : t3.commitVer ≤ minActiveSnap)
    (hkeep2 : minActiveSnap < t2.commitVer) (hout2 : t2.hasOutConflict = true) :
    (∀ u ∈ ssiGcStep minActiveSnap H, u.committed = true → minActiveSnap < u.commitVer) ∧
    ssiGcPrunable minActiveSnap t3 = true ∧
    ∃ t2' ∈ ssiGcStep minActiveSnap H,
      t2'.txid = t2.txid ∧
      t2'.hasOutConflict = true ∧
      ssiIsPivotFlag (ssiRecordInConflict t2') = true := by
  refine ⟨?_, ?_, ?_⟩
  . intro u hu hcu; unfold ssiGcStep at hu; rw [List.mem_filterMap] at hu
    cases hu; rename_i x h1_; cases h1_; rename_i _ hx; split at hx
    · cases hx
    . rename_i hnp; injection hx with hxu; subst hxu; simp only [ssiGcRetain] at hcu
      simp only [ssiGcPrunable, hcu, Bool.true_and, decide_eq_true_eq] at hnp; exact Nat.lt_of_not_ge hnp
  · simp [ssiGcPrunable, hc3, hold3]
  · refine ⟨ssiGcRetain t2 false false, ?_, rfl, ?_, ?_⟩
    . unfold ssiGcStep; rw [List.mem_filterMap]; refine .intro t2 (.intro hm2 ?_)
      have hnp : ssiGcPrunable minActiveSnap t2 = false := by
        unfold ssiGcPrunable
        cases t2.committed with
        | false => rfl
        | true => have hnotle : Not (t2.commitVer <= minActiveSnap) := Nat.not_le_of_gt hkeep2; simp [hnotle]
      simp [hnp]
    · simp [ssiGcRetain, hout2]
    · simp [ssiIsPivotFlag, ssiRecordInConflict, ssiGcRetain, hout2]

/-! ## 10. B*-Tree Sibling Redistribution (`pager.aln`) -/

/-- Strictly ascending key order for a B*-tree leaf entry list `(key, val)`. -/
inductive BStarSorted : List (Nat × Nat) → Prop where
  | nil : BStarSorted []
  | cons (x : Nat × Nat) (xs : List (Nat × Nat))
      (hlt : ∀ y ∈ xs, x.1 < y.1) (hxs : BStarSorted xs) : BStarSorted (x :: xs)

/-- Every key in `L` is strictly less than every key in `R`. -/
def BStarAllLt (L R : List (Nat × Nat)) : Prop :=
  ∀ x ∈ L, ∀ y ∈ R, x.1 < y.1

private theorem bstar_sorted_append_iff (L R : List (Nat × Nat)) :
    BStarSorted (L ++ R) ↔ BStarSorted L ∧ BStarSorted R ∧ BStarAllLt L R := by
  induction L with
  | nil => simp [BStarAllLt]; intro _; exact BStarSorted.nil
  | cons a xs ih =>
    constructor
    · intro h
      cases h with
      | cons _ _ hlt hrest =>
        have (.intro hxs (.intro hR hall)) := ih.mp hrest
        refine .intro (BStarSorted.cons a xs (fun y hy => hlt y (List.mem_append_left R hy)) hxs) (.intro hR ?_)
        intro x hx y hy; simp only [List.mem_cons] at hx; rcases hx with rfl | hxs'
        · exact hlt y (List.mem_append_right xs hy)
        · exact hall x hxs' y hy
    · intro ⟨hL, hR, hall⟩
      cases hL with
      | cons _ _ hlt hxs =>
        apply BStarSorted.cons
        · intro y hy
          change y ∈ xs ++ R at hy
          rw [List.mem_append] at hy; rcases hy with hy | hy
          · exact hlt y hy
          · exact hall a (List.Mem.head xs) y hy
        · exact ih.mpr ⟨hxs, hR, fun x hx y hy => hall x (List.Mem.tail a hx) y hy⟩

/-- Shift `m` rightmost entries from left leaf `L` into right leaf `R`. -/
def bstarShiftRight (L R : List (Nat × Nat)) (m : Nat) :
    List (Nat × Nat) × List (Nat × Nat) :=
  let cut := L.length - m
  (L.take cut, L.drop cut ++ R)

/-- Shift `m` leftmost entries from right leaf `R` into left leaf `L`. -/
def bstarShiftLeft (L R : List (Nat × Nat)) (m : Nat) :
    List (Nat × Nat) × List (Nat × Nat) :=
  (L ++ R.take m, R.drop m)

/-- Minimum key of a non-empty leaf (used as the parent separator key `newSep`). -/
def bstarMinKey : List (Nat × Nat) → Nat
  | [] => 0
  | x :: _ => x.1

/-- Linear key lookup in a single leaf. -/
def bstarLeafLookup : List (Nat × Nat) → Nat → Option Nat
  | [], _ => none
  | (k', v) :: rest, k => if k == k' then some v else bstarLeafLookup rest k

/-- Two-leaf routed lookup using parent separator `sep`: keys `< sep` go left, `>= sep` go right. -/
def bstarTwoLeafLookup (L R : List (Nat × Nat)) (sep k : Nat) : Option Nat :=
  if k < sep then bstarLeafLookup L k else bstarLeafLookup R k

private theorem bstar_leafLookup_none_of_lt (L : List (Nat × Nat)) (k : Nat)
    (h : ∀ x ∈ L, x.1 < k) : bstarLeafLookup L k = none := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | mk k' v =>
      have hlt : k' < k := h (k', v) (List.Mem.head xs)
      have hne : (k == k') = false := by simp [beq_eq_false_iff_ne]; exact Nat.ne_of_gt hlt
      simp only [bstarLeafLookup, hne]; exact ih (fun y hy => h y (List.Mem.tail (k', v) hy))

private theorem bstar_leafLookup_none_of_gt (R : List (Nat × Nat)) (k : Nat)
    (h : ∀ y ∈ R, k < y.1) : bstarLeafLookup R k = none := by
  induction R with
  | nil => rfl
  | cons y ys ih =>
    cases y with
    | mk k' v =>
      have hlt : k < k' := h (k', v) (List.Mem.head ys)
      have hne : (k == k') = false := by simp [beq_eq_false_iff_ne]; exact Nat.ne_of_lt hlt
      simp only [bstarLeafLookup, hne]; exact ih (fun z hz => h z (List.Mem.tail (k', v) hz))

private theorem bstar_leafLookup_append (L R : List (Nat × Nat)) (k : Nat) :
    bstarLeafLookup (L ++ R) k =
      match bstarLeafLookup L k with
      | some v => some v
      | none => bstarLeafLookup R k := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | mk k' v =>
      simp only [List.cons_append, bstarLeafLookup]; by_cases heq : k = k'
      · simp [heq]
      · simp [beq_iff_eq, heq, ih]

private theorem bstar_twoLeafLookup_eq_append (L R : List (Nat × Nat)) (sep k : Nat)
    (hL : ∀ x ∈ L, x.1 < sep) (hR : ∀ y ∈ R, sep ≤ y.1) :
    bstarTwoLeafLookup L R sep k = bstarLeafLookup (L ++ R) k := by
  rw [bstar_leafLookup_append]; unfold bstarTwoLeafLookup; by_cases hk : k < sep
  · simp only [hk, ↓reduceIte]
    have hnone : bstarLeafLookup R k = none :=
      bstar_leafLookup_none_of_gt R k (fun y hy => Nat.lt_of_lt_of_le hk (hR y hy))
    cases hlook : bstarLeafLookup L k with | some v => rfl | none => exact hnone.symm
  . simp only [hk, reduceIte]; have hge : sep <= k := Nat.le_of_not_lt hk
    have hnone : bstarLeafLookup L k = none :=
      bstar_leafLookup_none_of_lt L k (fun x hx => Nat.lt_of_lt_of_le (hL x hx) hge)
    rw [hnone]

private theorem bstar_minKey_le_all (R : List (Nat × Nat)) (hR : BStarSorted R) :
    ∀ y ∈ R, bstarMinKey R ≤ y.1 := by
  cases hR with
  | nil => intro y hy; cases hy
  | cons a xs hlt _ =>
    intro y hy; simp only [bstarMinKey]; simp only [List.mem_cons] at hy; rcases hy with rfl | hmem
    · exact Nat.le_refl _
    · exact Nat.le_of_lt (hlt y hmem)

/-- 1. Shifting `m` rightmost keys from sorted left leaf `L` to sorted right leaf `R`
    preserves strict sortedness of both leaves and the separator invariant `max(L') < newSep ≤ min(R')`. -/
theorem bstar_shift_right_sorted (L R : List (Nat × Nat)) (m : Nat)
    (hL : BStarSorted L) (hR : BStarSorted R) (hLR : BStarAllLt L R)
    (hne : (bstarShiftRight L R m).2 ≠ []) :
    let (L', R') := bstarShiftRight L R m
    let newSep := bstarMinKey R'
    BStarSorted L' ∧ BStarSorted R' ∧
    (∀ x ∈ L', x.1 < newSep) ∧ (∀ y ∈ R', newSep ≤ y.1) := by
  dsimp only [bstarShiftRight] at hne ⊢
  have hcat : L.take (L.length - m) ++ (L.drop (L.length - m) ++ R) = L ++ R := by
    rw [← List.append_assoc, List.take_append_drop]
  have hcomb : BStarSorted (L ++ R) := (bstar_sorted_append_iff L R).mpr (.intro hL (.intro hR hLR))
  rw [<- hcat] at hcomb; have (.intro hL' (.intro hR' hall)) := (bstar_sorted_append_iff _ _).mp hcomb
  refine .intro hL' (.intro hR' (.intro ?_ (bstar_minKey_le_all _ hR'))); intro x hx
  cases hR'eq : L.drop (L.length - m) ++ R with
  | nil => exact absurd hR'eq hne
  | cons hd tl => simp only [bstarMinKey]; exact hall x hx hd (by rw [hR'eq]; exact List.Mem.head tl)

/-- 2. Symmetric left shift from `R` into `L` preserves strict sortedness and `max(L') < newSep ≤ min(R')`. -/
theorem bstar_shift_left_sorted (L R : List (Nat × Nat)) (m : Nat)
    (hL : BStarSorted L) (hR : BStarSorted R) (hLR : BStarAllLt L R)
    (hne : (bstarShiftLeft L R m).2 ≠ []) :
    let (L', R') := bstarShiftLeft L R m
    let newSep := bstarMinKey R'
    BStarSorted L' ∧ BStarSorted R' ∧
    (∀ x ∈ L', x.1 < newSep) ∧ (∀ y ∈ R', newSep ≤ y.1) := by
  dsimp only [bstarShiftLeft] at hne ⊢
  have hcat : (L ++ R.take m) ++ R.drop m = L ++ R := by rw [List.append_assoc, List.take_append_drop]
  have hcomb : BStarSorted (L ++ R) := (bstar_sorted_append_iff L R).mpr (.intro hL (.intro hR hLR))
  rw [<- hcat] at hcomb; have (.intro hL' (.intro hR' hall)) := (bstar_sorted_append_iff _ _).mp hcomb
  refine .intro hL' (.intro hR' (.intro ?_ (bstar_minKey_le_all _ hR'))); intro x hx
  cases hR'eq : R.drop m with
  | nil => exact absurd hR'eq hne
  | cons hd tl => simp only [bstarMinKey]; exact hall x hx hd (by rw [hR'eq]; exact List.Mem.head tl)

/-- 3. Right sibling shift conserves total entry count: `|L'| + |R'| = |L| + |R|`. -/
theorem bstar_shift_right_conserves_len (L R : List (Nat × Nat)) (m : Nat) :
    (bstarShiftRight L R m).1.length + (bstarShiftRight L R m).2.length =
      L.length + R.length := by
  dsimp only [bstarShiftRight]
  have hcat : L.take (L.length - m) ++ (L.drop (L.length - m) ++ R) = L ++ R := by
    rw [← List.append_assoc, List.take_append_drop]
  have hlen := congrArg List.length hcat
  simp only [List.length_append] at hlen ⊢
  exact hlen

/-- 4. Right sibling shift conserves exact entry membership: `e ∈ L' ∨ e ∈ R' ↔ e ∈ L ∨ e ∈ R`. -/
theorem bstar_shift_right_conserves_mem (L R : List (Nat × Nat)) (m : Nat) (e : Nat × Nat) :
    (e ∈ (bstarShiftRight L R m).1 ∨ e ∈ (bstarShiftRight L R m).2) ↔ (e ∈ L ∨ e ∈ R) := by
  dsimp only [bstarShiftRight]
  have hcat : L.take (L.length - m) ++ (L.drop (L.length - m) ++ R) = L ++ R := by
    rw [← List.append_assoc, List.take_append_drop]
  rw [← List.mem_append, hcat, List.mem_append]

/-- 5. Lookup in the redistributed two-leaf pair using `newSep` equals the original two-leaf lookup
    for ALL keys `k`. -/
theorem bstar_shift_right_lookup_exact (L R : List (Nat × Nat)) (m oldSep : Nat)
    (hL : BStarSorted L) (hR : BStarSorted R) (hLR : BStarAllLt L R)
    (hOldL : ∀ x ∈ L, x.1 < oldSep) (hOldR : ∀ y ∈ R, oldSep ≤ y.1)
    (hne : (bstarShiftRight L R m).2 ≠ []) (k : Nat) :
    let (L', R') := bstarShiftRight L R m
    bstarTwoLeafLookup L' R' (bstarMinKey R') k = bstarTwoLeafLookup L R oldSep k := by
  have ⟨_, _, hNewL, hNewR⟩ := bstar_shift_right_sorted L R m hL hR hLR hne
  dsimp only [bstarShiftRight] at hNewL hNewR ⊢
  rw [bstar_twoLeafLookup_eq_append _ _ (bstarMinKey _) k hNewL hNewR]
  rw [bstar_twoLeafLookup_eq_append L R oldSep k hOldL hOldR]
  have hcat : L.take (L.length - m) ++ (L.drop (L.length - m) ++ R) = L ++ R := by
    rw [← List.append_assoc, List.take_append_drop]
  rw [hcat]

/-! ## 11. PITR WAL-Prefix Monotonicity & Recovery Soundness (`pitr.aln`) -/

/-- Abstract committed multi-op APWR WAL transaction record with contiguous LSN range `[startLsn, endLsn]`
    and commit timestamp, matching `PitrTxnRecord` in `lib/db/pitr.aln`. -/
structure PitrTxn where
  startLsn : Nat
  endLsn : Nat
  commitTs : Nat
  ops : List (Nat × Option Nat)
  deriving DecidableEq, Repr

abbrev PitrState := Nat → Option Nat

def pitrApplyOp (st : PitrState) (kv : Nat × Option Nat) : PitrState :=
  fun k => if k == kv.1 then kv.2 else st k

def pitrApplyTxn (st : PitrState) (tx : PitrTxn) : PitrState :=
  tx.ops.foldl pitrApplyOp st

def pitrApplyLog (base : PitrState) (log : List PitrTxn) : PitrState :=
  log.foldl pitrApplyTxn base

/-- Stop-at-first-past-target LSN replay prefix, matching `replay-apws-loop` in `pitr.aln`. -/
def replayLogUntilLsn (baseLsn targetLsn : Nat) : List PitrTxn → List PitrTxn
  | [] => []
  | tx :: rest =>
    if tx.endLsn ≤ baseLsn then
      replayLogUntilLsn baseLsn targetLsn rest
    else if tx.endLsn ≤ targetLsn then
      tx :: replayLogUntilLsn baseLsn targetLsn rest
    else
      []

/-- Stop-at-first-past-target LSN state replay (`pitr-restore-to-lsn`). -/
def replayUntilLsn (base : PitrState) (baseLsn targetLsn : Nat) : List PitrTxn → PitrState
  | [] => base
  | tx :: rest =>
    if tx.endLsn ≤ baseLsn then
      replayUntilLsn base baseLsn targetLsn rest
    else if tx.endLsn ≤ targetLsn then
      replayUntilLsn (pitrApplyTxn base tx) baseLsn targetLsn rest
    else
      base

/-- Stop-at-first-past-target timestamp state replay (`pitr-restore-to-ts`). -/
def replayUntilTs (base : PitrState) (baseLsn targetTs : Nat) : List PitrTxn → PitrState
  | [] => base
  | tx :: rest =>
    if tx.endLsn ≤ baseLsn then
      replayUntilTs base baseLsn targetTs rest
    else if tx.commitTs ≤ targetTs then
      replayUntilTs (pitrApplyTxn base tx) baseLsn targetTs rest
    else
      base

private theorem replayUntilLsn_eq_applyLog (base : PitrState) (baseLsn targetLsn : Nat) (wal : List PitrTxn) :
    replayUntilLsn base baseLsn targetLsn wal = pitrApplyLog base (replayLogUntilLsn baseLsn targetLsn wal) := by
  induction wal generalizing base with
  | nil => rfl
  | cons tx rest ih =>
    unfold replayUntilLsn replayLogUntilLsn; by_cases hbase : tx.endLsn <= baseLsn
    . simp only [hbase, reduceIte]; exact ih base
    · by_cases htgt : tx.endLsn ≤ targetLsn
      . simp only [hbase, htgt, reduceIte, pitrApplyLog, List.foldl_cons]; exact ih (pitrApplyTxn base tx)
      · simp only [hbase, htgt, ↓reduceIte, pitrApplyLog, List.foldl_nil]

/-- 1. Stop-at-first-past-target LSN replay up to `t1 ≤ t2` always yields a prefix of the
    replay log up to `t2` over arbitrary transaction lists. -/
theorem pitr_prefix_monotone (baseLsn t1 t2 : Nat) (wal : List PitrTxn)
    (hle : t1 ≤ t2) :
    ∃ suf, replayLogUntilLsn baseLsn t2 wal = replayLogUntilLsn baseLsn t1 wal ++ suf := by
  induction wal with
  | nil => exact ⟨[], rfl⟩
  | cons tx rest ih =>
    unfold replayLogUntilLsn; by_cases hbase : tx.endLsn <= baseLsn
    . simp only [hbase, reduceIte]; exact ih
    · by_cases h1 : tx.endLsn ≤ t1
      . have h2 : tx.endLsn <= t2 := Nat.le_trans h1 hle; cases ih; rename_i suf hsuf; refine .intro suf ?_
        simp only [hbase, h1, h2, reduceIte, List.cons_append]; exact congrArg (List.cons tx) hsuf
      · by_cases h2 : tx.endLsn ≤ t2
        · refine ⟨tx :: replayLogUntilLsn baseLsn t2 rest, ?_⟩
          simp only [hbase, h1, h2, ↓reduceIte, List.nil_append]
        · exact ⟨[], by simp [hbase, h1, h2]⟩

/-- 2. Any post-disaster transactions with `endLsn > targetLsn` have ZERO effect on
    stop-at-first-past-target `replayUntilLsn`. -/
theorem pitr_restore_excludes_post_disaster (base : PitrState) (baseLsn targetLsn : Nat)
    (pre post : List PitrTxn)
    (hpost : ∀ tx ∈ post, targetLsn < tx.endLsn) (hge : baseLsn ≤ targetLsn) :
    replayUntilLsn base baseLsn targetLsn (pre ++ post) =
      replayUntilLsn base baseLsn targetLsn pre := by
  induction pre generalizing base with
  | nil =>
    cases post with
    | nil => rfl
    | cons tx rest =>
      have hgt : targetLsn < tx.endLsn := hpost tx (List.Mem.head rest)
      have hn1 : ¬ (tx.endLsn ≤ baseLsn) := by omega
      have hn2 : ¬ (tx.endLsn ≤ targetLsn) := by omega
      simp [replayUntilLsn, hn1, hn2]
  | cons tx rest ih =>
    simp only [List.cons_append, replayUntilLsn]; by_cases hbase : tx.endLsn <= baseLsn
    . simp only [hbase, reduceIte]; exact ih base
    · by_cases htgt : tx.endLsn ≤ targetLsn
      . simp only [hbase, htgt, reduceIte]; exact ih (pitrApplyTxn base tx)
      · simp [hbase, htgt]

/-- 3. Restoring to `targetLsn` over `pre ++ post` equals applying `base` plus exactly `pre`
    when every `tx ∈ pre` lies in `(baseLsn, targetLsn]` and every `tx ∈ post` has `endLsn > targetLsn`. -/
theorem pitr_restore_exact_target (base : PitrState) (baseLsn targetLsn : Nat)
    (pre post : List PitrTxn)
    (hpre : ∀ tx ∈ pre, baseLsn < tx.endLsn ∧ tx.endLsn ≤ targetLsn)
    (hpost : ∀ tx ∈ post, targetLsn < tx.endLsn) (hge : baseLsn ≤ targetLsn) :
    replayUntilLsn base baseLsn targetLsn (pre ++ post) = pitrApplyLog base pre := by
  rw [pitr_restore_excludes_post_disaster base baseLsn targetLsn pre post hpost hge]; rw [replayUntilLsn_eq_applyLog]
  have hkeep : replayLogUntilLsn baseLsn targetLsn pre = pre := by
    induction pre with
    | nil => rfl
    | cons tx rest ih =>
      have hx := hpre tx (List.Mem.head rest); have hn1 : Not (tx.endLsn <= baseLsn) := Nat.not_le_of_gt hx.1
      simp only [replayLogUntilLsn, hn1, hx.2, reduceIte]
      exact congrArg (List.cons tx) (ih (fun y hy => hpre y (List.Mem.tail tx hy)))
  rw [hkeep]

/-- 4. Timestamp-target PITR (`pitr-restore-to-ts`): over `pre ++ post`, if every `tx ∈ pre` has
    `baseLsn < endLsn` and `commitTs ≤ targetTs`, and every `tx ∈ post` has `baseLsn < endLsn`
    and `commitTs > targetTs`, then `replayUntilTs` applies `pre` and excludes all of `post`. -/
theorem pitr_restore_ts_excludes_post_disaster (base : PitrState) (baseLsn targetTs : Nat)
    (pre post : List PitrTxn)
    (hpre : ∀ tx ∈ pre, baseLsn < tx.endLsn ∧ tx.commitTs ≤ targetTs)
    (hpost : ∀ tx ∈ post, baseLsn < tx.endLsn ∧ targetTs < tx.commitTs) :
    replayUntilTs base baseLsn targetTs (pre ++ post) = pitrApplyLog base pre := by
  induction pre generalizing base with
  | nil =>
    cases post with
    | nil => rfl
    | cons tx rest =>
      have hx := hpost tx (List.Mem.head rest); have hn1 : Not (tx.endLsn <= baseLsn) := Nat.not_le_of_gt hx.1
      have hn2 : Not (tx.commitTs <= targetTs) := Nat.not_le_of_gt hx.2; simp [replayUntilTs, pitrApplyLog, hn1, hn2]
  | cons tx rest ih =>
    have hx := hpre tx (List.Mem.head rest); have hn1 : Not (tx.endLsn <= baseLsn) := Nat.not_le_of_gt hx.1
    simp only [List.cons_append, replayUntilTs, pitrApplyLog, List.foldl_cons, hn1, hx.2, reduceIte]
    exact ih (pitrApplyTxn base tx) (fun y hy => hpre y (List.Mem.tail tx hy))

/-- Immutable archived WAL segment LSN range `[startLsn, endLsn]`. -/
structure PitrSeg where
  startLsn : Nat
  endLsn : Nat
  deriving DecidableEq, Repr

/-- Gap-free contiguous archived WAL segment chain spanning `(baseLsn, tip]`. -/
inductive PitrSegChain : Nat → List PitrSeg → Nat → Prop where
  | nil (b : Nat) : PitrSegChain b [] b
  | cons (b : Nat) (s : PitrSeg) (rest : List PitrSeg) (tip : Nat)
      (hstart : s.startLsn = b + 1)
      (hvalid : s.startLsn ≤ s.endLsn)
      (hrest : PitrSegChain s.endLsn rest tip) :
      PitrSegChain b (s :: rest) tip

/-- 5. A contiguous archived WAL segment chain covers every LSN in `[baseLsn + 1, tip]` with no gap. -/
theorem pitr_archive_contiguous_no_gap (baseLsn tip lsn : Nat) (segs : List PitrSeg)
    (hchain : PitrSegChain baseLsn segs tip)
    (hlo : baseLsn < lsn) (hhi : lsn ≤ tip) :
    ∃ seg ∈ segs, seg.startLsn ≤ lsn ∧ lsn ≤ seg.endLsn := by
  induction hchain with
  | nil b => exact absurd hhi (Nat.not_le_of_gt hlo)
  | cons b s rest t hstart hvalid _ ih =>
    by_cases hle : lsn ≤ s.endLsn
    · exact ⟨s, List.Mem.head rest, by omega, hle⟩
    · have hgt : s.endLsn < lsn := Nat.lt_of_not_ge hle
      rcases ih hgt hhi with ⟨seg, hmem, h1, h2⟩
      exact ⟨seg, List.Mem.tail s hmem, h1, h2⟩

/-- Abstract CRC-protected archive component (manifest or archived segment) with stored & computed CRC32C. -/
structure PitrCrcItem where
  storedCrc : Nat
  computedCrc : Nat
  deriving DecidableEq, Repr

/-- Verify manifest CRC and every archived segment CRC in `segs` before loading `baseState`. -/
def pitrVerifyChain (items : List PitrCrcItem) : Bool :=
  items.foldl (fun ok it => ok && (it.storedCrc == it.computedCrc)) true

def pitrVerifyArchiveAndLoad (manifest : PitrCrcItem) (segs : List PitrCrcItem)
    (baseState : PitrState) : Option PitrState :=
  if pitrVerifyChain (manifest :: segs) then some baseState else none

private theorem pitrVerifyChain_false_init (items : List PitrCrcItem) :
    items.foldl (fun ok it => ok && (it.storedCrc == it.computedCrc)) false = false := by
  induction items with | nil => rfl | cons x xs ih => simp only [List.foldl_cons, Bool.false_and]; exact ih

private theorem pitrVerifyChain_false_of_bad_mem (items : List PitrCrcItem) (bad : PitrCrcItem)
    (hmem : bad ∈ items) (hbad : bad.storedCrc ≠ bad.computedCrc) :
    pitrVerifyChain items = false := by
  unfold pitrVerifyChain
  induction items with
  | nil => cases hmem
  | cons x xs ih =>
    simp only [List.foldl_cons, Bool.true_and]
    cases hmem with
    | head =>
      have hne : (bad.storedCrc == bad.computedCrc) = false := by simp [beq_eq_false_iff_ne, hbad]
      rw [hne]; exact pitrVerifyChain_false_init xs
    | tail _ htail =>
      cases hxeq : (x.storedCrc == x.computedCrc)
      · exact pitrVerifyChain_false_init xs
      · exact ih htail

/-- 6. Any tampered/corrupt CRC in EITHER the PITR manifest OR ANY segment in an arbitrary
    archived segment list causes `pitrVerifyArchiveAndLoad` to fail closed (`none`). -/
theorem pitr_corrupt_manifest_rejected (manifest : PitrCrcItem) (segs : List PitrCrcItem)
    (baseState : PitrState)
    (hbad : manifest.storedCrc ≠ manifest.computedCrc ∨
            ∃ s ∈ segs, s.storedCrc ≠ s.computedCrc) :
    pitrVerifyArchiveAndLoad manifest segs baseState = none := by
  unfold pitrVerifyArchiveAndLoad
  have hfalse : pitrVerifyChain (manifest :: segs) = false := by
    cases hbad with
    | inl hm => exact pitrVerifyChain_false_of_bad_mem (manifest :: segs) manifest (List.Mem.head segs) hm
    | inr hseg =>
      rcases hseg with ⟨s, hs, hsbad⟩
      exact pitrVerifyChain_false_of_bad_mem (manifest :: segs) s (List.Mem.tail manifest hs) hsbad
  rw [hfalse]; rfl

/-! ## 12. Online Shard-Split Dual-Write Linearizability (multi-process TCP/mTLS `ALNR`, `acr_dist_alnr*.aln`) -/

abbrev ShardMap := Nat → Option Nat

inductive SplitPhase where
  | SingleShard
  | DualWriteCatchup
  | Cutover
  deriving DecidableEq, Repr

structure ElasticRouter where
  epoch : Nat
  splitKey : Nat
  phase : SplitPhase
  parent : ShardMap
  child : ShardMap

def shardPut (s : ShardMap) (k : Nat) (v : Option Nat) : ShardMap :=
  fun x => if x == k then v else s x

def elasticDualWrite (r : ElasticRouter) (k : Nat) (v : Option Nat) : ElasticRouter :=
  { r with
    parent := shardPut r.parent k v
    child := if k ≥ r.splitKey then shardPut r.child k v else r.child }

def elasticDualWriteSeq (r : ElasticRouter) (ops : List (Nat × Option Nat)) : ElasticRouter :=
  ops.foldl (fun acc kv => elasticDualWrite acc kv.1 kv.2) r

def elasticCutover (r : ElasticRouter) : ElasticRouter :=
  { r with epoch := r.epoch + 1, phase := .Cutover }

def elasticRunRound (r : ElasticRouter) (ops : List (Nat × Option Nat)) : ElasticRouter :=
  elasticCutover (elasticDualWriteSeq r ops)

def elasticRunRounds (r : ElasticRouter) (rounds : List (List (Nat × Option Nat))) : ElasticRouter :=
  rounds.foldl elasticRunRound r

def elasticRead (r : ElasticRouter) (k : Nat) : Option Nat :=
  match r.phase with
  | .Cutover => if k < r.splitKey then r.parent k else r.child k
  | _ => r.parent k

def elasticAcceptEpoch (r : ElasticRouter) (reqEpoch : Nat) : Bool :=
  decide (r.epoch ≤ reqEpoch)

private theorem split_dual_write_step (r : ElasticRouter) (wk : Nat) (wv : Option Nat)
    (hmir : forall k, k >= r.splitKey -> r.child k = r.parent k) : forall k, k >= (elasticDualWrite r wk wv).splitKey ->
    (elasticDualWrite r wk wv).child k = (elasticDualWrite r wk wv).parent k := by
  intro k hk
  dsimp only [elasticDualWrite] at hk ⊢
  by_cases hwk : wk ≥ r.splitKey
  . simp only [hwk, reduceIte, shardPut]; by_cases heq : k = wk
    · simp [heq]
    · simp [beq_iff_eq, heq, hmir k hk]
  · simp only [hwk, ↓reduceIte, shardPut]
    have hne : k ≠ wk := by omega
    simp [beq_iff_eq, hne, hmir k hk]

private theorem split_dual_write_preserves_left_step (r : ElasticRouter) (wk : Nat) (wv : Option Nat) :
    ∀ k, k < r.splitKey → (elasticDualWrite r wk wv).child k = r.child k := by
  intro k hk; dsimp only [elasticDualWrite]; by_cases hwk : wk >= r.splitKey
  · have hne : k ≠ wk := by omega
    simp [hwk, shardPut, beq_iff_eq, hne]
  · simp [hwk]

private theorem split_dual_write_seq_splitKey (r : ElasticRouter) (ops : List (Nat × Option Nat)) :
    (elasticDualWriteSeq r ops).splitKey = r.splitKey := by
  induction ops generalizing r with | nil => rfl | cons kv rest ih => exact ih (elasticDualWrite r kv.1 kv.2)

private theorem split_dual_write_seq_epoch (r : ElasticRouter) (ops : List (Nat × Option Nat)) :
    (elasticDualWriteSeq r ops).epoch = r.epoch := by
  induction ops generalizing r with | nil => rfl | cons kv rest ih => exact ih (elasticDualWrite r kv.1 kv.2)

private theorem split_dual_write_seq_phase (r : ElasticRouter) (ops : List (Nat × Option Nat)) :
    (elasticDualWriteSeq r ops).phase = r.phase := by
  induction ops generalizing r with | nil => rfl | cons kv rest ih => exact ih (elasticDualWrite r kv.1 kv.2)

/-- 1. Over any multi-step `DualWriteCatchup` write trace `ops`, writes partition cleanly at
    `splitKey`: keys `< splitKey` never mutate `child`, while keys `>= splitKey` remain
    strictly mirrored between `child` and `parent`. -/
theorem split_partition_disjoint (r : ElasticRouter) (ops : List (Nat × Option Nat))
    (hmir : ∀ k, k ≥ r.splitKey → r.child k = r.parent k) :
    let r' := elasticDualWriteSeq r ops
    (∀ k, k < r.splitKey → r'.child k = r.child k) ∧
    (∀ k, k ≥ r.splitKey → r'.child k = r'.parent k) := by
  induction ops generalizing r with
  | nil => exact ⟨fun _ _ => rfl, hmir⟩
  | cons kv rest ih =>
    have hstep := split_dual_write_step r kv.1 kv.2 hmir; have hleft := split_dual_write_preserves_left_step r kv.1 kv.2
    have (.intro hl hr) := ih (elasticDualWrite r kv.1 kv.2) hstep; refine .intro ?_ ?_
    . intro k hk; change (elasticDualWriteSeq (elasticDualWrite r kv.1 kv.2) rest).child k = r.child k
      rw [hl k hk, hleft k hk]
    · exact hr

/-- 2. During `DualWriteCatchup`, every write to `k >= splitKey` is mirrored to child so
    post-catchup child matches parent on all `k >= splitKey` after arbitrary write sequences. -/
theorem split_dual_write_preserves_key (r : ElasticRouter) (ops : List (Nat × Option Nat))
    (hmir : ∀ k, k ≥ r.splitKey → r.child k = r.parent k) :
    let r' := elasticDualWriteSeq r ops
    ∀ k, k ≥ r'.splitKey → r'.child k = r'.parent k := by
  induction ops generalizing r with
  | nil => exact hmir
  | cons kv rest ih => exact ih (elasticDualWrite r kv.1 kv.2) (split_dual_write_step r kv.1 kv.2 hmir)

/-- 3. After an arbitrary `DualWriteCatchup` write trace `ops` followed by cutover, reading any
    key `k` through the post-cutover 2-shard router returns the EXACT value of the pre-cutover
    1-shard router after `ops` for ALL keys `k`. -/
theorem split_cutover_read_equivalence (r : ElasticRouter) (ops : List (Nat × Option Nat))
    (hphase : r.phase = .DualWriteCatchup)
    (hmir : ∀ k, k ≥ r.splitKey → r.child k = r.parent k) (k : Nat) :
    elasticRead (elasticCutover (elasticDualWriteSeq r ops)) k =
      elasticRead (elasticDualWriteSeq r ops) k := by
  let r' := elasticDualWriteSeq r ops
  have hp' : r'.phase = .DualWriteCatchup := by
    change (elasticDualWriteSeq r ops).phase = .DualWriteCatchup; rw [split_dual_write_seq_phase, hphase]
  have hmir' : forall x, x >= r'.splitKey -> r'.child x = r'.parent x := split_dual_write_preserves_key r ops hmir
  change elasticRead (elasticCutover r') k = elasticRead r' k; unfold elasticRead elasticCutover; rw [hp']; dsimp only
  by_cases hk : k < r'.splitKey
  · simp [hk]
  . simp only [hk, reduceIte]; exact hmir' k (Nat.le_of_not_lt hk)

private theorem split_run_rounds_epoch (r : ElasticRouter)
    (rounds : List (List (Nat × Option Nat))) :
    (elasticRunRounds r rounds).epoch = r.epoch + rounds.length := by
  induction rounds generalizing r with
  | nil => simp [elasticRunRounds]
  | cons ops rest ih =>
    simp only [elasticRunRounds, List.foldl_cons, List.length_cons]; have h1 := ih (elasticRunRound r ops)
    unfold elasticRunRounds at h1; rw [h1]; unfold elasticRunRound elasticCutover; dsimp only
    rw [split_dual_write_seq_epoch]; omega

/-- 4. Across any non-empty multi-round split trace `rounds`, the router epoch strictly increases
    by `rounds.length` (`(elasticRunRounds r rounds).epoch > r.epoch`). -/
theorem split_epoch_strictly_monotone (r : ElasticRouter)
    (rounds : List (List (Nat × Option Nat))) (hne : rounds ≠ []) :
    (elasticRunRounds r rounds).epoch > r.epoch := by
  rw [split_run_rounds_epoch]; cases rounds with | nil => exact absurd rfl hne | cons _ _ => simp [List.length_cons]

/-- 5. After any multi-round split trace `rounds`, EVERY stale routing epoch
    `reqEpoch < r.epoch + rounds.length` (including every prior round's epoch) is rejected. -/
theorem split_stale_epoch_rejected (r : ElasticRouter)
    (rounds : List (List (Nat × Option Nat))) (reqEpoch : Nat)
    (hstale : reqEpoch < r.epoch + rounds.length) :
    elasticAcceptEpoch (elasticRunRounds r rounds) reqEpoch = false := by
  unfold elasticAcceptEpoch; rw [split_run_rounds_epoch]; simp [Nat.not_le_of_gt hstale]

/-! ## 13. Transactional `LISTEN`/`NOTIFY` Commit Atomicity (multi-process TCP/mTLS `ALNR`, `acr_dist_stream.aln`) -/

structure NotifyMsg where
  channel : Nat
  payload : Nat
  deriving DecidableEq, Repr

structure NotifyListener where
  subs : List Nat
  inbox : List NotifyMsg
  deriving DecidableEq, Repr

structure NotifyTxn where
  staged : List NotifyMsg
  deriving DecidableEq, Repr

structure NotifySys where
  listener : NotifyListener
  activeTxn : NotifyTxn
  deriving DecidableEq, Repr

/-- Multi-step transaction command trace for transactional `LISTEN`/`NOTIFY`. -/
inductive TxnStep where
  | stage (msg : NotifyMsg)
  | noop
  deriving DecidableEq, Repr

def notifyUnlisten (l : NotifyListener) (ch : Nat) : NotifyListener :=
  { l with subs := l.subs.filter (fun c => c != ch) }

def notifyStage (sys : NotifySys) (msg : NotifyMsg) : NotifySys :=
  { sys with activeTxn := { staged := sys.activeTxn.staged ++ [msg] } }

def notifyRunStep (sys : NotifySys) : TxnStep → NotifySys
  | .stage m => notifyStage sys m
  | .noop => sys

def notifyRunSteps (sys : NotifySys) (steps : List TxnStep) : NotifySys :=
  steps.foldl notifyRunStep sys

def stagedFromSteps : List TxnStep → List NotifyMsg
  | [] => []
  | .stage m :: rest => m :: stagedFromSteps rest
  | .noop :: rest => stagedFromSteps rest

def notifyDeliver (l : NotifyListener) (msgs : List NotifyMsg) : NotifyListener :=
  { l with inbox := l.inbox ++ msgs.filter (fun m => l.subs.contains m.channel) }

def notifyCommit (sys : NotifySys) : NotifySys :=
  { listener := notifyDeliver sys.listener sys.activeTxn.staged, activeTxn := { staged := [] } }

def notifyRollback (sys : NotifySys) : NotifySys :=
  { sys with activeTxn := { staged := [] } }

private theorem list_filter_all_true {α : Type} (p : α → Bool) (xs : List α)
    (h : ∀ x ∈ xs, p x = true) : xs.filter p = xs := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.filter_cons, h a (List.Mem.head rest)]
    exact congrArg (List.cons a) (ih (fun y hy => h y (List.Mem.tail a hy)))

private theorem list_filter_all_false {α : Type} (p : α → Bool) (xs : List α)
    (h : ∀ x ∈ xs, p x = false) : xs.filter p = [] := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.filter_cons, h a (List.Mem.head rest)]; exact ih (fun y hy => h y (List.Mem.tail a hy))

private theorem list_contains_false_of_not_mem (xs : List Nat) (x : Nat)
    (h : ∀ y ∈ xs, y ≠ x) : xs.contains x = false := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    have hne : (x == a) = false := by simp [beq_eq_false_iff_ne]; exact (h a (List.Mem.head rest)).symm
    simp only [List.contains, List.elem, hne]; exact ih (fun y hy => h y (List.Mem.tail a hy))

private theorem notifyRunSteps_listener (sys : NotifySys) (steps : List TxnStep) :
    (notifyRunSteps sys steps).listener = sys.listener := by
  induction steps generalizing sys with
  | nil => rfl
  | cons st rest ih =>
    simp only [notifyRunSteps, List.foldl_cons]; have h1 := ih (notifyRunStep sys st); unfold notifyRunSteps at h1
    rw [h1]; cases st <;> rfl

private theorem notifyRunSteps_staged (sys : NotifySys) (steps : List TxnStep) :
    (notifyRunSteps sys steps).activeTxn.staged = sys.activeTxn.staged ++ stagedFromSteps steps := by
  induction steps generalizing sys with
  | nil => simp [notifyRunSteps, stagedFromSteps]
  | cons st rest ih =>
    simp only [notifyRunSteps, List.foldl_cons]; have h1 := ih (notifyRunStep sys st); unfold notifyRunSteps at h1
    rw [h1]
    cases st with
    | stage m => simp [notifyRunStep, notifyStage, stagedFromSteps, List.append_assoc]
    | noop => simp [notifyRunStep, stagedFromSteps]

/-- 1. Over any arbitrary multi-step uncommitted transaction trace `steps`, staging notifications
    and executing ops before `COMMIT` NEVER modifies any listener's inbox. -/
theorem notify_no_premature_delivery (sys : NotifySys) (steps : List TxnStep) :
    (notifyRunSteps sys steps).listener.inbox = sys.listener.inbox := by
  rw [notifyRunSteps_listener]

/-- 2. Over any arbitrary multi-step transaction trace `steps` ending in `ROLLBACK`, ZERO
    notifications are delivered to any listener and all staged messages are discarded. -/
theorem notify_rollback_silent (sys : NotifySys) (steps : List TxnStep) :
    (notifyRollback (notifyRunSteps sys steps)).listener.inbox = sys.listener.inbox ∧
    (notifyRollback (notifyRunSteps sys steps)).activeTxn.staged = [] := by
  refine .intro ?_ rfl; unfold notifyRollback; dsimp only; rw [notifyRunSteps_listener]

/-- 3. Over any multi-step transaction trace `steps` ending in `COMMIT`, all previously and
    newly staged notifications on subscribed channels are delivered in exact FIFO order. -/
theorem notify_commit_delivers_all (sys : NotifySys) (steps : List TxnStep)
    (hsub : ∀ m ∈ sys.activeTxn.staged ++ stagedFromSteps steps,
      sys.listener.subs.contains m.channel = true) :
    (notifyCommit (notifyRunSteps sys steps)).listener.inbox =
      sys.listener.inbox ++ (sys.activeTxn.staged ++ stagedFromSteps steps) := by
  unfold notifyCommit notifyDeliver; dsimp only; rw [notifyRunSteps_listener, notifyRunSteps_staged]
  rw [list_filter_all_true _ _ hsub]

/-- 4. After `UNLISTEN ch`, running any multi-step transaction trace `steps` targeting `ch`
    and committing delivers zero notifications to that listener. -/
theorem notify_unlisten_stops_delivery (l : NotifyListener) (ch : Nat) (steps : List TxnStep)
    (hch : ∀ m ∈ stagedFromSteps steps, m.channel = ch) :
    (notifyCommit (notifyRunSteps { listener := notifyUnlisten l ch, activeTxn := { staged := [] } }
      steps)).listener.inbox = l.inbox := by
  unfold notifyCommit notifyDeliver; dsimp only; rw [notifyRunSteps_listener, notifyRunSteps_staged]
  simp only [List.nil_append]; unfold notifyUnlisten; dsimp only
  have hnone : ∀ m ∈ stagedFromSteps steps,
      (l.subs.filter (fun c => c != ch)).contains m.channel = false := by
    intro m hm; rw [hch m hm]; apply list_contains_false_of_not_mem; intro y hy; rw [List.mem_filter] at hy
    have hne : (y != ch) = true := hy.2; simp [bne_iff_ne] at hne; exact hne
  rw [list_filter_all_false _ _ hnone, List.append_nil]

/-- 5. `NOTIFY ch1` over any multi-step transaction trace `steps` targeting `ch1` never delivers
    to a listener subscribed only to `ch2 ≠ ch1`. -/
theorem notify_channel_isolation (l : NotifyListener) (ch1 ch2 : Nat) (steps : List TxnStep)
    (hsub : l.subs = [ch2]) (hne : ch1 ≠ ch2)
    (hmsgs : ∀ m ∈ stagedFromSteps steps, m.channel = ch1) :
    (notifyCommit (notifyRunSteps { listener := l, activeTxn := { staged := [] } }
      steps)).listener.inbox = l.inbox := by
  unfold notifyCommit notifyDeliver; dsimp only; rw [notifyRunSteps_listener, notifyRunSteps_staged]
  simp only [List.nil_append]; rw [hsub]
  have hnone : ∀ m ∈ stagedFromSteps steps, ([ch2] : List Nat).contains m.channel = false := by
    intro m hm; rw [hmsgs m hm]; apply list_contains_false_of_not_mem; intro y hy; simp only [List.mem_singleton] at hy
    subst hy; exact hne.symm
  rw [list_filter_all_false _ _ hnone, List.append_nil]

/-! ## 16. Distributed Scatter-Gather Top-k Merge Equivalence (multi-process TCP/mTLS `ALNR`, `acr_dist_aql_{alnr,push}.aln`) -/

/-- A ranked candidate `(score, pk)`: lower score ranks first (L2/cosine distance, or a negated
    BM25/RRF/inner-product score), ties broken deterministically by ascending primary key. -/
abbrev TopkItem := Nat × Nat

/-- Total deterministic ranking order: score ascending, then pk ascending. -/
def topkLe (a b : TopkItem) : Bool :=
  decide (a.1 < b.1) || (decide (a.1 = b.1) && decide (a.2 ≤ b.2))

/-- Exact ranked order of a candidate list (stable merge sort under `topkLe`). -/
def topkSort (l : List TopkItem) : List TopkItem := l.mergeSort topkLe

/-- Per-shard local top-k: each shard ranks only its own rows and returns the first `k`. -/
def localTopK (k : Nat) (l : List TopkItem) : List TopkItem := (topkSort l).take k

/-- Coordinator gather: merge the ranked per-shard top-k runs into one ranked stream. -/
def gatherTopK (k : Nat) (shards : List (List TopkItem)) : List TopkItem :=
  shards.foldr (fun s acc => List.merge (localTopK k s) acc topkLe) []

/-- Distributed answer: the first `k` of the merged per-shard top-k runs. -/
def distTopK (k : Nat) (shards : List (List TopkItem)) : List TopkItem :=
  (gatherTopK k shards).take k

/-- Single-node ground truth: exact top-k of the global union of all shard rows. -/
def globalTopK (k : Nat) (shards : List (List TopkItem)) : List TopkItem :=
  localTopK k shards.flatten

private theorem topkLe_trans (a b c : TopkItem) : topkLe a b = true -> topkLe b c = true -> topkLe a c = true := by
  simp only [topkLe, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; omega

private theorem topkLe_total (a b : TopkItem) : (topkLe a b || topkLe b a) = true := by
  simp only [topkLe, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; omega

private theorem topkLe_antisymm (a b : TopkItem) : topkLe a b = true -> topkLe b a = true -> a = b := by
  cases a; rename_i a1 a2; cases b; rename_i b1 b2
  simp only [topkLe, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Prod.mk.injEq]; omega

private theorem topkSort_sorted (l : List TopkItem) : (topkSort l).Pairwise (fun a b => topkLe a b = true) :=
  List.pairwise_mergeSort topkLe_trans topkLe_total l

/-- Any two ranked permutations of the same rows are identical (total antisymmetric order). -/
private theorem topk_sorted_perm_eq {l₁ l₂ : List TopkItem}
    (h₁ : l₁.Pairwise (fun a b => topkLe a b = true)) (h₂ : l₂.Pairwise (fun a b => topkLe a b = true))
    (hp : l₁.Perm l₂) : l₁ = l₂ :=
  List.Perm.eq_of_pairwise (fun a b _ _ hab hba => topkLe_antisymm a b hab hba) h₁ h₂ hp

/-- Ranking a union equals merging the two ranked halves. -/
private theorem topkSort_append (a b : List TopkItem) :
    topkSort (a ++ b) = List.merge (topkSort a) (topkSort b) topkLe := by
  apply topk_sorted_perm_eq (topkSort_sorted _)
    (List.pairwise_merge topkLe_trans topkLe_total _ _ (topkSort_sorted a) (topkSort_sorted b))
  exact (List.mergeSort_perm _ _).trans
    ((List.Perm.append (List.mergeSort_perm a topkLe).symm (List.mergeSort_perm b topkLe).symm).trans
      (List.merge_perm_append topkLe).symm)

/-- Truncating either merge input to at least `k` items never changes the first `k` merged items. -/
private theorem take_merge_truncate (le : TopkItem → TopkItem → Bool) :
    ∀ (k : Nat) (xs ys : List TopkItem) (m n : Nat), k ≤ m → k ≤ n →
      (List.merge xs ys le).take k = (List.merge (xs.take m) (ys.take n) le).take k := by
  intro k
  induction k with
  | zero => intros; simp
  | succ k ih =>
    intro xs ys m n hm hn
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    cases xs with
    | nil => simp only [List.take_nil, List.nil_merge, List.take_take]; congr 1; omega
    | cons x xs =>
      cases ys with
      | nil => simp only [List.take_nil, List.merge_right, List.take_take]; congr 1; omega
      | cons y ys =>
        simp only [List.take_succ_cons]; by_cases hxy : le x y = true
        · rw [List.cons_merge_cons_pos _ _ _ hxy, List.cons_merge_cons_pos _ _ _ hxy, List.take_succ_cons,
            List.take_succ_cons]
          have := ih xs (y :: ys) m' (n' + 1) (by omega) (by omega)
          rw [this, List.take_succ_cons]
        · rw [List.cons_merge_cons_neg _ _ _ hxy, List.cons_merge_cons_neg _ _ _ hxy, List.take_succ_cons,
            List.take_succ_cons]
          have := ih (x :: xs) ys (m' + 1) n' (by omega) (by omega)
          rw [this, List.take_succ_cons]

/-- 16.1 Scatter-gather exactness: merging every shard's local top-k and keeping the first `k`
    equals the single-node top-k of the global union of all shard rows. -/
theorem dist_topk_eq_global (k : Nat) (shards : List (List TopkItem)) :
    distTopK k shards = globalTopK k shards := by
  unfold distTopK globalTopK
  induction shards with
  | nil => simp [gatherTopK, localTopK, topkSort]
  | cons s rest ih =>
    have hg : gatherTopK k (s :: rest) = List.merge (localTopK k s) (gatherTopK k rest) topkLe := rfl
    have T := take_merge_truncate topkLe k
    calc (gatherTopK k (s :: rest)).take k
        = (List.merge ((topkSort s).take k) (gatherTopK k rest) topkLe).take k := by rw [hg]; rfl
      _ = (List.merge (((topkSort s).take k).take k) ((gatherTopK k rest).take k) topkLe).take k :=
          T _ _ k k (Nat.le_refl _) (Nat.le_refl _)
      _ = (List.merge ((topkSort s).take k) ((topkSort rest.flatten).take k) topkLe).take k := by
          rw [List.take_take, Nat.min_self, ih]; rfl
      _ = (List.merge (topkSort s) (topkSort rest.flatten) topkLe).take k :=
          (T _ _ k k (Nat.le_refl _) (Nat.le_refl _)).symm
      _ = localTopK k (s :: rest).flatten := by rw [List.flatten_cons, localTopK, topkSort_append]

/-- 16.2 Empty-shard identity: an empty shard response anywhere in the gather is a no-op. -/
theorem dist_topk_empty_shard_identity (k : Nat) (pre post : List (List TopkItem)) :
    distTopK k (pre ++ [] :: post) = distTopK k (pre ++ post) := by
  simp [dist_topk_eq_global, globalTopK, List.flatten_append]

/-- 16.3 Deterministic tie-break: the distributed top-k depends only on the multiset of rows, so
    any shard response order, row order or re-sharding yields the identical answer. -/
theorem dist_topk_reshard_invariant (k : Nat) (shards shards' : List (List TopkItem))
    (hp : shards.flatten.Perm shards'.flatten) : distTopK k shards = distTopK k shards' := by
  rw [dist_topk_eq_global, dist_topk_eq_global, globalTopK, globalTopK, localTopK, localTopK]; congr 1
  exact topk_sorted_perm_eq (topkSort_sorted _) (topkSort_sorted _)
    (((List.mergeSort_perm _ _).trans hp).trans (List.mergeSort_perm _ _).symm)

/-- 16.4 Ranked output: the distributed top-k is ordered by (score, pk) with deterministic ties. -/
theorem dist_topk_sorted (k : Nat) (shards : List (List TopkItem)) :
    (distTopK k shards).Pairwise (fun a b => topkLe a b = true) := by
  rw [dist_topk_eq_global, globalTopK, localTopK]; exact (topkSort_sorted _).sublist (List.take_sublist _ _)

/-- 16.5 Exact cardinality and content: the answer has `min k N` rows over `N` total rows, and every
    returned row is a real row of some shard (no fabricated or lost candidates). -/
theorem dist_topk_length_and_sound (k : Nat) (shards : List (List TopkItem)) :
    (distTopK k shards).length = min k shards.flatten.length ∧
      ∀ x ∈ distTopK k shards, ∃ s ∈ shards, x ∈ s := by
  rw [dist_topk_eq_global, globalTopK, localTopK, topkSort]; refine .intro (by simp) (fun x hx => ?_)
  have hm : x ∈ shards.flatten := List.mem_mergeSort.mp (List.mem_of_mem_take hx)
  exact List.mem_flatten.mp hm

/-! ## 17. Multi-Shard Co-Located & Broadcast Join Equivalence (multi-process TCP/mTLS `ALNR`, `acr_dist_aql_{alnr,join,push}.aln`) -/

/-- A join-side row `(joinKey, payload)`. -/
abbrev JoinRow := Nat × Nat

/-- Right rows whose join key equals the left row's key. -/
def joinMatches (l : JoinRow) (R : List JoinRow) : List JoinRow :=
  R.filter (fun r => r.1 == l.1)

/-- Single-node nested-loop INNER equijoin on the join key. -/
def innerJoin (L R : List JoinRow) : List (JoinRow × JoinRow) :=
  L.flatMap (fun l => (joinMatches l R).map (fun r => (l, r)))

/-- Single-node LEFT equijoin: unmatched left rows are emitted once, NULL-padded (`none`). -/
def leftJoin (L R : List JoinRow) : List (JoinRow × Option JoinRow) :=
  L.flatMap (fun l =>
    match joinMatches l R with
    | [] => [(l, none)]
    | ms => ms.map (fun r => (l, some r)))

/-- Rows of `rows` owned by shard `i` under the shard function `f` on the join (= shard) key. -/
def shardPart (f : Nat → Nat) (i : Nat) (rows : List JoinRow) : List JoinRow :=
  rows.filter (fun x => f x.1 == i)

/-- Co-located hash join: every shard joins only its own left and right partitions, zero shuffle. -/
def colocJoin (f : Nat → Nat) (ids : List Nat) (L R : List JoinRow) : List (JoinRow × JoinRow) :=
  ids.flatMap (fun i => innerJoin (shardPart f i L) (shardPart f i R))

/-- Broadcast INNER join: the small right side is shipped whole to every shard's local probe. -/
def bcastInnerJoin (Ls : List (List JoinRow)) (R : List JoinRow) : List (JoinRow × JoinRow) :=
  Ls.flatMap (fun Li => innerJoin Li R)

/-- Broadcast LEFT join: each shard NULL-pads its own unmatched left rows against the full right side. -/
def bcastLeftJoin (Ls : List (List JoinRow)) (R : List JoinRow) : List (JoinRow × Option JoinRow) :=
  Ls.flatMap (fun Li => leftJoin Li R)

/-- Membership-dependent congruence for `flatMap`. -/
private theorem flatMap_congr_mem {α β : Type} :
    ∀ (l : List α) (f g : α → List β), (∀ a ∈ l, f a = g a) → l.flatMap f = l.flatMap g
  | [], _, _, _ => rfl
  | a :: l, f, g, h => by
    rw [List.flatMap_cons, List.flatMap_cons, h a (by simp),
      flatMap_congr_mem l f g (fun x hx => h x (List.mem_cons_of_mem _ hx))]

/-- Probing each shard's left partition is probing the concatenated left side. -/
private theorem flatMap_flatten_eq {α β : Type} (f : α → List β) :
    ∀ (Ls : List (List α)), Ls.flatMap (fun Li => Li.flatMap f) = Ls.flatten.flatMap f
  | [] => rfl
  | Li :: Ls => by
    rw [List.flatMap_cons, List.flatten_cons, List.flatMap_append, flatMap_flatten_eq f Ls]

/-- 17.1 Shard partition is lossless: concatenating every shard's partition (over a duplicate-free
    shard-id list covering all keys) is a permutation of the original rows. -/
theorem shard_partition_perm (f : Nat → Nat) :
    ∀ (ids : List Nat) (rows : List JoinRow), ids.Nodup → (∀ x ∈ rows, f x.1 ∈ ids) →
      (ids.flatMap (fun i => shardPart f i rows)).Perm rows := by
  intro ids
  induction ids with
  | nil => intro rows _ hcov; cases rows with | nil => simp | cons x _ => exact absurd (hcov x (by simp)) (by simp)
  | cons i rest ih =>
    intro rows hnd hcov; have hnd' := List.nodup_cons.mp hnd; let rows' := rows.filter (fun x => !(f x.1 == i))
    have hcov' : ∀ x ∈ rows', f x.1 ∈ rest := by
      intro x hx; have (.intro hxm hxi) := List.mem_filter.mp hx
      have hne : f x.1 ≠ i := by simpa using hxi
      rcases List.mem_cons.mp (hcov x hxm) with h | h
      · exact absurd h hne
      · exact h
    have hcongr : rest.flatMap (fun j => shardPart f j rows) = rest.flatMap (fun j => shardPart f j rows') := by
      apply flatMap_congr_mem; intro j hj
      have hji : j ≠ i := fun h => hnd'.1 (h ▸ hj)
      unfold shardPart; rw [List.filter_filter]; apply List.filter_congr; intro x _; by_cases hx : f x.1 = j
      · simp [hx, hji]
      · simp [hx]
    rw [List.flatMap_cons, hcongr]
    exact ((List.Perm.append_left _ (ih rows' hnd'.2 hcov'))).trans (List.filter_append_perm _ rows)

/-- Restricting the right side to the probing shard's partition never drops a key-equal match. -/
private theorem joinMatches_part_right (f : Nat → Nat) (i : Nat) (l : JoinRow) (R : List JoinRow)
    (hli : f l.1 = i) : joinMatches l (shardPart f i R) = joinMatches l R := by
  unfold joinMatches shardPart; rw [List.filter_filter]; apply List.filter_congr; intro r _; by_cases hr : r.1 = l.1
  · simp [hr, hli]
  · simp [hr]

/-- Keeping only local build rows preserves every INNER match. -/
private theorem innerJoin_part_right (f : Nat → Nat) (i : Nat) (L R : List JoinRow) :
    innerJoin (shardPart f i L) (shardPart f i R) = innerJoin (shardPart f i L) R := by
  unfold innerJoin; apply flatMap_congr_mem; intro l hl
  rw [joinMatches_part_right f i l R (by simpa [shardPart] using (List.mem_filter.mp hl).2)]

/-- 17.2 Co-located join equivalence: when the join key is the shard key, the union of per-shard
    local joins is exactly (as a multiset) the global INNER join. -/
theorem coloc_join_eq_global (f : Nat → Nat) (ids : List Nat) (L R : List JoinRow)
    (hnd : ids.Nodup) (hcov : ∀ x ∈ L, f x.1 ∈ ids) :
    (colocJoin f ids L R).Perm (innerJoin L R) := by
  unfold colocJoin
  have h : ids.flatMap (fun i => innerJoin (shardPart f i L) (shardPart f i R)) =
      (ids.flatMap (fun i => shardPart f i L)).flatMap (fun l => (joinMatches l R).map (fun r => (l, r))) := by
    rw [List.flatMap_assoc]; apply flatMap_congr_mem; intro i _; rw [innerJoin_part_right]; rfl
  rw [h]; exact List.Perm.flatMap_right _ (shard_partition_perm f ids L hnd hcov)

/-- Co-located LEFT JOIN is also exact: the same complete match list determines NULL padding. -/
theorem coloc_left_join_eq_global (f : Nat → Nat) (ids : List Nat) (L R : List JoinRow)
    (hnd : ids.Nodup) (hcov : ∀ x ∈ L, f x.1 ∈ ids) :
    (ids.flatMap (fun i => leftJoin (shardPart f i L) (shardPart f i R))).Perm (leftJoin L R) := by
  have hl : ids.flatMap (fun i => leftJoin (shardPart f i L) (shardPart f i R)) =
      leftJoin (ids.flatMap (fun i => shardPart f i L)) R := by
    unfold leftJoin; rw [List.flatMap_assoc]; apply flatMap_congr_mem; intro i _; apply flatMap_congr_mem; intro l hl
    rw [joinMatches_part_right f i l R (by simpa [shardPart] using (List.mem_filter.mp hl).2)]
  rw [hl, leftJoin, leftJoin]; exact List.Perm.flatMap_right _ (shard_partition_perm f ids L hnd hcov)

/-- 17.3 Broadcast INNER join equivalence: for any left partition (any multiset split across
    shards), probing the broadcast right side on every shard returns the global INNER join. -/
theorem broadcast_inner_join_eq_global (Ls : List (List JoinRow)) (L R : List JoinRow)
    (hp : Ls.flatten.Perm L) : (bcastInnerJoin Ls R).Perm (innerJoin L R) := by
  have h : bcastInnerJoin Ls R = innerJoin Ls.flatten R := by
    unfold bcastInnerJoin innerJoin; exact flatMap_flatten_eq _ Ls
  rw [h]; exact List.Perm.flatMap_right _ hp

/-- 17.4 Broadcast LEFT join equivalence: shard-local NULL padding against the full broadcast right
    side reproduces the global LEFT join exactly (every match kept, every orphan padded once). -/
theorem broadcast_left_join_eq_global (Ls : List (List JoinRow)) (L R : List JoinRow)
    (hp : Ls.flatten.Perm L) : (bcastLeftJoin Ls R).Perm (leftJoin L R) := by
  have h : bcastLeftJoin Ls R = leftJoin Ls.flatten R := by unfold bcastLeftJoin leftJoin; exact flatMap_flatten_eq _ Ls
  rw [h]; exact List.Perm.flatMap_right _ hp

/-- 17.5 LEFT join padding exactness: a NULL-padded row appears iff the left row has no match, and
    every matched pair of the LEFT join is exactly an INNER join pair. -/
theorem left_join_null_padding_exact (L R : List JoinRow) (l r : JoinRow) :
    ((l, none) ∈ leftJoin L R ↔ l ∈ L ∧ ∀ x ∈ R, x.1 ≠ l.1) ∧
      ((l, some r) ∈ leftJoin L R ↔ (l, r) ∈ innerJoin L R) := by
  constructor
  . simp only [leftJoin, List.mem_flatMap]; constructor
    · rintro ⟨a, ha, hm⟩
      split at hm
      . rename_i heq; simp only [List.mem_singleton, Prod.mk.injEq] at hm
        obtain ⟨rfl, -⟩ := hm
        refine ⟨ha, fun x hx hxa => ?_⟩
        have : x ∈ joinMatches l R := List.mem_filter.mpr ⟨hx, by simp [hxa]⟩
        rw [heq] at this; simp at this
      · simp at hm
    · rintro ⟨hl, hno⟩
      refine ⟨l, hl, ?_⟩
      have : joinMatches l R = [] := by apply List.filter_eq_nil_iff.mpr; intro x hx; simpa using hno x hx
      rw [this]; simp
  . simp only [leftJoin, innerJoin, List.mem_flatMap]; constructor
    · rintro ⟨a, ha, hm⟩
      refine .intro a (.intro ha ?_); split at hm
      · simp at hm
      · simp only [List.mem_map, Prod.mk.injEq, Option.some.injEq] at hm ⊢
        exact hm
    · rintro ⟨a, ha, hm⟩
      refine .intro a (.intro ha ?_); split
      . rename_i heq; rw [heq] at hm; simp at hm
      · simp only [List.mem_map, Prod.mk.injEq, Option.some.injEq] at hm ⊢
        exact hm

/-! ## 18. Distributed Cross-Shard SSI Safety (`SsiSt` certifier, multi-process TCP/mTLS `ALNR` in `acr_dist_alnr*.aln` & `acr_dist_aql_alnr.aln`) -/

/-- A distributed SERIALIZABLE transaction: global versions plus a per-shard footprint of SIREAD
    predicate locks and written `(tableId, pk)` keys reported to the coordinator. -/
structure DistSsiTxn where
  txid : Nat
  snapVer : Nat
  commitVer : Nat
  committed : Bool
  reads : Nat → List SsiPred
  writes : Nat → Nat → Nat → Bool

/-- Coordinator view of a transaction over shards `shards`: the union of every per-shard footprint. -/
def distGlobalRec (shards : List Nat) (t : DistSsiTxn) : SsiTxnRec where
  txid := t.txid
  snapVer := t.snapVer
  commitVer := t.commitVer
  committed := t.committed
  readPreds := shards.flatMap t.reads
  writeKeys := fun tid pk => shards.any (fun s => t.writes s tid pk)
  hasInConflict := false
  hasOutConflict := false

/-- Shard-local rw-antidependency observed on shard `s` alone. -/
def distLocalRw (s : Nat) (t1 t2 : DistSsiTxn) : Prop :=
  ssiConcurrent (distGlobalRec [] t1) (distGlobalRec [] t2) ∧
  ∃ tid pk, predsMatchKey (t1.reads s) tid pk = true ∧ t2.writes s tid pk = true

/-- Global footprint disjointness: no SIREAD lock of `t1` on any shard matches any write of `t2`. -/
def distFootprintDisjoint (shards : List Nat) (t1 t2 : DistSsiTxn) : Prop :=
  ∀ s ∈ shards, ∀ s' ∈ shards, ∀ tid pk,
    predsMatchKey (t1.reads s) tid pk = true → t2.writes s' tid pk = false

/-- Coordinator pivot abort rule: `p` has both an incoming and an outgoing global rw-edge. -/
def distCoordAbortsPivot (G : List SsiTxnRec) (p : SsiTxnRec) : Prop :=
  (∃ u ∈ G, ssiRwEdge u p) ∧ (∃ v ∈ G, ssiRwEdge p v)

/-- 18.1 Local-to-global lifting: an rw-antidependency observed on any participating shard is an
    rw-edge in the coordinator's merged global SIREAD graph (no cross-shard edge is lost). -/
theorem dist_ssi_local_rw_lifts (shards : List Nat) (s : Nat) (hs : s ∈ shards)
    (t1 t2 : DistSsiTxn) (h : distLocalRw s t1 t2) :
    ssiRwEdge (distGlobalRec shards t1) (distGlobalRec shards t2) := by
  obtain ⟨hc, tid, pk, hr, hw⟩ := h
  refine ⟨hc, tid, pk, ?_, ?_⟩
  · simp only [predsMatchKey, distGlobalRec, List.any_flatMap, List.any_eq_true] at hr ⊢
    exact ⟨s, hs, hr⟩
  . simp only [distGlobalRec, List.any_eq_true]; exact .intro s (.intro hs hw)

/-- A nonempty rw path assembled from edges observed at possibly different owners. -/
inductive DistRwPath (shards : List Nat) : DistSsiTxn → DistSsiTxn → Prop
  | edge {a b} (s : Nat) : s ∈ shards → distLocalRw s a b → DistRwPath shards a b
  | join {a b c} : DistRwPath shards a b → DistRwPath shards b c → DistRwPath shards a c

/-- Every strict serialization order respecting the merged graph respects assembled paths. -/
theorem dist_ssi_path_respects_order (shards : List Nat) (rank : SsiTxnRec → Nat)
    (h : ∀ a b, ssiRwEdge a b → rank a < rank b) (a b : DistSsiTxn)
    (path : DistRwPath shards a b) : rank (distGlobalRec shards a) < rank (distGlobalRec shards b) := by
  induction path with
  | edge s hs he => exact h _ _ (dist_ssi_local_rw_lifts shards s hs _ _ he)
  | join _ _ ih₁ ih₂ => exact Nat.lt_trans ih₁ ih₂

/-- 18.2 Independent shard witnesses compose into a global path and supply both inputs to the
    pivot-abort decision. No assumption that the merged history is already SSI-valid is needed. -/
theorem dist_ssi_cross_shard_pivot_aborted (shards : List Nat) (a b : Nat)
    (ha : a ∈ shards) (hb : b ∈ shards) (t1 t2 t3 : DistSsiTxn)
    (hin : distLocalRw a t1 t2) (hout : distLocalRw b t2 t3) :
    DistRwPath shards t1 t3 ∧
      distCoordAbortsPivot ([t1, t2, t3].map (distGlobalRec shards)) (distGlobalRec shards t2) := by
  exact ⟨.join (.edge a ha hin) (.edge b hb hout),
    ⟨distGlobalRec shards t1, by simp, dist_ssi_local_rw_lifts shards a ha _ _ hin⟩,
    ⟨distGlobalRec shards t3, by simp, dist_ssi_local_rw_lifts shards b hb _ _ hout⟩⟩

/-- 18.3 A two-owner write skew forms a global cycle, ruling out any strict serialization order
    that respects the rw dependencies of both transactions. -/
theorem dist_ssi_cross_shard_write_skew_impossible (shards : List Nat)
    (a b tid x y : Nat) (ha : a ∈ shards) (hb : b ∈ shards) (t1 t2 : DistSsiTxn)
    (hconc : ssiConcurrent (distGlobalRec [] t1) (distGlobalRec [] t2))
    (hr1 : SsiPred.key tid x ∈ t1.reads a) (hw1 : t1.writes b tid y = true)
    (hr2 : SsiPred.key tid y ∈ t2.reads b) (hw2 : t2.writes a tid x = true) :
    DistRwPath shards t1 t1 ∧ ¬ ∃ rank : DistSsiTxn → Nat,
      ∀ u ∈ [t1, t2], ∀ v ∈ [t1, t2],
        ssiRwEdge (distGlobalRec shards u) (distGlobalRec shards v) → rank u < rank v := by
  have hm : ∀ (ps : List SsiPred) (k : Nat), SsiPred.key tid k ∈ ps → predsMatchKey ps tid k = true :=
    fun ps k hk => List.any_eq_true.mpr ⟨_, hk, by simp [predMatches]⟩
  have e12 : distLocalRw a t1 t2 := ⟨hconc, tid, x, hm _ _ hr1, hw2⟩
  have e21 : distLocalRw b t2 t1 := ⟨ssi_concurrent_symm _ _ hconc, tid, y, hm _ _ hr2, hw1⟩
  have cycle : DistRwPath shards t1 t1 := .join (.edge a ha e12) (.edge b hb e21); refine .intro cycle ?_
  rintro ⟨rank, h⟩
  have h12 := h t1 (by simp) t2 (by simp) (dist_ssi_local_rw_lifts shards a ha _ _ e12)
  have h21 := h t2 (by simp) t1 (by simp) (dist_ssi_local_rw_lifts shards b hb _ _ e21)
  exact Nat.lt_irrefl _ (Nat.lt_trans h12 h21)

/-- 18.4 Zero false aborts: when all multi-shard transactions have pairwise disjoint global
    footprints, the coordinator never aborts any of them as a pivot. -/
theorem dist_ssi_disjoint_zero_false_abort (shards : List Nat) (H : List DistSsiTxn)
    (hdisj : ∀ u ∈ H, ∀ v ∈ H, distFootprintDisjoint shards u v) :
    ∀ p ∈ H, ¬ distCoordAbortsPivot (H.map (distGlobalRec shards)) (distGlobalRec shards p) := by
  intro p hp ⟨⟨u', hu', hrw⟩, _⟩
  cases (List.mem_map.mp hu'); rename_i u h2_; cases h2_; rename_i hu h1_; subst h1_
  cases hrw; rename_i _ h1_; cases h1_; rename_i tid h2_; cases h2_; rename_i pk h3_; cases h3_; rename_i hr hw
  simp only [predsMatchKey, distGlobalRec, List.any_flatMap, List.any_eq_true] at hr hw
  cases hr; rename_i s h1_; cases h1_; rename_i hs hr; cases hw; rename_i s' h1_; cases h1_; rename_i hs' hw
  have := hdisj u hu p hp s hs s' hs' tid pk (List.any_eq_true.mpr hr)
  rw [hw] at this; exact Bool.noConfusion this

/-- A projection in which no transaction both reads and writes has no dangerous structure. -/
private theorem dist_no_rw_pivot (G : List SsiTxnRec)
    (h : ∀ t ∈ G, t.readPreds = [] ∨ ∀ tid pk, t.writeKeys tid pk = false) :
    ¬ ssiHasDangerousStructure G := by
  rintro ⟨_, t2, _, _, h2, _, _, _, _, ⟨_, tid, pk, _, hw⟩, ⟨_, tid', pk', hr, _⟩⟩
  rcases h t2 h2 with he | he
  · rw [he] at hr; simp [predsMatchKey] at hr
  · rw [he] at hw; exact Bool.noConfusion hw

/-- Witness history: `T1` reads `(0,1)` on shard 0, pivot `T2` writes `(0,1)` on shard 0 and reads
    `(0,2)` on shard 1, and `T3` writes `(0,2)` on shard 1; all three are concurrent. -/
def distSsiWitness : List DistSsiTxn :=
  [ { txid := 1, snapVer := 0, commitVer := 3, committed := true,
      reads := fun s => if s = 0 then [SsiPred.key 0 1] else [], writes := fun _ _ _ => false },
    { txid := 2, snapVer := 0, commitVer := 2, committed := true,
      reads := fun s => if s = 1 then [SsiPred.key 0 2] else [],
      writes := fun s tid pk => decide (s = 0 ∧ tid = 0 ∧ pk = 1) },
    { txid := 3, snapVer := 0, commitVer := 1, committed := true,
      reads := fun _ => [], writes := fun s tid pk => decide (s = 1 ∧ tid = 0 ∧ pk = 2) } ]

/-- 18.5 Coordinator necessity (non-vacuity): each shard's local SIREAD graph is free of dangerous
    structures, yet the merged cross-shard graph has one, so only the global coordinator detects it. -/
theorem dist_ssi_local_check_insufficient :
    (∀ s ∈ [0, 1], ¬ ssiHasDangerousStructure (distSsiWitness.map (distGlobalRec [s]))) ∧
      ssiHasDangerousStructure (distSsiWitness.map (distGlobalRec [0, 1])) := by
  constructor
  . intro s hs; apply dist_no_rw_pivot; intro t ht
    simp only [distSsiWitness, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl | rfl <;>
      simp [distGlobalRec]
  · refine ⟨distGlobalRec [0, 1] distSsiWitness[0], distGlobalRec [0, 1] distSsiWitness[1],
      distGlobalRec [0, 1] distSsiWitness[2], by simp [distSsiWitness], by simp [distSsiWitness],
      by simp [distSsiWitness], rfl, rfl, rfl, ⟨?_, 0, 1, ?_, ?_⟩, ⟨?_, 0, 2, ?_, ?_⟩⟩ <;>
      simp [distSsiWitness, distGlobalRec, ssiConcurrent, predsMatchKey, predMatches]

/-! ## 19. Elastic Shard Merge & Auto-Rebalance Linearizability (multi-process TCP/mTLS `ALNR`, `acr_dist_alnr*.aln`) -/

/-- Online merge of two adjacent shards `[lo, mid)` and `[mid, hi)` into one destination shard. -/
structure MergeRouter where
  epoch : Nat
  mid : Nat
  merged : Bool
  left : ShardMap
  right : ShardMap
  dest : ShardMap

/-- Pre-cutover owner read: keys below `mid` belong to the left source, the rest to the right. -/
def mergeOwnerRead (r : MergeRouter) (k : Nat) : Option Nat :=
  if k < r.mid then r.left k else r.right k

/-- Bulk copy: install the union of both immutable source snapshots in the destination. -/
def mergeBulkCopy (r : MergeRouter) : MergeRouter :=
  { r with dest := fun k => mergeOwnerRead r k }

/-- After bulk copy an acknowledged write changes only its source; its key enters the dirty set. -/
def mergeSourceWrite (r : MergeRouter) (k : Nat) (v : Option Nat) : MergeRouter :=
  if k < r.mid then { r with left := shardPut r.left k v }
  else { r with right := shardPut r.right k v }

/-- Replay the writes acknowledged by the old owners after the bulk copy. -/
def mergeSourceWrites (r : MergeRouter) (ops : List (Nat × Option Nat)) : MergeRouter :=
  ops.foldl (fun acc kv => mergeSourceWrite acc kv.1 kv.2) r

/-- `SFinal` sends one latest value or tombstone for every dirty key; clean keys retain bulk bytes. -/
def mergeFinalDelta (r : MergeRouter) (dirty : List Nat) : MergeRouter :=
  { r with dest := fun k => if k ∈ dirty then mergeOwnerRead r k else r.dest k }

/-- Cutover publishes the destination at the successor epoch, with reads queued behind SFinal. -/
def mergeCutover (r : MergeRouter) : MergeRouter :=
  { r with epoch := r.epoch + 1, merged := true }

/-- Router read: destination after cutover, owner shard before it. -/
def mergeRead (r : MergeRouter) (k : Nat) : Option Nat :=
  if r.merged then r.dest k else mergeOwnerRead r k

/-- One full online merge: bulk copy, source-only writes, dirty-key delta, then serve the destination. -/
def mergeRound (r : MergeRouter) (ops : List (Nat × Option Nat)) : MergeRouter :=
  mergeCutover (mergeFinalDelta (mergeSourceWrites (mergeBulkCopy r) ops) (ops.map Prod.fst))

private theorem merge_source_writes_shape (r : MergeRouter) (ops : List (Nat × Option Nat)) :
    (mergeSourceWrites r ops).epoch = r.epoch ∧ (mergeSourceWrites r ops).merged = r.merged ∧
      (mergeSourceWrites r ops).dest = r.dest := by
  induction ops generalizing r with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons kv rest ih =>
    let written := mergeSourceWrite r kv.1 kv.2; have h := ih written
    have shape : written.epoch = r.epoch ∧ written.merged = r.merged ∧ written.dest = r.dest := by
      dsimp [written, mergeSourceWrite]; split <;> exact ⟨rfl, rfl, rfl⟩
    exact ⟨h.1.trans shape.1, h.2.1.trans shape.2.1, h.2.2.trans shape.2.2⟩

private theorem merge_clean_key_unchanged (r : MergeRouter) (ops : List (Nat × Option Nat)) (k : Nat)
    (h : k ∉ ops.map Prod.fst) : mergeOwnerRead (mergeSourceWrites r ops) k = mergeOwnerRead r k := by
  induction ops generalizing r with
  | nil => rfl
  | cons kv rest ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    change mergeOwnerRead (mergeSourceWrites (mergeSourceWrite r kv.1 kv.2) rest) k = _; rw [ih _ h.2]
    unfold mergeSourceWrite; split <;> simp [mergeOwnerRead, shardPut, beq_iff_eq, h.1]

/-- 19.1 After SFinal, every destination key agrees with its source, including deleted keys. -/
theorem merge_conserves_all_keys (r : MergeRouter) (ops : List (Nat × Option Nat)) (k : Nat) :
    (mergeRound r ops).dest k = mergeOwnerRead (mergeSourceWrites (mergeBulkCopy r) ops) k := by
  by_cases h : k ∈ ops.map Prod.fst
  · simp [mergeRound, mergeCutover, mergeFinalDelta, h]
  . simp only [mergeRound, mergeCutover, mergeFinalDelta, h, reduceIte]
    rw [(merge_source_writes_shape (mergeBulkCopy r) ops).2.2, merge_clean_key_unchanged _ _ _ h]; rfl

/-- 19.2 The final delta makes the cutover invisible to readers of any key. -/
theorem merge_cutover_read_equivalence (r : MergeRouter) (hm : r.merged = false)
    (ops : List (Nat × Option Nat)) (k : Nat) :
    mergeRead (mergeRound r ops) k = mergeRead (mergeSourceWrites (mergeBulkCopy r) ops) k := by
  have hmf : (mergeSourceWrites (mergeBulkCopy r) ops).merged = false :=
    (merge_source_writes_shape (mergeBulkCopy r) ops).2.1.trans hm
  have hcut : (mergeRound r ops).merged = true := rfl
  simpa [mergeRead, hmf, hcut] using merge_conserves_all_keys r ops k

/-- Apply an auto-rebalance proposal only if its telemetry epoch still matches publication. -/
def mergeAutoProposal (r : MergeRouter) (observed : Nat) (ops : List (Nat × Option Nat)) : MergeRouter :=
  if observed = r.epoch then mergeRound r ops else r

private theorem merge_epoch_advance (r : MergeRouter) (ops : List (Nat × Option Nat)) :
    (mergeRound r ops).epoch = r.epoch + 1 := by
  simp only [mergeRound, mergeCutover, mergeFinalDelta]; rw [(merge_source_writes_shape (mergeBulkCopy r) ops).1]; rfl

/-- 19.3 A cached observation cannot trigger another merge or replace routing state after a cutover. -/
theorem merge_epoch_monotone_stale_rejected (rounds : List (List (Nat × Option Nat))) (r : MergeRouter) :
    (rounds.foldl mergeRound r).epoch = r.epoch + rounds.length ∧
      (rounds ≠ [] → ∀ ops, mergeAutoProposal (rounds.foldl mergeRound r) r.epoch ops = rounds.foldl mergeRound r) := by
  have advance : ∀ (xs : List (List (Nat × Option Nat))) (rr : MergeRouter),
      (xs.foldl mergeRound rr).epoch = rr.epoch + xs.length := by
    intro xs rr
    induction xs generalizing rr with
    | nil => simp
    | cons ops rest ih => simp only [List.foldl_cons, ih, merge_epoch_advance, List.length_cons]; omega
  refine .intro (advance rounds r) ?_; intro h ops; simp [mergeAutoProposal, advance, h]

/-- Lower half of a split: keys below `mid`. -/
def splitLo (s : ShardMap) (mid : Nat) : ShardMap := fun k => if k < mid then s k else none

/-- Upper half of a split: keys at or above `mid`. -/
def splitHi (s : ShardMap) (mid : Nat) : ShardMap := fun k => if k < mid then none else s k

/-- 19.4 Split-then-merge round trip: splitting a shard at `mid` and merging the halves back
    (bulk copy, then cutover) restores the identical key/value map; and the inverse direction
    re-splitting the merged destination recovers both original halves. -/
theorem split_then_merge_roundtrip (s : ShardMap) (e mid : Nat) (d : ShardMap) :
    (mergeRound (MergeRouter.mk e mid false (splitLo s mid) (splitHi s mid) d) []).dest = s ∧
      ∀ (a b : ShardMap), (∀ k, mid ≤ k → a k = none) → (∀ k, k < mid → b k = none) →
        splitLo (mergeBulkCopy (MergeRouter.mk e mid false a b d)).dest mid = a ∧
          splitHi (mergeBulkCopy (MergeRouter.mk e mid false a b d)).dest mid = b := by
  refine ⟨?_, fun a b ha hb => ⟨?_, ?_⟩⟩ <;> funext k
  · simp only [mergeRound, mergeCutover, mergeFinalDelta, mergeSourceWrites, List.foldl_nil, List.map_nil, List.not_mem_nil, ↓reduceIte, mergeBulkCopy,
      mergeOwnerRead, splitLo, splitHi]
    by_cases hk : k < mid <;> simp [hk]
  . simp only [splitLo, mergeBulkCopy, mergeOwnerRead]; by_cases hk : k < mid
    · simp [hk]
    · simp [hk, ha k (by omega)]
  . simp only [splitHi, mergeBulkCopy, mergeOwnerRead]; by_cases hk : k < mid
    · simp [hk, hb k hk]
    · simp [hk]

/-- Auto-hotspot policy knobs: shard-count bounds, split/merge row thresholds and cooldown ticks. -/
structure RebalPolicy where
  minShards : Nat
  maxShards : Nat
  splitRows : Nat
  mergeRows : Nat
  cooldown : Nat

/-- Rebalance decision for one policy evaluation. -/
inductive RebalAction where
  | keep
  | split
  | merge
  deriving DecidableEq, Repr

/-- `dist-auto-rebalance-step`: split the hottest shard above `splitRows`, merge the coldest
    adjacent pair below `mergeRows`, never inside the cooldown or outside the shard bounds. -/
def autoRebalanceStep (p : RebalPolicy) (n hotRows coldRows sinceLast : Nat) : RebalAction :=
  if sinceLast < p.cooldown then .keep
  else if p.splitRows < hotRows ∧ n < p.maxShards then .split
  else if coldRows < p.mergeRows ∧ p.minShards < n then .merge
  else .keep

/-- Shard count after applying a rebalance action. -/
def applyRebal (n : Nat) : RebalAction → Nat
  | .keep => n
  | .split => n + 1
  | .merge => n - 1

/-- Run the policy over a trace of `(hotRows, coldRows, sinceLast)` observations. -/
def autoRebalanceRun (p : RebalPolicy) (n : Nat) (obs : List (Nat × Nat × Nat)) : Nat :=
  obs.foldl (fun m o => applyRebal m (autoRebalanceStep p m o.1 o.2.1 o.2.2)) n

/-- 19.5 Auto-rebalance safety: over any observation trace the shard count stays within
    `[minShards, maxShards]`, and no split or merge ever fires inside the cooldown window. -/
theorem auto_rebalance_respects_bounds (p : RebalPolicy) :
    (∀ n h c t, t < p.cooldown → autoRebalanceStep p n h c t = .keep) ∧
      ∀ (obs : List (Nat × Nat × Nat)) (n : Nat), p.minShards ≤ n → n ≤ p.maxShards →
        p.minShards ≤ autoRebalanceRun p n obs ∧ autoRebalanceRun p n obs ≤ p.maxShards := by
  refine .intro (fun n h c t ht => by simp [autoRebalanceStep, ht]) ?_; intro obs
  induction obs with
  | nil => intro n h1 h2; exact ⟨h1, h2⟩
  | cons o rest ih =>
    intro n h1 h2
    have hstep : p.minShards ≤ applyRebal n (autoRebalanceStep p n o.1 o.2.1 o.2.2) ∧
        applyRebal n (autoRebalanceStep p n o.1 o.2.1 o.2.2) ≤ p.maxShards := by
      unfold autoRebalanceStep; split
      · exact ⟨h1, h2⟩
      · split
        · rename_i hs; simp only [applyRebal]; omega
        · split
          · rename_i hm; simp only [applyRebal]; omega
          · exact ⟨h1, h2⟩
    exact ih _ hstep.1 hstep.2

/-! ## 20. Composite Index (`cidx.aln`) Order-Preserving Encoding & Range Soundness -/

/-- Value types encoded by `db.cidx` (`NULL < BOOL < INT < REAL < TEXT < BYTES`). -/
inductive CidxVal where
  | cNull
  | cBool (b : Bool)
  | cInt (n : Int)
  | cReal (sign : Bool) (expMant : Nat)
  | cText (bs : List Nat)
  | cBytes (bs : List Nat)
  deriving DecidableEq, Repr

/-- Type-prefix tag matching `cidx-enc-one` ("0".."5"). -/
def cidxTag : CidxVal → Nat
  | .cNull => 0
  | .cBool _ => 1
  | .cInt _ => 2
  | .cReal _ _ => 3
  | .cText _ => 4
  | .cBytes _ => 5

/-- 61-bit signed fixnum magnitude bias `2^60 = 16^15` used by `cidx-enc-one`. -/
def CidxIntBias : Int := 1152921504606846976

/-- 60-bit unsigned range `16^15 = 2^60` for 15-hex-digit fixed-width integer payloads. -/
def CidxIntHexCap : Nat := 1152921504606846976

/-- Sign-split integer key encoding matching `cidx-enc-one` in `lib/db/cidx.aln`:
    negatives emit prefix `"20"` (`[2, 0]`) + `(n + 2^60)` in 15 big-endian hex digits;
    non-negatives emit prefix `"21"` (`[2, 1]`) + `n` in 15 big-endian hex digits. -/
def cidxEncIntKey (n : Int) : List Nat :=
  if n < 0 then [2, 0, (n + CidxIntBias).toNat]
  else [2, 1, n.toNat]

/-- Extract the 60-bit unsigned payload from `cidxEncIntKey`. -/
def cidxEncIntPayload (n : Int) : Nat :=
  if n < 0 then (n + CidxIntBias).toNat else n.toNat

/-- Single-byte NUL-free escaping matching `escape-text` in `lib/db/cidx.aln`:
    `0x00 -> 0x02 0x01`, `0x01 -> 0x02 0x02`, `0x02 -> 0x02 0x03`, `b >= 3 -> b`. -/
def cidxEscByte : Nat → List Nat
  | 0 => [2, 1]
  | 1 => [2, 2]
  | 2 => [2, 3]
  | b => [b]

/-- Escape a byte sequence so `0x00` never appears and `0x01` can terminate fields cleanly. -/
def cidxEscBytes : List Nat → List Nat
  | [] => []
  | b :: bs => cidxEscByte b ++ cidxEscBytes bs

/-- IEEE-754 64-bit sign bit (`2^63`) and all-ones mask (`2^64 - 1`) matching `enc-real`. -/
def F64SignBit : Nat := 9223372036854775808
def F64AllOnes : Nat := 18446744073709551615

/-- Finite IEEE-754 64-bit float decomposed into `(sign, expMant)` with `expMant < 2^63`. -/
structure FloatKey where
  sign : Bool
  expMant : Nat
  deriving DecidableEq, Repr

/-- Canonicalize `-0.0` (`sign = true, expMant = 0`) to `+0.0` (`sign = false, expMant = 0`). -/
def cidxCanonFloat (f : FloatKey) : FloatKey :=
  if f.expMant == 0 then ⟨false, 0⟩ else f

/-- Raw 64-bit unsigned IEEE-754 bit pattern `(sign << 63) | expMant`. -/
def f64ToBits (f : FloatKey) : Nat :=
  if f.sign then F64SignBit + f.expMant else f.expMant

/-- Exact `cidx.aln` `enc-real` sign-bit-flip transform on 64-bit IEEE-754 bits:
    `-0.0` canonicalizes to `+0.0`; negative floats flip all 64 bits (`2^64 - 1 - bits`);
    non-negative floats flip the sign bit (`bits + 2^63`). -/
def cidxEncRealOrd (f : FloatKey) : Nat :=
  let bits := f64ToBits (cidxCanonFloat f)
  if F64SignBit ≤ bits then F64AllOnes - bits else bits + F64SignBit

/-- Full `cidx-enc-one` REAL key: `some f` (finite/inf) emits `"31"` + 16-hex `ord`;
    `none` (`NaN`) emits `"32"`, sorting strictly after all finite/infinite reals. -/
def cidxEncRealKey : Option FloatKey → List Nat
  | some f => [3, 1, cidxEncRealOrd f]
  | none => [3, 2]

/-- Mathematical strict total order on finite IEEE-754 floats (with `-0.0 == +0.0`). -/
def FloatLt (a b : FloatKey) : Prop :=
  let ca := cidxCanonFloat a
  let cb := cidxCanonFloat b
  (ca.sign = true ∧ cb.sign = false) ∨
  (ca.sign = true ∧ cb.sign = true ∧ cb.expMant < ca.expMant) ∨
  (ca.sign = false ∧ cb.sign = false ∧ ca.expMant < cb.expMant)

/-- Strict lexicographic order on byte lists. -/
inductive LexLt : List Nat → List Nat → Prop where
  | nil_cons (b : Nat) (bs : List Nat) : LexLt [] (b :: bs)
  | head_lt {a b : Nat} (as bs : List Nat) (h : a < b) : LexLt (a :: as) (b :: bs)
  | head_eq (a : Nat) {as bs : List Nat} (h : LexLt as bs) : LexLt (a :: as) (a :: bs)

/-- Reflexive lexicographic order on byte lists. -/
def LexLe (a b : List Nat) : Prop := a = b ∨ LexLt a b

private theorem lexLt_irrefl (a : List Nat) : ¬ LexLt a a := by
  induction a with
  | nil => intro h; cases h
  | cons x xs ih => intro h; cases h with | head_lt _ _ hlt => omega | head_eq _ hrest => exact ih hrest

private theorem lexLt_trans {a b c : List Nat} (hab : LexLt a b) (hbc : LexLt b c) : LexLt a c := by
  induction hab generalizing c with
  | nil_cons x xs =>
    cases hbc with | head_lt _ _ _ => exact LexLt.nil_cons _ _ | head_eq _ _ => exact LexLt.nil_cons _ _
  | head_lt as bs hlt =>
    cases hbc with
    | head_lt _ _ hlt2 => exact LexLt.head_lt _ _ (Nat.lt_trans hlt hlt2)
    | head_eq _ _ => exact LexLt.head_lt _ _ hlt
  | head_eq x _ ih =>
    cases hbc with
    | head_lt _ _ hlt => exact LexLt.head_lt _ _ hlt
    | head_eq _ hrest => exact LexLt.head_eq x (ih hrest)

private theorem lexLt_append_left (p : List Nat) {a b : List Nat} (h : LexLt a b) : LexLt (p ++ a) (p ++ b) := by
  induction p with | nil => exact h | cons x xs ih => exact LexLt.head_eq x ih

private theorem lexLt_append_left_cancel (p : List Nat) {a b : List Nat} (h : LexLt (p ++ a) (p ++ b)) : LexLt a b := by
  induction p with
  | nil => exact h
  | cons x xs ih => cases h with | head_lt _ _ hlt => omega | head_eq _ hrest => exact ih hrest

private theorem cidxEscByte_head_ge_two (b : Nat) : exists h t, cidxEscByte b = h :: t /\ 2 <= h := by
  match b with
  | 0 => exact ⟨2, [1], rfl, by omega⟩
  | 1 => exact ⟨2, [2], rfl, by omega⟩
  | 2 => exact ⟨2, [3], rfl, by omega⟩
  | n + 3 => exact ⟨n + 3, [], rfl, by omega⟩

private theorem cidxEscByte_no_nul (b : Nat) : 0 ∉ cidxEscByte b := by
  match b with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | n + 3 => simp [cidxEscByte]

private theorem cidxEscByte_lt {a b : Nat} (hab : a < b) (as bs : List Nat) :
    LexLt (cidxEscByte a ++ as) (cidxEscByte b ++ bs) := by
  match a, b with
  | 0, 1 => exact LexLt.head_eq 2 (LexLt.head_lt _ _ (by omega))
  | 0, 2 => exact LexLt.head_eq 2 (LexLt.head_lt _ _ (by omega))
  | 0, n + 3 => exact LexLt.head_lt _ _ (by omega)
  | 1, 2 => exact LexLt.head_eq 2 (LexLt.head_lt _ _ (by omega))
  | 1, n + 3 => exact LexLt.head_lt _ _ (by omega)
  | 2, n + 3 => exact LexLt.head_lt _ _ (by omega)
  | m + 3, n + 3 => exact LexLt.head_lt _ _ (by omega)

/-- 20.1 Composite index type-tag ordering: `NULL < BOOL < INT < REAL < TEXT < BYTES`. -/
theorem cidx_tag_strict_order (b : Bool) (n : Int) (s : Bool) (m : Nat) (t1 t2 : List Nat) :
    cidxTag .cNull < cidxTag (.cBool b) ∧
    cidxTag (.cBool b) < cidxTag (.cInt n) ∧
    cidxTag (.cInt n) < cidxTag (.cReal s m) ∧
    cidxTag (.cReal s m) < cidxTag (.cText t1) ∧
    cidxTag (.cText t1) < cidxTag (.cBytes t2) := by
  simp [cidxTag]

private theorem lexLt_triple_inv {a b c d : Nat} (h : LexLt [2, a, b] [2, c, d]) : a < c \/ (a = c /\ b < d) := by
  cases h with
  | head_lt _ _ hlt => omega
  | head_eq _ h1 =>
    cases h1 with
    | head_lt _ _ hlt => exact Or.inl hlt
    | head_eq _ h2 => cases h2 with | head_lt _ _ hlt => exact Or.inr (.intro rfl hlt) | head_eq _ h3 => cases h3

/-- 20.2 Sign-split integer encoding (`neg -> "20" + (n + 2^60)`, `nonneg -> "21" + n`)
    is strictly monotone across negative, zero, and positive boundaries. -/
theorem cidx_enc_int_strict_mono (x y : Int)
    (hx : -CidxIntBias ≤ x) (hy : -CidxIntBias ≤ y) :
    x < y ↔ LexLt (cidxEncIntKey x) (cidxEncIntKey y) := by
  unfold cidxEncIntKey; by_cases hxn : x < 0 <;> by_cases hyn : y < 0
  . simp only [hxn, hyn, reduceIte]; constructor
    . intro hxy; exact LexLt.head_eq 2 (LexLt.head_eq 0 (LexLt.head_lt [] [] (by omega)))
    · intro hlex
      rcases lexLt_triple_inv hlex with h | ⟨_, h⟩ <;> omega
  . simp only [hxn, hyn, reduceIte]; constructor
    . intro _; exact LexLt.head_eq 2 (LexLt.head_lt _ _ (by omega))
    · intro _; omega
  . simp only [hxn, hyn, reduceIte]; constructor
    · intro hxy; omega
    · intro hlex
      rcases lexLt_triple_inv hlex with h | ⟨h, _⟩ <;> omega
  . simp only [hxn, hyn, reduceIte]; constructor
    . intro hxy; exact LexLt.head_eq 2 (LexLt.head_eq 1 (LexLt.head_lt [] [] (by omega)))
    · intro hlex
      rcases lexLt_triple_inv hlex with h | ⟨_, h⟩ <;> omega

/-- 20.3 Sign-split integer payload fits strictly inside 15 big-endian hex digits (`< 2^60`)
    for every 61-bit signed fixnum `n ∈ [-2^60, 2^60 - 1]`. -/
theorem cidx_enc_int_payload_fits_15hex (n : Int)
    (hlo : -CidxIntBias ≤ n) (hhi : n < CidxIntBias) :
    cidxEncIntPayload n < CidxIntHexCap := by
  unfold cidxEncIntPayload CidxIntBias CidxIntHexCap at *
  split <;> omega

/-- 20.4 Sign-split integer encoding is injective on all inputs `x, y ≥ -2^60`. -/
theorem cidx_enc_int_injective (x y : Int)
    (hx : -CidxIntBias ≤ x) (hy : -CidxIntBias ≤ y)
    (h : cidxEncIntKey x = cidxEncIntKey y) : x = y := by
  unfold cidxEncIntKey at h; by_cases hxn : x < 0 <;> by_cases hyn : y < 0 <;> simp [hxn, hyn] at h <;> omega

/-- 20.5 Escaped byte sequences are strictly NUL-free (`0x00` never appears). -/
theorem cidx_escape_no_nul (bs : List Nat) : 0 ∉ cidxEscBytes bs := by
  induction bs with
  | nil => simp [cidxEscBytes]
  | cons b rest ih => simp only [cidxEscBytes, List.mem_append, not_or]; exact .intro (cidxEscByte_no_nul b) ih

/-- 20.6 Byte escaping is injective on arbitrary byte sequences. -/
theorem cidx_escape_injective (a b : List Nat) (h : cidxEscBytes a = cidxEscBytes b) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons b0 bs =>
      obtain ⟨hd, tl, heq, _⟩ := cidxEscByte_head_ge_two b0
      simp [cidxEscBytes, heq] at h
  | cons a0 as ih =>
    cases b with
    | nil =>
      obtain ⟨hd, tl, heq, _⟩ := cidxEscByte_head_ge_two a0
      simp [cidxEscBytes, heq] at h
    | cons b0 bs =>
      simp only [cidxEscBytes] at h
      match a0, b0 with
      | 0, 0 => simp [cidxEscByte] at h; exact congrArg (0 :: ·) (ih bs h)
      | 0, 1 => simp [cidxEscByte] at h
      | 0, 2 => simp [cidxEscByte] at h
      | 0, n + 3 => simp [cidxEscByte] at h
      | 1, 0 => simp [cidxEscByte] at h
      | 1, 1 => simp [cidxEscByte] at h; exact congrArg (1 :: ·) (ih bs h)
      | 1, 2 => simp [cidxEscByte] at h
      | 1, n + 3 => simp [cidxEscByte] at h
      | 2, 0 => simp [cidxEscByte] at h
      | 2, 1 => simp [cidxEscByte] at h
      | 2, 2 => simp [cidxEscByte] at h; exact congrArg (2 :: ·) (ih bs h)
      | 2, n + 3 => simp [cidxEscByte] at h
      | m + 3, 0 => simp [cidxEscByte] at h
      | m + 3, 1 => simp [cidxEscByte] at h
      | m + 3, 2 => simp [cidxEscByte] at h
      | m + 3, n + 3 =>
        simp [cidxEscByte] at h; cases h; rename_i hm hrest; subst hm
        exact congrArg ((m + 3) :: ·) (ih bs hrest)

/-- 20.7 Byte escaping strictly preserves lexicographic order. -/
theorem cidx_escape_lex_mono (a b : List Nat) (h : LexLt a b) :
    LexLt (cidxEscBytes a) (cidxEscBytes b) := by
  induction h with
  | nil_cons x xs =>
    cases (cidxEscByte_head_ge_two x); rename_i hd h1_; cases h1_; rename_i tl h2_; cases h2_; rename_i heq _
    simp only [cidxEscBytes, heq, List.cons_append]; exact LexLt.nil_cons _ _
  | head_lt as bs hlt => simp only [cidxEscBytes]; exact cidxEscByte_lt hlt _ _
  | head_eq x _ ih => simp only [cidxEscBytes]; exact lexLt_append_left (cidxEscByte x) ih

/-- 20.8 Escaped byte sequences with field terminator `0x01` preserve lexicographic order
    in both directions (`LexLt a b <-> LexLt (esc a ++ [1]) (esc b ++ [1])`). -/
theorem cidx_escape_terminated_lex_mono (a b : List Nat) :
    LexLt a b ↔ LexLt (cidxEscBytes a ++ [1]) (cidxEscBytes b ++ [1]) := by
  constructor
  · intro h
    induction h with
    | nil_cons x xs =>
      cases (cidxEscByte_head_ge_two x); rename_i hd h1_; cases h1_; rename_i tl h2_; cases h2_; rename_i heq hge
      simp only [cidxEscBytes, List.nil_append, heq, List.cons_append]; exact LexLt.head_lt _ _ (by omega)
    | head_lt as bs hlt => simp only [cidxEscBytes, List.append_assoc]; exact cidxEscByte_lt hlt _ _
    | head_eq x _ ih => simp only [cidxEscBytes, List.append_assoc]; exact lexLt_append_left (cidxEscByte x) ih
  · intro h
    induction a generalizing b with
    | nil => cases b with | nil => exact absurd h (lexLt_irrefl _) | cons b0 bs => exact LexLt.nil_cons b0 bs
    | cons a0 as ih =>
      cases b with
      | nil =>
        obtain ⟨hd, tl, heq, hge⟩ := cidxEscByte_head_ge_two a0
        simp only [cidxEscBytes, List.nil_append, heq, List.cons_append] at h
        cases h with | head_lt _ _ hlt => omega | head_eq _ _ => omega
      | cons b0 bs =>
        rcases Nat.lt_trichotomy a0 b0 with hlt | heq | hgt
        · exact LexLt.head_lt as bs hlt
        . subst heq; simp only [cidxEscBytes, List.append_assoc] at h
          exact LexLt.head_eq a0 (ih bs (lexLt_append_left_cancel (cidxEscByte a0) h))
        · have hrev : LexLt (cidxEscBytes (b0 :: bs) ++ [1]) (cidxEscBytes (a0 :: as) ++ [1]) := by
            simp only [cidxEscBytes, List.append_assoc]; exact cidxEscByte_lt hgt _ _
          exact absurd (lexLt_trans h hrev) (lexLt_irrefl _)

private theorem cidxEncRealOrd_eq_of_canon (f : FloatKey) (hm : f.expMant < F64SignBit) :
    (cidxCanonFloat f).sign = true -> cidxEncRealOrd f = F64SignBit - 1 - (cidxCanonFloat f).expMant := by
  intro hs
  have hcm : (cidxCanonFloat f).expMant < F64SignBit := by
    unfold cidxCanonFloat; split <;> simp [F64SignBit] at * <;> omega
  have hge : F64SignBit ≤ F64SignBit + (cidxCanonFloat f).expMant := by omega
  simp only [cidxEncRealOrd, f64ToBits, hs, ↓reduceIte, hge]
  unfold F64AllOnes F64SignBit at *
  omega

private theorem cidxEncRealOrd_eq_nonneg (f : FloatKey) (hm : f.expMant < F64SignBit) :
    (cidxCanonFloat f).sign = false -> cidxEncRealOrd f = F64SignBit + (cidxCanonFloat f).expMant := by
  intro hs
  have hcm : (cidxCanonFloat f).expMant < F64SignBit := by
    unfold cidxCanonFloat; split <;> simp [F64SignBit] at * <;> omega
  have hlt : ¬ (F64SignBit ≤ (cidxCanonFloat f).expMant) := by omega
  simp only [cidxEncRealOrd, f64ToBits, hs, Bool.false_eq_true, reduceIte, hlt]; exact Nat.add_comm _ _

/-- 20.9 IEEE-754 sign-bit-flip encoding maps `-0.0` and `+0.0` to the exact same 64-bit
    sortable key (`2^63`). -/
theorem cidx_float_neg_zero_eq_pos_zero :
    cidxEncRealOrd ⟨true, 0⟩ = cidxEncRealOrd ⟨false, 0⟩ ∧
    cidxEncRealOrd ⟨false, 0⟩ = F64SignBit := by
  decide

/-- 20.10 IEEE-754 64-bit sign-bit-flip encoding (`enc-real`) strictly preserves order across
    all negative, `-0.0 == +0.0`, and positive finite floats. -/
theorem cidx_float_strict_order (a b : FloatKey)
    (ha : a.expMant < F64SignBit) (hb : b.expMant < F64SignBit) :
    FloatLt a b ↔ cidxEncRealOrd a < cidxEncRealOrd b := by
  have hca_lt : (cidxCanonFloat a).expMant < F64SignBit := by
    unfold cidxCanonFloat; split <;> simp [F64SignBit] at * <;> omega
  have hcb_lt : (cidxCanonFloat b).expMant < F64SignBit := by
    unfold cidxCanonFloat; split <;> simp [F64SignBit] at * <;> omega
  cases hsa : (cidxCanonFloat a).sign <;> cases hsb : (cidxCanonFloat b).sign
  · -- both non-negative
    have hoa := cidxEncRealOrd_eq_nonneg a ha hsa; have hob := cidxEncRealOrd_eq_nonneg b hb hsb; unfold FloatLt
    simp only [hsa, hsb, hoa, hob, Bool.false_eq_true, false_and, true_and, false_or]; omega
  · -- a non-negative, b negative
    have hoa := cidxEncRealOrd_eq_nonneg a ha hsa; have hob := cidxEncRealOrd_eq_of_canon b hb hsb; unfold FloatLt
    simp only [hsa, hsb, hoa, hob, Bool.false_eq_true, Bool.true_eq_false, false_and, true_and, false_or]
    unfold F64SignBit at *
    constructor
    · intro h; exact False.elim h
    · intro h; omega
  · -- a negative, b non-negative
    have hoa := cidxEncRealOrd_eq_of_canon a ha hsa; have hob := cidxEncRealOrd_eq_nonneg b hb hsb; unfold FloatLt
    simp only [hsa, hsb, hoa, hob, Bool.true_eq_false, true_and, true_or]
    unfold F64SignBit at *
    constructor
    · intro _; omega
    · intro _; trivial
  · -- both negative: larger magnitude is strictly smaller float
    have hoa := cidxEncRealOrd_eq_of_canon a ha hsa; have hob := cidxEncRealOrd_eq_of_canon b hb hsb; unfold FloatLt
    simp only [hsa, hsb, hoa, hob, Bool.true_eq_false, true_and, false_and, and_false, false_or, or_false]
    unfold F64SignBit at *
    omega

/-- 20.11 Every finite/infinite IEEE-754 float key (`"31" + ord`) sorts strictly before `NaN` (`"32"`). -/
theorem cidx_float_finite_lt_nan (f : FloatKey) :
    LexLt (cidxEncRealKey (some f)) (cidxEncRealKey none) := by
  exact LexLt.head_eq 3 (LexLt.head_lt _ _ (by omega))

/-- 20.12 Inclusive prefix-range bounds `[pfx, pfx ++ [255]]` contain every composite key
    `pfx ++ (c :: rest)` whose first suffix byte is strictly less than the `0xFF` sentinel. -/
theorem cidx_prefix_bounds_include_matching (pfx rest : List Nat) (c : Nat) (hc : c < 255) :
    LexLe pfx (pfx ++ c :: rest) ∧ LexLe (pfx ++ c :: rest) (pfx ++ [255]) := by
  constructor
  . right; have h : LexLt ([] : List Nat) (c :: rest) := LexLt.nil_cons c rest
    simpa [List.append_nil] using lexLt_append_left pfx h
  . right; exact lexLt_append_left pfx (LexLt.head_lt rest [] hc)

/-- 20.13 Inclusive prefix-range bounds `[pfx, pfx ++ [255]]` exclude any key `k` whose
    leading `pfx.length` bytes differ from `pfx` (for `k.length >= pfx.length`). -/
theorem cidx_prefix_bounds_exclude_nonmatching (pfx k : List Nat)
    (hlen : pfx.length ≤ k.length) (hne : k.take pfx.length ≠ pfx) :
    ¬ (LexLe pfx k ∧ LexLe k (pfx ++ [255])) := by
  induction pfx generalizing k with
  | nil => simp at hne
  | cons p ps ih =>
    cases k with
    | nil => simp at hlen
    | cons k0 ks =>
      intro ⟨hlo, hhi⟩
      rcases Nat.lt_trichotomy k0 p with hlt | heq | hgt
      · rcases hlo with heq1 | hlt'
        · have := (List.cons.inj heq1).1; omega
        · cases hlt' with
          | head_lt _ _ h1 => omega
          | head_eq _ _ => omega
      · subst heq
        have hne' : ks.take ps.length ≠ ps := by
          intro h; apply hne; simp [h]
        have hlen' : ps.length ≤ ks.length := by simp at hlen; omega
        have hlo' : LexLe ps ks := by
          rcases hlo with heq1 | hlt1
          · left; exact List.cons.inj heq1 |>.2
          . right; cases hlt1 with | head_lt _ _ h1 => omega | head_eq _ hrest => exact hrest
        have hhi' : LexLe ks (ps ++ [255]) := by
          rcases hhi with heq2 | hlt2
          · left; exact List.cons.inj heq2 |>.2
          . right; cases hlt2 with | head_lt _ _ h1 => omega | head_eq _ hrest => exact hrest
        exact ih ks hlen' hne' ⟨hlo', hhi'⟩
      · rcases hhi with heq2 | hlt2
        · have := List.cons.inj heq2 |>.1; omega
        · cases hlt2 with
          | head_lt _ _ h1 => omega
          | head_eq _ _ => omega

/-! ## 21. AlienQL Relational Algebra & Join Soundness (`aql.aln`) -/

/-- Row with an optional canonical join key (`none` models `NULL` or `NaN`, which never match). -/
structure AqlRow where
  key : Option Nat
  val : Nat
  deriving DecidableEq, Repr

/-- Nested-loop INNER join reference semantics. -/
def nlInnerJoin (ls rs : List AqlRow) : List (AqlRow × AqlRow) :=
  ls.flatMap fun l =>
    match l.key with
    | none => []
    | some k => (rs.filter fun r => r.key == some k).map fun r => (l, r)

/-- Hash-bucket map (`key -> rows in reverse arrival order`) matching `hj-build` in `aql.aln`. -/
abbrev HjBucketMap := Nat → List AqlRow

/-- Empty hash-bucket map. -/
def hjEmpty : HjBucketMap := fun _ => []

/-- Insert one right row onto the front of bucket `k` (matching `(put ht k (cons r (get-or ht k nil)))`). -/
def hjPut (ht : HjBucketMap) (k : Nat) (r : AqlRow) : HjBucketMap :=
  fun q => if q == k then r :: ht q else ht q

/-- Build phase matching `hj-build`: folds right rows into the bucket map, skipping NULL/NaN (`none`). -/
def hjBuild : List AqlRow → HjBucketMap → HjBucketMap
  | [], ht => ht
  | r :: rest, ht =>
    match r.key with
    | none => hjBuild rest ht
    | some k => hjBuild rest (hjPut ht k r)

private theorem hjBuild_lookup (rs : List AqlRow) (ht : HjBucketMap) (k : Nat) :
    (hjBuild rs ht k).reverse = (ht k).reverse ++ rs.filter (fun r => r.key == some k) := by
  induction rs generalizing ht with
  | nil => simp [hjBuild]
  | cons r rest ih =>
    cases hk : r.key with
    | none => simp only [hjBuild, hk, List.filter_cons]; exact ih ht
    | some rk =>
      simp only [hjBuild, hk, List.filter_cons]; rw [ih (hjPut ht rk r)]; by_cases heq : rk = k
      . subst heq; simp [hjPut, List.reverse_cons, List.append_assoc]
      · have hne1 : (k == rk) = false := by simp [beq_eq_false_iff_ne]; omega
        have hne2 : (some rk == some k) = false := by simp [beq_eq_false_iff_ne, heq]
        simp [hjPut, hne1, hne2]

/-- Probe phase for INNER join matching `hj-probe`: looks up `l.key` in `ht` and reverses the bucket. -/
def hjProbeInner (ls : List AqlRow) (ht : HjBucketMap) : List (AqlRow × AqlRow) :=
  ls.flatMap fun l =>
    match l.key with
    | none => []
    | some k => (ht k).reverse.map fun r => (l, r)

/-- Hash INNER join (`hjBuild` + `hjProbeInner`) matching `aql-hash-join AqlInner`. -/
def hashInnerJoin (ls rs : List AqlRow) : List (AqlRow × AqlRow) :=
  hjProbeInner ls (hjBuild rs hjEmpty)

/-- Nested-loop LEFT outer join reference semantics (NULL-padded via `none`). -/
def nlLeftJoin (ls rs : List AqlRow) : List (AqlRow × Option AqlRow) :=
  ls.flatMap fun l =>
    match l.key with
    | none => [(l, none)]
    | some k =>
      let matches_ := rs.filter fun r => r.key == some k
      if matches_.isEmpty then [(l, none)] else matches_.map fun r => (l, some r)

/-- Probe phase for LEFT outer join matching `hj-probe`: reverses matched bucket or pads with `none`. -/
def hjProbeLeft (ls : List AqlRow) (ht : HjBucketMap) : List (AqlRow × Option AqlRow) :=
  ls.flatMap fun l =>
    match l.key with
    | none => [(l, none)]
    | some k =>
      let matches_ := (ht k).reverse
      if matches_.isEmpty then [(l, none)] else matches_.map fun r => (l, some r)

/-- Hash LEFT outer join (`hjBuild` + `hjProbeLeft`) matching `aql-hash-join AqlLeft`. -/
def hashLeftJoin (ls rs : List AqlRow) : List (AqlRow × Option AqlRow) :=
  hjProbeLeft ls (hjBuild rs hjEmpty)

/-- Keyed row with a non-NULL integer key (used for sort-merge join). -/
structure KeyedRow where
  k : Nat
  v : Nat
  deriving DecidableEq, Repr

/-- Sortedness predicate on `List KeyedRow` by ascending key `k`. -/
def SortedKeyed : List KeyedRow → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a.k ≤ b.k ∧ SortedKeyed (b :: rest)

private theorem sortedKeyed_all_ge {x : KeyedRow} {xs : List KeyedRow}
    (hs : SortedKeyed (x :: xs)) : ∀ y ∈ xs, x.k ≤ y.k := by
  induction xs generalizing x with
  | nil => intro y hy; cases hy
  | cons z zs ih =>
    intro y hy; cases hs; rename_i hxz hzs; rcases List.mem_cons.mp hy with rfl | hy'
    · exact hxz
    · exact Nat.le_trans hxz (ih hzs y hy')

private theorem sortedKeyed_tail {x : KeyedRow} {xs : List KeyedRow} (hs : SortedKeyed (x :: xs)) : SortedKeyed xs := by
  cases xs with | nil => trivial | cons z zs => exact hs.2

private theorem sortedKeyed_dropWhile {xs : List KeyedRow} (hs : SortedKeyed xs) (p : KeyedRow → Bool) :
    SortedKeyed (xs.dropWhile p) := by
  induction xs with
  | nil => trivial
  | cons x rest ih =>
    simp only [List.dropWhile]; split
    · exact ih (sortedKeyed_tail hs)
    · exact hs

/-- Sort-merge INNER join on sorted `KeyedRow` lists (advances past smaller keys, emits cross-product
    of equal-key runs, matching `aql-sort-merge-join`). -/
def mergeInnerJoin : List KeyedRow → List KeyedRow → List (KeyedRow × KeyedRow)
  | [], _ => []
  | _, [] => []
  | l :: ls, r :: rs =>
    if l.k < r.k then
      mergeInnerJoin ls (r :: rs)
    else if r.k < l.k then
      mergeInnerJoin (l :: ls) rs
    else
      let rRun := (r :: rs).takeWhile (fun x => x.k == l.k)
      (rRun.map fun x => (l, x)) ++ mergeInnerJoin ls (r :: rs)
termination_by a b => a.length + b.length

/-- Nested-loop INNER join on `KeyedRow` lists. -/
def nlKeyedInnerJoin (ls rs : List KeyedRow) : List (KeyedRow × KeyedRow) :=
  ls.flatMap fun l => (rs.filter fun r => r.k == l.k).map fun r => (l, r)

private theorem filter_eq_empty_of_lt {k : Nat} {rs : List KeyedRow}
    (hs : SortedKeyed rs) (hlt : ∀ r ∈ rs, k < r.k) :
    rs.filter (fun r => r.k == k) = [] := by
  induction rs with
  | nil => rfl
  | cons r rest ih =>
    have hr : k < r.k := hlt r (by simp); have hne : (r.k == k) = false := by simp [beq_eq_false_iff_ne]; omega
    simp only [List.filter, hne]; exact ih (sortedKeyed_tail hs) (fun x hx => hlt x (by simp [hx]))

private theorem takeWhile_eq_filter_of_sorted {k : Nat} {rs : List KeyedRow}
    (hs : SortedKeyed rs) (hge : ∀ r ∈ rs, k ≤ r.k) :
    rs.takeWhile (fun r => r.k == k) = rs.filter (fun r => r.k == k) := by
  induction rs with
  | nil => rfl
  | cons r rest ih =>
    by_cases heq : r.k = k
    · have hbeq : (r.k == k) = true := by simp [heq]
      simp only [List.takeWhile, List.filter, hbeq]
      exact congrArg (r :: ·) (ih (sortedKeyed_tail hs) (fun x hx => hge x (by simp [hx])))
    · have hbeq : (r.k == k) = false := by simp [heq]
      have hgt : k < r.k := by
        have := hge r (by simp); omega
      have hall : ∀ x ∈ rest, k < x.k := fun x hx =>
        Nat.lt_of_lt_of_le hgt (sortedKeyed_all_ge hs x hx)
      simp only [List.takeWhile, List.filter, hbeq]; exact (filter_eq_empty_of_lt (sortedKeyed_tail hs) hall).symm

/-- Columnar `aql-sum-ge` pushdown over an integer column segment. -/
def colSumGe (xs : List Nat) (thresh : Nat) : Nat × Nat :=
  xs.foldl (fun acc x => if thresh ≤ x then (acc.1 + x, acc.2 + 1) else acc) (0, 0)

/-- Abstract `AqlAgg` partial aggregate over non-NULL `Nat` values (COUNT, SUM, MIN, MAX). -/
structure AqlAggState where
  count : Nat
  sum : Nat
  minVal : Option Nat
  maxVal : Option Nat
  deriving DecidableEq, Repr

/-- Empty partial aggregate (`aql-agg-empty`). -/
def aqlAggEmpty : AqlAggState := ⟨0, 0, none, none⟩

/-- Optional minimum combiner. -/
def optMin : Option Nat → Option Nat → Option Nat
  | none, b => b
  | a, none => a
  | some x, some y => some (Nat.min x y)

/-- Optional maximum combiner. -/
def optMax : Option Nat → Option Nat → Option Nat
  | none, b => b
  | a, none => a
  | some x, some y => some (Nat.max x y)

/-- Merge two partial aggregates (`aql-agg-merge`). -/
def aqlAggMerge (a b : AqlAggState) : AqlAggState :=
  ⟨a.count + b.count, a.sum + b.sum, optMin a.minVal b.minVal, optMax a.maxVal b.maxVal⟩

/-- Single-element partial aggregate. -/
def aqlAggSingle (x : Nat) : AqlAggState :=
  ⟨1, x, some x, some x⟩

/-- Aggregate over a list of values. -/
def aqlAggOf : List Nat → AqlAggState
  | [] => aqlAggEmpty
  | x :: xs => aqlAggMerge (aqlAggSingle x) (aqlAggOf xs)

/-- Abstract Materialized View state (`AqlMatView`). -/
structure MatView (Snap RowTy PlanTy : Type) where
  plan : PlanTy
  rows : List RowTy
  snapTx : Nat
  refreshes : Nat

/-- Refresh a materialized view against `snap` at transaction id `txId`. -/
def matViewRefresh {Snap RowTy PlanTy : Type} (eval : PlanTy → Snap → List RowTy)
    (mv : MatView Snap RowTy PlanTy) (snap : Snap) (txId : Nat) : MatView Snap RowTy PlanTy :=
  ⟨mv.plan, eval mv.plan snap, txId, mv.refreshes + 1⟩

/-- Staleness check (`aql-matview-stale-p`). -/
def matViewStale {Snap RowTy PlanTy : Type} (mv : MatView Snap RowTy PlanTy) (curTx : Nat) : Bool :=
  mv.snapTx != curTx

/-- Apply `k` consecutive refreshes of a materialized view against `(snap, txId)`. -/
def matViewRefreshN {Snap RowTy PlanTy : Type} (eval : PlanTy → Snap → List RowTy)
    (mv : MatView Snap RowTy PlanTy) (snap : Snap) (txId : Nat) : Nat → MatView Snap RowTy PlanTy
  | 0 => mv
  | k + 1 => matViewRefresh eval (matViewRefreshN eval mv snap txId k) snap txId

/-- 21.1 Hash INNER join (`hjBuild` + `hjProbeInner`) equals Nested-Loop INNER join,
    proved by structural induction over the build bucket map and left relation. -/
theorem aql_hash_inner_eq_nl (ls rs : List AqlRow) :
    hashInnerJoin ls rs = nlInnerJoin ls rs := by
  unfold hashInnerJoin hjProbeInner nlInnerJoin
  induction ls with
  | nil => rfl
  | cons l rest ih =>
    simp only [List.flatMap_cons, ih]
    cases hk : l.key with
    | none => rfl
    | some k =>
      have hlu : (hjBuild rs hjEmpty k).reverse = rs.filter (fun r => r.key == some k) := by
        simpa [hjEmpty] using hjBuild_lookup rs hjEmpty k
      simp [hlu]

/-- 21.2 Hash LEFT outer join (`hjBuild` + `hjProbeLeft`) equals Nested-Loop LEFT outer join,
    proved by structural induction over the build bucket map and left relation. -/
theorem aql_hash_left_eq_nl (ls rs : List AqlRow) :
    hashLeftJoin ls rs = nlLeftJoin ls rs := by
  unfold hashLeftJoin hjProbeLeft nlLeftJoin
  induction ls with
  | nil => rfl
  | cons l rest ih =>
    simp only [List.flatMap_cons, ih]
    cases hk : l.key with
    | none => rfl
    | some k =>
      have hlu : (hjBuild rs hjEmpty k).reverse = rs.filter (fun r => r.key == some k) := by
        simpa [hjEmpty] using hjBuild_lookup rs hjEmpty k
      simp [hlu]

/-- 21.3 INNER join excludes rows with NULL/NaN (`none`) join keys. -/
theorem aql_inner_excludes_null_key (v : Nat) (rs : List AqlRow) :
    hashInnerJoin [⟨none, v⟩] rs = [] := by
  simp [hashInnerJoin, hjProbeInner]

/-- 21.4 LEFT outer join preserves rows with NULL/NaN (`none`) join keys with `none` right padding. -/
theorem aql_left_preserves_null_key (v : Nat) (rs : List AqlRow) :
    hashLeftJoin [⟨none, v⟩] rs = [(⟨none, v⟩, none)] := by
  simp [hashLeftJoin, hjProbeLeft]

/-- 21.5 Sort-Merge INNER join equals Nested-Loop INNER join on arbitrary sorted inputs. -/
theorem aql_merge_inner_eq_nl (ls rs : List KeyedRow)
    (hls : SortedKeyed ls) (hrs : SortedKeyed rs) :
    mergeInnerJoin ls rs = nlKeyedInnerJoin ls rs := by
  match ls, rs with
  | [], _ => simp [mergeInnerJoin, nlKeyedInnerJoin]
  | l :: ls', [] => simp [mergeInnerJoin, nlKeyedInnerJoin]
  | l :: ls', r :: rs' =>
    unfold mergeInnerJoin; split
    · rename_i hlt
      have hall : ∀ x ∈ (r :: rs'), l.k < x.k := by
        intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
        · exact hlt
        · exact Nat.lt_of_lt_of_le hlt (sortedKeyed_all_ge hrs x hx')
      have hempty := filter_eq_empty_of_lt hrs hall
      simp only [nlKeyedInnerJoin, List.flatMap_cons, hempty, List.map_nil, List.nil_append]
      exact aql_merge_inner_eq_nl ls' (r :: rs') (sortedKeyed_tail hls) hrs
    · split
      · rename_i _ hgt
        have hdrop : ∀ x ∈ (l :: ls'), (r.k == x.k) = false := by
          intro x hx
          have hge : l.k ≤ x.k := by
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact Nat.le_refl _
            · exact sortedKeyed_all_ge hls x hx'
          simp [beq_eq_false_iff_ne]; omega
        have hstep : nlKeyedInnerJoin (l :: ls') (r :: rs') = nlKeyedInnerJoin (l :: ls') rs' := by
          have go : ∀ (xs : List KeyedRow), (∀ x ∈ xs, (r.k == x.k) = false) →
              nlKeyedInnerJoin xs (r :: rs') = nlKeyedInnerJoin xs rs' := by
            intro xs hxs
            induction xs with
            | nil => rfl
            | cons x rest ihx =>
              have hx := hxs x (by simp); have hrest := ihx (fun y hy => hxs y (by simp [hy]))
              unfold nlKeyedInnerJoin at hrest ⊢
              simp only [List.flatMap_cons]
              rw [List.filter_cons, hx]; simp only [Bool.false_eq_true, reduceIte, hrest]
          exact go (l :: ls') hdrop
        rw [hstep]; exact aql_merge_inner_eq_nl (l :: ls') rs' hls (sortedKeyed_tail hrs)
      . rename_i h1 h2; have heq : l.k = r.k := by omega
        have hge : ∀ x ∈ (r :: rs'), l.k ≤ x.k := by
          intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
          · omega
          · have := sortedKeyed_all_ge hrs x hx'; omega
        have htw := takeWhile_eq_filter_of_sorted hrs hge; simp only [nlKeyedInnerJoin, List.flatMap_cons, htw]
        exact congrArg _ (aql_merge_inner_eq_nl ls' (r :: rs') (sortedKeyed_tail hls) hrs)
termination_by ls.length + rs.length

/-- 21.6 Filter conjunction law: chaining two filters equals one conjunctive filter. -/
theorem aql_filter_conj {α : Type} (p q : α → Bool) (xs : List α) :
    (xs.filter q).filter p = xs.filter (fun x => p x && q x) := by
  induction xs with
  | nil => rfl
  | cons x rest ih => cases hq : q x <;> cases hp : p x <;> simp [List.filter, hq, hp, ih]

/-- 21.7 Filter-Map / Projection commutativity: filtering before projection equals projecting then filtering. -/
theorem aql_filter_map_commute {α β : Type} (f : α → β) (p : β → Bool) (xs : List α) :
    (xs.filter (fun x => p (f x))).map f = (xs.map f).filter p := by
  induction xs with | nil => rfl | cons x rest ih => cases hp : p (f x) <;> simp [List.filter, List.map, hp, ih]

private theorem colSumGe_foldl_acc (xs : List Nat) (thresh s c : Nat) :
    xs.foldl (fun acc x => if thresh ≤ x then (acc.1 + x, acc.2 + 1) else acc) (s, c) =
    ((xs.filter (fun x => decide (thresh ≤ x))).foldl (· + ·) s,
     c + (xs.filter (fun x => decide (thresh ≤ x))).length) := by
  induction xs generalizing s c with
  | nil => simp
  | cons x rest ih =>
    by_cases h : thresh ≤ x
    . simp only [List.foldl_cons, List.filter_cons, h, decide_true, reduceIte, List.length_cons]
      rw [ih (s + x) (c + 1)]; exact Prod.ext rfl (by omega)
    . simp only [List.foldl_cons, List.filter_cons, h, decide_false, reduceIte]; exact ih s c

/-- 21.8 Columnar `colSumGe` pushdown equals exact `List.foldl` sum and count of filtered rows. -/
theorem aql_col_sum_ge_eq_foldl (xs : List Nat) (thresh : Nat) :
    colSumGe xs thresh =
      ((xs.filter (fun x => decide (thresh ≤ x))).foldl (· + ·) 0,
       (xs.filter (fun x => decide (thresh ≤ x))).length) := by
  simpa [colSumGe] using colSumGe_foldl_acc xs thresh 0 0

private theorem optMin_assoc (a b c : Option Nat) : optMin (optMin a b) c = optMin a (optMin b c) := by
  cases a <;> cases b <;> cases c <;> simp [optMin, Nat.min_assoc]

private theorem optMax_assoc (a b c : Option Nat) : optMax (optMax a b) c = optMax a (optMax b c) := by
  cases a <;> cases b <;> cases c <;> simp [optMax, Nat.max_assoc]

private theorem optMin_comm (a b : Option Nat) : optMin a b = optMin b a := by
  cases a <;> cases b <;> simp [optMin, Nat.min_comm]

private theorem optMax_comm (a b : Option Nat) : optMax a b = optMax b a := by
  cases a <;> cases b <;> simp [optMax, Nat.max_comm]

/-- 21.9 `AqlAgg` partition merge is associative (COUNT, SUM, MIN, MAX across arbitrary shard trees). -/
theorem aql_agg_merge_assoc (a b c : AqlAggState) :
    aqlAggMerge (aqlAggMerge a b) c = aqlAggMerge a (aqlAggMerge b c) := by
  cases a; cases b; cases c; simp [aqlAggMerge, Nat.add_assoc, optMin_assoc, optMax_assoc]

/-- 21.10 `AqlAgg` partition merge is commutative across shards. -/
theorem aql_agg_merge_comm (a b : AqlAggState) :
    aqlAggMerge a b = aqlAggMerge b a := by
  cases a; cases b; simp [aqlAggMerge, Nat.add_comm, optMin_comm, optMax_comm]

/-- 21.11 `AqlAgg` is a monoid homomorphism over list concatenation (distributed shard pushdown). -/
theorem aql_agg_merge_homomorphism (xs ys : List Nat) :
    aqlAggOf (xs ++ ys) = aqlAggMerge (aqlAggOf xs) (aqlAggOf ys) := by
  induction xs with
  | nil => cases h : aqlAggOf ys; simp [aqlAggOf, aqlAggEmpty, aqlAggMerge, optMin, optMax]; exact h
  | cons x rest ih => simp [aqlAggOf, ih, aql_agg_merge_assoc]

/-- 21.12 Materialized View stale-version detection & repeated-refresh idempotence:
    any snapshot advance `txId ≠ mv.snapTx` marks `mv` stale; after `k + 1` refreshes on
    `(snap, txId)`, rows equal `eval mv.plan snap`, staleness is cleared, refresh count advances
    by `k + 1`, and further refreshes are idempotent on `(plan, rows, snapTx)`. -/
theorem aql_matview_stale_and_refresh_idempotent {Snap RowTy PlanTy : Type}
    (eval : PlanTy → Snap → List RowTy) (mv : MatView Snap RowTy PlanTy)
    (snap : Snap) (txId : Nat) (k : Nat) :
    (txId ≠ mv.snapTx → matViewStale mv txId = true) ∧
    (matViewRefreshN eval mv snap txId (k + 1)).plan = mv.plan ∧
    (matViewRefreshN eval mv snap txId (k + 1)).rows = eval mv.plan snap ∧
    matViewStale (matViewRefreshN eval mv snap txId (k + 1)) txId = false ∧
    (matViewRefreshN eval mv snap txId (k + 1)).refreshes = mv.refreshes + (k + 1) := by
  have hplan : ∀ n, (matViewRefreshN eval mv snap txId n).plan = mv.plan := by
    intro n; induction n with | zero => rfl | succ m ih => simp [matViewRefreshN, matViewRefresh, ih]
  have href : ∀ n, (matViewRefreshN eval mv snap txId n).refreshes = mv.refreshes + n := by
    intro n
    induction n with | zero => simp [matViewRefreshN] | succ m ih => simp [matViewRefreshN, matViewRefresh, ih]; omega
  refine ⟨?_, hplan (k + 1), ?_, ?_, href (k + 1)⟩
  . intro hne; unfold matViewStale; simp [bne_iff_ne, Ne.symm hne]
  · simp [matViewRefreshN, matViewRefresh, hplan k]
  · simp [matViewRefreshN, matViewRefresh, matViewStale]

/-! ## 22. ADBW v1 Group-Commit WAL Framing, Torn-Tail Prefix Recovery & Atomic Transfer Conservation (`wal.aln`) -/

/-- ADBW v1 file-header magic `"ADBW"` (`0x41444257`) and frame magic `"ADBF"` (`0x41444246`). -/
def ADBW_MAGIC : Nat := 0x41444257
def ADBF_MAGIC : Nat := 0x41444246

/-- 36-byte ADBW v1 WAL file header (`"ADBW"`, version 1, epoch, header CRC32C validity). -/
structure AdbwHeader where
  magic : Nat
  version : Nat
  epoch : Nat
  hdrCrcOk : Bool
  deriving DecidableEq, Repr

/-- Validate an ADBW v1 file header matching `wal-header-decode` in `lib/db/wal.aln`. -/
def adbwHeaderValid (h : AdbwHeader) (expEpoch : Nat) : Bool :=
  h.magic == ADBW_MAGIC && h.version == 1 && h.epoch == expEpoch && h.hdrCrcOk

/-- One ADBF-framed record in an ADBW v1 WAL segment: frame magic (`"ADBF"`), transaction id,
    payload transaction batch (single txn or concatenated group-commit batch), and two-stage
    header + payload CRC32C validity predicates matching `lib/db/wal.aln`. -/
structure AdbwFrame (Txn : Type) where
  magic : Nat
  txId : Nat
  payload : List Txn
  hdrCrcOk : Bool
  payCrcOk : Bool

/-- Two-stage ADBF frame integrity predicate (magic + header CRC32C + payload CRC32C). -/
def adbwFrameValid {Txn : Type} (f : AdbwFrame Txn) : Bool :=
  f.magic == ADBF_MAGIC && f.hdrCrcOk && f.payCrcOk

/-- Helper to construct a valid ADBF frame for transaction id `txId` and payload `txns`. -/
def mkValidAdbwFrame {Txn : Type} (txId : Nat) (txns : List Txn) : AdbwFrame Txn :=
  ⟨ADBF_MAGIC, txId, txns, true, true⟩

/-- Apply a list of transactions sequentially to a state. -/
def applyTxnBatch {St Txn : Type} (step : St → Txn → St) (st : St) (txns : List Txn) : St :=
  txns.foldl step st

/-- Replay a sequence of ADBF frames, stopping cleanly at the first torn or CRC-corrupt frame. -/
def replayAdbwFrames {St Txn : Type} (step : St → Txn → St) (st : St) : List (AdbwFrame Txn) → St
  | [] => st
  | f :: fs =>
    if adbwFrameValid f then replayAdbwFrames step (applyTxnBatch step st f.payload) fs
    else st

/-- Replay a complete ADBW v1 WAL segment (36-byte header + ADBF frame list), failing closed
    (`none`) on any bad file header magic, version, epoch, or header CRC32C. -/
def replayAdbwLog {St Txn : Type} (step : St → Txn → St) (st : St)
    (hdr : AdbwHeader) (expEpoch : Nat) (frames : List (AdbwFrame Txn)) : Option St :=
  if adbwHeaderValid hdr expEpoch then some (replayAdbwFrames step st frames) else none

/-- Atomic balance transfer (`fromAcct` -> `toAcct`, `amount`). -/
structure BankTransfer where
  fromAcct : Nat
  toAcct : Nat
  amount : Nat
  deriving DecidableEq, Repr

/-- Apply one checked transfer on a finite account vector (`List Nat`). -/
def applyBankTransfer (bal : List Nat) (tx : BankTransfer) : List Nat :=
  if h1 : tx.fromAcct < bal.length then
    if h2 : tx.toAcct < bal.length then
      if tx.fromAcct == tx.toAcct then bal
      else if tx.amount ≤ bal[tx.fromAcct] then
        let bal1 := bal.set tx.fromAcct (bal[tx.fromAcct] - tx.amount)
        bal1.set tx.toAcct (bal1[tx.toAcct]'(by simp [bal1]; exact h2) + tx.amount)
      else bal
    else bal
  else bal

/-- Sum of all account balances. -/
def totalBalance (bal : List Nat) : Nat :=
  bal.foldl (· + ·) 0

private theorem foldl_add_init (xs : List Nat) (acc : Nat) :
    xs.foldl (· + ·) acc = acc + xs.foldl (· + ·) 0 := by
  induction xs generalizing acc with
  | nil => simp
  | cons x rest ih => simp only [List.foldl_cons]; rw [ih (acc + x), ih (0 + x)]; omega

private theorem totalBalance_set (xs : List Nat) (i v : Nat) (hi : i < xs.length) :
    totalBalance (xs.set i v) + xs[i] = totalBalance xs + v := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x rest ih =>
    cases i with
    | zero =>
      simp only [List.set, totalBalance, List.foldl_cons, List.getElem_cons_zero]
      rw [foldl_add_init rest (0 + v), foldl_add_init rest (0 + x)]; omega
    | succ j =>
      have hj : j < rest.length := by simp at hi; omega
      simp only [List.set, totalBalance, List.foldl_cons, List.getElem_cons_succ]
      rw [foldl_add_init (rest.set j v) (0 + x), foldl_add_init rest (0 + x)]; have hsub := ih j hj
      unfold totalBalance at hsub; omega

/-- 22.1 ADBW v1 file-header validation fails closed on bad magic, wrong version, wrong epoch,
    or corrupted header CRC32C. -/
theorem adbw_header_fail_closed {St Txn : Type} (step : St → Txn → St) (st : St)
    (hdr : AdbwHeader) (expEpoch : Nat) (frames : List (AdbwFrame Txn))
    (hbad : hdr.magic ≠ ADBW_MAGIC ∨ hdr.version ≠ 1 ∨ hdr.epoch ≠ expEpoch ∨ hdr.hdrCrcOk = false) :
    replayAdbwLog step st hdr expEpoch frames = none := by
  unfold replayAdbwLog adbwHeaderValid; rcases hbad with hm | hv | he | hc
  · simp [beq_iff_eq, hm]
  · simp [beq_iff_eq, hv]
  · simp [beq_iff_eq, he]
  · simp [hc]

/-- 22.2 Group-commit batch serializability: committing a batch `[t1, ..., tk]` in one valid
    ADBF frame yields the exact same state as concatenating individual single-txn ADBF frames. -/
theorem gc_batch_apply_eq_sequential {St Txn : Type} (step : St → Txn → St)
    (st : St) (txId : Nat) (batch : List Txn) :
    replayAdbwFrames step st [mkValidAdbwFrame txId batch] =
    replayAdbwFrames step st (batch.map fun t => mkValidAdbwFrame txId [t]) := by
  induction batch generalizing st with
  | nil => simp [replayAdbwFrames, mkValidAdbwFrame, adbwFrameValid, applyTxnBatch]
  | cons t rest ih =>
    simp only [replayAdbwFrames, mkValidAdbwFrame, adbwFrameValid, applyTxnBatch,
      beq_self_eq_true, Bool.and_self, ↓reduceIte, List.foldl_cons, List.map_cons] at ih ⊢
    exact ih (step st t)

/-- 22.3 Group-commit all-or-nothing durability: a valid ADBF frame commits all transactions in
    its payload, whereas a frame with bad magic or failed header/payload CRC exposes zero partial
    transactions. -/
theorem gc_batch_durability_all_or_nothing {St Txn : Type} (step : St → Txn → St)
    (st : St) (txId : Nat) (batch : List Txn) (f : AdbwFrame Txn)
    (hbad : f.magic ≠ ADBF_MAGIC ∨ f.hdrCrcOk = false ∨ f.payCrcOk = false) :
    replayAdbwFrames step st [mkValidAdbwFrame txId batch] = applyTxnBatch step st batch ∧
    replayAdbwFrames step st [f] = st := by
  constructor
  · simp [replayAdbwFrames, mkValidAdbwFrame, adbwFrameValid]
  . unfold replayAdbwFrames adbwFrameValid; rcases hbad with hm | hh | hp
    · simp [beq_iff_eq, hm]
    · simp [hh]
    · simp [hp]

/-- 22.4 Torn-tail crash recovery (models salvage-mode prefix recovery): a torn/corrupt ADBF frame
    followed by arbitrary trailing bytes recovers the exact committed prefix with zero
    partial-transaction visibility. -/
theorem gc_torn_tail_recovers_valid_prefix {St Txn : Type} (step : St → Txn → St)
    (st : St) (good trailing : List (AdbwFrame Txn)) (torn : AdbwFrame Txn)
    (hgood : ∀ f ∈ good, adbwFrameValid f = true) (htorn : adbwFrameValid torn = false) :
    replayAdbwFrames step st (good ++ torn :: trailing) = replayAdbwFrames step st good := by
  induction good generalizing st with
  | nil => simp [replayAdbwFrames, htorn]
  | cons f rest ih =>
    have hf : adbwFrameValid f = true := hgood f (by simp)
    simp only [List.cons_append, replayAdbwFrames, hf, ↓reduceIte]
    exact ih (applyTxnBatch step st f.payload) (fun g hg => hgood g (by simp [hg]))

/-- 22.5 Empty group-commit ADBF frame is an exact state identity. -/
theorem gc_empty_batch_identity {St Txn : Type} (step : St → Txn → St) (st : St) (txId : Nat) :
    replayAdbwFrames step st [mkValidAdbwFrame txId []] = st := by
  simp [replayAdbwFrames, mkValidAdbwFrame, adbwFrameValid, applyTxnBatch]

/-- 22.6 Replay append homomorphism over valid ADBW v1 frame sequences. -/
theorem gc_append_homomorphism {St Txn : Type} (step : St → Txn → St)
    (st : St) (f1 f2 : List (AdbwFrame Txn)) (h1 : ∀ f ∈ f1, adbwFrameValid f = true) :
    replayAdbwFrames step st (f1 ++ f2) = replayAdbwFrames step (replayAdbwFrames step st f1) f2 := by
  induction f1 generalizing st with
  | nil => rfl
  | cons f rest ih =>
    have hf : adbwFrameValid f = true := h1 f (by simp); simp only [List.cons_append, replayAdbwFrames, hf, reduceIte]
    exact ih (applyTxnBatch step st f.payload) (fun g hg => h1 g (by simp [hg]))

/-- 22.7 Single atomic balance transfer strictly conserves total balance. -/
theorem gc_transfer_conserves_balance (bal : List Nat) (tx : BankTransfer) :
    totalBalance (applyBankTransfer bal tx) = totalBalance bal := by
  unfold applyBankTransfer; split
  . rename_i h1; split
    . rename_i h2; split
      · rfl
      . rename_i hne; split
        · rename_i hle
          have hne' : tx.fromAcct ≠ tx.toAcct := by simpa using hne
          have h2' : tx.toAcct < (bal.set tx.fromAcct (bal[tx.fromAcct] - tx.amount)).length := by simp; exact h2
          have hget : (bal.set tx.fromAcct (bal[tx.fromAcct] - tx.amount))[tx.toAcct]'h2' = bal[tx.toAcct]'h2 := by
            simp [List.getElem_set_ne hne']
          have hset1 := totalBalance_set bal tx.fromAcct (bal[tx.fromAcct] - tx.amount) h1
          have hset2 := totalBalance_set (bal.set tx.fromAcct (bal[tx.fromAcct] - tx.amount))
            tx.toAcct ((bal.set tx.fromAcct (bal[tx.fromAcct] - tx.amount))[tx.toAcct]'h2' + tx.amount) h2'
          dsimp only; omega
        · rfl
    · rfl
  · rfl

/-- 22.8 Arbitrary group-commit batch of balance transfers strictly conserves total balance. -/
theorem gc_transfer_batch_conserves_balance (bal : List Nat) (batch : List BankTransfer) :
    totalBalance (applyTxnBatch applyBankTransfer bal batch) = totalBalance bal := by
  induction batch generalizing bal with
  | nil => rfl
  | cons tx rest ih =>
    simp only [applyTxnBatch, List.foldl_cons]; have h1 := ih (applyBankTransfer bal tx)
    simp only [applyTxnBatch] at h1; rw [h1, gc_transfer_conserves_balance]

/-- 22.9 ADBW v1 group-commit WAL replay of balance transfers conserves total balance even
    under arbitrary torn or CRC-corrupted frames. -/
theorem gc_transfer_wal_crash_conserves_balance (bal : List Nat)
    (frames : List (AdbwFrame BankTransfer)) :
    totalBalance (replayAdbwFrames applyBankTransfer bal frames) = totalBalance bal := by
  induction frames generalizing bal with
  | nil => rfl
  | cons f rest ih =>
    simp only [replayAdbwFrames]; split
    · rw [ih (applyTxnBatch applyBankTransfer bal f.payload), gc_transfer_batch_conserves_balance]
    · rfl

/-! ## 23. 4 KiB Fixed-Slot APG1 Leaf & Variable-Schema Heap+Index Invariants (`pager.aln`) -/

/-- Exact APG1 4 KiB page geometry constants matching `lib/db/pager.aln`. -/
def APG1_PAGE_BYTES : Nat := 4096
def APG1_HDR_BYTES : Nat := 64
def APG1_SLOT_BYTES : Nat := 16
def APG1_MAX_SLOTS : Nat := 252

/-- Strictly ascending key order on packed APG1 `(key, val)` leaf entries. -/
def Apg1Sorted : List (Nat × Nat) → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a.1 < b.1 ∧ Apg1Sorted (b :: rest)

/-- 4 KiB APG1 fixed-slot leaf page matching `lib/db/pager.aln`:
    64-byte header (`w0..w7`) + 252 fixed 16-byte `(key, val)` slots with live entries
    occupying contiguous slots `[firstSlot, firstSlot + entries.length)`. -/
structure Apg1LeafPage where
  firstSlot : Nat
  entries : List (Nat × Nat)
  deriving DecidableEq, Repr

/-- `w4` free-start byte offset (`64 + (firstSlot + n) * 16`, first byte past live entries),
    matching `pager_wb.aln`'s `layout-word` and `pager.aln`'s `set-count`. -/
def apg1FreeStart (p : Apg1LeafPage) : Nat :=
  APG1_HDR_BYTES + (p.firstSlot + p.entries.length) * APG1_SLOT_BYTES

/-- `w4` free-end byte offset (`4096`), matching `pager_wb.aln`'s `layout-word`. -/
def apg1FreeEnd (_p : Apg1LeafPage) : Nat :=
  APG1_PAGE_BYTES

/-- Exact `w4` header word for `(n, start)` matching `layout-word` in `lib/db/pager_wb.aln`:
    `(64 + (start + n) * 16) + 4096 * 2^16 + start * 2^32`. -/
def apg1LayoutWord (n start : Nat) : Nat :=
  (APG1_HDR_BYTES + (start + n) * APG1_SLOT_BYTES) + APG1_PAGE_BYTES * 65536 + start * 4294967296

/-- Exact `w4` header word packing for a leaf page: `freeStart + freeEnd * 2^16 + firstSlot * 2^32`. -/
def apg1PackW4 (p : Apg1LeafPage) : Nat :=
  apg1FreeStart p + apg1FreeEnd p * 65536 + p.firstSlot * 4294967296

/-- Exact `layout-ok-p` predicate from `lib/db/pager_wb.aln` on raw decoded `(n, w4)` words. -/
def apg1LayoutOk (n w4 : Nat) : Bool :=
  let start := (w4 / 4294967296) % 65536
  decide (n ≤ APG1_MAX_SLOTS ∧ w4 < 1099511627776 ∧ start + n ≤ APG1_MAX_SLOTS ∧
    w4 = apg1LayoutWord n start)

/-- Unpack `freeStart`, `freeEnd`, and `firstSlot` from `w4`. -/
def apg1UnpackFreeStart (w4 : Nat) : Nat := w4 % 65536
def apg1UnpackFreeEnd (w4 : Nat) : Nat := (w4 / 65536) % 65536
def apg1UnpackFirstSlot (w4 : Nat) : Nat := w4 / 4294967296

/-- APG1 leaf well-formedness: slot window `[firstSlot, firstSlot + n)` fits inside 252 slots
    and all live entries are strictly sorted by key. -/
def Apg1LeafWf (p : Apg1LeafPage) : Prop :=
  p.firstSlot + p.entries.length ≤ APG1_MAX_SLOTS ∧ Apg1Sorted p.entries

private theorem apg1Sorted_all_gt {x : Nat × Nat} {xs : List (Nat × Nat)}
    (hs : Apg1Sorted (x :: xs)) : ∀ y ∈ xs, x.1 < y.1 := by
  induction xs generalizing x with
  | nil => intro y hy; cases hy
  | cons z zs ih =>
    intro y hy; cases hs; rename_i hxz hzs; rcases List.mem_cons.mp hy with rfl | hy'
    · exact hxz
    · exact Nat.lt_trans hxz (ih hzs y hy')

private theorem apg1Sorted_tail {x : Nat × Nat} {xs : List (Nat × Nat)}
    (hs : Apg1Sorted (x :: xs)) : Apg1Sorted xs := by
  cases xs with | nil => trivial | cons z zs => exact hs.2

private theorem apg1Sorted_take {xs : List (Nat × Nat)} (hs : Apg1Sorted xs) (n : Nat) :
    Apg1Sorted (xs.take n) := by
  induction xs generalizing n with
  | nil => simp [Apg1Sorted]
  | cons x rest ih =>
    cases n with
    | zero => simp [Apg1Sorted]
    | succ m =>
      simp only [List.take_succ_cons]
      cases rest with
      | nil => simp [Apg1Sorted]
      | cons y ys =>
        cases m with
        | zero => simp [Apg1Sorted]
        | succ m' => simp only [List.take_succ_cons, Apg1Sorted]; exact .intro hs.1 (ih hs.2 (m' + 1))

private theorem apg1Sorted_drop {xs : List (Nat × Nat)} (hs : Apg1Sorted xs) (n : Nat) :
    Apg1Sorted (xs.drop n) := by
  induction xs generalizing n with
  | nil => simp [Apg1Sorted]
  | cons x rest ih => cases n with | zero => exact hs | succ m => exact ih (apg1Sorted_tail hs) m

private theorem apg1Sorted_append {a b : List (Nat × Nat)}
    (ha : Apg1Sorted a) (hb : Apg1Sorted b) (hsep : ∀ x ∈ a, ∀ y ∈ b, x.1 < y.1) :
    Apg1Sorted (a ++ b) := by
  induction a with
  | nil => simpa using hb
  | cons x rest ih =>
    cases rest with
    | nil =>
      cases b with
      | nil => trivial
      | cons y ys => simp only [List.singleton_append, Apg1Sorted]; exact .intro (hsep x (by simp) y (by simp)) hb
    | cons z zs =>
      simp only [List.cons_append, Apg1Sorted]
      exact ⟨ha.1, ih ha.2 (fun u hu y hy => hsep u (by simp [hu]) y hy)⟩

/-- Shift `k` trailing entries from `left` into the front of `right` (re-centering both slot
    windows at `firstSlot = 0`), matching `pager.aln`'s `ltrim` + `bulk` sibling redistribution. -/
def apg1RedistRight (left right : Apg1LeafPage) (k : Nat) : Apg1LeafPage × Apg1LeafPage :=
  let keep := left.entries.length - k
  let moved := left.entries.drop keep
  (⟨0, left.entries.take keep⟩, ⟨0, moved ++ right.entries⟩)

/-- Shift `k` leading entries from `right` into the tail of `left` (re-centering both slot
    windows at `firstSlot = 0`), matching `pager.aln`'s left-neighbor redistribution. -/
def apg1RedistLeft (left right : Apg1LeafPage) (k : Nat) : Apg1LeafPage × Apg1LeafPage :=
  let moved := right.entries.take k
  (⟨0, left.entries ++ moved⟩, ⟨0, right.entries.drop k⟩)

/-- 23.1 Empty 4 KiB APG1 leaf at any `firstSlot ≤ 252` is well-formed. -/
theorem apg1_empty_wf (firstSlot : Nat) (h : firstSlot ≤ APG1_MAX_SLOTS) :
    Apg1LeafWf ⟨firstSlot, []⟩ := by
  simp [Apg1LeafWf, Apg1Sorted, h]

/-- 23.2 APG1 `w4` header word bounds, exact round-trip unpacking, and `layout-ok-p` equivalence
    for every well-formed 4 KiB leaf page (`64 ≤ freeStart ≤ freeEnd = 4096`,
    `freeEnd - freeStart = 4096 - 64 - (firstSlot + n) * 16`, and exact `layout-ok-p` iff). -/
theorem apg1_w4_bounds_and_roundtrip (p : Apg1LeafPage) (hwf : Apg1LeafWf p) :
    APG1_HDR_BYTES ≤ apg1FreeStart p ∧
    apg1FreeStart p ≤ apg1FreeEnd p ∧
    apg1FreeEnd p = APG1_PAGE_BYTES ∧
    apg1FreeEnd p - apg1FreeStart p =
      APG1_PAGE_BYTES - APG1_HDR_BYTES - (p.firstSlot + p.entries.length) * APG1_SLOT_BYTES ∧
    apg1UnpackFreeStart (apg1PackW4 p) = apg1FreeStart p ∧
    apg1UnpackFreeEnd (apg1PackW4 p) = apg1FreeEnd p ∧
    apg1UnpackFirstSlot (apg1PackW4 p) = p.firstSlot ∧
    apg1LayoutOk p.entries.length (apg1PackW4 p) = true ∧
    (∀ n w4, apg1LayoutOk n w4 = true ↔
      ∃ start, start + n ≤ APG1_MAX_SLOTS ∧ w4 = apg1LayoutWord n start) := by
  obtain ⟨hcap, _⟩ := hwf
  have hiff : ∀ n w4, apg1LayoutOk n w4 = true ↔
      ∃ start, start + n ≤ APG1_MAX_SLOTS ∧ w4 = apg1LayoutWord n start := by
    intro n w4; unfold apg1LayoutOk apg1LayoutWord APG1_PAGE_BYTES APG1_HDR_BYTES APG1_SLOT_BYTES APG1_MAX_SLOTS
    simp only [decide_eq_true_eq]; constructor
    · rintro ⟨_, _, hsum, hw4⟩
      exact ⟨(w4 / 4294967296) % 65536, hsum, hw4⟩
    · rintro ⟨start, hsum, rfl⟩
      have hstart : ((64 + (start + n) * 16 + 4096 * 65536 + start * 4294967296) / 4294967296) % 65536 = start := by
        omega
      refine ⟨by omega, by omega, ?_, ?_⟩
      · rw [hstart]; exact hsum
      · rw [hstart]
  have hok : apg1LayoutOk p.entries.length (apg1PackW4 p) = true :=
    (hiff p.entries.length (apg1PackW4 p)).mpr ⟨p.firstSlot, hcap, rfl⟩
  simp only [apg1PackW4, apg1UnpackFreeStart, apg1UnpackFreeEnd, apg1UnpackFirstSlot,
    apg1FreeStart, apg1FreeEnd, APG1_PAGE_BYTES, APG1_HDR_BYTES, APG1_SLOT_BYTES, APG1_MAX_SLOTS] at hcap |-
  have hdiv : (64 + (p.firstSlot + p.entries.length) * 16 + 4096 * 65536 +
      p.firstSlot * 4294967296) / 65536 =
      4096 + p.firstSlot * 65536 := by omega
  refine ⟨by omega, by omega, trivial, by omega, by omega, ?_, by omega, hok, hiff⟩
  rw [hdiv]; omega

/-- 23.3 Right-neighbor redistribution (`apg1RedistRight`) preserves `Apg1LeafWf` on both
    leaves, conserves total entry count and concatenated sequence, and establishes a valid
    sorted parent separator `newSep` (`∀ e ∈ left', e.1 < newSep` and `∀ e ∈ right', newSep ≤ e.1`). -/
theorem apg1_redist_right_preserves_wf_and_count (left right : Apg1LeafPage) (sep k : Nat)
    (hl : Apg1LeafWf left) (hr : Apg1LeafWf right)
    (hsepL : ∀ e ∈ left.entries, e.1 < sep) (hsepR : ∀ e ∈ right.entries, sep ≤ e.1)
    (hk1 : 1 ≤ k) (hk2 : k ≤ left.entries.length)
    (hroom : right.entries.length + k ≤ APG1_MAX_SLOTS) :
    let res := apg1RedistRight left right k
    Apg1LeafWf res.1 ∧ Apg1LeafWf res.2 ∧
    res.1.entries.length + res.2.entries.length = left.entries.length + right.entries.length ∧
    res.1.entries ++ res.2.entries = left.entries ++ right.entries ∧
    ∃ newSep, (∀ e ∈ res.1.entries, e.1 < newSep) ∧ (∀ e ∈ res.2.entries, newSep ≤ e.1) := by
  have hall : Apg1Sorted (left.entries ++ right.entries) :=
    apg1Sorted_append hl.2 hr.2 (fun x hx y hy => Nat.lt_of_lt_of_le (hsepL x hx) (hsepR y hy))
  have hkeep : left.entries.length - k ≤ left.entries.length := Nat.sub_le _ _
  have hcat : left.entries.take (left.entries.length - k) ++
      (left.entries.drop (left.entries.length - k) ++ right.entries) =
      left.entries ++ right.entries := by
    rw [← List.append_assoc, List.take_append_drop]
  have hmoved_len : (left.entries.drop (left.entries.length - k)).length = k := by simp; omega
  have hres1_wf : Apg1LeafWf ⟨0, left.entries.take (left.entries.length - k)⟩ := by
    refine ⟨?_, apg1Sorted_take hl.2 _⟩
    have := hl.1
    simp; omega
  have hres2_sorted : Apg1Sorted (left.entries.drop (left.entries.length - k) ++ right.entries) := by
    have hdrop := apg1Sorted_drop hall (left.entries.length - k); rwa [List.drop_append_of_le_length hkeep] at hdrop
  have hres2_wf : Apg1LeafWf ⟨0, left.entries.drop (left.entries.length - k) ++ right.entries⟩ := by
    refine .intro ?_ hres2_sorted; simp [hmoved_len]; omega
  refine ⟨hres1_wf, hres2_wf, ?_, hcat, ?_⟩
  · simp [apg1RedistRight, hmoved_len]; omega
  · cases hhd : (left.entries.drop (left.entries.length - k) ++ right.entries) with
    | nil => have hlen0 := congrArg List.length hhd; simp [hmoved_len] at hlen0; omega
    | cons m ms =>
      refine ⟨m.1, ?_, ?_⟩
      . intro e he; dsimp only [apg1RedistRight] at he
        have hall' : Apg1Sorted (left.entries.take (left.entries.length - k) ++ m :: ms) := by
          rw [<- hcat, hhd] at hall; exact hall
        have hlt_all : ∀ (a b : List (Nat × Nat)),
            Apg1Sorted (a ++ m :: b) → ∀ u ∈ a, u.1 < m.1 := by
          intro a b hs
          induction a with
          | nil => intro u hu; cases hu
          | cons x xs iha =>
            intro u hu; rcases List.mem_cons.mp hu with rfl | hu'
            · exact apg1Sorted_all_gt hs m (by simp)
            · exact iha (apg1Sorted_tail hs) u hu'
        exact hlt_all _ ms hall' e he
      . intro e he; dsimp only [apg1RedistRight] at he; rw [hhd] at he; rcases List.mem_cons.mp he with rfl | he'
        · exact Nat.le_refl _
        . rw [hhd] at hres2_sorted; exact Nat.le_of_lt (apg1Sorted_all_gt hres2_sorted e he')

/-- 23.4 Left-neighbor redistribution (`apg1RedistLeft`) preserves `Apg1LeafWf` on both leaves,
    conserves total entry count and concatenated sequence, and establishes a valid sorted parent
    separator whenever `right'` remains non-empty. -/
theorem apg1_redist_left_preserves_wf_and_count (left right : Apg1LeafPage) (sep k : Nat)
    (hl : Apg1LeafWf left) (hr : Apg1LeafWf right)
    (hsepL : ∀ e ∈ left.entries, e.1 < sep) (hsepR : ∀ e ∈ right.entries, sep ≤ e.1)
    (hk : k < right.entries.length) (hroom : left.entries.length + k ≤ APG1_MAX_SLOTS) :
    let res := apg1RedistLeft left right k
    Apg1LeafWf res.1 ∧ Apg1LeafWf res.2 ∧
    res.1.entries.length + res.2.entries.length = left.entries.length + right.entries.length ∧
    res.1.entries ++ res.2.entries = left.entries ++ right.entries ∧
    ∃ newSep, (∀ e ∈ res.1.entries, e.1 < newSep) ∧ (∀ e ∈ res.2.entries, newSep ≤ e.1) := by
  have hall : Apg1Sorted (left.entries ++ right.entries) :=
    apg1Sorted_append hl.2 hr.2 (fun x hx y hy => Nat.lt_of_lt_of_le (hsepL x hx) (hsepR y hy))
  have hcat : (left.entries ++ right.entries.take k) ++ right.entries.drop k =
      left.entries ++ right.entries := by
    rw [List.append_assoc, List.take_append_drop]
  have hres1_sorted : Apg1Sorted (left.entries ++ right.entries.take k) := by
    have htk := apg1Sorted_take hall (left.entries.length + k)
    rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at htk; exact htk
  have hres1_wf : Apg1LeafWf ⟨0, left.entries ++ right.entries.take k⟩ := by
    refine .intro ?_ hres1_sorted; simp; omega
  have hres2_wf : Apg1LeafWf ⟨0, right.entries.drop k⟩ := by
    refine ⟨?_, apg1Sorted_drop hr.2 k⟩
    have := hr.1
    simp; omega
  refine ⟨hres1_wf, hres2_wf, ?_, hcat, ?_⟩
  · simp [apg1RedistLeft]; omega
  · cases hhd : right.entries.drop k with
    | nil => have hlen0 := congrArg List.length hhd; simp at hlen0; omega
    | cons m ms =>
      refine ⟨m.1, ?_, ?_⟩
      . intro e he; dsimp only [apg1RedistLeft] at he
        have hall' : Apg1Sorted ((left.entries ++ right.entries.take k) ++ m :: ms) := by
          rw [<- hcat, hhd] at hall; exact hall
        have hlt_all : ∀ (a b : List (Nat × Nat)),
            Apg1Sorted (a ++ m :: b) → ∀ u ∈ a, u.1 < m.1 := by
          intro a b hs
          induction a with
          | nil => intro u hu; cases hu
          | cons x xs iha =>
            intro u hu; rcases List.mem_cons.mp hu with rfl | hu'
            · exact apg1Sorted_all_gt hs m (by simp)
            · exact iha (apg1Sorted_tail hs) u hu'
        exact hlt_all _ ms hall' e he
      . intro e he; dsimp only [apg1RedistLeft] at he; rw [hhd] at he; rcases List.mem_cons.mp he with rfl | he'
        · exact Nat.le_refl _
        . have hs2 := apg1Sorted_drop hr.2 k; rw [hhd] at hs2; exact Nat.le_of_lt (apg1Sorted_all_gt hs2 e he')

/-- Variable-schema heap slotted page state (for variable-length records). -/
structure SlottedPage where
  pageSize : Nat
  hdrSize : Nat
  slotSize : Nat
  slots : List (Option Nat)
  usedPayload : Nat
  deriving DecidableEq, Repr

/-- Total payload bytes currently referenced by live (non-tombstone) slots. -/
def sumLivePayload : List (Option Nat) → Nat
  | [] => 0
  | none :: rest => sumLivePayload rest
  | some n :: rest => n + sumLivePayload rest

/-- Slotted-page well-formedness invariant: header + slot directory + payload fits in `pageSize`,
    and live payload never exceeds bump-allocated `usedPayload`. -/
def PageWf (p : SlottedPage) : Prop :=
  p.hdrSize + p.slots.length * p.slotSize + p.usedPayload ≤ p.pageSize ∧
  sumLivePayload p.slots ≤ p.usedPayload

/-- Free bytes remaining between slot directory and payload heap. -/
def pageFreeBytes (p : SlottedPage) : Nat :=
  p.pageSize - (p.hdrSize + p.slots.length * p.slotSize + p.usedPayload)

/-- Append a new live slot of length `recLen` to the variable-schema heap page. -/
def pageInsert (p : SlottedPage) (recLen : Nat) : SlottedPage :=
  ⟨p.pageSize, p.hdrSize, p.slotSize, p.slots ++ [some recLen], p.usedPayload + recLen⟩

/-- Mark slot `idx` as deleted (tombstone `none`), preserving slot directory offsets. -/
def pageDelete (p : SlottedPage) (idx : Nat) : SlottedPage :=
  ⟨p.pageSize, p.hdrSize, p.slotSize, p.slots.set idx none, p.usedPayload⟩

/-- Compact the slotted page by reclaiming dead payload bytes from tombstoned slots. -/
def pageCompact (p : SlottedPage) : SlottedPage :=
  ⟨p.pageSize, p.hdrSize, p.slotSize, p.slots, sumLivePayload p.slots⟩

private theorem sumLivePayload_append (a b : List (Option Nat)) :
    sumLivePayload (a ++ b) = sumLivePayload a + sumLivePayload b := by
  induction a with
  | nil => simp [sumLivePayload]
  | cons x rest ih => cases x <;> simp [sumLivePayload, ih, Nat.add_assoc]

private theorem sumLivePayload_set_none (slots : List (Option Nat)) (idx : Nat) :
    sumLivePayload (slots.set idx none) ≤ sumLivePayload slots := by
  induction slots generalizing idx with
  | nil => simp [sumLivePayload]
  | cons x rest ih =>
    cases idx with
    | zero => cases x <;> simp [List.set, sumLivePayload]
    | succ j =>
      cases x with
      | none => simpa [List.set, sumLivePayload] using ih j
      | some n =>
        simp only [List.set, sumLivePayload]
        have := ih j
        omega

/-- 23.5 Variable-schema heap page insert preserves `PageWf` and decrements `pageFreeBytes`
    by exactly `slotSize + recLen`. -/
theorem slotted_page_insert_wf (p : SlottedPage) (recLen : Nat)
    (hwf : PageWf p) (hfit : p.slotSize + recLen ≤ pageFreeBytes p) :
    PageWf (pageInsert p recLen) ∧
    pageFreeBytes (pageInsert p recLen) = pageFreeBytes p - (p.slotSize + recLen) := by
  obtain ⟨hbound, hlive⟩ := hwf
  unfold pageFreeBytes at *
  refine ⟨⟨?_, ?_⟩, ?_⟩
  . simp only [pageInsert, List.length_append, List.length_singleton, Nat.add_mul, Nat.one_mul]; omega
  . simp only [pageInsert, sumLivePayload_append, sumLivePayload]; omega
  . simp only [pageInsert, List.length_append, List.length_singleton, Nat.add_mul, Nat.one_mul]; omega

/-- 23.6 Variable-schema heap page delete preserves `PageWf`, and compaction reclaims all dead
    payload bytes while preserving live slots and never decreasing `pageFreeBytes`. -/
theorem slotted_page_delete_and_compact_wf (p : SlottedPage) (idx : Nat) (hwf : PageWf p) :
    PageWf (pageDelete p idx) ∧
    PageWf (pageCompact (pageDelete p idx)) ∧
    (pageCompact (pageDelete p idx)).usedPayload = sumLivePayload (pageDelete p idx).slots ∧
    pageFreeBytes p ≤ pageFreeBytes (pageCompact (pageDelete p idx)) := by
  obtain ⟨hbound, hlive⟩ := hwf
  have hdel_live : sumLivePayload (p.slots.set idx none) ≤ p.usedPayload :=
    Nat.le_trans (sumLivePayload_set_none p.slots idx) hlive
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, rfl, ?_⟩
  · simp [pageDelete, hbound]
  · exact hdel_live
  · simp only [pageCompact, pageDelete, List.length_set]; omega
  · simp [pageCompact]
  · simp only [pageFreeBytes, pageCompact, pageDelete, List.length_set]; omega

/-- Distinct heap+index operations: `.put` inserts a row, `.update` explicitly deletes the old
    primary row and old secondary-index key before inserting the updated row, `.del` deletes pk. -/
inductive PagerIdxOp where
  | put (r : Row)
  | update (r : Row)
  | del (pk : Nat)

/-- Explicit heap+index update semantics: delete old `(pk, oldIdxKey)` entry first, then insert
    the replacement row and its new `(pk, r.idxKey)` index entry (distinct from `.put`). -/
def heapUpdateRow (st : Table × SecIdx) (r : Row) : Table × SecIdx :=
  let tbl1 := tblDel st.1 r.pk
  let idx1 := idxDel st.1 st.2 r.pk
  (tblPut tbl1 r, idxPut tbl1 idx1 r)

/-- Apply one `PagerIdxOp` to the `(Table, SecIdx)` pair. -/
def applyPagerIdxOp (st : Table × SecIdx) : PagerIdxOp → Table × SecIdx
  | .put r => (tblPut st.1 r, idxPut st.1 st.2 r)
  | .update r => heapUpdateRow st r
  | .del pk => (tblDel st.1 pk, idxDel st.1 st.2 pk)

/-- 23.7 Updating a row to a new indexed key via `.update` explicitly removes `r.pk` from the
    old secondary-index bucket and inserts `r.pk` into the new bucket. -/
theorem pager_secidx_update_removes_old_key (tbl : Table) (idx : SecIdx) (old r : Row)
    (hwk : WellKeyed tbl) (hcoh : IndexCoherent tbl idx)
    (_hold : tbl r.pk = some old) (hne : old.idxKey ≠ r.idxKey) :
    let res := applyPagerIdxOp (tbl, idx) (.update r)
    res.2 old.idxKey r.pk = false ∧ res.2 r.idxKey r.pk = true := by
  have hwk1 : WellKeyed (tblDel tbl r.pk) := del_wellKeyed tbl r.pk hwk
  have hcoh1 : IndexCoherent (tblDel tbl r.pk) (idxDel tbl idx r.pk) := index_coherent_del tbl idx r.pk hwk hcoh
  have hcoh2 : IndexCoherent (tblPut (tblDel tbl r.pk) r) (idxPut (tblDel tbl r.pk) (idxDel tbl idx r.pk) r) :=
    index_coherent_put (tblDel tbl r.pk) (idxDel tbl idx r.pk) r hwk1 hcoh1
  refine ⟨?_, ?_⟩
  · cases hval : (applyPagerIdxOp (tbl, idx) (.update r)).2 old.idxKey r.pk with
    | false => rfl
    | true =>
      cases ((hcoh2 old.idxKey r.pk).mp hval); rename_i r' h1_; cases h1_; rename_i hr' h2_; cases h2_; rename_i hk' _
      simp [tblPut] at hr'; subst hr'; exact absurd hk' hne.symm
  · exact (hcoh2 r.idxKey r.pk).mpr ⟨r, by simp [tblPut], rfl, rfl⟩

/-- 23.8 Distinct `.update` (explicit delete-old + insert-new) maintains `WellKeyed` and exact
    secondary index bijection. -/
theorem pager_secidx_update_coherent (tbl : Table) (idx : SecIdx) (r : Row)
    (hwk : WellKeyed tbl) (hcoh : IndexCoherent tbl idx) :
    WellKeyed (applyPagerIdxOp (tbl, idx) (.update r)).1 ∧
    IndexCoherent (applyPagerIdxOp (tbl, idx) (.update r)).1
                  (applyPagerIdxOp (tbl, idx) (.update r)).2 := by
  have hwk1 := del_wellKeyed tbl r.pk hwk; have hcoh1 := index_coherent_del tbl idx r.pk hwk hcoh
  exact .intro (put_wellKeyed _ r hwk1) (index_coherent_put _ _ r hwk1 hcoh1)

/-- 23.9 Arbitrary sequences of `put`, `update`, and `del` on primary page entries maintain
    `WellKeyed` and exact secondary index bijection. -/
theorem pager_secidx_batch_put_update_del_coherent (ops : List PagerIdxOp)
    (tbl : Table) (idx : SecIdx) (hwk : WellKeyed tbl) (hcoh : IndexCoherent tbl idx) :
    let res := ops.foldl applyPagerIdxOp (tbl, idx)
    WellKeyed res.1 ∧ IndexCoherent res.1 res.2 := by
  induction ops generalizing tbl idx with
  | nil => exact ⟨hwk, hcoh⟩
  | cons op rest ih =>
    cases op with
    | put r =>
      exact ih (tblPut tbl r) (idxPut tbl idx r) (put_wellKeyed tbl r hwk) (index_coherent_put tbl idx r hwk hcoh)
    | update r =>
      have hupd := pager_secidx_update_coherent tbl idx r hwk hcoh
      exact ih (applyPagerIdxOp (tbl, idx) (.update r)).1 (applyPagerIdxOp (tbl, idx) (.update r)).2 hupd.1 hupd.2
    | del pk =>
      exact ih (tblDel tbl pk) (idxDel tbl idx pk) (del_wellKeyed tbl pk hwk) (index_coherent_del tbl idx pk hwk hcoh)

/-! ## 24. Coalesced ALNR v1 Group-Commit & OP_PIPELINE Fencing (`acr_alnr_srv.aln`) -/

inductive AlnrMut where
  | upsert (r : Row)
  | delete (pk : Nat)
  deriving DecidableEq, Repr

def applyAlnrMut (tbl : Table) : AlnrMut → Table
  | .upsert r => tblPut tbl r
  | .delete pk => tblDel tbl pk

/-- One ALNR transaction: a sequence of mutations plus a schema/constraint validity predicate
    (modeling `apply-write` / `apply-mutations` / `add-balance` / `insert-history`). -/
structure AlnrTxn where
  valid : Table → Bool
  ops : List AlnrMut

def execAlnrTxn (tbl : Table) (tx : AlnrTxn) : Option Table :=
  if tx.valid tbl then some (tx.ops.foldl applyAlnrMut tbl) else none

def execAlnrTxns (tbl : Table) : List AlnrTxn → Option Table
  | [] => some tbl
  | tx :: rest =>
    match execAlnrTxn tbl tx with
    | none => none
    | some tbl' => execAlnrTxns tbl' rest

/-- Mirrors `stage-group` in `lib/db/acr_alnr_srv.aln`: stages transactions in FIFO order
    without mutating the published snapshot; aborts the group on the first validation error. -/
def alnrStageGroup (snap : Table) (txns : List AlnrTxn)
    (recs : List (Table × AlnrTxn)) : Option (Table × List (Table × AlnrTxn)) :=
  match txns with
  | [] => some (snap, recs)
  | tx :: rest =>
    match execAlnrTxn snap tx with
    | none => none
    | some snap' => alnrStageGroup snap' rest ((snap, tx) :: recs)

/-- Outcome of `write-group` in `acr_alnr_srv.aln`:
    - `encodeErr` (`rc = -1`): encoding/size limit rejected before pwrite (status 3, not fenced)
    - `ioErr` (`rc = -2`): short pwrite or fdatasync failure (status 4, fences owner)
    - `written bytes`: full pwrite (+ fdatasync when `mode = 0`) succeeded (status 0). -/
inductive AlnrWriteRc where
  | encodeErr
  | ioErr
  | written (bytes : Nat)
  deriving DecidableEq, Repr

/-- Coordinator state matching `CommitState` in `lib/db/acr_alnr_srv.aln`. -/
structure AlnrCommitState where
  snap : Table
  fenced : Bool
  walBytes : Nat
  syncedBytes : Nat
  mode : Nat       -- 0 = strict fdatasync, 1 = buffered, 2 = periodic sync
  txns : Nat
  batches : Nat

/-- Mirrors `commit-bodies` in `lib/db/acr_alnr_srv.aln`. -/
def alnrCommitBodies (s : AlnrCommitState) (bs : List AlnrTxn)
    (writeGroup : List (Table × AlnrTxn) → Bool → AlnrWriteRc) : AlnrCommitState × Nat :=
  if s.fenced then
    (s, 4)
  else
    match alnrStageGroup s.snap bs [] with
    | none => (s, 3)
    | some (stagedSnap, recs) =>
      match writeGroup recs (s.mode == 0) with
      | .encodeErr => (s, 3)
      | .ioErr => ({ s with fenced := true }, 4)
      | .written n =>
        let newBytes := s.walBytes + n
        let newSynced := if s.mode == 0 then newBytes else s.syncedBytes
        ({ s with
            snap := stagedSnap
            walBytes := newBytes
            syncedBytes := newSynced
            txns := s.txns + bs.length
            batches := s.batches + 1 }, 0)

/-- 24.1 `alnrStageGroup` is linearizable: the final staged snapshot equals sequential
    execution of the batch in submission order. -/
theorem alnr_stage_group_linearizable (snap : Table) (bs : List AlnrTxn)
    (recs : List (Table × AlnrTxn)) (finalSnap : Table) (finalRecs : List (Table × AlnrTxn))
    (h : alnrStageGroup snap bs recs = some (finalSnap, finalRecs)) :
    execAlnrTxns snap bs = some finalSnap := by
  induction bs generalizing snap recs with
  | nil => simp [alnrStageGroup] at h; simp [execAlnrTxns, h.1]
  | cons tx rest ih =>
    simp only [alnrStageGroup] at h
    cases htx : execAlnrTxn snap tx with
    | none => rw [htx] at h; cases h
    | some snap' => rw [htx] at h; simp only [execAlnrTxns, htx]; exact ih snap' ((snap, tx) :: recs) h

/-- 24.2 Coalesced WAL group publish linearizability: whenever `alnrCommitBodies` returns
    status `0`, the newly published snapshot equals sequential execution of the batch on the
    prior snapshot, and the coordinator remains unfenced. -/
theorem alnr_commit_group_publish_linearizable (s : AlnrCommitState) (bs : List AlnrTxn)
    (wg : List (Table × AlnrTxn) → Bool → AlnrWriteRc)
    (s' : AlnrCommitState)
    (h : alnrCommitBodies s bs wg = (s', 0)) :
    execAlnrTxns s.snap bs = some s'.snap ∧ s'.fenced = false := by
  unfold alnrCommitBodies at h
  cases hf : s.fenced with
  | true => simp [hf] at h
  | false =>
    simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
    cases hst : alnrStageGroup s.snap bs [] with
    | none => simp [hst] at h
    | some pair =>
      cases pair; rename_i stagedSnap recs; simp only [hst] at h
      cases hwg : wg recs (s.mode == 0) with
      | encodeErr => simp [hwg] at h
      | ioErr => simp [hwg] at h
      | written n =>
        simp only [hwg, Prod.mk.injEq, and_true] at h; subst h
        exact .intro (alnr_stage_group_linearizable s.snap bs [] stagedSnap recs hst) (by simp)

/-- 24.3 Strict-mode durable prefix safety: in tier 0 (`mode = 0`), a status `0` reply implies
    the entire group's WAL bytes were written and fdatasynced before snapshot publication. -/
theorem alnr_commit_strict_durable_prefix (s : AlnrCommitState) (bs : List AlnrTxn)
    (wg : List (Table × AlnrTxn) → Bool → AlnrWriteRc) (s' : AlnrCommitState)
    (hmode : s.mode = 0)
    (h : alnrCommitBodies s bs wg = (s', 0)) :
    s'.syncedBytes = s'.walBytes ∧ s.walBytes ≤ s'.walBytes := by
  unfold alnrCommitBodies at h
  cases hf : s.fenced with
  | true => simp [hf] at h
  | false =>
    simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
    cases hst : alnrStageGroup s.snap bs [] with
    | none => simp [hst] at h
    | some pair =>
      cases pair; rename_i stagedSnap recs; simp only [hst] at h
      cases hwg : wg recs (s.mode == 0) with
      | encodeErr => simp [hwg] at h
      | ioErr => simp [hwg] at h
      | written n => simp only [hwg, Prod.mk.injEq, and_true] at h; subst h; simp [hmode]

/-- 24.4 Fail-closed fencing on `rc = -2` (`ioErr`): sets `fenced = true`, returns status `4`,
    retains the exact pre-batch snapshot (zero partial publication), and never advances `walBytes`. -/
theorem alnr_commit_io_err_fences_no_publish (s : AlnrCommitState) (bs : List AlnrTxn)
    (wg : List (Table × AlnrTxn) → Bool → AlnrWriteRc)
    (huf : s.fenced = false)
    (stagedSnap : Table) (recs : List (Table × AlnrTxn))
    (hst : alnrStageGroup s.snap bs [] = some (stagedSnap, recs))
    (hio : wg recs (s.mode == 0) = .ioErr) :
    let res := alnrCommitBodies s bs wg
    res.2 = 4 ∧ res.1.fenced = true ∧ res.1.snap = s.snap ∧ res.1.walBytes = s.walBytes := by
  simp [alnrCommitBodies, huf, hst, hio]

/-- 24.5 Encode/size-cap rejection on `rc = -1` (`encodeErr`): returns status `3`, leaves
    snapshot and `walBytes` untouched, and does NOT fence the coordinator. -/
theorem alnr_commit_encode_err_no_publish_no_fence (s : AlnrCommitState) (bs : List AlnrTxn)
    (wg : List (Table × AlnrTxn) → Bool → AlnrWriteRc)
    (huf : s.fenced = false)
    (stagedSnap : Table) (recs : List (Table × AlnrTxn))
    (hst : alnrStageGroup s.snap bs [] = some (stagedSnap, recs))
    (henc : wg recs (s.mode == 0) = .encodeErr) :
    let res := alnrCommitBodies s bs wg
    res.2 = 3 ∧ res.1.fenced = false ∧ res.1.snap = s.snap ∧ res.1.walBytes = s.walBytes := by
  simp [alnrCommitBodies, huf, hst, henc]

/-- 24.6 Sticky fence safety: once `s.fenced = true`, every subsequent `alnrCommitBodies`
    immediately returns status `4` without touching snapshot or `walBytes`. -/
theorem alnr_fenced_rejects_all_subsequent_writes (s : AlnrCommitState) (bs : List AlnrTxn)
    (wg : List (Table × AlnrTxn) → Bool → AlnrWriteRc)
    (hf : s.fenced = true) :
    alnrCommitBodies s bs wg = (s, 4) := by
  simp [alnrCommitBodies, hf]

/-- `alnr-frame-limit` in `lib/db/acr_alnr_srv.aln` (1 MiB). -/
def alnrFrameLimit : Nat := 1048576

/-- Mirrors `pipe-reply` in `lib/db/acr_alnr_srv.aln`: reserves 6 bytes for every remaining
    entry and degrades any oversized sub-reply to status `5` with empty body. -/
def alnrPipeReplySize (curSize bodyLen left : Nat) : Nat × Nat :=
  let fits := curSize + 7 + bodyLen + left * 6 ≤ alnrFrameLimit
  let usedBody := if fits then bodyLen else 0
  let usedStatus := if fits then 0 else 5
  (curSize + 6 + usedBody, usedStatus)

def alnrRunPipeSizes (curSize : Nat) : List Nat → Nat
  | [] => curSize
  | bodyLen :: rest =>
    let (nextSize, _) := alnrPipeReplySize curSize bodyLen rest.length
    alnrRunPipeSizes nextSize rest

/-- 24.7 Single-step `OP_PIPELINE` budget invariant: if the remaining reservation fits in
    `alnrFrameLimit`, emitting one entry preserves the reservation for all remaining entries. -/
theorem alnr_pipe_reply_preserves_budget (curSize bodyLen left : Nat)
    (hinv : curSize + 1 + (left + 1) * 6 ≤ alnrFrameLimit) :
    (alnrPipeReplySize curSize bodyLen left).1 + 1 + left * 6 ≤ alnrFrameLimit := by
  unfold alnrPipeReplySize; by_cases hfits : curSize + 7 + bodyLen + left * 6 <= alnrFrameLimit
  . simp only [hfits, reduceIte]; omega
  . simp only [hfits, reduceIte]; omega

/-- 24.8 Whole-pipeline frame-limit safety: starting from the 4-byte `u32 count` header with
    at most 64 sub-requests (matching `dispatch-pipe`), the assembled `OP_PIPELINE` reply
    plus its 1-byte outer status ALWAYS fits within `alnrFrameLimit` (1 MiB). -/
theorem alnr_pipeline_never_overflows_frame_limit (bodyLens : List Nat)
    (hlen : bodyLens.length ≤ 64) :
    alnrRunPipeSizes 4 bodyLens + 1 ≤ alnrFrameLimit := by
  suffices hgen : ∀ (sz : Nat) (xs : List Nat),
      sz + 1 + xs.length * 6 ≤ alnrFrameLimit → alnrRunPipeSizes sz xs + 1 ≤ alnrFrameLimit by
    apply hgen 4 bodyLens; unfold alnrFrameLimit; omega
  intro sz xs
  induction xs generalizing sz with
  | nil =>
    intro h
    simp [alnrRunPipeSizes] at *
    omega
  | cons b rest ih =>
    intro h; simp only [alnrRunPipeSizes]; apply ih
    have hstep := alnr_pipe_reply_preserves_budget sz b rest.length (by simp at h; omega); exact hstep

/-! ## 25. Generation-Tagged WalWriter Token Fencing & O(N) Bulk OrdTree Ingest (`wal.aln` & `store.aln`) -/

inductive WalSyncMode where
  | unbuffered
  | buffered
  | always
  deriving DecidableEq, Repr

/-- Shared lifecycle token slot table modeling `fd-mmap-ro` / `fd-munmap` / `fd-mmap-len`
    generation-tagged slot fencing in `lib/db/wal.aln`. -/
structure WalTokSlot where
  alive : Bool
  gen : Nat
  deriving DecidableEq, Repr

abbrev WalTokTable := Nat → WalTokSlot

structure WalToken where
  slot : Nat
  gen : Nat
  deriving DecidableEq, Repr

/-- Mirrors `WalWriter` in `lib/db/wal.aln`. -/
structure WalWriterSt where
  fd : Nat
  fileOff : Nat
  bufLen : Nat
  bufCap : Nat
  syncMode : WalSyncMode
  fenced : Bool
  tok : WalToken
  syncedOff : Nat
  deriving DecidableEq, Repr

/-- Mirrors `wal-writer-alive-p` in `lib/db/wal.aln`. -/
def walWriterAlive (tt : WalTokTable) (w : WalWriterSt) : Bool :=
  !w.fenced && (tt w.tok.slot).alive && (tt w.tok.slot).gen == w.tok.gen

/-- Mirrors `wal-writer-close-fd-once` in `lib/db/wal.aln`: atomically claims the shared
    token (marking slot dead and bumping generation) and returns `true` iff this call performed
    the unique `fd-close`. -/
def walWriterCloseFdOnce (tt : WalTokTable) (w : WalWriterSt) : WalTokTable × Bool :=
  if (tt w.tok.slot).alive && (tt w.tok.slot).gen == w.tok.gen then
    (fun s => if s == w.tok.slot then { alive := false, gen := (tt s).gen + 1 } else tt s, true)
  else
    (tt, false)

/-- Reallocating a closed token slot for a new WAL fd reuses the generation already bumped
    on close (`munmap`), matching `rt_w1u` / `rt_mmap_tab` slot reuse identically. -/
def walTokReuseSlot (tt : WalTokTable) (slot : Nat) : WalTokTable :=
  fun s => if s == slot then { alive := true, gen := (tt s).gen } else tt s

/-- Mirrors `wal-writer-append-checked` (success path) in `lib/db/wal.aln`. -/
def walWriterAppend (tt : WalTokTable) (w : WalWriterSt) (frameLen : Nat)
    (syncOverride : Bool) : Option WalWriterSt :=
  if !walWriterAlive tt w then none
  else
    let doSync := syncOverride || (w.syncMode == .always)
    let useBuf := !doSync && (w.syncMode == .buffered)
    let nextLen := w.bufLen + frameLen
    if doSync || !useBuf || nextLen ≥ w.bufCap then
      let newOff := w.fileOff + nextLen
      let newSynced := if doSync then newOff else w.syncedOff
      some { w with fileOff := newOff, bufLen := 0, syncedOff := newSynced }
    else
      some { w with bufLen := nextLen }

/-- Mirrors `wal-writer-flush-checked` (success path) in `lib/db/wal.aln`. -/
def walWriterFlush (tt : WalTokTable) (w : WalWriterSt) (doSync : Bool) : Option WalWriterSt :=
  if !walWriterAlive tt w then none
  else
    let newOff := w.fileOff + w.bufLen
    let newSynced := if doSync then newOff else w.syncedOff
    some { w with fileOff := newOff, bufLen := 0, syncedOff := newSynced }

/-- 25.1 One-shot fd close soundness: closing/fencing via `walWriterCloseFdOnce` invalidates
    ALL stale handle copies sharing `(slot, gen)`, and any second close on a stale copy
    returns `false` (never double-closes the fd). -/
theorem wal_writer_close_once_invalidates_all_copies (tt : WalTokTable) (w1 w2 : WalWriterSt)
    (hsame : w2.tok = w1.tok) :
    let (tt', _) := walWriterCloseFdOnce tt w1
    walWriterAlive tt' w2 = false ∧ (walWriterCloseFdOnce tt' w2).2 = false := by
  unfold walWriterCloseFdOnce; by_cases hlive : (tt w1.tok.slot).alive && (tt w1.tok.slot).gen == w1.tok.gen
  · simp only [hlive, ↓reduceIte, walWriterAlive, hsame, beq_self_eq_true, Bool.false_eq_true,
               Bool.and_false, Bool.false_and, and_self]
  · simp only [hlive, walWriterAlive, hsame]
    have hnot : ((tt w1.tok.slot).alive && (tt w1.tok.slot).gen == w1.tok.gen) = false := by
      cases h : ((tt w1.tok.slot).alive && (tt w1.tok.slot).gen == w1.tok.gen)
      · rfl
      · exact absurd h hlive
    constructor
    · cases w2.fenced <;> simp [hnot]
    · simp [hnot]

/-- 25.2 Generation-tagged ABA immunity: after `walWriterCloseFdOnce` and slot reuse via
    `walTokReuseSlot`, any stale copy `w2` holding the old `(slot, gen)` is rejected by
    `walWriterAlive`, `walWriterAppend`, and `walWriterCloseFdOnce`. -/
theorem wal_writer_stale_token_rejected_on_reuse (tt : WalTokTable) (w1 w2 : WalWriterSt)
    (hsame : w2.tok = w1.tok)
    (hlive : (tt w1.tok.slot).alive = true ∧ (tt w1.tok.slot).gen = w1.tok.gen)
    (frameLen : Nat) (syncOv : Bool) :
    let tt1 := (walWriterCloseFdOnce tt w1).1
    let tt2 := walTokReuseSlot tt1 w1.tok.slot
    walWriterAlive tt2 w2 = false ∧
    walWriterAppend tt2 w2 frameLen syncOv = none ∧
    (walWriterCloseFdOnce tt2 w2).2 = false := by
  let tt2 := walTokReuseSlot (walWriterCloseFdOnce tt w1).1 w1.tok.slot
  have hslot : tt2 w1.tok.slot = { alive := true, gen := w1.tok.gen + 1 } := by
    simp [tt2, walTokReuseSlot, walWriterCloseFdOnce, hlive.1, hlive.2]
  have hgenNe : (w1.tok.gen + 1 == w1.tok.gen) = false := by rw [beq_eq_false_iff_ne]; omega
  have halive : walWriterAlive tt2 w2 = false := by
    unfold walWriterAlive; rw [hsame, hslot]; cases w2.fenced <;> simp [hgenNe]
  refine ⟨halive, ?_, ?_⟩
  . change walWriterAppend tt2 w2 frameLen syncOv = none; simp [walWriterAppend, halive]
  . change (walWriterCloseFdOnce tt2 w2).2 = false; unfold walWriterCloseFdOnce; rw [hsame, hslot]; simp [hgenNe]

/-- 25.3 `WalSyncAlways` durability invariant: every successful append leaves `bufLen = 0`
    and `syncedOff = fileOff` (zero un-synced buffered bytes). -/
theorem wal_sync_always_zero_buffered_and_synced (tt : WalTokTable) (w w' : WalWriterSt)
    (frameLen : Nat) (syncOv : Bool)
    (hmode : w.syncMode = .always)
    (h : walWriterAppend tt w frameLen syncOv = some w') :
    w'.bufLen = 0 ∧ w'.syncedOff = w'.fileOff := by
  unfold walWriterAppend at h
  cases ha : walWriterAlive tt w with
  | false => rw [ha] at h; simp at h
  | true => rw [ha] at h; simp [hmode] at h; subst h; exact .intro rfl rfl

/-- 25.4 `WalSyncBuffered` flush invariant: `walWriterFlush tt w true` drains all buffered
    bytes positionally (`fileOff' = fileOff + bufLen`), resets `bufLen = 0`, and syncs up to
    `fileOff'`. -/
theorem wal_sync_buffered_flush_drains_all (tt : WalTokTable) (w w' : WalWriterSt)
    (h : walWriterFlush tt w true = some w') :
    w'.bufLen = 0 ∧ w'.fileOff = w.fileOff + w.bufLen ∧ w'.syncedOff = w'.fileOff := by
  unfold walWriterFlush at h
  cases ha : walWriterAlive tt w with
  | false => rw [ha] at h; simp at h
  | true => rw [ha] at h; simp at h; subst h; exact .intro rfl (.intro rfl rfl)

/-- 25.5 Positional WAL offset monotonicity & byte conservation (no `O_APPEND` duplication):
    every successful append preserves `w'.fileOff + w'.bufLen = w.fileOff + w.bufLen + frameLen`
    and `w.fileOff ≤ w'.fileOff`. -/
theorem wal_writer_offset_monotone (tt : WalTokTable) (w w' : WalWriterSt)
    (frameLen : Nat) (syncOv : Bool)
    (h : walWriterAppend tt w frameLen syncOv = some w') :
    w'.fileOff + w'.bufLen = w.fileOff + w.bufLen + frameLen ∧ w.fileOff ≤ w'.fileOff := by
  unfold walWriterAppend at h
  cases ha : walWriterAlive tt w with
  | false => simp [ha] at h
  | true =>
    simp only [ha, Bool.not_true, Bool.false_eq_true, reduceIte] at h; split at h
    . simp only [Option.some.injEq] at h; subst h; simp only [Nat.add_zero]; omega
    . simp only [Option.some.injEq] at h; subst h; simp only; omega

/-- Balanced `OrdTree` modeling `build-ord-pk-range` in `lib/db/store.aln`. -/
inductive BulkOrdTree where
  | empty
  | node (h : Nat) (sz : Nat) (key : Int) (l r : BulkOrdTree)
  deriving DecidableEq, Repr

def bulkOrdHeight : BulkOrdTree → Nat
  | .empty => 0
  | .node h _ _ _ _ => h

def bulkOrdSize : BulkOrdTree → Nat
  | .empty => 0
  | .node _ sz _ _ _ => sz

def bulkOrdInorder : BulkOrdTree → List Int
  | .empty => []
  | .node _ _ k l r => bulkOrdInorder l ++ [k] ++ bulkOrdInorder r

/-- Mirrors `build-ord-pk-range` in `lib/db/store.aln`: splits sorted slice at `mid = n / 2`
    in O(N) with zero rotations. -/
def buildOrdPkRange (pks : List Int) : BulkOrdTree :=
  match hlen : pks.length with
  | 0 => .empty
  | n + 1 =>
    let mid := (n + 1) / 2
    let left := pks.take mid
    let pivot := pks[mid]'(by omega)
    let right := pks.drop (mid + 1)
    let l := buildOrdPkRange left
    let r := buildOrdPkRange right
    let hl := bulkOrdHeight l
    let hr := bulkOrdHeight r
    .node (1 + max hl hr) (n + 1) pivot l r
termination_by pks.length
decreasing_by
  · simp [List.length_take]; omega
  · simp [List.length_drop]; omega

def bulkOrdIsBst : BulkOrdTree → Prop
  | .empty => True
  | .node _ _ k l r =>
    bulkOrdIsBst l ∧ bulkOrdIsBst r ∧
    (∀ x ∈ bulkOrdInorder l, x < k) ∧
    (∀ y ∈ bulkOrdInorder r, k < y)

private theorem list_split_at_mid (xs : List Int) (mid : Nat) (hmid : mid < xs.length) :
    xs.take mid ++ [xs[mid]] ++ xs.drop (mid + 1) = xs := by
  have h1 : xs.take mid ++ xs.drop mid = xs := List.take_append_drop mid xs
  have h2 : xs.drop mid = xs[mid] :: xs.drop (mid + 1) := List.drop_eq_getElem_cons hmid; rw [h2] at h1; simp

/-- 25.6 `buildOrdPkRange` exact inorder preservation: the inorder traversal of the constructed
    `OrdTree` equals the input key list `pks` identically. -/
theorem build_ord_pk_inorder_exact (pks : List Int) :
    bulkOrdInorder (buildOrdPkRange pks) = pks := by
  unfold buildOrdPkRange; split
  . rename_i hlen; exact (List.eq_nil_of_length_eq_zero hlen).symm
  . rename_i n hlen; simp only [bulkOrdInorder]
    have hlt1 : (pks.take ((n + 1) / 2)).length < pks.length := by simp [List.length_take]; omega
    have hlt2 : (pks.drop ((n + 1) / 2 + 1)).length < pks.length := by simp [List.length_drop]; omega
    rw [build_ord_pk_inorder_exact (pks.take ((n + 1) / 2))]
    rw [build_ord_pk_inorder_exact (pks.drop ((n + 1) / 2 + 1))]; exact list_split_at_mid pks ((n + 1) / 2) (by omega)
termination_by pks.length

private theorem pairwise_split_mid {xs : List Int} {mid : Nat} (hmid : mid < xs.length)
    (hp : List.Pairwise (· < ·) xs) :
    List.Pairwise (· < ·) (xs.take mid) ∧
    List.Pairwise (· < ·) (xs.drop (mid + 1)) ∧
    (∀ x ∈ xs.take mid, x < xs[mid]) ∧
    (∀ y ∈ xs.drop (mid + 1), xs[mid] < y) := by
  have hsplit := list_split_at_mid xs mid hmid; rw [<- hsplit] at hp; rw [List.append_assoc, List.pairwise_append] at hp
  cases hp; rename_i hpl h1_; cases h1_; rename_i hpr_cons hcross
  simp only [List.cons_append, List.nil_append, List.pairwise_cons] at hpr_cons; cases hpr_cons; rename_i hmid_lt_r hpr
  refine .intro hpl (.intro hpr (.intro ?_ hmid_lt_r)); intro x hx; exact hcross x hx xs[mid] (List.Mem.head _)

/-- 25.7 `buildOrdPkRange` BST ordering, exact size, and logarithmic height bound:
    for any strictly sorted input `pks`, `buildOrdPkRange pks` satisfies `bulkOrdIsBst`,
    `bulkOrdSize = pks.length`, and `2 ^ (bulkOrdHeight - 1) ≤ pks.length` (for `pks ≠ []`). -/
theorem build_ord_pk_bst_and_log_height (pks : List Int) (hp : List.Pairwise (· < ·) pks) :
    bulkOrdIsBst (buildOrdPkRange pks) ∧
    bulkOrdSize (buildOrdPkRange pks) = pks.length ∧
    (pks.length > 0 → 2 ^ (bulkOrdHeight (buildOrdPkRange pks) - 1) ≤ pks.length) := by
  unfold buildOrdPkRange; split
  . rename_i hlen; simp [hlen, bulkOrdIsBst, bulkOrdSize]
  . rename_i n hlen; simp only [bulkOrdIsBst, bulkOrdSize, bulkOrdHeight]
    have hmid : (n + 1) / 2 < pks.length := by omega
    have hsp := pairwise_split_mid hmid hp
    have hlt1 : (pks.take ((n + 1) / 2)).length < pks.length := by simp [List.length_take]; omega
    have hlt2 : (pks.drop ((n + 1) / 2 + 1)).length < pks.length := by simp [List.length_drop]; omega
    have ihL := build_ord_pk_bst_and_log_height (pks.take ((n + 1) / 2)) hsp.1
    have ihR := build_ord_pk_bst_and_log_height (pks.drop ((n + 1) / 2 + 1)) hsp.2.1
    refine ⟨⟨ihL.1, ihR.1, ?_, ?_⟩, hlen.symm, ?_⟩
    . intro x hx; rw [build_ord_pk_inorder_exact] at hx; exact hsp.2.2.1 x hx
    . intro y hy; rw [build_ord_pk_inorder_exact] at hy; exact hsp.2.2.2 y hy
    . intro _; simp only [Nat.add_sub_cancel_left]
      have hlenL : (pks.take ((n + 1) / 2)).length = (n + 1) / 2 := by simp [List.length_take]; omega
      have hlenR : (pks.drop ((n + 1) / 2 + 1)).length = n - (n + 1) / 2 := by simp [List.length_drop]; omega
      have hboundL : 2 ^ bulkOrdHeight (buildOrdPkRange (pks.take ((n + 1) / 2))) ≤ n + 1 := by
        cases hhl : bulkOrdHeight (buildOrdPkRange (pks.take ((n + 1) / 2))) with
        | zero => simp
        | succ k =>
          have hposL : (pks.take ((n + 1) / 2)).length > 0 := by
            apply Classical.byContradiction; intro h0; have hz : (pks.take ((n + 1) / 2)).length = 0 := by omega
            have hnil : pks.take ((n + 1) / 2) = [] := List.eq_nil_of_length_eq_zero hz
            have hhe : bulkOrdHeight (buildOrdPkRange (pks.take ((n + 1) / 2))) = 0 := by
              rw [hnil]; unfold buildOrdPkRange; simp [bulkOrdHeight]
            omega
          have h2 := ihL.2.2 hposL; rw [hhl, Nat.add_sub_cancel] at h2; rw [Nat.pow_succ]; omega
      have hboundR : 2 ^ bulkOrdHeight (buildOrdPkRange (pks.drop ((n + 1) / 2 + 1))) ≤ n + 1 := by
        cases hhr : bulkOrdHeight (buildOrdPkRange (pks.drop ((n + 1) / 2 + 1))) with
        | zero => simp
        | succ k =>
          have hposR : (pks.drop ((n + 1) / 2 + 1)).length > 0 := by
            apply Classical.byContradiction; intro h0; have hz : (pks.drop ((n + 1) / 2 + 1)).length = 0 := by omega
            have hnil : pks.drop ((n + 1) / 2 + 1) = [] := List.eq_nil_of_length_eq_zero hz
            have hhe : bulkOrdHeight (buildOrdPkRange (pks.drop ((n + 1) / 2 + 1))) = 0 := by
              rw [hnil]; unfold buildOrdPkRange; simp [bulkOrdHeight]
            omega
          have h2 := ihR.2.2 hposR; rw [hhr, Nat.add_sub_cancel] at h2; rw [Nat.pow_succ]; omega
      rw [hlen]
      change 2 ^ max (bulkOrdHeight (buildOrdPkRange (pks.take ((n + 1) / 2))))
                     (bulkOrdHeight (buildOrdPkRange (pks.drop ((n + 1) / 2 + 1)))) ≤ n + 1
      by_cases hle : bulkOrdHeight (buildOrdPkRange (pks.take ((n + 1) / 2))) ≤
                     bulkOrdHeight (buildOrdPkRange (pks.drop ((n + 1) / 2 + 1)))
      · simp [hle, hboundR]
      · simp [Nat.max_def, hle, hboundL]
termination_by pks.length

/-- Snapshot with `(txId, lsn)` metadata modeling `db-snap-bulk-put-rows` in `store.aln`. -/
structure BulkSnap where
  txId : Nat
  lsn : Nat
  tbl : Table

/-- Mirrors `db-snap-bulk-put-rows`: rejects duplicate PKs (pre-existing or within-batch)
    consistently on empty and non-empty tables, and preserves `(txId, lsn)`. -/
def bulkPutRows (s : BulkSnap) : List Row → Option BulkSnap
  | [] => some s
  | r :: rest =>
    match s.tbl r.pk with
    | some _ => none
    | none => bulkPutRows { s with tbl := tblPut s.tbl r } rest

/-- 25.8 `db-snap-bulk-put-rows` duplicate-PK rejection & metadata invariance:
    (a) inserting any row whose PK already exists in `s.tbl` fails with `none`;
    (b) any successful bulk put preserves `txId` and `lsn` and yields the exact same table
        as sequential `tblPut`. -/
theorem bulk_put_rows_rejects_dup_and_preserves_meta (s : BulkSnap) (rows : List Row) :
    (∀ r ∈ rows, (s.tbl r.pk).isSome → bulkPutRows s rows = none) ∧
    (∀ s', bulkPutRows s rows = some s' →
      s'.txId = s.txId ∧ s'.lsn = s.lsn ∧ s'.tbl = rows.foldl tblPut s.tbl) := by
  induction rows generalizing s with
  | nil =>
    refine .intro (fun _ h => by cases h) (fun s' h => ?_); simp [bulkPutRows] at h; subst h
    exact .intro rfl (.intro rfl rfl)
  | cons r rest ih =>
    constructor
    . intro x hx hsome; simp only [bulkPutRows]
      cases hpk : s.tbl r.pk with
      | some _ => rfl
      | none =>
        rcases List.mem_cons.mp hx with rfl | hmem
        · rw [hpk] at hsome; simp at hsome
        . apply (ih { s with tbl := tblPut s.tbl r }).1 x hmem; by_cases heq : x.pk = r.pk
          · rw [heq, hpk] at hsome; simp at hsome
          · simp [tblPut, heq]; exact hsome
    . intro s' h; simp only [bulkPutRows] at h
      cases hpk : s.tbl r.pk with
      | some _ => rw [hpk] at h; cases h
      | none =>
        rw [hpk] at h; have hrec := (ih { s with tbl := tblPut s.tbl r }).2 s' h
        exact .intro hrec.1 (.intro hrec.2.1 hrec.2.2)

/-! ## 26. Multi-Process Distributed ALNR 2PC Recovery & Quorum Safety (`acr_dist_alnr*.aln`) -/

/-- Mirrors `dist-alnr-txstatus` return values in `lib/db/acr_dist_alnr.aln`:
    0 committed, 1 still prepared, 2 unknown (aborted), -1 unavailable. -/
inductive DanTxStatus where
  | committed
  | prepared
  | unknown
  | unavail
  deriving DecidableEq, Repr

/-- Mirrors the primary's `ABORT_2PC` (opcode 34) wire status in `acr_dist_alnr.aln`:
    0 confirmed abort, 3 already committed, or unreachable/uncertain (4/8/254/255). -/
inductive DanAbortReply where
  | confirmedAbort
  | alreadyCommitted
  | uncertain (code : Nat)
  deriving DecidableEq, Repr

/-- Mirrors `resolve` return values in `acr_dist_alnr.aln`: 1 commit, 0 abort, -1 in doubt. -/
inductive DanResolveOut where
  | commit
  | abort
  | inDoubt
  deriving DecidableEq, Repr

/-- Exact model of `resolve` in `lib/db/acr_dist_alnr.aln`. -/
def danResolve (st : DanTxStatus) (primKnown : Bool) (abReply : DanAbortReply) : DanResolveOut :=
  match st with
  | .committed => .commit
  | _ =>
    if !primKnown then .inDoubt
    else
      match abReply with
      | .alreadyCommitted => .commit
      | .confirmedAbort => .abort
      | .uncertain _ => .inDoubt

/-- 26.1 2PC `resolve` atomicity: when the primary is unreachable or its abort reply is
    uncertain (`4`/`8`/`254`/`255`), `resolve` NEVER aborts a secondary (leaves it in doubt). -/
theorem dan_resolve_unreachable_never_aborts (st : DanTxStatus) (primKnown : Bool)
    (abReply : DanAbortReply)
    (hunreach : primKnown = false ∨ ∃ c, abReply = .uncertain c) :
    danResolve st primKnown abReply ≠ .abort := by
  rcases hunreach with hfk | ⟨c, hab⟩
  · cases st <;> simp [danResolve, hfk]
  · cases st <;> cases primKnown <;> simp [danResolve, hab]

/-- 26.2 Committed-primary safety: if the primary committed (`st = .committed` or
    `abReply = .alreadyCommitted`), `resolve` NEVER aborts the secondary. -/
theorem dan_resolve_committed_primary_never_aborts (st : DanTxStatus) (primKnown : Bool)
    (abReply : DanAbortReply)
    (hcomm : st = .committed ∨ abReply = .alreadyCommitted) :
    danResolve st primKnown abReply ≠ .abort := by
  rcases hcomm with rfl | rfl
  · simp [danResolve]
  · cases st <;> cases primKnown <;> simp [danResolve]

/-- 26.3 Presumed-abort confirmation gate: `resolve` returns `.abort` ONLY when the primary
    was not reported committed, its route was known, AND the primary explicitly confirmed
    `ABORT_2PC` with status `0`. -/
theorem dan_resolve_abort_requires_primary_confirmation (st : DanTxStatus) (primKnown : Bool)
    (abReply : DanAbortReply)
    (h : danResolve st primKnown abReply = .abort) :
    st ≠ .committed ∧ primKnown = true ∧ abReply = .confirmedAbort := by
  cases st <;> cases primKnown <;> cases abReply <;> simp [danResolve] at h ⊢

/-- Count of `true` elements in a boolean indicator over `{0, ..., n-1}`. -/
def countTrue (n : Nat) (f : Nat → Bool) : Nat :=
  match n with
  | 0 => 0
  | k + 1 => countTrue k f + (if f k then 1 else 0)

private theorem countTrue_sum_le (n : Nat) (q1 q2 : Nat → Bool)
    (hdisj : ∀ i < n, !(q1 i && q2 i)) :
    countTrue n q1 + countTrue n q2 ≤ n := by
  induction n with
  | zero => simp [countTrue]
  | succ k ih =>
    have ih' := ih (fun i hi => hdisj i (Nat.lt_succ_of_lt hi)); have hk := hdisj k (Nat.lt_succ_self k)
    simp only [countTrue]; cases h1 : q1 k <;> cases h2 : q2 k <;> simp [h1, h2] at hk |- <;> omega

/-- 26.4 Strict-majority quorum intersection: any two strict-majority quorums `q1`, `q2`
    in an `rf`-node replica group share at least one common replica `i < rf`. -/
theorem dan_quorum_strict_majority_intersection (rf : Nat) (q1 q2 : Nat → Bool)
    (hq1 : 2 * countTrue rf q1 > rf) (hq2 : 2 * countTrue rf q2 > rf) :
    ∃ i < rf, q1 i = true ∧ q2 i = true := by
  apply Classical.byContradiction; intro hnone
  have hdisj : ∀ i < rf, !(q1 i && q2 i) := by
    intro i hi; cases h1 : q1 i <;> cases h2 : q2 i <;> simp; exact hnone (.intro i (.intro hi (.intro h1 h2)))
  have hle := countTrue_sum_le rf q1 q2 hdisj
  omega

/-- Mirrors `quorum-p` and `do-write` (`PlanReply` branch) in `lib/db/acr_dist_alnr_node.aln`. -/
def danQuorumP (attachedFols rf : Nat) : Bool :=
  2 * (1 + attachedFols) > rf

def danDoWritePlanReply (status rf attachedFols : Nat) : Nat :=
  if status == 0 && rf > 1 && !danQuorumP attachedFols rf then 4 else status

/-- 26.5 Isolated primary fencing: when `rf > 1` and `!(danQuorumP attachedFols rf)`,
    `do-write` NEVER acknowledges `PlanReply 0` (always returns status `4`). -/
theorem dan_isolated_primary_never_acks_ok (rf attachedFols : Nat)
    (hrf : rf > 1) (hnoq : danQuorumP attachedFols rf = false) :
    danDoWritePlanReply 0 rf attachedFols = 4 := by
  simp [danDoWritePlanReply, hrf, hnoq]

/-- Online shard split/merge interval transfer (models `dist-alnr-move` / `split` / `merge`). -/
def danMoveInterval (src dst : List (Nat × Int)) (lo hi : Nat) :
    List (Nat × Int) × List (Nat × Int) :=
  let moved := src.filter (fun p => lo ≤ p.1 && p.1 ≤ hi)
  let kept := src.filter (fun p => !(lo ≤ p.1 && p.1 ≤ hi))
  (kept, dst ++ moved)

def danSumBalances : List (Nat × Int) → Int
  | [] => 0
  | (_, v) :: rest => v + danSumBalances rest

private theorem danSumBalances_append (a b : List (Nat × Int)) :
    danSumBalances (a ++ b) = danSumBalances a + danSumBalances b := by
  induction a with
  | nil => simp [danSumBalances]
  | cons p rest ih => cases p; rename_i k v; simp [danSumBalances, ih, Int.add_assoc]

private theorem filter_len_partition {α : Type} (xs : List α) (p : α → Bool) :
    (xs.filter p).length + (xs.filter (fun x => !p x)).length = xs.length := by
  induction xs with | nil => simp | cons x rest ih => cases hx : p x <;> simp [List.filter, hx] <;> omega

private theorem filter_sum_partition (xs : List (Nat × Int)) (p : Nat × Int → Bool) :
    danSumBalances (xs.filter p) + danSumBalances (xs.filter (fun x => !p x)) = danSumBalances xs := by
  induction xs with
  | nil => simp [danSumBalances]
  | cons x rest ih => cases x; rename_i k v; cases hx : p (k, v) <;> simp [List.filter, hx, danSumBalances] <;> omega

/-- 26.6 Online split/merge row-count conservation across source and destination shards. -/
theorem dan_move_conserves_row_count (src dst : List (Nat × Int)) (lo hi : Nat) :
    let (src', dst') := danMoveInterval src dst lo hi
    src'.length + dst'.length = src.length + dst.length := by
  simp only [danMoveInterval, List.length_append]
  have hpart := filter_len_partition src (fun p => lo <= p.1 && p.1 <= hi); omega

/-- 26.7 Online split/merge balance-sum conservation across source and destination shards. -/
theorem dan_move_conserves_balance_sum (src dst : List (Nat × Int)) (lo hi : Nat) :
    let (src', dst') := danMoveInterval src dst lo hi
    danSumBalances src' + danSumBalances dst' = danSumBalances src + danSumBalances dst := by
  simp only [danMoveInterval, danSumBalances_append]
  have hpart := filter_sum_partition src (fun p => lo <= p.1 && p.1 <= hi); omega

/-- Mirrors `dist-alnr-hybrid` -> `aq/aql-rrf ... k` in `lib/db/acr_dist_alnr.aln`:
    `none` models a shard failure (fails closed), `some []` models zero hits on one modality.
    When both modalities succeed, RRF fuses both candidate lists and returns the top-`k` prefix;
    when lexical hits are empty (`fh = []`), strictly decreasing reciprocal rank `1/(60+i)`
    preserves the vector hit order truncated to `k` (`vh.take k`). -/
def danHybridMerge (vecRaw ftsRaw : Option (List Nat)) (k : Nat) : Option (List Nat) :=
  match vecRaw, ftsRaw with
  | some vh, some fh => some ((vh ++ fh.filter (fun pk => !vh.contains pk)).take k)
  | _, _ => none

/-- 26.8 `dist-alnr-hybrid` RRF modality preservation: when BM25 returns zero lexical hits
    (`some []`), for any `k > 0` and non-empty vector hits `vs`, RRF preserves the top-`k`
    vector prefix `vs.take k` with length `min vs.length k > 0` (and a shard failure `none`
    on either side fails closed with `none`). -/
theorem dan_hybrid_empty_fts_preserves_vec_hits (vs : List Nat) (k : Nat)
    (hvs : vs ≠ []) (hk : 0 < k) :
    danHybridMerge (some vs) (some []) k = some (vs.take k) ∧
    (vs.take k).length = min vs.length k ∧
    0 < (vs.take k).length ∧
    danHybridMerge (some vs) none k = none ∧
    danHybridMerge none (some vs) k = none := by
  have hlen : 0 < vs.length := by cases vs with | nil => exact absurd rfl hvs | cons _ _ => simp
  refine ⟨?_, ?_, ?_, rfl, rfl⟩
  · simp [danHybridMerge]
  · rw [List.length_take]; omega
  · rw [List.length_take]; omega

/-! ## 27. Cost-Based AQL Optimizer Plan Equivalence (`aql_opt.aln`) -/

/-- Predicate AST matching `AqlPred` handled by `bounds` in `lib/db/aql_opt.aln`. -/
inductive OptPred where
  | trueP
  | eqP (col : Nat) (v : Int)
  | betweenP (col : Nat) (lo hi : Int)
  | gtP (col : Nat) (v : Int)
  | geP (col : Nat) (v : Int)
  | ltP (col : Nat) (v : Int)
  | leP (col : Nat) (v : Int)
  | andP (a b : OptPred)
  | orP (a b : OptPred)
  | notP (a : OptPred)
  deriving DecidableEq, Repr

def evalOptPred (row : Nat → Int) : OptPred → Bool
  | .trueP => true
  | .eqP c v => row c == v
  | .betweenP c lo hi => decide (lo ≤ row c) && decide (row c ≤ hi)
  | .gtP c v => decide (v < row c)
  | .geP c v => decide (v ≤ row c)
  | .ltP c v => decide (row c < v)
  | .leP c v => decide (row c ≤ v)
  | .andP a b => evalOptPred row a && evalOptPred row b
  | .orP a b => evalOptPred row a || evalOptPred row b
  | .notP a => !evalOptPred row a

structure OptBound where
  col : Nat
  lo : Option Int
  hi : Option Int
  deriving DecidableEq, Repr

def optSingleBound : OptPred → Option OptBound
  | .eqP c x => some { col := c, lo := some x, hi := some x }
  | .betweenP c x y => some { col := c, lo := some x, hi := some y }
  | .gtP c x => some { col := c, lo := some x, hi := none }
  | .geP c x => some { col := c, lo := some x, hi := none }
  | .ltP c x => some { col := c, lo := none, hi := some x }
  | .leP c x => some { col := c, lo := none, hi := some x }
  | _ => none

/-- Mirrors `bounds` in `lib/db/aql_opt.aln`: descends ONLY into top-level `andP`,
    never `orP` or `notP`. -/
def optExtractBounds (p : OptPred) (acc : List OptBound) : List OptBound :=
  match p with
  | .andP a b => optExtractBounds a (optExtractBounds b acc)
  | _ =>
    match optSingleBound p with
    | none => acc
    | some b => b :: acc

def optSatBound (row : Nat → Int) (b : OptBound) : Bool :=
  (match b.lo with | none => true | some lo => decide (lo ≤ row b.col)) &&
  (match b.hi with | none => true | some hi => decide (row b.col ≤ hi))

/-- 27.1 `bounds` extraction soundness: every bound extracted from `p` (even when `p`
    contains `orP`/`notP`) is a necessary condition satisfied by every row matching `p`. -/
theorem opt_bounds_sound_for_pred (row : Nat → Int) (p : OptPred) (acc : List OptBound)
    (hp : evalOptPred row p = true)
    (hacc : ∀ b ∈ acc, optSatBound row b = true) :
    ∀ b ∈ optExtractBounds p acc, optSatBound row b = true := by
  induction p generalizing acc with
  | andP a b iha ihb =>
    simp only [evalOptPred, Bool.and_eq_true] at hp; simp only [optExtractBounds]
    exact iha (optExtractBounds b acc) hp.1 (ihb acc hp.2 hacc)
  | trueP | orP _ _ | notP _ => simp only [optExtractBounds, optSingleBound]; exact hacc
  | eqP c v =>
    simp only [evalOptPred, beq_iff_eq] at hp; intro b hb
    simp only [optExtractBounds, optSingleBound, List.mem_cons] at hb; rcases hb with rfl | hmem
    · simp [optSatBound, hp]
    · exact hacc b hmem
  | betweenP c lo hi =>
    simp only [evalOptPred, Bool.and_eq_true, decide_eq_true_eq] at hp; intro b hb
    simp only [optExtractBounds, optSingleBound, List.mem_cons] at hb; rcases hb with rfl | hmem
    · simp [optSatBound, hp.1, hp.2]
    · exact hacc b hmem
  | gtP c v =>
    simp only [evalOptPred, decide_eq_true_eq] at hp; intro b hb
    simp only [optExtractBounds, optSingleBound, List.mem_cons] at hb; rcases hb with rfl | hmem
    · simp [optSatBound]; omega
    · exact hacc b hmem
  | geP c v =>
    simp only [evalOptPred, decide_eq_true_eq] at hp; intro b hb
    simp only [optExtractBounds, optSingleBound, List.mem_cons] at hb; rcases hb with rfl | hmem
    · simp [optSatBound, hp]
    · exact hacc b hmem
  | ltP c v =>
    simp only [evalOptPred, decide_eq_true_eq] at hp; intro b hb
    simp only [optExtractBounds, optSingleBound, List.mem_cons] at hb; rcases hb with rfl | hmem
    · simp [optSatBound]; omega
    · exact hacc b hmem
  | leP c v =>
    simp only [evalOptPred, decide_eq_true_eq] at hp; intro b hb
    simp only [optExtractBounds, optSingleBound, List.mem_cons] at hb; rcases hb with rfl | hmem
    · simp [optSatBound, hp]
    · exact hacc b hmem

/-- 27.2 Filter pushdown + residual filter exactness: for any sound superset index predicate
    `idxCond` implied by `p`, running `aql-filter` as a residual check over the index output
    produces the exact same rows as a full scan filter. -/
theorem opt_access_residual_filter_exact {α : Type} (rows : List α) (idxCond pred : α → Bool)
    (hsound : ∀ r, pred r = true → idxCond r = true) :
    (rows.filter idxCond).filter pred = rows.filter pred := by
  induction rows with
  | nil => rfl
  | cons r rest ih =>
    cases hp : pred r with
    | true => have hi := hsound r hp; simp [List.filter, hi, hp, ih]
    | false => cases hi : idxCond r <;> simp [List.filter, hi, hp, ih]

/-- Mirrors `pk-aligned` in `lib/db/aql_opt.aln`. -/
def optPkAligned (rows : List (Int × (Nat → Int))) (pkCol : Nat) : Bool :=
  rows.all (fun r => r.2 pkCol == r.1)

/-- 27.3 `pk-aligned` seek soundness: when every row's logical PK column agrees with its
    storage key (`optPkAligned = true`), a storage-key range probe `[lo, hi]` followed by
    residual `p` (whose bounds imply `lo ≤ row pkCol ≤ hi`) equals full-scan filtering. -/
theorem opt_pk_aligned_seek_exact (rows : List (Int × (Nat → Int))) (pkCol : Nat)
    (lo hi : Int) (p : OptPred)
    (halign : optPkAligned rows pkCol = true)
    (himp : ∀ row, evalOptPred row p = true → lo ≤ row pkCol ∧ row pkCol ≤ hi) :
    (rows.filter (fun r => decide (lo ≤ r.1) && decide (r.1 ≤ hi))).filter
      (fun r => evalOptPred r.2 p) =
    rows.filter (fun r => evalOptPred r.2 p) := by
  induction rows with
  | nil => rfl
  | cons r rest ih =>
    simp only [optPkAligned, List.all_cons, Bool.and_eq_true, beq_iff_eq] at halign; have ih' := ih halign.2
    cases hp : evalOptPred r.2 p with
    | true => have hb := himp r.2 hp; rw [halign.1] at hb; simp [List.filter, hp, hb.1, hb.2, ih']
    | false => cases hrg : (decide (lo <= r.1) && decide (r.1 <= hi)) <;> simp [List.filter, hp, hrg, ih']

/-- Nested-loop inner equi-join emitting `(l, r)` pairs where `lk l = rk r`. -/
def optNlJoin {α β : Type} (ls : List α) (rs : List β) (lk : α → Int) (rk : β → Int) :
    List (α × β) :=
  ls.flatMap (fun l => (rs.filter (fun r => lk l == rk r)).map (fun r => (l, r)))

/-- Mirrors `join-rows` `swap = true` arm in `lib/db/aql_opt.aln`: swaps build/probe
    sides and projects `(r, l) ↦ (l, r)` to restore `FROM` column order. -/
def optSwapJoin {α β : Type} (ls : List α) (rs : List β) (lk : α → Int) (rk : β → Int) :
    List (α × β) :=
  (optNlJoin rs ls rk lk).map (fun p => (p.2, p.1))

/-- 27.4 Join commutativity & `FROM` projection restoration: swapping build/probe sides and
    reordering output columns preserves exact row membership (for every pair `(l, r)`). -/
theorem opt_hash_join_swap_preserves_rows {α β : Type} (ls : List α) (rs : List β)
    (lk : α → Int) (rk : β → Int) (l : α) (r : β) :
    (l, r) ∈ optSwapJoin ls rs lk rk ↔ (l, r) ∈ optNlJoin ls rs lk rk := by
  simp only [optSwapJoin, optNlJoin, List.mem_map, List.mem_flatMap, List.mem_filter, beq_iff_eq]; constructor
  · rintro ⟨⟨r', l'⟩, ⟨r0, hr0, l0, ⟨hl0, hkey⟩, hpair⟩, hswap⟩
    simp only [Prod.mk.injEq] at hpair hswap; cases hpair; rename_i h1_ h2_; subst h1_; subst h2_
    cases hswap; rename_i h1_ h2_; subst h1_; subst h2_
    exact .intro l0 (.intro hl0 (.intro r0 (.intro (.intro hr0 hkey.symm) rfl)))
  · rintro ⟨l0, hl0, r0, ⟨hr0, hkey⟩, hpair⟩
    simp only [Prod.mk.injEq] at hpair; cases hpair; rename_i h1_ h2_; subst h1_; subst h2_
    exact .intro (r0, l0) (.intro (.intro r0 (.intro hr0 (.intro l0 (.intro (.intro hl0 hkey.symm) rfl)))) rfl)

/-- 27.5 `source-order` / `project-order` layout restoration: concatenating shifted column
    tuples in physical join order and indexing via `layout` recovers the exact logical column. -/
theorem opt_source_order_restores_projection {α : Type} (a b : List α) (i : Nat)
    (ha : i < a.length) (j : Nat) (hb : j < b.length) :
    (a ++ b)[i]'(by simp; omega) = a[i]'ha ∧
    (a ++ b)[a.length + j]'(by simp; omega) = b[j]'hb := by
  exact ⟨List.getElem_append_left ha, by simp [List.getElem_append_right]⟩

private theorem length_dropWhile_le {α : Type} (p : α → Bool) (xs : List α) :
    (xs.dropWhile p).length ≤ xs.length := by
  induction xs with | nil => simp | cons a rest ih => simp only [List.dropWhile_cons]; cases p a <;> simp <;> omega

private theorem mem_takeWhile_imp {α : Type} {p : α → Bool} {xs : List α} {x : α}
    (h : x ∈ xs.takeWhile p) : p x = true := by
  induction xs with
  | nil => cases h
  | cons a rest ih =>
    simp only [List.takeWhile_cons] at h
    cases ha : p a with
    | false => simp [ha] at h
    | true =>
      simp only [ha, reduceIte, List.mem_cons] at h; rcases h with rfl | hmem
      · exact ha
      · exact ih hmem

/-- Sorted merge join matching `merge-sorted` in `lib/db/aql_opt.aln`. -/
def optMergeSorted {α β : Type} (ls : List α) (rs : List β) (lk : α → Int) (rk : β → Int) :
    List (α × β) :=
  match ls, rs with
  | [], _ => []
  | _, [] => []
  | l :: ls', r :: rs' =>
    if lk l < rk r then optMergeSorted ls' (r :: rs') lk rk
    else if rk r < lk l then optMergeSorted (l :: ls') rs' lk rk
    else
      let lSame := l :: ls'.takeWhile (fun x => lk x == lk l)
      let lRest := ls'.dropWhile (fun x => lk x == lk l)
      let rSame := r :: rs'.takeWhile (fun y => rk y == rk r)
      let rRest := rs'.dropWhile (fun y => rk y == rk r)
      lSame.flatMap (fun x => rSame.map (fun y => (x, y))) ++ optMergeSorted lRest rRest lk rk
termination_by ls.length + rs.length
decreasing_by
  · simp_wf
  · simp_wf
  · simp_wf
    have h1 := length_dropWhile_le (fun x => lk x == lk l) ls'
    have h2 := length_dropWhile_le (fun y => rk y == rk r) rs'
    omega

private theorem list_flatMap_congr {α β : Type} (xs : List α) (f g : α → List β)
    (h : ∀ x ∈ xs, f x = g x) : xs.flatMap f = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.flatMap_cons]; rw [h a (List.Mem.head _), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private theorem sorted_dropWhile_gt {α : Type} (xs : List α) (k : α → Int) (v : Int)
    (hsort : List.Pairwise (fun a b => k a ≤ k b) xs)
    (hge : ∀ x ∈ xs, v ≤ k x) :
    ∀ x ∈ xs.dropWhile (fun x => k x == v), v < k x := by
  induction xs with
  | nil => intro x hx; cases hx
  | cons a rest ih =>
    simp only [List.dropWhile_cons]
    cases heq : (k a == v) with
    | true => apply ih (List.pairwise_cons.mp hsort).2; intro x hx; exact hge x (List.mem_cons_of_mem a hx)
    | false =>
      intro x hx; have hv := hge x hx; rcases List.mem_cons.mp hx with rfl | hmem
      · rw [beq_eq_false_iff_ne] at heq; omega
      . have hale := (List.pairwise_cons.mp hsort).1 x hmem; have ha_ge := hge a (List.Mem.head _)
        rw [beq_eq_false_iff_ne] at heq; omega

private theorem takeWhile_eq_filter_sorted {α : Type} (xs : List α) (k : α → Int) (v : Int)
    (hsort : List.Pairwise (fun a b => k a ≤ k b) xs)
    (hge : ∀ x ∈ xs, v ≤ k x) :
    xs.takeWhile (fun x => k x == v) = xs.filter (fun x => k x == v) := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.takeWhile_cons, List.filter_cons]
    cases heq : (k a == v) with
    | true =>
      simp only [↓reduceIte, List.cons.injEq, true_and]
      exact ih (List.pairwise_cons.mp hsort).2 (fun x hx => hge x (List.mem_cons_of_mem a hx))
    | false =>
      simp only [Bool.false_eq_true, reduceIte]; symm; rw [List.filter_eq_nil_iff]; intro x hx
      have hale := (List.pairwise_cons.mp hsort).1 x hx; have ha_ge := hge a (List.Mem.head _)
      rw [beq_eq_false_iff_ne] at heq; intro hkv; rw [beq_iff_eq] at hkv; omega

private theorem filter_empty_of_lt {α : Type} (xs : List α) (k : α → Int) (v : Int)
    (hgt : ∀ x ∈ xs, v < k x) :
    xs.filter (fun x => v == k x) = [] := by
  rw [List.filter_eq_nil_iff]; intro x hx
  have := hgt x hx
  simp [beq_iff_eq]; omega

/-- 27.6 `SortMergeJoin` == `NestedLoopJoin` exact list equality on sorted inputs. -/
theorem opt_sort_merge_join_eq_nl_join {α β : Type} (ls : List α) (rs : List β)
    (lk : α → Int) (rk : β → Int)
    (hls : List.Pairwise (fun a b => lk a ≤ lk b) ls)
    (hrs : List.Pairwise (fun a b => rk a ≤ rk b) rs) :
    optMergeSorted ls rs lk rk = optNlJoin ls rs lk rk := by
  match ls, rs with
  | [], _ => simp [optMergeSorted, optNlJoin]
  | l :: ls', [] => simp [optMergeSorted, optNlJoin]
  | l :: ls', r :: rs' =>
    unfold optMergeSorted; have hls' := List.pairwise_cons.mp hls; have hrs' := List.pairwise_cons.mp hrs
    by_cases hlt : lk l < rk r
    . simp only [hlt, reduceIte]; rw [opt_sort_merge_join_eq_nl_join ls' (r :: rs') lk rk hls'.2 hrs]
      simp only [optNlJoin, List.flatMap_cons]
      have hempty : ((r :: rs').filter (fun y => lk l == rk y)) = [] := by
        apply filter_empty_of_lt; intro y hy; rcases List.mem_cons.mp hy with rfl | hmem
        · exact hlt
        · have := hrs'.1 y hmem; omega
      simp [hempty]
    . simp only [hlt, reduceIte]; by_cases hgt : rk r < lk l
      . simp only [hgt, reduceIte]; rw [opt_sort_merge_join_eq_nl_join (l :: ls') rs' lk rk hls hrs'.2]
        simp only [optNlJoin]; apply list_flatMap_congr; intro x hx
        have hge : lk l ≤ lk x := by
          rcases List.mem_cons.mp hx with rfl | hmem
          · exact Int.le_refl _
          · exact hls'.1 x hmem
        have hne : (lk x == rk r) = false := by rw [beq_eq_false_iff_ne]; omega
        simp [hne]
      . simp only [hgt, reduceIte]; have heq : lk l = rk r := by omega
        let lSame := l :: ls'.takeWhile (fun x => lk x == lk l); let lRest := ls'.dropWhile (fun x => lk x == lk l)
        let rSame := r :: rs'.takeWhile (fun y => rk y == rk r); let rRest := rs'.dropWhile (fun y => rk y == rk r)
        have hlRest_sort : List.Pairwise (fun a b => lk a ≤ lk b) lRest := by
          have hsp := List.takeWhile_append_dropWhile (p := fun x => lk x == lk l) (l := ls'); rw [<- hsp] at hls'
          exact (List.pairwise_append.mp hls'.2).2.1
        have hrRest_sort : List.Pairwise (fun a b => rk a ≤ rk b) rRest := by
          have hsp := List.takeWhile_append_dropWhile (p := fun y => rk y == rk r) (l := rs'); rw [<- hsp] at hrs'
          exact (List.pairwise_append.mp hrs'.2).2.1
        change lSame.flatMap (fun x => rSame.map (fun y => (x, y))) ++
               optMergeSorted lRest rRest lk rk = optNlJoin (l :: ls') (r :: rs') lk rk
        rw [opt_sort_merge_join_eq_nl_join lRest rRest lk rk hlRest_sort hrRest_sort]
        have hlSplit : l :: ls' = lSame ++ lRest := by
          simp only [lSame, lRest, List.cons_append, List.takeWhile_append_dropWhile]
        have hrSplit : r :: rs' = rSame ++ rRest := by
          simp only [rSame, rRest, List.cons_append, List.takeWhile_append_dropWhile]
        have hrhs : optNlJoin (l :: ls') (r :: rs') lk rk =
            optNlJoin (lSame ++ lRest) (r :: rs') lk rk := by
          rw [← hlSplit]
        rw [hrhs]; simp only [optNlJoin, List.flatMap_append]; congr 1
        . apply list_flatMap_congr; intro x hx
          have hkx : lk x = rk r := by
            rcases List.mem_cons.mp hx with rfl | hmem
            · exact heq
            . have htw := mem_takeWhile_imp hmem; simp [beq_iff_eq] at htw; omega
          have hrFilt : (r :: rs').filter (fun y => lk x == rk y) = rSame := by
            simp only [List.filter_cons, hkx, beq_self_eq_true, reduceIte, rSame, List.cons.injEq, true_and]
            have htw := takeWhile_eq_filter_sorted rs' rk (rk r) hrs'.2 hrs'.1; rw [htw]; congr 1; funext y
            by_cases hy : rk y = rk r
            · simp [hy]
            · have h1 : (rk r == rk y) = false := by rw [beq_eq_false_iff_ne]; exact Ne.symm hy
              have h2 : (rk y == rk r) = false := by rw [beq_eq_false_iff_ne]; exact hy
              rw [h1, h2]
          rw [hrFilt]
        . apply list_flatMap_congr; intro x hx
          have hkx : rk r < lk x := by
            have := sorted_dropWhile_gt ls' lk (lk l) hls'.2 hls'.1 x hx
            omega
          rw [hrSplit, List.filter_append]
          have hzero : rSame.filter (fun y => lk x == rk y) = [] := by
            rw [List.filter_eq_nil_iff]; intro y hy
            have hky : rk y = rk r := by
              rcases List.mem_cons.mp hy with rfl | hmem
              · rfl
              . have htw := mem_takeWhile_imp hmem; exact beq_iff_eq.mp htw
            intro heq'; rw [beq_iff_eq] at heq'; omega
          rw [hzero, List.nil_append]
termination_by ls.length + rs.length
decreasing_by
  · simp_wf
  · simp_wf
  · simp_wf
    have h1 := length_dropWhile_le (fun x => lk x == lk l) ls'
    have h2 := length_dropWhile_le (fun y => rk y == rk r) rs'
    omega

/-- Equi-depth histogram bucket matching `Bucket` / `histogram` / `bucket-tail` in `aql_opt.aln`. -/
structure OptBucket where
  low : Int
  high : Int
  rows : Nat
  deriving DecidableEq, Repr

def optBuildHistogram (xs : List Int) (depth : Nat) : List OptBucket :=
  if h0 : depth = 0 then []
  else
    match xs with
    | [] => []
    | x :: restXs =>
      let chunk := (x :: restXs).take depth
      let rest := (x :: restXs).drop depth
      let hi := chunk.getLast (by
        intro hnil
        have hlen : chunk.length = 0 := by rw [hnil]; rfl
        have hpos : depth > 0 := Nat.pos_of_ne_zero h0
        have hmin : chunk.length = min depth (restXs.length + 1) := by
          simp [chunk, List.length_take]
        omega)
      { low := x, high := hi, rows := chunk.length } :: optBuildHistogram rest depth
termination_by xs.length
decreasing_by
  have hpos : depth > 0 := Nat.pos_of_ne_zero h0
  simp [List.length_drop]
  omega

private theorem optHistogram_foldl_aux (depth : Nat) (hd : depth > 0) (acc : Nat) (ys : List Int) :
    (optBuildHistogram ys depth).foldl (fun a b => a + b.rows) acc = acc + ys.length := by
  have hne : depth ≠ 0 := by omega
  unfold optBuildHistogram
  simp only [hne, ↓reduceDIte]
  match ys with
  | [] => simp
  | x :: rest =>
    simp only [List.foldl_cons]
    have hlt : ((x :: rest).drop depth).length < (x :: rest).length := by simp [List.length_drop]; omega
    rw [optHistogram_foldl_aux depth hd (acc + ((x :: rest).take depth).length) ((x :: rest).drop depth)]
    have hsum : ((x :: rest).take depth).length + ((x :: rest).drop depth).length = (x :: rest).length := by
      rw [← List.length_append, List.take_append_drop]
    omega
termination_by ys.length

/-- 27.7 Equi-depth histogram bucket count conservation: for any `depth > 0`, the sum of
    bucket row counts equals the exact number of non-null input observations. -/
theorem opt_histogram_bucket_count_conservation (xs : List Int) (depth : Nat)
    (hd : depth > 0) :
    (optBuildHistogram xs depth).foldl (fun acc b => acc + b.rows) 0 = xs.length := by
  simpa using optHistogram_foldl_aux depth hd 0 xs

/-! ## 28. O(1) CoW DB Branching, 3-Way Merge & Reactive Stream Delta Soundness (`branch.aln` & multi-process TCP/mTLS `ALNR` in `acr_dist_stream.aln`) -/

/-- Revision entry matching `Revision` in `lib/db/branch.aln`. -/
structure BranchRev where
  lsn : Nat
  ts : Nat
  snap : Table

/-- Persistent branch handle matching `Branch` in `lib/db/branch.aln`. -/
structure DbBranch where
  name : String
  headLsn : Nat
  headTs : Nat
  headSnap : Table
  history : List BranchRev  -- stored in strictly ascending LSN order

/-- Mirrors `branch-fork` in `lib/db/branch.aln`: O(1) persistent sharing of head and history. -/
def dbBranchFork (parent : DbBranch) (newName : String) : DbBranch :=
  { parent with name := newName }

/-- Mirrors `branch-commit` in `lib/db/branch.aln`: enforces strictly increasing LSN and
    non-decreasing timestamp. -/
def dbBranchCommit (b : DbBranch) (snap : Table) (lsn ts : Nat) : Option DbBranch :=
  if lsn ≤ b.headLsn || ts < b.headTs then none
  else
    some { name := b.name
           headLsn := lsn
           headTs := ts
           headSnap := snap
           history := b.history ++ [{ lsn := lsn, ts := ts, snap := snap }] }

/-- Mirrors `branch-revision-as-of` in `lib/db/branch.aln`: returns the latest revision
    with `r.lsn ≤ queryLsn`, or `none` if all revisions are newer. -/
def dbBranchAsOf : List BranchRev → Nat → Option BranchRev
  | [], _ => none
  | r :: rest, q =>
    if r.lsn ≤ q then
      match dbBranchAsOf rest q with
      | some r' => some r'
      | none => some r
    else
      none

/-- Well-formed branch history: strictly ascending LSNs, with `headLsn` matching the last entry. -/
def branchHistorySorted (h : List BranchRev) : Prop :=
  List.Pairwise (fun a b => a.lsn < b.lsn) h

/-- 28.1 O(1) CoW branch isolation: forking `parent` into `child` and committing to `child`
    NEVER mutates `parent`'s head snapshot, head LSN, or any historical revision in `parent`. -/
theorem branch_fork_commit_isolates_parent (parent child : DbBranch) (newName : String)
    (snap' : Table) (lsn' ts' : Nat)
    (hfork : child = dbBranchFork parent newName)
    (hcomm : dbBranchCommit child snap' lsn' ts' = some child') :
    parent.headSnap = (dbBranchFork parent newName).headSnap ∧
    ∀ q ≤ parent.headLsn,
      (∀ r ∈ parent.history, r.lsn ≤ parent.headLsn) →
      dbBranchAsOf child'.history q = dbBranchAsOf parent.history q := by
  subst hfork; unfold dbBranchCommit at hcomm
  cases hbad : (decide (lsn' ≤ (dbBranchFork parent newName).headLsn) ||
                decide (ts' < (dbBranchFork parent newName).headTs)) with
  | true => simp [hbad] at hcomm
  | false =>
    simp only [hbad, Bool.false_eq_true, reduceIte, Option.some.injEq] at hcomm; subst hcomm
    have hlt : parent.headLsn < lsn' := by
      simp only [dbBranchFork, Bool.or_eq_false_iff] at hbad; exact Nat.lt_of_not_le (of_decide_eq_false hbad.1)
    refine .intro rfl ?_; intro q hq hle; simp only [dbBranchFork]; have hgt : q < lsn' := by omega
    have hstep : ∀ (h : List BranchRev),
        (∀ r ∈ h, r.lsn ≤ parent.headLsn) →
        dbBranchAsOf (h ++ [{ lsn := lsn', ts := ts', snap := snap' }]) q = dbBranchAsOf h q := by
      intro h
      induction h with
      | nil => intro _; simp [dbBranchAsOf, Nat.not_le.mpr hgt]
      | cons r rest ih =>
        intro hall; simp only [List.cons_append, dbBranchAsOf]; split
        · rw [ih (fun x hx => hall x (List.mem_cons_of_mem r hx))]
        · rfl
    exact hstep parent.history hle

/-- 28.2 Monotonic LSN commits: every successful `dbBranchCommit` strictly increases `headLsn`
    and preserves strictly ascending LSN ordering in `history`. -/
theorem branch_commit_strictly_monotone_lsn (b b' : DbBranch) (snap' : Table) (lsn' ts' : Nat)
    (hsort : branchHistorySorted b.history)
    (hmax : ∀ r ∈ b.history, r.lsn ≤ b.headLsn)
    (hcomm : dbBranchCommit b snap' lsn' ts' = some b') :
    b.headLsn < b'.headLsn ∧ branchHistorySorted b'.history := by
  unfold dbBranchCommit at hcomm
  cases hbad : (decide (lsn' ≤ b.headLsn) || decide (ts' < b.headTs)) with
  | true => simp [hbad] at hcomm
  | false =>
    simp only [hbad, Bool.false_eq_true, reduceIte, Option.some.injEq] at hcomm; subst hcomm
    have hlt : b.headLsn < lsn' := by
      simp only [Bool.or_eq_false_iff] at hbad; exact Nat.lt_of_not_le (of_decide_eq_false hbad.1)
    refine .intro hlt ?_; unfold branchHistorySorted; rw [List.pairwise_append]
    refine .intro hsort (.intro (List.pairwise_singleton _ _) ?_); intro a ha c hc; simp only [List.mem_singleton] at hc
    subst hc
    have := hmax a ha
    dsimp only; omega

/-- 28.3 `branch-as-of` exactness: on any strictly LSN-sorted history `h`, querying at `q`
    returns the exact revision with maximal LSN `≤ q` (or `none` iff every revision has `lsn > q`). -/
theorem branch_as_of_exact (h : List BranchRev) (q : Nat) (hsort : branchHistorySorted h) :
    (∀ r, dbBranchAsOf h q = some r →
      r ∈ h ∧ r.lsn ≤ q ∧ ∀ r' ∈ h, r'.lsn ≤ q → r'.lsn ≤ r.lsn) ∧
    (dbBranchAsOf h q = none → ∀ r' ∈ h, q < r'.lsn) := by
  induction h with
  | nil => refine .intro (fun _ h => by cases h) (fun _ _ hm => by cases hm)
  | cons a rest ih =>
    have hs := List.pairwise_cons.mp hsort; have ih' := ih hs.2; constructor
    . intro r hr; simp only [dbBranchAsOf] at hr; split at hr
      · rename_i hale
        cases hrest : dbBranchAsOf rest q with
        | some r2 =>
          rw [hrest] at hr; simp only [Option.some.injEq] at hr; subst hr; have h2 := ih'.1 r2 hrest
          refine .intro (List.mem_cons_of_mem a h2.1) (.intro h2.2.1 ?_); intro r' hr' hle'
          rcases List.mem_cons.mp hr' with rfl | hmem
          · have := hs.1 r2 h2.1; omega
          · exact h2.2.2 r' hmem hle'
        | none =>
          rw [hrest] at hr; simp only [Option.some.injEq] at hr; subst hr
          refine .intro (List.Mem.head _) (.intro hale ?_); intro r' hr' hle'
          rcases List.mem_cons.mp hr' with rfl | hmem
          · exact Nat.le_refl _
          . have hgt := ih'.2 hrest r' hmem; omega
      · cases hr
    . intro hnone r' hr'; simp only [dbBranchAsOf] at hnone; split at hnone
      · cases hrest : dbBranchAsOf rest q <;> rw [hrest] at hnone <;> cases hnone
      . rename_i hgt; rcases List.mem_cons.mp hr' with rfl | hmem
        · omega
        · have := hs.1 r' hmem; omega

/-- Per-key 3-way merge rule matching `check-change` + `apply-changes` in `lib/db/branch.aln`:
    returns `none` on write-write conflict, or `some mergedRow`. -/
def dbBranchMergeKey (base ours theirs : Option Row) : Option (Option Row) :=
  if base == theirs then some ours
  else if base == ours then some theirs
  else if ours == theirs then some ours
  else none

/-- Whole-table 3-way merge over a finite key set `keys`: detects ALL conflicts before
    producing a merged snapshot (returns `none` on any conflict, zero partial mutation). -/
def dbBranchMerge (base ours theirs : Table) (keys : List Nat) : Option Table :=
  if keys.any (fun k => (dbBranchMergeKey (base k) (ours k) (theirs k)).isNone) then
    none
  else
    some (fun k =>
      match dbBranchMergeKey (base k) (ours k) (theirs k) with
      | some v => v
      | none => ours k)

/-- 28.4 3-way `branch-merge` commutativity on disjoint write sets: whenever at most one
    side modifies a key relative to `base`, merging `(ours, theirs)` equals merging
    `(theirs, ours)` with zero conflicts. -/
theorem branch_merge_disjoint_commutes (base ours theirs : Option Row)
    (hdisj : base = ours ∨ base = theirs) :
    dbBranchMergeKey base ours theirs = dbBranchMergeKey base theirs ours ∧
    (dbBranchMergeKey base ours theirs).isSome = true := by
  rcases hdisj with h1 | h2
  . subst h1; by_cases hbt : base = theirs
    · subst hbt; simp [dbBranchMergeKey]
    · simp [dbBranchMergeKey, hbt]
  . subst h2; by_cases hbo : base = ours
    · subst hbo; simp [dbBranchMergeKey]
    · simp [dbBranchMergeKey, hbo]

/-- 28.5 Convergent-write idempotence: identical edits on both branches deduplicate cleanly
    with zero conflict. -/
theorem branch_merge_convergent_idempotent (base ours theirs : Option Row)
    (hconv : ours = theirs) :
    dbBranchMergeKey base ours theirs = some ours := by
  subst hconv; by_cases hbo : base = ours <;> simp [dbBranchMergeKey, hbo]

/-- 28.6 Zero partial mutation on conflict: if any key in `keys` has a true write-write
    conflict (`base k ≠ ours k ∧ base k ≠ theirs k ∧ ours k ≠ theirs k`), `dbBranchMerge`
    returns `none` (never exposing a partially merged snapshot). -/
theorem branch_merge_conflict_zero_partial_mutation (base ours theirs : Table)
    (keys : List Nat) (k : Nat) (hk : k ∈ keys)
    (h1 : base k ≠ ours k) (h2 : base k ≠ theirs k) (h3 : ours k ≠ theirs k) :
    dbBranchMerge base ours theirs keys = none := by
  have hnone : dbBranchMergeKey (base k) (ours k) (theirs k) = none := by simp [dbBranchMergeKey, h1, h2, h3]
  have hany : keys.any (fun j => (dbBranchMergeKey (base j) (ours j) (theirs j)).isNone) = true := by
    rw [List.any_eq_true]; exact .intro k (.intro hk (by simp [hnone]))
  simp [dbBranchMerge, hany]

/-- Reactive stream helpers modeling incremental delta maintenance for the surviving
    multi-process TCP/mTLS `ALNR` change-stream protocol (`lib/db/acr_dist_stream.aln`). -/
def streamTblSet (tbl : Table) (k : Nat) (v : Option Row) : Table :=
  fun j => if j == k then v else tbl j

def streamMember (p : Row → Bool) (r : Option Row) : Nat :=
  match r with
  | some row => if p row then 1 else 0
  | none => 0

def streamContrib (p : Row → Bool) (val : Row → Int) (r : Option Row) : Int :=
  match r with
  | some row => if p row then val row else 0
  | none => 0

/-- Mirrors `delta` for `COUNT` (mode 1): returns `(removed, added)` in `{0, 1} × {0, 1}`. -/
def streamCountDelta (p : Row → Bool) (oldRow newRow : Option Row) : Nat × Nat :=
  (streamMember p oldRow, streamMember p newRow)

/-- Mirrors `delta` for `SUM` (mode 2): returns `(oldContrib, newContrib)` separately so
    `(new - old)` cannot overflow signed `i61` on the wire. -/
def streamSumDelta (p : Row → Bool) (val : Row → Int) (oldRow newRow : Option Row) : Int × Int :=
  (streamContrib p val oldRow, streamContrib p val newRow)

def streamCountAgg (p : Row → Bool) (ks : List Nat) (tbl : Table) : Nat :=
  ks.foldl (fun acc k => acc + streamMember p (tbl k)) 0

def streamSumAgg (p : Row → Bool) (val : Row → Int) (ks : List Nat) (tbl : Table) : Int :=
  ks.foldl (fun acc k => acc + streamContrib p val (tbl k)) 0

private theorem streamCountAgg_cons (p : Row → Bool) (a : Nat) (rest : List Nat) (tbl : Table) :
    streamCountAgg p (a :: rest) tbl = streamMember p (tbl a) + streamCountAgg p rest tbl := by
  suffices h : ∀ (init : Nat) (xs : List Nat),
      xs.foldl (fun acc k => acc + streamMember p (tbl k)) init =
      init + xs.foldl (fun acc k => acc + streamMember p (tbl k)) 0 by
    simpa [streamCountAgg] using h (streamMember p (tbl a)) rest
  intro init xs
  induction xs generalizing init with
  | nil => simp
  | cons x xs' ih =>
    simp only [List.foldl_cons, Nat.zero_add]; rw [ih (init + streamMember p (tbl x)), ih (streamMember p (tbl x))]
    omega

private theorem streamSumAgg_cons (p : Row -> Bool) (val : Row -> Int) (a : Nat) (rest : List Nat) (tbl : Table) :
    streamSumAgg p val (a :: rest) tbl = streamContrib p val (tbl a) + streamSumAgg p val rest tbl := by
  suffices h : ∀ (init : Int) (xs : List Nat),
      xs.foldl (fun acc k => acc + streamContrib p val (tbl k)) init =
      init + xs.foldl (fun acc k => acc + streamContrib p val (tbl k)) 0 by
    simpa [streamSumAgg] using h (streamContrib p val (tbl a)) rest
  intro init xs
  induction xs generalizing init with
  | nil => simp
  | cons x xs' ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [ih (init + streamContrib p val (tbl x)), ih (streamContrib p val (tbl x))]; omega

private theorem streamCountAgg_not_mem (p : Row → Bool) (ks : List Nat) (tbl : Table)
    (k : Nat) (v : Option Row) (hnot : k ∉ ks) :
    streamCountAgg p ks (streamTblSet tbl k v) = streamCountAgg p ks tbl := by
  induction ks with
  | nil => rfl
  | cons a rest ih =>
    have hne : a ≠ k := fun h => hnot (h ▸ List.Mem.head _)
    have hnot' : k ∉ rest := fun h => hnot (List.mem_cons_of_mem a h)
    rw [streamCountAgg_cons, streamCountAgg_cons, ih hnot']; simp [streamTblSet, hne]

private theorem streamSumAgg_not_mem (p : Row → Bool) (val : Row → Int) (ks : List Nat)
    (tbl : Table) (k : Nat) (v : Option Row) (hnot : k ∉ ks) :
    streamSumAgg p val ks (streamTblSet tbl k v) = streamSumAgg p val ks tbl := by
  induction ks with
  | nil => rfl
  | cons a rest ih =>
    have hne : a ≠ k := fun h => hnot (h ▸ List.Mem.head _)
    have hnot' : k ∉ rest := fun h => hnot (List.mem_cons_of_mem a h)
    rw [streamSumAgg_cons, streamSumAgg_cons, ih hnot']; simp [streamTblSet, hne]

/-- 28.7 Reactive `COUNT` incremental delta conservation: updating key `k ∈ ks` (with distinct
    keys `ks`) satisfies `count(tbl') + removed = count(tbl) + added`. -/
theorem stream_count_delta_conservation (p : Row → Bool) (ks : List Nat) (tbl : Table)
    (k : Nat) (newRow : Option Row)
    (hnodup : ks.Nodup) (hk : k ∈ ks) :
    let (removed, added) := streamCountDelta p (tbl k) newRow
    streamCountAgg p ks (streamTblSet tbl k newRow) + removed =
    streamCountAgg p ks tbl + added := by
  induction ks with
  | nil => cases hk
  | cons a rest ih =>
    have hnd := List.nodup_cons.mp hnodup; rcases List.mem_cons.mp hk with rfl | hmem
    . simp only [streamCountDelta]
      rw [streamCountAgg_cons, streamCountAgg_cons, streamCountAgg_not_mem p rest tbl k newRow hnd.1]
      simp [streamTblSet]; omega
    · have hne : a ≠ k := fun h => hnd.1 (h ▸ hmem)
      have ih' := ih hnd.2 hmem
      simp only [streamCountDelta] at ih' ⊢
      rw [streamCountAgg_cons, streamCountAgg_cons]
      simp only [streamTblSet, beq_iff_eq, hne, reduceIte]; omega

/-- 28.8 Reactive `SUM` incremental delta conservation: updating key `k ∈ ks` (with distinct
    keys `ks`) satisfies `sum(tbl') = sum(tbl) + newContrib - oldContrib` (exact integer
    conservation using wide accumulator over `(old, new)` pair). -/
theorem stream_sum_delta_conservation (p : Row → Bool) (val : Row → Int) (ks : List Nat)
    (tbl : Table) (k : Nat) (newRow : Option Row)
    (hnodup : ks.Nodup) (hk : k ∈ ks) :
    let (oldC, newC) := streamSumDelta p val (tbl k) newRow
    streamSumAgg p val ks (streamTblSet tbl k newRow) =
    streamSumAgg p val ks tbl + newC - oldC := by
  induction ks with
  | nil => cases hk
  | cons a rest ih =>
    have hnd := List.nodup_cons.mp hnodup; rcases List.mem_cons.mp hk with rfl | hmem
    . simp only [streamSumDelta]
      rw [streamSumAgg_cons, streamSumAgg_cons, streamSumAgg_not_mem p val rest tbl k newRow hnd.1]; simp [streamTblSet]
      omega
    · have hne : a ≠ k := fun h => hnd.1 (h ▸ hmem)
      have ih' := ih hnd.2 hmem
      simp only [streamSumDelta] at ih' ⊢
      rw [streamSumAgg_cons, streamSumAgg_cons]
      simp only [streamTblSet, beq_iff_eq, hne, reduceIte]; omega

/-- Mirrors subscriber session state (`subs` active session list + current `lsn`) and
    serialized subscription barrier messages for the surviving multi-process TCP/mTLS `ALNR`
    change-stream protocol (`lib/db/acr_dist_stream.aln`). -/
structure StreamSrvSt where
  lsn : Nat
  subs : List Nat

inductive OwnerMsg where
  | Subscribe (sid : Nat)
  | Unsubscribe (sid : Nat)
  | Commit (commitLsn : Nat)
  deriving DecidableEq, Repr

/-- One serialized `owner-loop` step returning `(nextState, emittedPushes)` where each push
    is `(sessionId, commitLsn)`. -/
def streamStep (s : StreamSrvSt) : OwnerMsg → StreamSrvSt × List (Nat × Nat)
  | .Subscribe sid =>
    let subs' := if sid ∈ s.subs then s.subs else sid :: s.subs
    ({ s with subs := subs' }, [])
  | .Unsubscribe sid =>
    ({ s with subs := s.subs.filter (fun i => i != sid) }, [])
  | .Commit commitLsn =>
    let s' := { s with lsn := max s.lsn commitLsn }
    (s', s.subs.map (fun i => (i, commitLsn)))

/-- Process a serialized `owner-loop` mailbox, accumulating all emitted `(sid, commitLsn)` pushes. -/
def streamRunMailbox (s : StreamSrvSt) : List OwnerMsg → StreamSrvSt × List (Nat × Nat)
  | [] => (s, [])
  | m :: ms =>
    let (s1, p1) := streamStep s m
    let (s2, p2) := streamRunMailbox s1 ms
    (s2, p1 ++ p2)

private theorem streamRunMailbox_append (s : StreamSrvSt) (m1 m2 : List OwnerMsg) :
    let (s1, p1) := streamRunMailbox s m1
    let (s2, p2) := streamRunMailbox s1 m2
    streamRunMailbox s (m1 ++ m2) = (s2, p1 ++ p2) := by
  induction m1 generalizing s with
  | nil => simp [streamRunMailbox]
  | cons m ms ih =>
    simp only [List.cons_append, streamRunMailbox]; have h := ih (streamStep s m).1; simp only [h, List.append_assoc]

private theorem streamRunMailbox_no_push_after_unsub (s : StreamSrvSt) (sid : Nat)
    (after : List OwnerMsg) (habsent : sid ∉ s.subs)
    (hnoResub : ∀ m ∈ after, m ≠ OwnerMsg.Subscribe sid) :
    ∀ p ∈ (streamRunMailbox s after).2, p.1 ≠ sid := by
  induction after generalizing s with
  | nil => intro p hp; simp [streamRunMailbox] at hp
  | cons m ms ih =>
    have hm : m ≠ OwnerMsg.Subscribe sid := hnoResub m (List.mem_cons_self ..)
    have hms : ∀ x ∈ ms, x ≠ OwnerMsg.Subscribe sid :=
      fun x hx => hnoResub x (List.mem_cons_of_mem m hx)
    simp only [streamRunMailbox, List.mem_append]
    cases m with
    | Subscribe sid' =>
      have hne : sid' ≠ sid := fun h => hm (h ▸ rfl)
      have habs' : sid ∉ (streamStep s (.Subscribe sid')).1.subs := by
        simp only [streamStep]; split
        · exact habsent
        · simp [List.mem_cons, Ne.symm hne, habsent]
      intro p hp; rcases hp with hp1 | hp2
      · simp [streamStep] at hp1
      · exact ih (streamStep s (.Subscribe sid')).1 habs' hms p hp2
    | Unsubscribe sid' =>
      have habs' : sid ∉ (streamStep s (.Unsubscribe sid')).1.subs := by
        simp only [streamStep, List.mem_filter]; intro h; exact habsent h.1
      intro p hp; rcases hp with hp1 | hp2
      · simp [streamStep] at hp1
      · exact ih (streamStep s (.Unsubscribe sid')).1 habs' hms p hp2
    | Commit lsn =>
      have habs' : sid ∉ (streamStep s (.Commit lsn)).1.subs := habsent
      intro p hp; rcases hp with hp1 | hp2
      . simp only [streamStep, List.mem_map] at hp1; cases hp1; rename_i i h2_; cases h2_; rename_i hi h1_; subst h1_
        intro heq; exact habsent (heq ▸ hi)
      · exact ih (streamStep s (.Commit lsn)).1 habs' hms p hp2

/-- 28.9 `UNSUBSCRIBE` serialized mailbox barrier: in `owner-loop`, processing
    `before ++ [Unsubscribe sid] ++ after` (where `after` does not re-subscribe `sid`)
    removes `sid` from the active subscriber list at the barrier so every commit in `after`
    emits ZERO pushes to `sid` (and `before` + `Unsubscribe sid` leaves `sid` absent). -/
theorem stream_unsubscribe_lsn_barrier (s : StreamSrvSt) (sid : Nat)
    (before after : List OwnerMsg)
    (hnoResub : ∀ m ∈ after, m ≠ OwnerMsg.Subscribe sid) :
    let (s1, pBefore) := streamRunMailbox s (before ++ [OwnerMsg.Unsubscribe sid])
    let (s2, pAfter) := streamRunMailbox s1 after
    streamRunMailbox s (before ++ [OwnerMsg.Unsubscribe sid] ++ after) = (s2, pBefore ++ pAfter) ∧
    sid ∉ s1.subs ∧
    ∀ p ∈ pAfter, p.1 ≠ sid := by
  have happ := streamRunMailbox_append s (before ++ [OwnerMsg.Unsubscribe sid]) after
  have hbar : sid ∉ (streamRunMailbox s (before ++ [OwnerMsg.Unsubscribe sid])).1.subs := by
    have h1 := streamRunMailbox_append s before [OwnerMsg.Unsubscribe sid]
    simp [h1, streamRunMailbox, streamStep]
  refine ⟨happ, hbar, streamRunMailbox_no_push_after_unsub _ sid after hbar hnoResub⟩

/-! ==========================================================================
    Section 29. Fast KV WAL Durability, Fencing & Torn-Tail Recovery (`wal_fast.aln`)
    ========================================================================== -/

/-- Durability policy matching `WalFastMode` in `lib/db/wal_fast.aln`. -/
inductive WalFastMode where
  | fastUnbuffered
  | fastBuffered
  | fastSync
  deriving DecidableEq, Repr

/-- Fixed 24-byte ADBWF v1 header size and 48-byte fixed-width CRC32C record size. -/
def wfHeaderSize : Nat := 24
def wfFrameSize : Nat := 48

/-- Positional byte offset of frame `idx` (`24 + idx * 48`, zero `O_APPEND`). -/
def wfFrameOffset (idx : Nat) : Nat := wfHeaderSize + idx * wfFrameSize

/-- Exact physical write cursor matching `disk-off` in `wal_fast.aln`. -/
def wfDiskOff (records pending : Nat) : Nat :=
  wfHeaderSize + records * wfFrameSize - pending

/-- 29.1 Positional frame offsets are strictly non-overlapping for distinct frame indices. -/
theorem wf_frame_offset_non_overlap (i j : Nat) (hij : i < j) :
    wfFrameOffset i + wfFrameSize ≤ wfFrameOffset j := by
  simp only [wfFrameOffset, wfHeaderSize, wfFrameSize]; omega

/-- 29.2 `disk-off` with `k` buffered 48-byte frames lands on exact frame boundary `records - k`. -/
theorem wf_disk_off_exact (records k : Nat) (hk : k ≤ records) :
    wfDiskOff records (k * wfFrameSize) = wfFrameOffset (records - k) := by
  simp only [wfDiskOff, wfFrameOffset, wfHeaderSize, wfFrameSize]; omega

/-- Three-i61 value payload stored in each dense KV slot. -/
structure WfTriple where
  a : Int
  b : Int
  c : Int
  deriving DecidableEq, Repr

/-- Single 48-byte on-disk frame matching `encode` / `apply-record` in `wal_fast.aln`. -/
structure WfDiskFrame where
  validCrc : Bool
  seq : Nat
  pk : Nat
  val : WfTriple
  deriving DecidableEq, Repr

/-- Apply a list of frames sequentially to a KV map. -/
def wfApplyFrames (m : Nat → Option WfTriple) : List WfDiskFrame → (Nat → Option WfTriple)
  | [] => m
  | f :: fs => wfApplyFrames (fun k => if k = f.pk then some f.val else m k) fs

private theorem wfApplyFrames_append (m : Nat → Option WfTriple) (xs ys : List WfDiskFrame) :
    wfApplyFrames m (xs ++ ys) = wfApplyFrames (wfApplyFrames m xs) ys := by
  induction xs generalizing m with | nil => rfl | cons x xs ih => exact ih _

/-- Runtime state of an active `wal_fast` writer and its affine state buffer. -/
structure WfWriterSt where
  mode : WalFastMode
  baseLsn : Nat
  diskFrames : List WfDiskFrame
  syncedCount : Nat
  visibleMap : Nat → Option WfTriple
  pendingFrames : List WfDiskFrame
  alive : Bool

/-- Single `wal-fast-put` step parameterized on `ioOk` (pwrite + optional fdatasync result). -/
def wfPutStep (st : WfWriterSt) (pk : Nat) (val : WfTriple) (ioOk : Bool) : WfWriterSt × Bool :=
  if !st.alive then (st, false)
  else
    let records := st.diskFrames.length + st.pendingFrames.length
    let f : WfDiskFrame := { validCrc := true, seq := st.baseLsn + records + 1, pk := pk, val := val }
    let vis' := fun k => if k = pk then some val else st.visibleMap k
    match st.mode with
    | .fastSync =>
      if !ioOk then ({ st with alive := false }, false)
      else
        let df' := st.diskFrames ++ st.pendingFrames ++ [f]
        ({ st with diskFrames := df', syncedCount := df'.length, visibleMap := vis', pendingFrames := [] }, true)
    | .fastUnbuffered =>
      if !ioOk then ({ st with alive := false }, false)
      else
        let df' := st.diskFrames ++ st.pendingFrames ++ [f]
        ({ st with diskFrames := df', visibleMap := vis', pendingFrames := [] }, true)
    | .fastBuffered =>
      if (st.pendingFrames.length + 1) * wfFrameSize + wfFrameSize ≤ 32768 then
        ({ st with visibleMap := vis', pendingFrames := st.pendingFrames ++ [f] }, true)
      else if !ioOk then ({ st with alive := false }, false)
      else
        let df' := st.diskFrames ++ st.pendingFrames ++ [f]
        ({ st with diskFrames := df', visibleMap := vis', pendingFrames := [] }, true)

/-- 29.3 Strict `FastSync` durable-before-visible invariant: if the visible map matches
    the synced prefix before `wfPutStep` (with empty pending buffer), then any successful
    `FastSync` commit advances `syncedCount = diskFrames.length` and every visible key
    equals the replay of the synced disk prefix. -/
theorem wf_sync_durable_before_visible (st : WfWriterSt) (pk : Nat) (val : WfTriple)
    (ioOk : Bool) (hmode : st.mode = .fastSync) (hpending : st.pendingFrames = [])
    (hinv : st.syncedCount = st.diskFrames.length ∧
            st.visibleMap = wfApplyFrames (fun _ => none) (st.diskFrames.take st.syncedCount))
    (hok : (wfPutStep st pk val ioOk).2 = true) :
    let st' := (wfPutStep st pk val ioOk).1
    st'.syncedCount = st'.diskFrames.length ∧
    st'.visibleMap = wfApplyFrames (fun _ => none) (st'.diskFrames.take st'.syncedCount) := by
  simp only [wfPutStep, hmode, hpending] at hok ⊢
  cases hal : st.alive with
  | false => simp [hal] at hok
  | true =>
    cases hio : ioOk with
    | false => simp [hal, hio] at hok
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, reduceIte, List.append_nil, List.take_length]
      refine .intro trivial ?_; rw [wfApplyFrames_append]
      have htake : st.diskFrames.take st.syncedCount = st.diskFrames := by rw [hinv.1, List.take_length]
      rw [htake] at hinv; rw [hinv.2]; rfl

/-- 29.4 Uncertain I/O failure fences the writer (`alive = false`) and publishes zero state changes. -/
theorem wf_put_io_error_fences_and_no_publish (st : WfWriterSt) (pk : Nat) (val : WfTriple)
    (halive : st.alive = true)
    (hmode : st.mode = .fastSync ∨ st.mode = .fastUnbuffered) :
    let (st', ok) := wfPutStep st pk val false
    ok = false ∧ st'.alive = false ∧ st'.visibleMap = st.visibleMap ∧
    st'.syncedCount = st.syncedCount ∧ st'.diskFrames = st.diskFrames := by
  rcases hmode with hm | hm <;> simp [wfPutStep, halive, hm]

/-- Generation-tagged mmap lifecycle table modeling `fd-mmap-ro` / `fd-munmap` tokens in `wal_fast.aln`. -/
structure WfTokenTable where
  slotAlive : Nat → Bool
  slotGen : Nat → Nat

/-- Handle pairing an fd slot with its creation generation token. -/
structure WfHandle where
  slot : Nat
  gen : Nat
  deriving DecidableEq, Repr

/-- `wal-fast-alive-p` + `owns?` check: slot is live and generation matches buffer token. -/
def wfOwns (tab : WfTokenTable) (h : WfHandle) (bufGen : Nat) : Bool :=
  tab.slotAlive h.slot && (tab.slotGen h.slot == h.gen) && (bufGen == h.gen)

/-- One-shot `retire` (`fd-munmap token == 0`): only the first caller succeeds and closes the fd. -/
def wfRetire (tab : WfTokenTable) (h : WfHandle) : WfTokenTable × Bool :=
  if tab.slotAlive h.slot && (tab.slotGen h.slot == h.gen) then
    ({ tab with slotAlive := fun s => if s = h.slot then false else tab.slotAlive s }, true)
  else
    (tab, false)

/-- Slot reuse after retirement increments the generation monotonically. -/
def wfReuseSlot (tab : WfTokenTable) (slot : Nat) : WfTokenTable × WfHandle :=
  let g' := tab.slotGen slot + 1
  ({ slotAlive := fun s => if s = slot then true else tab.slotAlive s,
     slotGen := fun s => if s = slot then g' else tab.slotGen s },
   { slot := slot, gen := g' })

/-- 29.5 One-shot `retire` invalidates all aliases of a handle so a second close returns `false` (`-9`). -/
theorem wf_retire_one_shot_prevents_double_close (tab : WfTokenTable) (h : WfHandle) :
    let (tab1, _) := wfRetire tab h
    (wfRetire tab1 h).2 = false := by
  simp only [wfRetire]; split <;> simp_all

/-- 29.6 After retiring `h` and reusing the same slot/fd with a newer generation, `wfOwns`
    rejects the stale handle and buffer token (immune to fd-reuse aliasing). -/
theorem wf_stale_token_rejected_after_reuse (tab : WfTokenTable) (h : WfHandle)
    (hgen : tab.slotGen h.slot = h.gen) :
    let (tab1, _) := wfRetire tab h
    let (tab2, _hNew) := wfReuseSlot tab1 h.slot
    wfOwns tab2 h h.gen = false := by
  simp only [wfRetire, wfReuseSlot, wfOwns]; cases tab.slotAlive h.slot <;> simp [hgen]

/-- On-disk `fast.adbw` file model for `replay-rows` / `open-replayed` in `wal_fast.aln`. -/
structure WfDiskFile where
  baseLsn : Nat
  reqCount : Nat
  frames : List WfDiskFrame
  trailingBytes : Nat
  deriving DecidableEq, Repr

/-- Exact recursive frame verifier matching `replay-rows`:
    validates CRC and contiguous `seq = base + r + 1`. A bad frame or trailing `< 48` bytes
    is truncated ONLY if `r >= reqCount` AND remaining bytes `<= 48`; otherwise fails closed. -/
def wfReplayLoop (base req totalEnd : Nat) : Nat → List WfDiskFrame → Option (List WfDiskFrame)
  | _, [] => some []
  | r, f :: fs =>
    let pos := wfFrameOffset r
    if f.validCrc && (f.seq == base + r + 1) then
      match wfReplayLoop base req totalEnd (r + 1) fs with
      | none => none
      | some rest => some (f :: rest)
    else
      if r ≥ req && totalEnd - pos ≤ wfFrameSize then some []
      else none

/-- Full file replay including trailing partial-frame byte check (`trailingBytes < 48`). -/
def wfReplayFile (file : WfDiskFile) : Option (List WfDiskFrame) :=
  let totalEnd := wfFrameOffset file.frames.length + file.trailingBytes
  if file.frames.length < file.reqCount then none
  else if file.trailingBytes ≥ wfFrameSize then none
  else wfReplayLoop file.baseLsn file.reqCount totalEnd 0 file.frames

/-- Predicate asserting a frame list has valid CRCs and contiguous LSNs starting at `base + r + 1`. -/
def wfValidSeq (base : Nat) : Nat → List WfDiskFrame → Prop
  | _, [] => True
  | r, f :: fs => f.validCrc = true ∧ f.seq = base + r + 1 ∧ wfValidSeq base (r + 1) fs

private theorem wfReplayLoop_valid_prefix (base req totalEnd : Nat) :
    ∀ (r : Nat) (pref suf : List WfDiskFrame),
      wfValidSeq base r pref →
      wfReplayLoop base req totalEnd r (pref ++ suf) =
        match wfReplayLoop base req totalEnd (r + pref.length) suf with
        | none => none
        | some rest => some (pref ++ rest) := by
  intro r pref
  induction pref generalizing r with
  | nil =>
    intro suf _; simp only [List.nil_append, List.length_nil, Nat.add_zero]
    cases wfReplayLoop base req totalEnd r suf <;> rfl
  | cons f fs ih =>
    intro suf ⟨hcrc, hseq, hrest⟩
    simp only [List.cons_append, wfReplayLoop, hcrc, hseq, beq_self_eq_true, Bool.and_self, reduceIte, List.length_cons]
    have hstep := ih (r + 1) suf hrest; have hlen : r + 1 + fs.length = r + (fs.length + 1) := by omega
    rw [hlen] at hstep; rw [hstep]; cases wfReplayLoop base req totalEnd (r + (fs.length + 1)) suf <;> rfl

/-- 29.7 Torn-tail recovery: a valid committed prefix of length `n >= reqCount` followed by either
    `< 48` trailing bytes or a single corrupt tail frame (`<= 48` bytes) recovers the exact
    committed prefix `pref`. -/
theorem wf_torn_tail_recovers_exact_committed_prefix (base req : Nat)
    (pref : List WfDiskFrame) (hvalid : wfValidSeq base 0 pref) (hreq : req ≤ pref.length)
    (badTail : Option WfDiskFrame) (trail : Nat)
    (htail : match badTail with
             | none => trail < wfFrameSize
             | some f => f.validCrc = false ∧ trail = 0) :
    let frames := match badTail with | none => pref | some f => pref ++ [f]
    wfReplayFile { baseLsn := base, reqCount := req, frames := frames, trailingBytes := trail } = some pref := by
  cases badTail with
  | none =>
    simp only [wfReplayFile, wfFrameSize] at htail ⊢
    have h1 : ¬ (pref.length < req) := by omega
    have h2 : ¬ (trail ≥ 48) := by omega
    simp only [h1, h2, ↓reduceIte]
    have h := wfReplayLoop_valid_prefix base req (wfFrameOffset pref.length + trail) 0 pref [] hvalid
    simpa [wfReplayLoop] using h
  | some f =>
    rcases htail with ⟨hbad, rfl⟩
    simp only [wfReplayFile, List.length_append, List.length_singleton, wfFrameSize]
    have h1 : ¬ (pref.length + 1 < req) := by omega
    have h2 : ¬ (0 ≥ 48) := by omega
    simp only [h1, h2, reduceIte]
    have h := wfReplayLoop_valid_prefix base req (wfFrameOffset (pref.length + 1) + 0) 0 pref [f] hvalid; rw [h]
    simp only [Nat.zero_add, wfReplayLoop, hbad, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
               wfFrameOffset, wfHeaderSize, wfFrameSize]
    have hle : 24 + (pref.length + 1) * 48 ≤ 48 + (24 + pref.length * 48) := by omega
    simp [hreq, hle]

/-- 29.8 Mid-log or checkpoint corruption fails closed (`none`): a corrupt frame followed by at least
    one more frame (`end - pos > 48`) or inside the checkpoint region (`r < req`) is never truncated. -/
theorem wf_mid_log_corruption_fails_closed (base req : Nat)
    (pref suf : List WfDiskFrame) (bad : WfDiskFrame)
    (hvalid : wfValidSeq base 0 pref) (hbad : bad.validCrc = false)
    (hmid : pref.length < req ∨ suf.length ≥ 1) :
    wfReplayFile { baseLsn := base, reqCount := req, frames := pref ++ bad :: suf, trailingBytes := 0 } = none := by
  simp only [wfReplayFile, List.length_append, List.length_cons, wfFrameSize]; split
  · rfl
  · split
    · rfl
    · have h := wfReplayLoop_valid_prefix base req (wfFrameOffset (pref.length + (suf.length + 1)) + 0)
                  0 pref (bad :: suf) hvalid
      rw [h]
      simp only [Nat.zero_add, wfReplayLoop, hbad, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
                 wfFrameOffset, wfHeaderSize, wfFrameSize]
      have hcond : ¬ (req ≤ pref.length ∧ 24 + (pref.length + (suf.length + 1)) * 48 ≤ 48 + (24 + pref.length * 48)) := by
        omega
      simp [hcond]

/-- Compacted checkpoint frame builder matching `checkpoint-rows` in `wal_fast.aln`. -/
def wfCheckpointFramesLoop (base idx : Nat) (m : Nat → Option WfTriple) : List Nat → List WfDiskFrame
  | [] => []
  | k :: ks =>
    match m k with
    | none => wfCheckpointFramesLoop base idx m ks
    | some v =>
      { validCrc := true, seq := base + idx + 1, pk := k, val := v } ::
        wfCheckpointFramesLoop base (idx + 1) m ks

def wfCheckpointFrames (base : Nat) (m : Nat → Option WfTriple) (ks : List Nat) : List WfDiskFrame :=
  wfCheckpointFramesLoop base 0 m ks

private theorem wfApplyFrames_not_mem (m0 : Nat → Option WfTriple) (fs : List WfDiskFrame) (k : Nat)
    (hnot : ∀ f ∈ fs, f.pk ≠ k) :
    wfApplyFrames m0 fs k = m0 k := by
  induction fs generalizing m0 with
  | nil => rfl
  | cons x xs ih =>
    have hne : k ≠ x.pk := Ne.symm (hnot x (List.mem_cons_self ..))
    rw [wfApplyFrames, ih _ (fun f hf => hnot f (List.mem_cons_of_mem x hf))]; simp [hne]

private theorem wfCheckpointFramesLoop_pks_sub (base idx : Nat) (m : Nat → Option WfTriple)
    (ks : List Nat) (f : WfDiskFrame) (hf : f ∈ wfCheckpointFramesLoop base idx m ks) :
    f.pk ∈ ks := by
  induction ks generalizing idx with
  | nil => simp [wfCheckpointFramesLoop] at hf
  | cons x xs ih =>
    simp only [wfCheckpointFramesLoop] at hf
    cases hmx : m x with
    | none => simp only [hmx] at hf; exact List.mem_cons_of_mem x (ih idx hf)
    | some v =>
      simp only [hmx, List.mem_cons] at hf; rcases hf with rfl | hrest
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem x (ih (idx + 1) hrest)

private theorem wfCheckpointFramesLoop_apply (base idx : Nat) (m m0 : Nat → Option WfTriple)
    (ks : List Nat) (hnd : ks.Nodup) (k : Nat) :
    wfApplyFrames m0 (wfCheckpointFramesLoop base idx m ks) k =
      if k ∈ ks ∧ (m k).isSome then m k else m0 k := by
  induction ks generalizing idx m0 with
  | nil => simp [wfCheckpointFramesLoop, wfApplyFrames]
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd; simp only [wfCheckpointFramesLoop]
    cases hmx : m x with
    | none =>
      rw [ih idx m0 hnd.2]; by_cases hkx : k = x
      · subst hkx; simp [hnd.1, hmx]
      · simp [List.mem_cons, hkx]
    | some v =>
      simp only [wfApplyFrames]; rw [ih (idx + 1) _ hnd.2]; by_cases hkx : k = x
      . subst hkx; simp [hnd.1, hmx]
      · simp [List.mem_cons, hkx]

/-- 29.9 Atomic checkpoint crash equivalence: replaying the compacted checkpoint frames over
    distinct keys `ks` (covering all occupied keys of `m`) recovers the exact same KV map `m`
    as the pre-rename log, so both pre-rename and post-rename crash states agree on every key. -/
theorem wf_checkpoint_crash_equiv (base : Nat) (m : Nat → Option WfTriple) (ks : List Nat)
    (hnd : ks.Nodup) (hcover : ∀ k, (m k).isSome → k ∈ ks) :
    ∀ k, wfApplyFrames (fun _ => none) (wfCheckpointFrames base m ks) k = m k := by
  intro k; rw [wfCheckpointFrames, wfCheckpointFramesLoop_apply base 0 m (fun _ => none) ks hnd k]
  cases hmk : m k with
  | none => simp
  | some v =>
    have hmem : k ∈ ks := hcover k (by simp [hmk])
    simp [hmem]

/-! ==========================================================================
    Section 30. Opt-In `JsonbGinIdx` & Covering-Tuple Exactness (`jsonb_gin.aln`)
    ========================================================================== -/

/-- Abstract AJNB v1 JSONB value faithfully distinguishing integers, integral floats,
    and non-integral floats so numeric canonicalization (`1 == 1.0`) is modeled directly. -/
inductive JVal where
  | jNull
  | jBool (b : Bool)
  | jInt (z : Int)
  | jFloatInt (z : Int)
  | jFloatFrac (bits : Nat)
  | jStr (s : String)
  | jArr (xs : List JVal)
  | jObj (kvs : List (String × JVal))
  deriving Repr

/-- Canonical scalar equality matching `scalar-node-eq?` in `lib/db/jsonb_gin.aln`. -/
def jScalarEq : JVal → JVal → Bool
  | .jNull, .jNull => true
  | .jBool a, .jBool b => a == b
  | .jInt a, .jInt b => a == b
  | .jInt a, .jFloatInt b => a == b
  | .jFloatInt a, .jInt b => a == b
  | .jFloatInt a, .jFloatInt b => a == b
  | .jFloatFrac a, .jFloatFrac b => a == b
  | .jStr a, .jStr b => a == b
  | _, _ => false

/-- Lookup the first value for key `k` in an object's field list. -/
def jObjGet (kvs : List (String × JVal)) (k : String) : Option JVal :=
  match kvs.find? (fun p => p.1 == k) with
  | none => none
  | some p => some p.2

/- Structural size of `JVal` for clean well-founded recursion on nested JSONB trees. -/
mutual
  def jValSize : JVal → Nat
    | .jArr xs => 1 + jListSize xs
    | .jObj kvs => 1 + jKvsSize kvs
    | _ => 1
  def jListSize : List JVal → Nat
    | [] => 0
    | x :: xs => 1 + jValSize x + jListSize xs
  def jKvsSize : List (String × JVal) → Nat
    | [] => 0
    | (_, v) :: kvs => 1 + jValSize v + jKvsSize kvs
end

private theorem jValSize_mem_list {x : JVal} {xs : List JVal} (h : x ∈ xs) :
    jValSize x < 1 + jListSize xs := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    simp only [jListSize]; rcases List.mem_cons.mp h with rfl | h'
    · omega
    · have := ih h'; omega

private theorem jValSize_mem_kvs {k : String} {v : JVal} {kvs : List (String × JVal)}
    (h : (k, v) ∈ kvs) : jValSize v < 1 + jKvsSize kvs := by
  induction kvs with
  | nil => cases h
  | cons kv rest ih =>
    cases kv with
    | mk k' v' =>
      simp only [jKvsSize]; rcases List.mem_cons.mp h with heq | h'
      · cases heq; omega
      · have := ih h'; omega

/- Recursive structural containment matching `node-contains?` in `lib/db/jsonb.aln`. -/
mutual
  def jNodeContains : JVal → JVal → Bool
    | .jObj dKvs, .jObj nKvs => jObjAllContains dKvs nKvs
    | .jArr dXs, .jArr nXs => jArrAllContains dXs nXs
    | d, n => jScalarEq d n
  def jObjAllContains (dKvs : List (String × JVal)) : List (String × JVal) → Bool
    | [] => true
    | (k, nv) :: rest =>
      (match jObjGet dKvs k with | none => false | some dv => jNodeContains dv nv) &&
        jObjAllContains dKvs rest
  def jArrAllContains (dXs : List JVal) : List JVal → Bool
    | [] => true
    | nv :: rest => jArrAnyContains dXs nv && jArrAllContains dXs rest
  def jArrAnyContains : List JVal → JVal → Bool
    | [], _ => false
    | dv :: rest, nv => jNodeContains dv nv || jArrAnyContains rest nv
end

/-- Top-level scalar predicate matching `tag < 6` in `jsonb.aln` / `jsonb_gin.aln`. -/
def jIsScalar : JVal → Bool
  | .jArr _ | .jObj _ => false
  | _ => true

/-- Top-level PostgreSQL `@>` containment matching `jsonb-contains?` in `lib/db/jsonb.aln`:
    top-level array also contains a top-level scalar equal to one of its elements. -/
def jContains (doc needle : JVal) : Bool :=
  match doc with
  | .jArr dXs =>
    if jIsScalar needle then jArrAnyContains dXs needle
    else jNodeContains doc needle
  | _ => jNodeContains doc needle

/-- Path step inside a JSONB document (`.` object field or `[` wildcard array element). -/
inductive GinStep where
  | field (k : String)
  | elem
  deriving DecidableEq, Repr

/-- Canonical leaf/container key extracted by `extract-hashes` in `jsonb_gin.aln`. -/
inductive GinLeaf where
  | lNull
  | lBool (b : Bool)
  | lInt (z : Int)
  | lFloatFrac (bits : Nat)
  | lStr (s : String)
  | lArr
  | lObj
  deriving DecidableEq, Repr

abbrev GinKey := List GinStep × GinLeaf

/- Extract all indexed keys from a document (`query? = false`) or required keys from a needle
   (`query? = true`), faithfully modeling `extract-hashes` in `jsonb_gin.aln`. -/
mutual
  def ginExtract (path : List GinStep) (query : Bool) : JVal → List GinKey
    | .jNull => [(path, .lNull)]
    | .jBool b => [(path, .lBool b)]
    | .jInt z => [(path, .lInt z)]
    | .jFloatInt z => [(path, .lInt z)]
    | .jFloatFrac bits => [(path, .lFloatFrac bits)]
    | .jStr s => [(path, .lStr s)]
    | .jArr xs =>
      (if !query || xs.isEmpty then [(path, .lArr)] else []) ++ ginExtractArr (path ++ [.elem]) query xs
    | .jObj kvs =>
      (if !query || kvs.isEmpty then [(path, .lObj)] else []) ++ ginExtractObj path query kvs
  def ginExtractArr (path : List GinStep) (query : Bool) : List JVal → List GinKey
    | [] => []
    | x :: xs => ginExtract path query x ++ ginExtractArr path query xs
  def ginExtractObj (path : List GinStep) (query : Bool) : List (String × JVal) → List GinKey
    | [] => []
    | (k, v) :: kvs => ginExtract (path ++ [.field k]) query v ++ ginExtractObj path query kvs
end

private theorem jObjGet_mem {kvs : List (String × JVal)} {k : String} {v : JVal}
    (h : jObjGet kvs k = some v) : (k, v) ∈ kvs := by
  simp only [jObjGet] at h
  cases hf : kvs.find? (fun p => p.1 == k) with
  | none => simp [hf] at h
  | some p =>
    simp only [hf, Option.some.injEq] at h; have hmem := List.mem_of_find?_eq_some hf; have heq := List.find?_some hf
    have hk : p.1 = k := eq_of_beq heq; cases p with | mk pk pv => simp only at hk h; subst hk; subst h; exact hmem

private theorem mem_ginExtractArr_iff (path : List GinStep) (query : Bool) (xs : List JVal) (key : GinKey) :
    key ∈ ginExtractArr path query xs ↔ ∃ x ∈ xs, key ∈ ginExtract path query x := by
  induction xs with
  | nil => simp [ginExtractArr]
  | cons a as ih =>
    simp only [ginExtractArr, List.mem_append, List.mem_cons, ih]; constructor
    · rintro (h | ⟨x, hx, hk⟩)
      · exact ⟨a, Or.inl rfl, h⟩
      · exact ⟨x, Or.inr hx, hk⟩
    · rintro ⟨x, rfl | hx, hk⟩
      · exact Or.inl hk
      · exact Or.inr ⟨x, hx, hk⟩

private theorem mem_ginExtractObj_iff (path : List GinStep) (query : Bool)
    (kvs : List (String × JVal)) (key : GinKey) :
    key ∈ ginExtractObj path query kvs ↔ ∃ k v, (k, v) ∈ kvs ∧ key ∈ ginExtract (path ++ [.field k]) query v := by
  induction kvs with
  | nil => simp [ginExtractObj]
  | cons kv rest ih =>
    cases kv with
    | mk k0 v0 =>
      simp only [ginExtractObj, List.mem_append, List.mem_cons, ih]; constructor
      · rintro (h | ⟨k, v, hmem, hk⟩)
        · exact ⟨k0, v0, Or.inl rfl, h⟩
        · exact ⟨k, v, Or.inr hmem, hk⟩
      · rintro ⟨k, v, heq | hmem, hk⟩
        · cases heq; exact Or.inl hk
        · exact Or.inr ⟨k, v, hmem, hk⟩

private theorem jArrAnyContains_iff (dXs : List JVal) (nv : JVal) :
    jArrAnyContains dXs nv = true ↔ ∃ dv ∈ dXs, jNodeContains dv nv = true := by
  induction dXs with
  | nil => simp [jArrAnyContains]
  | cons d ds ih =>
    simp only [jArrAnyContains, Bool.or_eq_true, List.mem_cons, ih]; constructor
    · rintro (h | ⟨dv, hdv, hc⟩)
      · exact ⟨d, Or.inl rfl, h⟩
      · exact ⟨dv, Or.inr hdv, hc⟩
    · rintro ⟨dv, rfl | hdv, hc⟩
      · exact Or.inl hc
      · exact Or.inr ⟨dv, hdv, hc⟩

private theorem jArrAllContains_iff (dXs nXs : List JVal) :
    jArrAllContains dXs nXs = true ↔ ∀ nv ∈ nXs, ∃ dv ∈ dXs, jNodeContains dv nv = true := by
  induction nXs with
  | nil => simp [jArrAllContains]
  | cons n ns ih =>
    simp only [jArrAllContains, Bool.and_eq_true, jArrAnyContains_iff, List.mem_cons, ih]; constructor
    · rintro ⟨h1, h2⟩ nv (rfl | hmem)
      · exact h1
      · exact h2 nv hmem
    . intro h; exact .intro (h n (Or.inl rfl)) (fun nv hnv => h nv (Or.inr hnv))

private theorem jObjAllContains_iff (dKvs nKvs : List (String × JVal)) :
    jObjAllContains dKvs nKvs = true ↔
      ∀ k nv, (k, nv) ∈ nKvs → ∃ dv, jObjGet dKvs k = some dv ∧ jNodeContains dv nv = true := by
  induction nKvs with
  | nil => simp [jObjAllContains]
  | cons kv rest ih =>
    cases kv with
    | mk k0 nv0 =>
      simp only [jObjAllContains, Bool.and_eq_true, List.mem_cons, ih]; constructor
      · rintro ⟨h1, h2⟩ k nv (heq | hmem)
        · cases heq
          cases hg : jObjGet dKvs k0 with
          | none => simp [hg] at h1
          | some dv => exact ⟨dv, rfl, by simpa [hg] using h1⟩
        · exact h2 k nv hmem
      . intro h; refine .intro ?_ (fun k nv hmem => h k nv (Or.inr hmem))
        cases (h k0 nv0 (Or.inl rfl)); rename_i dv h1_; cases h1_; rename_i hget hc; simp [hget, hc]

private theorem gin_extract_monotone_aux :
    ∀ (sz : Nat) (doc needle : JVal) (path : List GinStep),
      jValSize doc ≤ sz →
      jNodeContains doc needle = true →
      ∀ key ∈ ginExtract path true needle, key ∈ ginExtract path false doc := by
  intro sz
  induction sz with
  | zero => intro doc; cases doc <;> simp [jValSize]
  | succ sz' ih =>
    intro doc needle path hsz hcont key hmem
    cases doc with
    | jArr dXs =>
      cases needle with
      | jArr nXs =>
        simp only [ginExtract, Bool.not_true, Bool.false_or, List.mem_append] at hmem ⊢
        rcases hmem with hself | hsub
        . left; split at hself
          · simp at hself; simp [hself]
          · simp at hself
        · right
          rw [mem_ginExtractArr_iff] at hsub ⊢
          rcases hsub with ⟨nv, hnv, hkey⟩
          rw [jNodeContains, jArrAllContains_iff] at hcont
          rcases hcont nv hnv with ⟨dv, hdv, hcdv⟩
          have hdvSz : jValSize dv <= sz' := by have h1 := jValSize_mem_list hdv; simp only [jValSize] at hsz; omega
          exact ⟨dv, hdv, ih dv nv (path ++ [.elem]) hdvSz hcdv key hkey⟩
      | _ => simp [jNodeContains, jScalarEq] at hcont
    | jObj dKvs =>
      cases needle with
      | jObj nKvs =>
        simp only [ginExtract, Bool.not_true, Bool.false_or, List.mem_append] at hmem ⊢
        rcases hmem with hself | hsub
        . left; split at hself
          · simp at hself; simp [hself]
          · simp at hself
        · right
          rw [mem_ginExtractObj_iff] at hsub ⊢
          rcases hsub with ⟨nk, nv, hnv, hkey⟩
          rw [jNodeContains, jObjAllContains_iff] at hcont
          cases (hcont nk nv hnv); rename_i dv h1_; cases h1_; rename_i hget hcdv; have hdmem := jObjGet_mem hget
          have hdvSz : jValSize dv <= sz' := by have h1 := jValSize_mem_kvs hdmem; simp only [jValSize] at hsz; omega
          exact ⟨nk, dv, hdmem, ih dv nv (path ++ [.field nk]) hdvSz hcdv key hkey⟩
      | _ => simp [jNodeContains, jScalarEq] at hcont
    | _ => clear ih hsz; cases needle <;> simp [jNodeContains, jScalarEq] at hcont <;> simp_all [ginExtract]

/-- 30.1 Extraction monotonicity: if `jNodeContains doc needle = true`, every query key
    extracted from `needle` at `path` is present in the document keys of `doc` at `path`. -/
theorem gin_extract_monotone_contains (doc needle : JVal) (path : List GinStep)
    (hcont : jNodeContains doc needle = true) :
    ∀ key ∈ ginExtract path true needle, key ∈ ginExtract path false doc :=
  gin_extract_monotone_aux (jValSize doc) doc needle path (Nat.le_refl _) hcont

/-- Persistent `JsonbGinIdx` snapshot pairing document store with inverted postings. -/
structure GinIdx where
  docs : Nat → Option JVal
  postings : GinKey → List Nat

/-- Coherence invariant: a posting list for `k` contains `pk` iff `pk` is present and `k ∈ ginExtract [] false doc`. -/
def ginCoherent (idx : GinIdx) : Prop :=
  ∀ pk k, pk ∈ idx.postings k ↔ ∃ doc, idx.docs pk = some doc ∧ k ∈ ginExtract [] false doc

/-- Candidate generation matching `jsonb-gin-contains` (`gin-scalar-cands` for top-level scalars,
    intersection over `ginExtract [] true needle` for container needles). -/
def ginCandidates (idx : GinIdx) (needle : JVal) : List Nat :=
  if jIsScalar needle then
    match ginExtract [] true needle with
    | [(_, leaf)] => idx.postings ([], leaf) ++ idx.postings ([.elem], leaf)
    | _ => []
  else
    match ginExtract [] true needle with
    | [] => []
    | k0 :: ks => (idx.postings k0).filter fun pk => ks.all fun k => pk ∈ idx.postings k

private theorem ginExtract_query_nonempty_aux :
    ∀ (sz : Nat) (v : JVal) (p : List GinStep), jValSize v ≤ sz → ginExtract p true v ≠ [] := by
  intro sz
  induction sz with
  | zero => intro v; cases v <;> simp [jValSize]
  | succ sz' ih =>
    intro v p hsz
    cases v with
    | jArr xs =>
      cases xs with
      | nil => simp [ginExtract]
      | cons x xs' =>
        simp only [ginExtract, ginExtractArr, Bool.not_true, List.isEmpty_cons, Bool.false_or,
                   Bool.false_eq_true, ↓reduceIte, List.nil_append]
        intro h; have h1 : ginExtract (p ++ [.elem]) true x = [] := (List.append_eq_nil_iff.mp h).1
        have hxs : jValSize x <= sz' := by simp [jValSize, jListSize] at hsz; omega
        exact ih x (p ++ [.elem]) hxs h1
    | jObj kvs =>
      cases kvs with
      | nil => simp [ginExtract]
      | cons kv kvs' =>
        cases kv with
        | mk k0 v0 =>
          simp only [ginExtract, ginExtractObj, Bool.not_true, List.isEmpty_cons, Bool.false_or,
                     Bool.false_eq_true, ↓reduceIte, List.nil_append]
          intro h; have h1 : ginExtract (p ++ [.field k0]) true v0 = [] := (List.append_eq_nil_iff.mp h).1
          have hvs : jValSize v0 <= sz' := by simp [jValSize, jKvsSize] at hsz; omega
          exact ih v0 (p ++ [.field k0]) hvs h1
    | _ => simp [ginExtract]

private theorem ginExtract_query_nonempty (v : JVal) (p : List GinStep) :
    ginExtract p true v ≠ [] :=
  ginExtract_query_nonempty_aux (jValSize v) v p (Nat.le_refl _)

/-- 30.2 Zero false negatives: in any coherent `JsonbGinIdx`, if `docs pk = some doc` and
    `jContains doc needle = true`, then `pk ∈ ginCandidates idx needle`. -/
theorem gin_zero_false_negatives (idx : GinIdx) (hcoh : ginCoherent idx)
    (pk : Nat) (doc needle : JVal) (hdoc : idx.docs pk = some doc)
    (hcont : jContains doc needle = true) :
    pk ∈ ginCandidates idx needle := by
  by_cases hsc : jIsScalar needle = true
  · cases needle with
    | jArr _ | jObj _ => simp [jIsScalar] at hsc
    | jNull | jBool _ | jInt _ | jFloatInt _ | jFloatFrac _ | jStr _ =>
      simp only [ginCandidates, hsc, ↓reduceIte, ginExtract, List.mem_append]
      cases doc with
      | jArr dXs =>
        simp only [jContains, hsc, reduceIte, jArrAnyContains_iff] at hcont
        cases hcont; rename_i dv h1_; cases h1_; rename_i hdv hcdv; right; rw [hcoh]
        refine .intro (.jArr dXs) (.intro hdoc ?_); have hm := gin_extract_monotone_contains dv _ [.elem] hcdv
        simp only [ginExtract, Bool.not_false, Bool.true_or, reduceIte, List.mem_append, mem_ginExtractArr_iff]; right
        exact .intro dv (.intro hdv (hm _ (by simp [ginExtract])))
      | _ =>
        left; rw [hcoh]; refine .intro _ (.intro hdoc ?_); simp only [jContains] at hcont
        exact gin_extract_monotone_contains _ _ [] hcont _ (by simp [ginExtract])
  · have hscF : jIsScalar needle = false := by cases h : jIsScalar needle <;> simp_all
    have hnc : jNodeContains doc needle = true := by cases doc <;> simp_all [jContains]
    have hne : ginExtract [] true needle ≠ [] := ginExtract_query_nonempty needle []
    cases hq : ginExtract [] true needle with
    | nil => exact absurd hq hne
    | cons k0 ks =>
      simp only [ginCandidates, hscF, Bool.false_eq_true, ↓reduceIte, hq, List.mem_filter,
                 List.all_eq_true, decide_eq_true_eq]
      refine ⟨?_, ?_⟩
      · rw [hcoh]
        exact ⟨doc, hdoc, gin_extract_monotone_contains doc needle [] hnc k0 (hq ▸ List.mem_cons_self ..)⟩
      . intro k hk; rw [hcoh]
        exact ⟨doc, hdoc, gin_extract_monotone_contains doc needle [] hnc k (hq ▸ List.mem_cons_of_mem k0 hk)⟩

/- Fast-path leaf-only object verification matching `object-leaves-match?` in `jsonb_gin.aln`. -/
mutual
  def objectLeavesMatch : JVal → JVal → Bool
    | .jObj dKvs, .jObj nKvs => !nKvs.isEmpty && objectLeavesMatchKvs dKvs nKvs
    | d, n => if jIsScalar n then jScalarEq d n else false
  def objectLeavesMatchKvs (dKvs : List (String × JVal)) : List (String × JVal) → Bool
    | [] => true
    | (k, nv) :: rest =>
      (match jObjGet dKvs k with | none => false | some dv => objectLeavesMatch dv nv) &&
        objectLeavesMatchKvs dKvs rest
end

private theorem objectLeavesMatchKvs_iff (dKvs nKvs : List (String × JVal)) :
    objectLeavesMatchKvs dKvs nKvs = true ↔
      ∀ k nv, (k, nv) ∈ nKvs → ∃ dv, jObjGet dKvs k = some dv ∧ objectLeavesMatch dv nv = true := by
  induction nKvs with
  | nil => simp [objectLeavesMatchKvs]
  | cons kv rest ih =>
    cases kv with
    | mk k0 nv0 =>
      simp only [objectLeavesMatchKvs, Bool.and_eq_true, List.mem_cons, ih]; constructor
      · rintro ⟨h1, h2⟩ k nv (heq | hmem)
        · cases heq
          cases hg : jObjGet dKvs k0 with
          | none => simp [hg] at h1
          | some dv => exact ⟨dv, rfl, by simpa [hg] using h1⟩
        · exact h2 k nv hmem
      . intro h; refine .intro ?_ (fun k nv hmem => h k nv (Or.inr hmem))
        cases (h k0 nv0 (Or.inl rfl)); rename_i dv h1_; cases h1_; rename_i hget hc; simp [hget, hc]

private theorem gin_fast_path_sound_aux : forall (sz : Nat) (doc needle : JVal),
    jValSize doc <= sz -> objectLeavesMatch doc needle = true -> jNodeContains doc needle = true := by
  intro sz
  induction sz with
  | zero => intro doc; cases doc <;> simp [jValSize]
  | succ sz' ih =>
    intro doc needle hsz hfast
    cases doc with
    | jObj dKvs =>
      cases needle with
      | jObj nKvs =>
        simp only [objectLeavesMatch, Bool.and_eq_true, objectLeavesMatchKvs_iff] at hfast
        rw [jNodeContains, jObjAllContains_iff]; intro k nv hmem
        cases (hfast.2 k nv hmem); rename_i dv h1_; cases h1_; rename_i hget hsub
        have hdvSz : jValSize dv ≤ sz' := by
          have h1 := jValSize_mem_kvs (jObjGet_mem hget); simp only [jValSize] at hsz; omega
        exact ⟨dv, hget, ih dv nv hdvSz hsub⟩
      | _ => clear ih hsz; simp only [objectLeavesMatch] at hfast; split at hfast <;> simp_all [jScalarEq]
    | jArr _ => clear ih hsz; cases needle <;> simp_all [objectLeavesMatch, jIsScalar, jScalarEq]
    | _ => clear ih hsz; cases needle <;> simp_all [objectLeavesMatch, jIsScalar, jScalarEq, jNodeContains]

/-- 30.3 Fast-path soundness: whenever `objectLeavesMatch doc needle = true`, exact containment
    `jContains doc needle = true` holds (zero false positives from the scalar fast path). -/
theorem gin_fast_path_sound (doc needle : JVal) (hfast : objectLeavesMatch doc needle = true) :
    jContains doc needle = true := by
  have hnc := gin_fast_path_sound_aux (jValSize doc) doc needle (Nat.le_refl _) hfast
  cases doc with
  | jArr _ => cases needle <;> simp_all [objectLeavesMatch, jIsScalar, jScalarEq]
  | _ => simpa [jContains] using hnc

/-- Candidate verifier matching `verify-object-candidate?` + `verify-gin-cands` in `jsonb_gin.aln`. -/
def verifyGinCandidate (doc needle : JVal) : Bool :=
  (match needle with | .jObj _ => objectLeavesMatch doc needle | _ => false) || jContains doc needle

/-- Full `jsonb-gin-contains` query returning verified matching document IDs. -/
def ginContains (idx : GinIdx) (needle : JVal) : List Nat :=
  (ginCandidates idx needle).filter fun pk =>
    match idx.docs pk with
    | none => false
    | some doc => verifyGinCandidate doc needle

/-- 30.4 Zero false positives: every `pk ∈ ginContains idx needle` is backed by a live document
    satisfying exact `jContains doc needle = true` (covering both fast-path and fallback). -/
theorem gin_zero_false_positives (idx : GinIdx) (needle : JVal) (pk : Nat)
    (hmem : pk ∈ ginContains idx needle) :
    ∃ doc, idx.docs pk = some doc ∧ jContains doc needle = true := by
  simp only [ginContains, List.mem_filter] at hmem
  cases hdoc : idx.docs pk with
  | none => simp [hdoc] at hmem
  | some doc =>
    refine .intro doc (.intro rfl ?_); have hv : verifyGinCandidate doc needle = true := by simpa [hdoc] using hmem.2
    simp only [verifyGinCandidate, Bool.or_eq_true] at hv; rcases hv with hfast | hcont
    · cases needle with
      | jObj _ => exact gin_fast_path_sound doc _ hfast
      | _ => simp at hfast
    · exact hcont

/-- 30.5 Exact containment iff: in a coherent `JsonbGinIdx`, `ginContains` returns `pk`
    if and only if `docs pk = some doc` and `jContains doc needle = true`. -/
theorem gin_contains_exact_iff (idx : GinIdx) (hcoh : ginCoherent idx)
    (needle : JVal) (pk : Nat) :
    pk ∈ ginContains idx needle ↔ ∃ doc, idx.docs pk = some doc ∧ jContains doc needle = true := by
  constructor
  · exact gin_zero_false_positives idx needle pk
  · rintro ⟨doc, hdoc, hcont⟩
    simp only [ginContains, List.mem_filter, hdoc, verifyGinCandidate, hcont, Bool.or_true, and_true]
    exact gin_zero_false_negatives idx hcoh pk doc needle hdoc hcont

/-- Persistent `jsonb-gin-put`: returns a new `GinIdx` without mutating `idx`. -/
def ginPut (idx : GinIdx) (pk : Nat) (doc : JVal) : GinIdx :=
  let ks := ginExtract [] false doc
  { docs := fun id => if id = pk then some doc else idx.docs id,
    postings := fun k =>
      let base := (idx.postings k).filter (· != pk)
      if k ∈ ks then pk :: base else base }

/-- Persistent `jsonb-gin-del`: returns a new `GinIdx` removing `pk` without mutating `idx`. -/
def ginDel (idx : GinIdx) (pk : Nat) : GinIdx :=
  { docs := fun id => if id = pk then none else idx.docs id,
    postings := fun k => (idx.postings k).filter (· != pk) }

/-- 30.6 Persistent `ginPut` preserves coherence and leaves all other document IDs unchanged
    (the prior snapshot `idx` is immutable). -/
theorem gin_put_preserves_old_snapshot_and_coherence (idx : GinIdx) (hcoh : ginCoherent idx)
    (pk : Nat) (doc : JVal) :
    ginCoherent (ginPut idx pk doc) ∧
    (∀ id, id ≠ pk → (ginPut idx pk doc).docs id = idx.docs id) ∧
    (ginPut idx pk doc).docs pk = some doc := by
  refine ⟨?_, ?_, by simp [ginPut]⟩
  . intro id k; simp only [ginPut]; by_cases heq : id = pk
    . subst heq; split
      . rename_i hmem; simp [hmem]
      . rename_i hnot; simp [List.mem_filter, hnot]
    · split
      · simp only [List.mem_cons, List.mem_filter, bne_iff_ne, heq, false_or, ne_eq, not_false_eq_true,
                   and_true]
        exact hcoh id k
      . simp only [List.mem_filter, bne_iff_ne, heq, ne_eq, not_false_eq_true, and_true]; exact hcoh id k
  · intro id hne; simp [ginPut, hne]

/-- 30.7 Persistent `ginDel` preserves coherence, removes `pk` from `docs` and every posting,
    and leaves all other document IDs unchanged. -/
theorem gin_del_preserves_old_snapshot_and_removes_pk (idx : GinIdx) (hcoh : ginCoherent idx)
    (pk : Nat) :
    ginCoherent (ginDel idx pk) ∧
    (ginDel idx pk).docs pk = none ∧
    (∀ k, pk ∉ (ginDel idx pk).postings k) ∧
    (∀ id, id ≠ pk → (ginDel idx pk).docs id = idx.docs id) := by
  refine ⟨?_, by simp [ginDel], ?_, ?_⟩
  . intro id k; simp only [ginDel, List.mem_filter, bne_iff_ne]; by_cases heq : id = pk
    · subst heq; simp
    · simp [heq, hcoh id k]
  · intro k; simp [ginDel, List.mem_filter]
  · intro id hne; simp [ginDel, hne]

/-- Self-delimiting covering-tuple scalar token encoding matching `composite-scalar` in `jsonb_gin.aln`:
    tags 0/1/2 (1 token), tag 3 + canonical int (for both `jInt` and `jFloatInt`), tag 4 + float bits,
    tag 5 + length-prefixed string bytes; containers return `none`. -/
inductive CoverAtom where
  | tag (t : Nat)
  | iVal (z : Int)
  | fVal (bits : Nat)
  | sLen (n : Nat)
  | sChar (c : Char)
  deriving DecidableEq, Repr

def encCoverScalar : JVal → Option (List CoverAtom)
  | .jNull => some [.tag 0]
  | .jBool false => some [.tag 1]
  | .jBool true => some [.tag 2]
  | .jInt z => some [.tag 3, .iVal z]
  | .jFloatInt z => some [.tag 3, .iVal z]
  | .jFloatFrac bits => some [.tag 4, .fVal bits]
  | .jStr s => some ([.tag 5, .sLen s.toList.length] ++ s.toList.map CoverAtom.sChar)
  | .jArr _ | .jObj _ => none

/-- Concatenate self-delimiting scalar encodings for a multi-path covering tuple. -/
def encCoverTuple : List JVal → Option (List CoverAtom)
  | [] => some []
  | v :: vs =>
    match encCoverScalar v, encCoverTuple vs with
    | some a, some b => some (a ++ b)
    | _, _ => none

/-- 30.8 Integral-float canonicalization: `1` (`jInt z`) and `1.0` (`jFloatInt z`) produce
    byte-identical covering-tuple encodings. -/
theorem cover_integral_float_canonical (z : Int) :
    encCoverScalar (.jInt z) = encCoverScalar (.jFloatInt z) := by
  simp [encCoverScalar]

private theorem map_sChar_inj {a b : List Char} (h : a.map CoverAtom.sChar = b.map CoverAtom.sChar) : a = b := by
  induction a generalizing b with
  | nil => cases b with | nil => rfl | cons _ _ => simp at h
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys => simp only [List.map_cons, List.cons.injEq, CoverAtom.sChar.injEq] at h; rw [h.1, ih h.2]

private theorem encCoverScalar_prefix_det {v1 v2 : JVal} {a1 a2 rest1 rest2 : List CoverAtom}
    (h1 : encCoverScalar v1 = some a1) (h2 : encCoverScalar v2 = some a2) (heq : a1 ++ rest1 = a2 ++ rest2) :
    jScalarEq v1 v2 = true /\ rest1 = rest2 := by
  cases v1 with
  | jNull =>
    simp only [encCoverScalar, Option.some.injEq] at h1; subst h1
    cases v2 with
    | jNull => simp only [encCoverScalar, Option.some.injEq] at h2; subst h2; simp_all [jScalarEq]
    | jBool b => cases b <;> simp [encCoverScalar] at h2 <;> subst h2 <;> simp at heq
    | jInt _ | jFloatInt _ | jFloatFrac _ | jStr _ =>
      simp only [encCoverScalar, Option.some.injEq] at h2; subst h2; simp at heq
    | jArr _ | jObj _ => simp [encCoverScalar] at h2
  | jBool b1 =>
    cases b1 <;> simp only [encCoverScalar, Option.some.injEq] at h1 <;> subst h1
    · cases v2 with
      | jBool b2 => cases b2 <;> simp [encCoverScalar] at h2 <;> subst h2 <;> simp_all [jScalarEq]
      | jNull | jInt _ | jFloatInt _ | jFloatFrac _ | jStr _ =>
        simp only [encCoverScalar, Option.some.injEq] at h2; subst h2; simp at heq
      | jArr _ | jObj _ => simp [encCoverScalar] at h2
    · cases v2 with
      | jBool b2 => cases b2 <;> simp [encCoverScalar] at h2 <;> subst h2 <;> simp_all [jScalarEq]
      | jNull | jInt _ | jFloatInt _ | jFloatFrac _ | jStr _ =>
        simp only [encCoverScalar, Option.some.injEq] at h2; subst h2; simp at heq
      | jArr _ | jObj _ => simp [encCoverScalar] at h2
  | jInt z1 =>
    simp only [encCoverScalar, Option.some.injEq] at h1; subst h1
    cases v2 with
    | jInt z2 | jFloatInt z2 => simp only [encCoverScalar, Option.some.injEq] at h2; subst h2; simp_all [jScalarEq]
    | jBool b => cases b <;> simp [encCoverScalar] at h2 <;> subst h2 <;> simp at heq
    | jNull | jFloatFrac _ | jStr _ => simp only [encCoverScalar, Option.some.injEq] at h2; subst h2; simp at heq
    | jArr _ | jObj _ => simp [encCoverScalar] at h2
  | jFloatInt z1 =>
    simp only [encCoverScalar, Option.some.injEq] at h1; subst h1
    cases v2 with
    | jInt z2 | jFloatInt z2 => simp only [encCoverScalar, Option.some.injEq] at h2; subst h2; simp_all [jScalarEq]
    | jBool b => cases b <;> simp [encCoverScalar] at h2 <;> subst h2 <;> simp at heq
    | jNull | jFloatFrac _ | jStr _ => simp only [encCoverScalar, Option.some.injEq] at h2; subst h2; simp at heq
    | jArr _ | jObj _ => simp [encCoverScalar] at h2
  | jFloatFrac f1 =>
    simp only [encCoverScalar, Option.some.injEq] at h1; subst h1
    cases v2 with
    | jFloatFrac f2 => simp only [encCoverScalar, Option.some.injEq] at h2; subst h2; simp_all [jScalarEq]
    | jBool b => cases b <;> simp [encCoverScalar] at h2 <;> subst h2 <;> simp at heq
    | jNull | jInt _ | jFloatInt _ | jStr _ =>
      simp only [encCoverScalar, Option.some.injEq] at h2; subst h2; simp at heq
    | jArr _ | jObj _ => simp [encCoverScalar] at h2
  | jStr s1 =>
    simp only [encCoverScalar, Option.some.injEq] at h1; subst h1
    cases v2 with
    | jStr s2 =>
      simp only [encCoverScalar, Option.some.injEq] at h2; subst h2
      simp only [List.cons_append, List.nil_append, List.cons.injEq, CoverAtom.sLen.injEq, true_and] at heq
      have hlen : s1.toList.length = s2.toList.length := heq.1
      have hrest : s1.toList.map CoverAtom.sChar ++ rest1 = s2.toList.map CoverAtom.sChar ++ rest2 := by
        simpa [List.append_assoc] using heq.2
      have htake : (s1.toList.map CoverAtom.sChar).length = (s2.toList.map CoverAtom.sChar).length := by simp [hlen]
      have hparts := List.append_inj hrest htake; have hchars : s1.toList = s2.toList := map_sChar_inj hparts.1
      have hstr : s1 = s2 := String.ext hchars; exact .intro (by simp [jScalarEq, hstr]) hparts.2
    | jBool b => cases b <;> simp [encCoverScalar] at h2 <;> subst h2 <;> simp at heq
    | jNull | jInt _ | jFloatInt _ | jFloatFrac _ =>
      simp only [encCoverScalar, Option.some.injEq] at h2; subst h2; simp at heq
    | jArr _ | jObj _ => simp [encCoverScalar] at h2
  | jArr _ | jObj _ => simp [encCoverScalar] at h1

/-- Elementwise canonical scalar equivalence between two JSONB value tuples. -/
def jTupleCanonEq : List JVal → List JVal → Prop
  | [], [] => True
  | x :: xs, y :: ys => jScalarEq x y = true ∧ jTupleCanonEq xs ys
  | _, _ => False

/-- 30.9 Covering-tuple injectivity up to numeric canonicalization: if two scalar tuples encode
    to the same covering key, they have equal length and are elementwise canonically equal
    (`jScalarEq`, so distinct types, values, or string lengths can never collide). -/
theorem cover_tuple_injective_up_to_numeric_canon :
    ∀ (xs ys : List JVal) (bs : List CoverAtom),
      encCoverTuple xs = some bs →
      encCoverTuple ys = some bs →
      xs.length = ys.length ∧ jTupleCanonEq xs ys := by
  intro xs
  induction xs with
  | nil =>
    intro ys bs hx hy; simp only [encCoverTuple, Option.some.injEq] at hx; subst hx
    cases ys with
    | nil => exact ⟨rfl, trivial⟩
    | cons y ys' =>
      simp only [encCoverTuple] at hy
      cases hsy : encCoverScalar y with
      | none => simp [hsy] at hy
      | some ay =>
        cases hty : encCoverTuple ys' with
        | none => simp [hsy, hty] at hy
        | some bys =>
          simp only [hsy, hty, Option.some.injEq] at hy
          have hne : ay ≠ [] := by
            cases y <;> simp [encCoverScalar] at hsy; all_goals try (subst hsy; simp)
            rename_i b; cases b <;> simp at hsy <;> subst hsy <;> simp
          exact absurd (List.append_eq_nil_iff.mp hy).1 hne
  | cons x xs' ih =>
    intro ys bs hx hy; simp only [encCoverTuple] at hx
    cases hsx : encCoverScalar x with
    | none => simp [hsx] at hx
    | some ax =>
      cases htx : encCoverTuple xs' with
      | none => simp [hsx, htx] at hx
      | some bxs =>
        simp only [hsx, htx, Option.some.injEq] at hx
        cases ys with
        | nil =>
          simp only [encCoverTuple, Option.some.injEq] at hy; subst hy
          have hne : ax ≠ [] := by
            cases x <;> simp [encCoverScalar] at hsx; all_goals try (subst hsx; simp)
            rename_i b; cases b <;> simp at hsx <;> subst hsx <;> simp
          exact absurd (List.append_eq_nil_iff.mp hx).1 hne
        | cons y ys' =>
          simp only [encCoverTuple] at hy
          cases hsy : encCoverScalar y with
          | none => simp [hsy] at hy
          | some ay =>
            cases hty : encCoverTuple ys' with
            | none => simp [hsy, hty] at hy
            | some bys =>
              simp only [hsy, hty, Option.some.injEq] at hy; have heq : ax ++ bxs = ay ++ bys := hx.trans hy.symm
              have (.intro hhead htail) := encCoverScalar_prefix_det hsx hsy heq; subst htail
              have (.intro hlen hfa) := ih ys' bxs htx hty; exact .intro (by simp [hlen]) (.intro hhead hfa)

/-! ==========================================================================
    Section 31. Distributed Pipelined Group Commit, Paged Split/Merge,
                Follower Rejoin & Zero-Leak mTLS (`acr_dist_alnr*.aln`, `acr_alnr_client.aln`)
    ========================================================================== -/

/-- Held write inbox awaiting durability of `reqSeq` (matches `Held` in `acr_dist_alnr_node.aln`). -/
structure PipeHeld where
  reqId : Nat
  reqSeq : Nat
  deriving DecidableEq, Repr

/-- Pipelined group-commit state matching `Pipe` in `acr_dist_alnr_node.aln`. -/
structure PipeState where
  seqNow : Nat
  synced : Nat
  dsnapSeq : Option Nat
  held : List PipeHeld
  dead : Bool
  deriving DecidableEq, Repr

/-- Durable snapshot sequence used by `durable-snap` for pure reads. -/
def pipeDurableSnapSeq (p : PipeState) : Nat :=
  match p.dsnapSeq with
  | none => p.seqNow
  | some d => d

/-- Well-formedness invariant of `PipeState`: `synced <= seqNow`, and whenever `dsnapSeq = none`
    everything appended is already durable (`seqNow = synced`), otherwise `d <= synced`. -/
def pipeWf (p : PipeState) : Prop :=
  p.synced ≤ p.seqNow ∧
  match p.dsnapSeq with
  | none => p.seqNow = p.synced
  | some d => d ≤ p.synced

/-- 31.1 Pure reads served via `durable-snap` never observe a sequence higher than `synced`. -/
theorem pipe_durable_read_never_exceeds_synced (p : PipeState) (hwf : pipeWf p) :
    pipeDurableSnapSeq p ≤ p.synced := by
  rcases hwf with ⟨_, hd⟩
  cases h : p.dsnapSeq with
  | none => simp [pipeDurableSnapSeq, h] at hd ⊢; omega
  | some d => simp [pipeDurableSnapSeq, h] at hd ⊢; exact hd

/-- `on-synced` transition matching `acr_dist_alnr_node.aln`: on `rc < 0` fail-stop (`dead = true`)
    with status 4 for every held inbox; on `rc >= 0` release held inboxes with `reqSeq <= seq`. -/
def pipeOnSynced (p : PipeState) (seq : Nat) (rc : Int) :
    PipeState × List (Nat × Nat) :=
  if rc < 0 then
    ({ p with dsnapSeq := none, held := [], dead := true },
     p.held.map fun h => (h.reqId, 4))
  else
    let released := p.held.filter fun h => h.reqSeq ≤ seq
    let stillHeld := p.held.filter fun h => !(h.reqSeq ≤ seq)
    let dsnap' := if seq ≥ p.seqNow then none else some seq
    ({ p with synced := seq, dsnapSeq := dsnap', held := stillHeld },
     released.map fun h => (h.reqId, 0))

/-- 31.2 Held write replies are released with status 0 by `on-synced` if and only if
    `rc >= 0` and a held entry for `reqId` has its commit sequence covered by `NSynced seq`. -/
theorem pipe_held_released_only_after_synced (p : PipeState) (seq : Nat) (rc : Int) (reqId : Nat) :
    (reqId, 0) ∈ (pipeOnSynced p seq rc).2 ↔
      (¬ rc < 0 ∧ ∃ h ∈ p.held, h.reqId = reqId ∧ h.reqSeq ≤ seq) := by
  simp only [pipeOnSynced]; split
  . rename_i hneg; simp [hneg]
  · rename_i hok
    simp only [hok, not_false_eq_true, true_and, List.mem_map, List.mem_filter, decide_eq_true_eq,
               Prod.mk.injEq, and_true]
    constructor
    · rintro ⟨h', ⟨hm', hle'⟩, hid⟩; exact ⟨h', hm', hid, hle'⟩
    · rintro ⟨h', hm', hid, hle'⟩; exact ⟨h', ⟨hm', hle'⟩, hid⟩

/-- `serve-batch` fail-stop response: when `dead = true`, every request answers status `4`. -/
def pipeServeBatchStatus (p : PipeState) (reqIds : List Nat) : List (Nat × Nat) :=
  if p.dead then reqIds.map fun id => (id, 4) else reqIds.map fun id => (id, 0)

/-- 31.3 Fail-stop on `fdatasync` error or timeout (`rc < 0`): `on-synced` marks `dead = true`,
    answers every held inbox with status `4`, and every subsequent batch answers status `4`. -/
theorem pipe_sync_error_fail_stop (p : PipeState) (seq : Nat) (rc : Int) (hrc : rc < 0)
    (laterReqs : List Nat) :
    let (p', replies) := pipeOnSynced p seq rc
    p'.dead = true ∧
    p'.held = [] ∧
    (∀ r ∈ replies, r.2 = 4) ∧
    (∀ r ∈ pipeServeBatchStatus p' laterReqs, r.2 = 4) := by
  simp only [pipeOnSynced, hrc, ↓reduceIte, pipeServeBatchStatus, List.mem_map]
  refine ⟨trivial, trivial, ?_, ?_⟩
  · rintro r ⟨h, _, rfl⟩; rfl
  · rintro r ⟨id, _, rfl⟩; rfl

/-- Table-2 staged intent predicate (`not (null (txn-intents snap txid))`) and Table-4 2PC decision
    map (`decision snap txid`) matching `plan-prepare` / `plan-commit-la` / `plan-abort` in
    `lib/db/acr_dist_alnr_node.aln`:
    `some true` = committed (1), `some false` = abort tombstone (0), `none` = undecided (-1). -/
abbrev IntentTab := Nat → Bool
abbrev DecTab := Nat → Option Bool

/-- 1:1 model of `plan-commit-la` in `acr_dist_alnr_node.aln` (for valid header bounds):
    committed -> 0 (idempotent); abort tombstone -> 1; staged intents -> 2;
    else check writes (`0` commits `some true` in table 4, failure returns `checkStatus`). -/
def planCommitLaStatus (intents : IntentTab) (dec : DecTab) (txid : Nat)
    (writesOk : Bool) (checkStatus : Nat := 3) : Nat × DecTab :=
  match dec txid with
  | some true => (0, dec)
  | some false => (1, dec)
  | none =>
    if intents txid then (2, dec)
    else if writesOk then (0, fun t => if t = txid then some true else dec t)
    else (checkStatus, dec)

/-- 1:1 model of `plan-prepare` in `acr_dist_alnr_node.aln` (for valid header bounds):
    already-staged intents -> 0 (idempotent); any decision (`>= 0`, committed OR aborted tombstone)
    -> 3 (rejected); else check writes (`0` on success, `checkStatus` such as ownership/3 on failure). -/
def planPrepareStatus (intents : IntentTab) (dec : DecTab) (txid : Nat)
    (writesOk : Bool) (checkStatus : Nat := 3) : Nat :=
  if intents txid then 0
  else match dec txid with
  | some _ => 3
  | none => if writesOk then 0 else checkStatus

/-- 1:1 model of `plan-abort` in `acr_dist_alnr_node.aln`:
    if intents are staged -> drop intents and write NO tombstone (status 0);
    else if committed (`d = 1`) -> status 3 (refused);
    else if abort tombstone already exists (`d = 0`) -> status 0 (idempotent);
    else write abort tombstone `some false` in table 4 (status 0). -/
def planAbortStatus (intents : IntentTab) (dec : DecTab) (txid : Nat) :
    Nat × IntentTab × DecTab :=
  if intents txid then
    (0, (fun t => if t = txid then false else intents t), dec)
  else match dec txid with
  | some true => (3, intents, dec)
  | some false => (0, intents, dec)
  | none => (0, intents, fun t => if t = txid then some false else dec t)

/-- 31.4 Abort-tombstone fencing: once `planAbortStatus` aborts an undecided `txid` with no staged
    intents (writing tombstone `some false` in table 4), any late `PREPARE` is rejected with
    status 3, any late `COMMIT_LA` is rejected with status 1, and table 4 retains the tombstone. -/
theorem commit_la_fenced_by_abort_tombstone (intents : IntentTab) (dec : DecTab) (txid : Nat)
    (hnoIntent : intents txid = false) (hundec : dec txid = none) (writesOk : Bool) :
    let (stA, intents1, dec1) := planAbortStatus intents dec txid
    stA = 0 ∧
    intents1 txid = false ∧
    planPrepareStatus intents1 dec1 txid writesOk = 3 ∧
    (planCommitLaStatus intents1 dec1 txid writesOk).1 = 1 ∧
    (planCommitLaStatus intents1 dec1 txid writesOk).2 txid = some false := by
  simp [planAbortStatus, planPrepareStatus, planCommitLaStatus, hnoIntent, hundec]

/-- 31.5 Committed `COMMIT_LA` blocks late `ABORT`: once `planCommitLaStatus` records `some true`
    (with no staged intents), `planAbortStatus` refuses with status 3 and preserves the committed
    decision in table 4. -/
theorem commit_la_commit_blocks_late_abort (intents : IntentTab) (dec : DecTab) (txid : Nat)
    (hnoIntent : intents txid = false) (hundec : dec txid = none) :
    let (stC, dec1) := planCommitLaStatus intents dec txid true
    stC = 0 ∧
    (planAbortStatus intents dec1 txid).1 = 3 ∧
    (planAbortStatus intents dec1 txid).2.2 txid = some true := by
  simp [planCommitLaStatus, planAbortStatus, hnoIntent, hundec]

/-- Paged split/merge state: `src` and `dst` KV maps, moving interval `[lo, hi]`, and tracked
    `dirty` key set during the copy phase (matching `PAGE` + `IMPORT_PAGE` + `FREEZE` + `MIG_COMMIT`). -/
def inSpan (lo hi k : Nat) : Bool := lo ≤ k && k ≤ hi

/-- Initial copy of `[lo, hi]` from `src0` into `dst0` (disjoint from `[lo, hi]`). -/
def pagedCopy (src0 dst0 : Nat → Option Int) (lo hi : Nat) : Nat → Option Int :=
  fun k => if inSpan lo hi k then src0 k else dst0 k

/-- Apply tracked dirty-key delta from frozen `src1` onto `dstCopy`. -/
def pagedApplyDelta (src1 dstCopy : Nat → Option Int) (lo hi : Nat) (dirty : Nat → Bool) :
    Nat → Option Int :=
  fun k => if inSpan lo hi k && dirty k then src1 k else dstCopy k

/-- 31.6 Cursor-paginated copy + dirty-delta exactness: if every key in `[lo, hi]` mutated
    between `src0` and frozen `src1` is recorded in `dirty`, then after `pagedApplyDelta`
    the destination matches `src1` on EVERY key in `[lo, hi]` and preserves its own keys outside `[lo, hi]`. -/
theorem paged_move_dirty_delta_exact (src0 src1 dst0 : Nat → Option Int) (lo hi : Nat)
    (dirty : Nat → Bool)
    (htracked : ∀ k, inSpan lo hi k = true → src1 k ≠ src0 k → dirty k = true) :
    let dstFinal := pagedApplyDelta src1 (pagedCopy src0 dst0 lo hi) lo hi dirty
    (∀ k, inSpan lo hi k = true → dstFinal k = src1 k) ∧
    (∀ k, inSpan lo hi k = false → dstFinal k = dst0 k) := by
  constructor
  . intro k hin; simp only [pagedApplyDelta, pagedCopy, hin, Bool.true_and, reduceIte]
    cases hd : dirty k with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, reduceIte]; by_cases heq : src1 k = src0 k
      · exact heq.symm
      · exact absurd (htracked k hin heq) (by simp [hd])
  . intro k hout; simp [pagedApplyDelta, pagedCopy, hout]

/-- Sum of `(rowCount, valueSum)` over a finite key list `ks` for a shard map. -/
def shardStats (m : Nat → Option Int) : List Nat → Nat × Int
  | [] => (0, 0)
  | k :: ks =>
    let (c, s) := shardStats m ks
    match m k with
    | none => (c, s)
    | some v => (c + 1, s + v)

/-- Post-`MIG_COMMIT` + `DROP` maps: `dst` owns `[lo, hi]` (adopted from `src`), `src` drops `[lo, hi]`. -/
def srcAfterDrop (src : Nat → Option Int) (lo hi : Nat) : Nat → Option Int :=
  fun k => if inSpan lo hi k then none else src k

/-- 31.7 `MIG_COMMIT` + `DROP` conservation: when `dst0` has no pre-existing rows in `[lo, hi]`,
    moving `[lo, hi]` from `src` to `dst` strictly conserves total `(rows, sum)` across both shards. -/
theorem paged_move_mig_commit_conserves_rows_and_sum (src dst0 : Nat → Option Int)
    (lo hi : Nat) (ks : List Nat)
    (hdisj : ∀ k, inSpan lo hi k = true → dst0 k = none) :
    let dst1 := pagedCopy src dst0 lo hi
    let src1 := srcAfterDrop src lo hi
    (shardStats src1 ks).1 + (shardStats dst1 ks).1 = (shardStats src ks).1 + (shardStats dst0 ks).1 ∧
    (shardStats src1 ks).2 + (shardStats dst1 ks).2 = (shardStats src ks).2 + (shardStats dst0 ks).2 := by
  induction ks with
  | nil => simp [shardStats]
  | cons k rest ih =>
    simp only [shardStats, pagedCopy, srcAfterDrop]; by_cases hin : inSpan lo hi k = true
    . have hdstNone : dst0 k = none := hdisj k hin; simp only [hin, reduceIte, hdstNone]
      cases hsk : src k with | none => exact ih | some v => simp; omega
    · have hout : inSpan lo hi k = false := by cases h : inSpan lo hi k <;> simp_all
      simp only [hout, Bool.false_eq_true, reduceIte]; cases src k <;> cases dst0 k <;> simp <;> omega

/-- Follower `INSTALL` phase model matching `plan-install` in `acr_dist_alnr_node.aln`:
    phase 0 wipes to `seq = 0`, phase 1 stores pages with `seq = 0`, phase 2 adopts `primarySeq`. -/
inductive InstallPhase where
  | phase0Wipe
  | phase1Page
  | phase2Adopt (primarySeq : Nat)
  deriving DecidableEq, Repr

def installResultSeq : InstallPhase → Nat
  | .phase0Wipe => 0
  | .phase1Page => 0
  | .phase2Adopt s => s

/-- Promotion rule: candidate can win promotion over a peer with `peerSeq` only if `candSeq >= peerSeq`. -/
def canWinPromotion (candSeq peerSeq : Nat) : Bool := candSeq ≥ peerSeq

/-- 31.8 `REJOIN` / `INSTALL` phase 0..1 `seq = 0` safety: a half-installed rejoining replica
    in phase 0 or phase 1 can NEVER win promotion over any up-to-date follower (`followerSeq > 0`). -/
theorem rejoin_install_phase01_cannot_win_promotion (ph : InstallPhase) (followerSeq : Nat)
    (hph : ph = .phase0Wipe ∨ ph = .phase1Page) (hpos : followerSeq > 0) :
    installResultSeq ph = 0 ∧ canWinPromotion (installResultSeq ph) followerSeq = false := by
  rcases hph with rfl | rfl <;> simp [installResultSeq, canWinPromotion] <;> omega

/-- TLS connection FD lifecycle state modeling `read-loop` / `drop` in `acr_alnr_client.aln`. -/
structure TlsFdState where
  fdOpen : Bool
  closeCount : Nat
  deriving DecidableEq, Repr

/-- Close helper matching `drop` (`tls/acr-tls-close c` then return `none`). -/
def tlsDrop (st : TlsFdState) : TlsFdState × Option String :=
  ({ fdOpen := false, closeCount := st.closeCount + 1 }, none)

/-- All possible exit events of `read-loop` in `acr_alnr_client.aln`. -/
inductive TlsReadEvent where
  | okPayload (msg : String)
  | trailingBytes
  | timeout
  | readNilClosedByTlsRead
  | nonStringEof
  | oversizeHeader
  deriving DecidableEq, Repr

/-- Single exit transition of `read-loop`: note `acr-tls-read` returning `nil` already closed
    the underlying socket once; every other failure path calls `drop` exactly once. -/
def tlsReadExit (st : TlsFdState) : TlsReadEvent → TlsFdState × Option String
  | .okPayload msg => (st, some msg)
  | .trailingBytes => tlsDrop st
  | .timeout => tlsDrop st
  | .readNilClosedByTlsRead => ({ fdOpen := false, closeCount := st.closeCount + 1 }, none)
  | .nonStringEof => tlsDrop st
  | .oversizeHeader => tlsDrop st

/-- 31.9 Zero-FD-leak mTLS invariant: starting from an open connection (`fdOpen = true, closeCount = 0`),
    whenever `read-msg` returns `none` (on EOF, timeout, oversize, trailing bytes, or read error),
    the socket is closed (`fdOpen = false`) and closed EXACTLY ONCE (`closeCount = 1`). -/
theorem tls_read_msg_none_closes_exactly_once (ev : TlsReadEvent)
    (hnone : (tlsReadExit { fdOpen := true, closeCount := 0 } ev).2 = none) :
    let st' := (tlsReadExit { fdOpen := true, closeCount := 0 } ev).1
    st'.fdOpen = false ∧ st'.closeCount = 1 := by
  cases ev <;> simp [tlsReadExit, tlsDrop] at hnone ⊢

/-! ==========================================================================
    Section 32. Pure-AQL `ai_memory.aln` Hybrid Ranking &
                `dw_live_bridge.aln` Incremental HTAP Parity
    ========================================================================== -/

/-- Scoped memory item metadata matching `MemItem` in `lib/db/ai_memory.aln`. -/
structure MemItemM where
  pk : Nat
  ns : String
  mtag : String
  tsMs : Nat
  entities : List Nat
  deriving DecidableEq, Repr

/-- Per-namespace + optional-metadata graph scope matching `GraphScope` in `ai_memory.aln`:
    two items share a 2-hop entity path ONLY if they belong to the same `(ns, mtag)` bucket
    when metadata filtering is active (and always within the same `ns`). -/
def memInScope (qNs : Option String) (qTag : Option String) (m : MemItemM) : Bool :=
  (match qNs with | none => true | some ns => m.ns == ns) &&
  (match qTag with | none => true | some mt => m.mtag == mt)

/-- Compute 1-hop / 2-hop graph boost for candidate `m` within scoped items `corpus`. -/
def memGraphHops (corpus : List MemItemM) (qNs qTag : Option String)
    (seeds : List Nat) (m : MemItemM) : Nat :=
  if !memInScope qNs qTag m then 0
  else if m.entities.any (fun e => e ∈ seeds) then 1
  else
    let inScopeItems := corpus.filter fun x =>
      x.ns == m.ns && (match qTag with | none => true | some mt => x.mtag == mt)
    if inScopeItems.any (fun bridge =>
        bridge.entities.any (fun e => e ∈ seeds) &&
        bridge.entities.any (fun e => e ∈ m.entities)) then 2
    else 0

/-- 32.1 Namespace and metadata graph-boost isolation: any item outside the requested namespace
    or metadata scope receives 0 graph hops (neither 1-hop nor 2-hop ever leaks across scopes). -/
theorem ai_mem_graph_namespace_meta_isolation (corpus : List MemItemM)
    (qNs qTag : Option String) (seeds : List Nat) (m : MemItemM)
    (hout : memInScope qNs qTag m = false) :
    memGraphHops corpus qNs qTag seeds m = 0 := by
  simp [memGraphHops, hout]

/-- Non-negative elapsed age in ms matching `(imax 0 (fx- now-ms ts-ms))` in `ai_memory.aln`. -/
def memAge (nowMs tsMs : Nat) : Nat :=
  if nowMs ≥ tsMs then nowMs - tsMs else 0

/-- Rational monotone decay proxy `1000000 / (1000 + lam * age)` for the floating-point
    exponential recency term `exp(-lam * age)` in `ai_memory.aln`. -/
def memDecayScaled (lam age : Nat) : Nat :=
  1000000 / (1000 + lam * age)

/-- 32.2 Future-timestamp clamping (under the rational monotone decay proxy `memDecayScaled`):
    any memory with `tsMs >= nowMs` has age 0 and maximal recency proxy value 1000. -/
theorem ai_mem_future_timestamp_clamped_zero (nowMs tsMs lam : Nat) (hfut : tsMs ≥ nowMs) :
    memAge nowMs tsMs = 0 ∧ memDecayScaled lam (memAge nowMs tsMs) = 1000 := by
  have hage : memAge nowMs tsMs = 0 := by simp only [memAge]; split <;> omega
  simp [hage, memDecayScaled]

/-- 32.3 Recency decay monotonicity (under the rational monotone decay proxy `memDecayScaled`):
    older memories (`age1 <= age2`) never score higher than newer memories. -/
theorem ai_mem_recency_decay_monotone (lam age1 age2 : Nat) (hle : age1 ≤ age2) :
    memDecayScaled lam age2 ≤ memDecayScaled lam age1 := by
  simp only [memDecayScaled]
  have hden : 1000 + lam * age1 ≤ 1000 + lam * age2 := by
    have hm : lam * age1 <= lam * age2 := Nat.mul_le_mul_left lam hle; omega
  exact Nat.div_le_div_left hden (by omega)

/-- Ranked memory hit matching `MemHit` + `better` (`score desc, pk asc`) in `ai_memory.aln`. -/
structure MemHitM where
  pk : Nat
  score : Int
  deriving DecidableEq, Repr

def memBetter (a b : MemHitM) : Bool :=
  a.score > b.score || (a.score == b.score && a.pk < b.pk)

/-- 32.4 Deterministic strict total order on `(score desc, pk asc)`: `memBetter` is irreflexive,
    transitive, and trichotomous on distinct hits. -/
theorem ai_mem_better_strict_total_order :
    (∀ a, memBetter a a = false) ∧
    (∀ a b c, memBetter a b = true → memBetter b c = true → memBetter a c = true) ∧
    (∀ a b, a ≠ b → memBetter a b = true ∨ memBetter b a = true) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a; simp [memBetter]
  · intro a b c hab hbc
    simp only [memBetter, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hab hbc ⊢
    omega
  · intro ⟨pa, sa⟩ ⟨pb, sb⟩ hne
    simp only [memBetter, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]; by_cases hs : sa = sb
    · subst hs
      have hp : pa ≠ pb := fun h => hne (by rw [h])
      omega
    · omega

/-- Episode fork/merge model matching `mem-fork-episode` / `mem-commit-episode` in `ai_memory.aln`. -/
abbrev MemMap := Nat → Option Int

structure MemEpisode where
  base : MemMap
  head : MemMap

/-- 3-way episode commit outcome matching `MemCommit` (`MemCommitted` / `MemConflicted`). -/
inductive MemCommitRes where
  | committed (merged : MemMap)
  | conflicted (keys : List Nat)

/-- Pure 3-way merge over keys `ks`: conflicts if both parent and episode changed `k` differently. -/
def memMergeKeys (base parent ep : MemMap) (ks : List Nat) : MemCommitRes :=
  let conflicts := ks.filter fun k =>
    parent k != base k && ep k != base k && parent k != ep k
  if !conflicts.isEmpty then .conflicted conflicts
  else .committed fun k =>
    if ep k != base k then ep k else parent k

/-- 32.5 O(1) episode fork isolation: mutating a forked episode (`epHead'`) never alters
    the parent `MemSpace` snapshot `parent`. -/
theorem ai_mem_fork_episode_isolated (parent : MemMap) (pk : Nat) (v : Int) :
    let ep : MemEpisode := { base := parent, head := parent }
    let ep' : MemEpisode := { ep with head := fun k => if k = pk then some v else ep.head k }
    ep'.base = parent ∧ ∀ k, k ≠ pk → ep'.head k = parent k := by
  refine .intro rfl ?_; intro k hne; simp [hne]

/-- 32.6 Conflict-free commit atomicity: if any key in `ks` was modified to distinct values in
    both `parent` and `episode`, `memMergeKeys` returns `conflicted` (zero partial publication). -/
theorem ai_mem_commit_episode_conflict_no_partial_mutation (base parent ep : MemMap)
    (ks : List Nat) (k : Nat) (hk : k ∈ ks)
    (hp : parent k ≠ base k) (he : ep k ≠ base k) (hd : parent k ≠ ep k) :
    ∃ cs, memMergeKeys base parent ep ks = .conflicted cs ∧ k ∈ cs := by
  unfold memMergeKeys
  have hmem : k ∈ ks.filter (fun x => parent x != base x && ep x != base x && parent x != ep x) := by
    simp only [List.mem_filter, Bool.and_eq_true, bne_iff_ne]; exact .intro hk (.intro (.intro hp he) hd)
  have hne : (!(ks.filter (fun x => parent x != base x && ep x != base x && parent x != ep x)).isEmpty) = true := by
    cases h : ks.filter (fun x => parent x != base x && ep x != base x && parent x != ep x) with
    | nil => simp [h] at hmem
    | cons _ _ => rfl
  refine .intro _ (.intro ?_ hmem); simp [hne]

/-- Signed 512-PK partition function matching `(fxshr pk 9)` in `lib/db/dw_live_bridge.aln`:
    floor division by 512 (`Int.ediv pk 512`), with partition bounds `[key * 512, key * 512 + 511]`. -/
def dwPart (pk : Int) : Int := pk / 512

/-- 32.7 Signed 512-PK partition cover and disjointness: every signed `pk : Int` falls inside
    `[dwPart pk * 512, dwPart pk * 512 + 511]`, and two keys share a partition iff their
    512-PK bucket intervals are identical. -/
theorem dw_partition_cover_and_disjoint (pk1 pk2 : Int) :
    (dwPart pk1 * 512 ≤ pk1 ∧ pk1 ≤ dwPart pk1 * 512 + 511) ∧
    (dwPart pk1 = dwPart pk2 ↔ dwPart pk1 * 512 ≤ pk2 ∧ pk2 ≤ dwPart pk1 * 512 + 511) := by
  simp only [dwPart]; omega

/-- Snapshot header metadata checked by `validate-next` in `lib/db/dw_live_bridge.aln`. -/
structure DwSnapMeta where
  uuid : String
  lsn : Nat
  txId : Nat
  schemaId : Nat
  deriving DecidableEq, Repr

/-- Exact `validate-next` predicate from `dw_live_bridge.aln`. -/
def dwValidateNext (old next : DwSnapMeta) : Bool :=
  old.uuid == next.uuid && next.lsn > old.lsn && next.txId > old.txId && old.schemaId == next.schemaId

/-- 32.8 `validate-next` enforces strict LSN and tx-id monotonicity plus UUID and schema identity. -/
theorem dw_validate_next_enforces_strict_lsn_tx_mono (old next : DwSnapMeta)
    (hok : dwValidateNext old next = true) :
    old.uuid = next.uuid ∧ old.lsn < next.lsn ∧ old.txId < next.txId ∧ old.schemaId = next.schemaId := by
  simp only [dwValidateNext, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
  exact ⟨hok.1.1.1, hok.1.1.2, hok.1.2, hok.2⟩

/-- Partitioned warehouse representation: each partition key maps to its `(COUNT, SUM)` aggregate. -/
def dwPartAgg (snap : Int → Option Int) (ks : List Int) (p : Int) : Nat × Int :=
  (ks.filter (fun k => dwPart k == p)).foldl
    (fun (c, s) k => match snap k with | none => (c, s) | some v => (c + 1, s + v))
    (0, 0)

/-- Full snapshot ingest `(COUNT, SUM)` across all keys `ks`. -/
def dwFullAgg (snap : Int → Option Int) (ks : List Int) : Nat × Int :=
  ks.foldl
    (fun (c, s) k => match snap k with | none => (c, s) | some v => (c + 1, s + v))
    (0, 0)

/-- Incremental dirty-partition update: reuse cached `oldAgg p` for clean partitions and
    recompute `dwPartAgg newSnap ks p` only for dirty partitions. -/
def dwIncPartAgg (oldSnap newSnap : Int → Option Int) (ks : List Int)
    (dirty : Int → Bool) (p : Int) : Nat × Int :=
  if dirty p then dwPartAgg newSnap ks p else dwPartAgg oldSnap ks p

private theorem foldl_agg_congr (f g : Int → Option Int) (ks : List Int) (acc : Nat × Int)
    (h : ∀ k ∈ ks, f k = g k) :
    ks.foldl (fun (c, s) k => match f k with | none => (c, s) | some v => (c + 1, s + v)) acc =
    ks.foldl (fun (c, s) k => match g k with | none => (c, s) | some v => (c + 1, s + v)) acc := by
  induction ks generalizing acc with
  | nil => rfl
  | cons k rest ih =>
    simp only [List.foldl_cons]; have hk : f k = g k := h k (List.mem_cons_self ..); rw [hk]
    exact ih _ (fun x hx => h x (List.mem_cons_of_mem k hx))

/-- 32.9 Incremental dirty-partition rebuild exact parity: if every key whose value changed
    between `oldSnap` and `newSnap` marks its partition `dwPart k` as dirty, then EVERY
    partition's `(COUNT, SUM)` under `dwIncPartAgg` is bit-identical to full rebuild `dwPartAgg newSnap`. -/
theorem dw_incremental_dirty_rebuild_exact_parity (oldSnap newSnap : Int → Option Int)
    (ks : List Int) (dirty : Int → Bool)
    (hdirty : ∀ k ∈ ks, oldSnap k ≠ newSnap k → dirty (dwPart k) = true) :
    ∀ p, dwIncPartAgg oldSnap newSnap ks dirty p = dwPartAgg newSnap ks p := by
  intro p; simp only [dwIncPartAgg]
  cases hd : dirty p with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, reduceIte, dwPartAgg]; apply foldl_agg_congr; intro k hk
    simp only [List.mem_filter, beq_iff_eq] at hk; by_cases heq : oldSnap k = newSnap k
    · exact heq
    . have hdp := hdirty k hk.1 heq; rw [hk.2] at hdp; exact absurd hdp (by simp [hd])

/-! ==========================================================================
    Section 33. Modular Import-Graph Allowlist & Affine Wasm Staging
                (`w12_lite_import_gate_test.aln`, `embed_lite_wasm.aln`, `embed_wasm_host_rows.aln`)
    ========================================================================== -/

/-- Module import graph (`mod -> direct imported modules`) matching `build-graph-loop` in
    `tests/db/w12_lite_import_gate_test.aln`. -/
abbrev ImpGraph := String → List String

/-- Inductive transitive reachability (`1+` import hops) matching `transitive-imports`. -/
inductive ImpReach (g : ImpGraph) : String → String → Prop where
  | direct {a b : String} (h : b ∈ g a) : ImpReach g a b
  | step {a b c : String} (h1 : b ∈ g a) (h2 : ImpReach g b c) : ImpReach g a c

/-- Strict fail-closed allowlist closure: every allowed module imports only allowed modules. -/
def allowlistClosed (g : ImpGraph) (allowed : String → Prop) : Prop :=
  ∀ m, allowed m → ∀ d ∈ g m, allowed d

/-- 33.1 Transitive closure soundness: if `allowed` is closed under `g`, then any module
    transitively reachable in ANY number of hops from an allowed module is itself allowed. -/
theorem import_allowlist_transitive_closure (g : ImpGraph) (allowed : String → Prop)
    (hclosed : allowlistClosed g allowed) {a b : String}
    (ha : allowed a) (hreach : ImpReach g a b) :
    allowed b := by
  induction hreach with | direct h => exact hclosed _ ha _ h | step h1 _ ih => exact ih (hclosed _ ha _ h1)

/-- 33.2 Heavy optional modules (`dw.*`, `acr_raft`, `db.ai_memory`, etc.) outside
    a closed core allowlist are unreachable in ANY number of hops from any core/lite module. -/
theorem import_disallowed_heavy_unreachable (g : ImpGraph) (allowed : String → Prop)
    (hclosed : allowlistClosed g allowed) (core heavy : String)
    (hcore : allowed core) (hheavy : ¬ allowed heavy) :
    ¬ ImpReach g core heavy :=
  fun hr => hheavy (import_allowlist_transitive_closure g allowed hclosed hcore hr)

/-- 33.3 `acr_net` isolation: if the non-server core allowlist excludes `acr_net` and is closed
    under `g`, no pure or embedded module in that allowlist can transitively reach `acr_net`. -/
theorem import_acr_net_isolated_from_embedded (g : ImpGraph) (allowedNonServer : String → Prop)
    (hclosed : allowlistClosed g allowedNonServer)
    (hnoNet : ¬ allowedNonServer "acr_net") (m : String) (hm : allowedNonServer m) :
    ¬ ImpReach g m "acr_net" :=
  import_disallowed_heavy_unreachable g allowedNonServer hclosed m "acr_net" hm hnoNet

/-- Shared Wasm row cap (`max-rows = 200000`) from `lib/db/embed_wasm_accounts.aln`. -/
def wasmMaxRows : Nat := 200000

/-- Staged account row `(pk, bal, code)`. -/
structure WasmRow where
  pk : Int
  bal : Int
  code : Int
  deriving DecidableEq, Repr

/-- Affine staging buffer matching `alndb-wasm-begin` / `alndb-wasm-stage-insert` in `embed_lite_wasm.aln`. -/
structure WasmStageBuf where
  poisoned : Bool
  rows : List WasmRow
  deriving DecidableEq, Repr

def wasmStageInsert (buf : WasmStageBuf) (r : WasmRow) : WasmStageBuf :=
  if buf.poisoned || buf.rows.length ≥ wasmMaxRows then
    { buf with poisoned := true }
  else
    { poisoned := false, rows := buf.rows ++ [r] }

/-- Committed snapshot map for accounts table. -/
abbrev WasmSnap := Int → Option WasmRow

/-- True when a row list contains duplicate PKs or collides with an existing PK in `snap`. -/
def wasmHasConflict (snap : WasmSnap) (rows : List WasmRow) : Bool :=
  !(rows.map (·.pk)).Nodup || rows.any (fun r => (snap r.pk).isSome)

/-- Atomic transactional commit matching `alndb-wasm-commit` in `embed_lite_wasm.aln`. -/
def wasmCommit (snap : WasmSnap) (buf : WasmStageBuf) : Option WasmSnap :=
  if buf.poisoned then none
  else if buf.rows.isEmpty then some snap
  else if buf.rows.length > wasmMaxRows then none
  else if wasmHasConflict snap buf.rows then none
  else some (buf.rows.foldl (fun s r => fun k => if k = r.pk then some r else s k) snap)

/-- Transactional rollback matching `alndb-wasm-rollback`. -/
def wasmRollback (snap : WasmSnap) (_buf : WasmStageBuf) : WasmSnap := snap

/-- 33.4 Staging overflow poisons the buffer and causes `wasmCommit` to abort with `none`. -/
theorem wasm_stage_overflow_poisons_and_aborts_commit (snap : WasmSnap)
    (buf : WasmStageBuf) (r : WasmRow) (hover : buf.rows.length ≥ wasmMaxRows) :
    let buf' := wasmStageInsert buf r
    buf'.poisoned = true ∧ wasmCommit snap buf' = none := by
  simp [wasmStageInsert, wasmCommit, hover]

/-- 33.5 Duplicate-PK atomic abort: if a staged batch has either an internal duplicate PK or
    a PK already present in `snap`, `wasmCommit` returns `none` (zero partial mutation). -/
theorem wasm_commit_dup_pk_atomic_abort (snap : WasmSnap) (buf : WasmStageBuf)
    (hne : buf.rows ≠ [])
    (hdup : ¬ (buf.rows.map (·.pk)).Nodup ∨ ∃ r ∈ buf.rows, (snap r.pk).isSome = true) :
    wasmCommit snap buf = none := by
  simp only [wasmCommit]; by_cases hp : buf.poisoned = true
  · simp [hp]
  · have hneB : buf.rows.isEmpty = false := by cases h : buf.rows <;> simp_all
    simp only [hp, hneB, Bool.false_eq_true, reduceIte]; split
    · rfl
    · have hconf : wasmHasConflict snap buf.rows = true := by
        simp only [wasmHasConflict, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.any_eq_true]
        exact hdup
      simp [hconf]

/-- 33.6 Rollback bit-identity: `wasmRollback` consumes any staged buffer while leaving
    the committed `DbSnap` completely identical for every key. -/
theorem wasm_rollback_leaves_snap_identical (snap : WasmSnap) (buf : WasmStageBuf) :
    wasmRollback snap buf = snap ∧ ∀ k, wasmRollback snap buf k = snap k := by
  exact ⟨rfl, fun _ => rfl⟩

/-- Exact `row-span?` and `stage-row` validation from `lib/db/embed_wasm_host_rows.aln`. -/
def wasmRowSpanOk (ptr endOff : Int) : Bool :=
  ptr > 0 && ptr ≤ 4294967296 - endOff && ptr % 8 == 0

def wasmStageRowCheck (ptr idx : Int) : Bool :=
  0 ≤ idx && idx < 200000 && wasmRowSpanOk ptr ((idx + 1) * 24)

/-- 33.7 `alndb_stage_row` rejects null (`ptr <= 0`), misaligned (`ptr % 8 ≠ 0`), out-of-range
    indices, and 4 GiB wasm32 linear-memory wrap-around pointers. -/
theorem wasm_stage_row_rejects_null_misaligned_oob (ptr idx : Int)
    (hok : wasmStageRowCheck ptr idx = true) :
    ptr > 0 ∧ ptr % 8 = 0 ∧ 0 ≤ idx ∧ idx < 200000 ∧ ptr + (idx + 1) * 24 ≤ 4294967296 := by
  simp only [wasmStageRowCheck, wasmRowSpanOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok; omega

/-- 33.8 Non-overlapping 24-byte host staging spans: distinct valid row indices write to
    completely disjoint 24-byte regions of wasm32 linear memory. -/
theorem wasm_stage_row_non_overlapping_24b (ptr idx1 idx2 : Int) (hne : idx1 ≠ idx2) :
    (ptr + idx1 * 24 + 24 ≤ ptr + idx2 * 24) ∨ (ptr + idx2 * 24 + 24 ≤ ptr + idx1 * 24) := by
  omega

/-! ==========================================================================
    SECTION 34: Pager Write-Buffer, No-WAL Crash Barrier, Mmap Error Fencing
                & 16 MiB Pool Budget
    (`lib/db/pager.aln`, `pager_wb.aln`, `pager_mmap.aln`)
    ========================================================================== -/

/-- State of an `db.pager` handle with bounded write buffer (`pager-open-wb`)
    and optional read-only mmap (`pager-mmap-open`). -/
structure W13WbPager where
  tree    : Int → Option Int
  wb      : Int → Option Int
  wbCount : Nat
  err     : Nat
  mapped  : Bool

/-- Blind write into the bounded write buffer (`stage-put-in`), no-op when fenced (`err ≠ 0`). -/
def w13WbPut (s : W13WbPager) (k v : Int) : W13WbPager :=
  if s.err ≠ 0 then s
  else
    { s with
      wb := fun x => if x == k then some v else s.wb x
      wbCount := if (s.wb k).isSome then s.wbCount else s.wbCount + 1 }

/-- Flush the write buffer into the B+Tree (`stage-flush` / `pager-wb-flush`). -/
def w13WbFlush (s : W13WbPager) : W13WbPager :=
  if s.err ≠ 0 then s
  else
    { s with
      tree := fun x => match s.wb x with | some v => some v | none => s.tree x
      wb := fun _ => none
      wbCount := 0 }

/-- Point lookup (`pager-get`): fenced on `err ≠ 0`, else checks write buffer before tree. -/
def w13WbGet (s : W13WbPager) (k : Int) : Option Int :=
  if s.err ≠ 0 then none
  else match s.wb k with
       | some v => some v
       | none => s.tree k

/-- Sum of values over keys `ks` via `w13WbGet` (models flush-on-scan parity). -/
def w13WbRangeSum (s : W13WbPager) : List Int → Int
  | [] => 0
  | k :: ks => (match w13WbGet s k with | some v => v | none => 0) + w13WbRangeSum s ks

/-- Exact 1:1 model of `pager-mmap-get` in `lib/db/pager_mmap.aln`:
    when `err ≠ 0` it skips `pager-wb-probe` and `mapped-p`, returning `none`
    so buffered rows are never leaked after an I/O error. -/
def w13PagerMmapGet (s : W13WbPager) (k : Int) : Option Int :=
  if s.err ≠ 0 then none
  else if s.wbCount > 0 then
    match s.wb k with
    | some v => some v
    | none => s.tree k
  else s.tree k

/-- State of a `pager-nowal` checkpoint group (`nowal-group` in `lib/db/pager.aln`). -/
structure W13NowalState where
  diskCkpt     : Int → Option Int
  walCommitted : Option (Int → Option Int)
  memState     : Int → Option Int
  err          : Nat

/-- Exact `nowal-group` barrier: `fd-fdatasync` runs BEFORE logging/syncing the WAL block;
    if `fdatasyncOk = false`, `PG-ERR-IO` is set and `walCommitted` is untouched. -/
def w13NowalGroupStep (s : W13NowalState) (fdatasyncOk : Bool) : W13NowalState :=
  if !fdatasyncOk then
    { s with err := 1 }
  else
    { s with walCommitted := some s.memState }

/-- Crash recovery under `pager-nowal`: committed WAL block if present, else pre-session checkpoint. -/
def w13NowalRecover (s : W13NowalState) : Int → Option Int :=
  match s.walCommitted with
  | some m => m
  | none   => s.diskCkpt

/-- Exact write-buffer word count `8 + 4 * s` (`stage-words` in `lib/db/pager_gap.aln`). -/
def w13StageWords (s : Nat) : Nat := 8 + 4 * s

/-- Exact `stage-fit` from `lib/db/pager_wb.aln`: halve `s` until `8 + 4 * s ≤ (cap / 8) * 512`
    or `s ≤ 16`. -/
def w13StageFit (cap : Nat) : Nat → Nat
  | s =>
    if _h : s ≤ 16 ∨ w13StageWords s ≤ (cap / 8) * 512 then s
    else w13StageFit cap (s / 2)
termination_by s => s
decreasing_by omega

/-- Exact `stage-size` from `lib/db/pager_wb.aln`: 0 below 64 frames, else `stage-fit cap s0`. -/
def w13StageSize (cap s0 : Nat) : Nat :=
  if cap < 64 then 0 else w13StageFit cap s0

/-- Exact borrowed frame count `wbk` from `pager-open-wb` (`lib/db/pager.aln`):
    0 when `stage-size = 0`, else `(stage-words s + 511) / 512`. -/
def w13StageFrames (cap s0 : Nat) : Nat :=
  let s := w13StageSize cap s0
  if s = 0 then 0 else (w13StageWords s + 511) / 512

/-- Remaining live B+Tree frames in the `cap`-frame pool when the write buffer is active. -/
def w13LiveFrames (cap s0 : Nat) : Nat :=
  cap - w13StageFrames cap s0

/-- Borrowed write-buffer byte footprint (`4096` bytes per 512-word page frame). -/
def w13StageBytes (cap s0 : Nat) : Nat :=
  w13StageFrames cap s0 * 4096

private theorem w13_stage_fit_words_le (cap s : Nat) (hcap : 64 ≤ cap) :
    w13StageWords (w13StageFit cap s) ≤ (cap / 8) * 512 := by
  induction s using Nat.strongRecOn with
  | ind n ih =>
    rw [w13StageFit]; split
    . rename_i h; rcases h with hle | hfit
      · unfold w13StageWords; omega
      · exact hfit
    . rename_i h; have hgt : 16 < n := by omega
      exact ih (n / 2) (by omega)

/-- 34.1 Read-your-writes: an unfenced `pager-open-wb` put is immediately visible to `pager-get`. -/
theorem w13_wb_read_your_writes (s : W13WbPager) (k v : Int) (hok : s.err = 0) :
    w13WbGet (w13WbPut s k v) k = some v := by
  simp [w13WbGet, w13WbPut, hok]

/-- 34.2 Isolation: a buffered put to key `k` leaves every distinct key `k' ≠ k` unchanged. -/
theorem w13_wb_put_other_key_preserved (s : W13WbPager) (k k' v : Int)
    (hok : s.err = 0) (hne : k' ≠ k) :
    w13WbGet (w13WbPut s k v) k' = w13WbGet s k' := by
  simp [w13WbGet, w13WbPut, hok, hne]

/-- 34.3 Flush-on-read/checkpoint equivalence: `pager-wb-flush` preserves `pager-get` for every key. -/
theorem w13_wb_flush_get_equiv (s : W13WbPager) (k : Int) (hok : s.err = 0) :
    w13WbGet (w13WbFlush s) k = w13WbGet s k := by
  simp [w13WbGet, w13WbFlush, hok]

/-- 34.4 `pager-wb-flush` drains the write buffer completely (`wbCount = 0` and empty map). -/
theorem w13_wb_flush_clears_buffer (s : W13WbPager) (hok : s.err = 0) :
    (w13WbFlush s).wbCount = 0 ∧ ∀ k, (w13WbFlush s).wb k = none := by
  simp [w13WbFlush, hok]

/-- 34.5 `pager-wb-flush` is idempotent on any pager state. -/
theorem w13_wb_flush_idempotent (s : W13WbPager) :
    w13WbFlush (w13WbFlush s) = w13WbFlush s := by
  by_cases h : s.err = 0
  · simp [w13WbFlush, h]
  · simp [w13WbFlush, h]

/-- 34.6 Flush-on-scan equivalence: scanning any key sequence before or after `pager-wb-flush`
    produces the exact same aggregate sum. -/
theorem w13_wb_scan_range_flush_equiv (s : W13WbPager) (ks : List Int) (hok : s.err = 0) :
    w13WbRangeSum (w13WbFlush s) ks = w13WbRangeSum s ks := by
  induction ks with | nil => rfl | cons k rest ih => simp [w13WbRangeSum, w13_wb_flush_get_equiv s k hok, ih]

/-- 34.7 `nowal-group` crash barrier: a failed `fdatasync` sets `PG-ERR-IO` and short-circuits
    BEFORE writing or syncing `pager.wal`. -/
theorem w13_nowal_fdatasync_err_short_circuits_wal (s : W13NowalState)
    (hwal : s.walCommitted = none) :
    (w13NowalGroupStep s false).err ≠ 0 ∧ (w13NowalGroupStep s false).walCommitted = none := by
  simp [w13NowalGroupStep, hwal]

/-- 34.8 `nowal-group` crash recovery: when `fdatasync` fails before WAL commit, recovery
    preserves the exact pre-session checkpoint. -/
theorem w13_nowal_fdatasync_err_preserves_pre_session_ckpt (s : W13NowalState)
    (hwal : s.walCommitted = none) :
    w13NowalRecover (w13NowalGroupStep s false) = s.diskCkpt := by
  simp [w13NowalRecover, w13NowalGroupStep, hwal]

/-- 34.9 `pager-mmap-get` error-state fencing: when `err ≠ 0`, `pager-mmap-get` bypasses the write
    buffer and calls `mget`; `mget` checks `mapped-p` (which requires `err = 0`) and falls back to
    `pg/pager-get` -> `get-tree`, which short-circuits on `err ≠ 0` and never returns buffered or
    mapped rows (even when `wbCount > 0` and `wb k = some v`). -/
theorem w13_pager_mmap_get_err_fenced (s : W13WbPager) (k : Int) (herr : s.err ≠ 0) :
    w13PagerMmapGet s k = none := by
  simp [w13PagerMmapGet, herr]

/-- 34.10 Write-buffer pool borrowing budget (`stage-fit` / `stage-words` in `pager_wb.aln` and
    `pager-open-wb` in `pager.aln`): for ANY pool capacity `cap ≥ 8` and requested size `s0`,
    borrowing `w13StageFrames cap s0` frames uses at most `cap / 8` frames, conserves the exact
    pool budget (`liveFrames + stageFrames = cap`, zero extra frames), keeps at least `7 * cap / 8`
    live B+Tree frames, and caps write-buffer bytes at `cap * 512` (1/8 of total pool bytes). -/
theorem w13_pager_wb_pool_budget (cap s0 : Nat) (_hcap : 8 ≤ cap) :
    w13StageFrames cap s0 ≤ cap / 8 ∧
    w13LiveFrames cap s0 + w13StageFrames cap s0 = cap ∧
    7 * cap / 8 ≤ w13LiveFrames cap s0 ∧
    w13StageBytes cap s0 ≤ cap * 512 := by
  have hsf : w13StageFrames cap s0 ≤ cap / 8 := by
    unfold w13StageFrames w13StageSize; by_cases h64 : cap < 64
    · simp [h64]
    . simp only [h64, reduceIte]; split
      · omega
      . have hw := w13_stage_fit_words_le cap s0 (by omega); omega
  refine ⟨hsf, ?_, ?_, ?_⟩
  · unfold w13LiveFrames; omega
  · unfold w13LiveFrames; omega
  · unfold w13StageBytes; omega

/-! ==========================================================================
    SECTION 35: Portable Wasm WAL Codec & Accounts Fast-Path Fallback
    (`lib/db/embed_wasm_wal.aln`, `lib/db/embed_wasm_accounts.aln`)
    ========================================================================== -/

/-- Maximum u60 LSN (`DB-U60-MAX = 2^60 - 1`). -/
def W13_U60_MAX : Nat := 1152921504606846975

/-- Portable Wasm WAL operation (`WalPut` / `WalDel`). -/
inductive W13WasmWalOp where
  | put (pk val : Int)
  | del (pk : Int)

/-- One encoded ADBW v2 WAL frame with independent header CRC, payload CRC, and completeness flag. -/
structure W13WasmWalFrame where
  lsn          : Nat
  ops          : List W13WasmWalOp
  hdrCrcOk     : Bool
  payloadCrcOk : Bool
  complete     : Bool

/-- Complete ADBW v2 log: checkpoint base + frame tail. -/
structure W13WasmWalLog where
  base      : Int → Option Int
  baseLsn   : Nat
  baseCrcOk : Bool
  frames    : List W13WasmWalFrame

/-- Apply one `W13WasmWalOp` to a key-value snapshot. -/
def w13ApplyWasmOp (snap : Int → Option Int) : W13WasmWalOp → (Int → Option Int)
  | .put pk val => fun k => if k == pk then some val else snap k
  | .del pk     => fun k => if k == pk then none else snap k

/-- Apply an ordered list of operations. -/
def w13ApplyWasmOps (snap : Int → Option Int) : List W13WasmWalOp → (Int → Option Int)
  | [] => snap
  | op :: rest => w13ApplyWasmOps (w13ApplyWasmOp snap op) rest

/-- Apply a list of frames purely (without CRC checks) for specification equivalence. -/
def w13ApplyWasmFrames (snap : Int → Option Int) : List W13WasmWalFrame → (Int → Option Int)
  | [] => snap
  | f :: rest => w13ApplyWasmFrames (w13ApplyWasmOps snap f.ops) rest

/-- Exact 1:1 model of `replay-frames` in `lib/db/embed_wasm_wal.aln`:
    header CRC fail -> Err; max-LSN or non-consecutive LSN -> Err;
    incomplete final frame -> Ok prefix; complete payload CRC fail -> Err. -/
def w13WasmReplayFrames (snap : Int → Option Int) (lastLsn : Nat) :
    List W13WasmWalFrame → Option ((Int → Option Int) × Nat)
  | [] => some (snap, lastLsn)
  | f :: rest =>
    if !f.hdrCrcOk then none
    else if lastLsn == W13_U60_MAX || f.lsn != lastLsn + 1 then none
    else if !f.complete then some (snap, lastLsn)
    else if !f.payloadCrcOk then none
    else w13WasmReplayFrames (w13ApplyWasmOps snap f.ops) f.lsn rest

/-- Full ADBW v2 replay: validates mandatory base CRC before replaying frame tail. -/
def w13WasmWalReplay (log : W13WasmWalLog) : Option ((Int → Option Int) × Nat) :=
  if !log.baseCrcOk then none
  else w13WasmReplayFrames log.base log.baseLsn log.frames

/-- Predicate asserting a list of frames is completely valid and consecutive starting after `lastLsn`. -/
def w13ValidConsecFrames (lastLsn : Nat) : List W13WasmWalFrame → Prop
  | [] => True
  | f :: rest =>
    f.hdrCrcOk = true ∧ f.complete = true ∧ f.payloadCrcOk = true ∧
    lastLsn < W13_U60_MAX ∧ f.lsn = lastLsn + 1 ∧
    w13ValidConsecFrames f.lsn rest

/-- 35.1 Consecutive LSN enforcement: any frame whose LSN is not `lastLsn + 1` is rejected. -/
theorem w13_wasm_wal_nonconsecutive_lsn_rejected (snap : Int → Option Int) (lastLsn : Nat)
    (f : W13WasmWalFrame) (rest : List W13WasmWalFrame)
    (hhdr : f.hdrCrcOk = true) (hneq : f.lsn ≠ lastLsn + 1) :
    w13WasmReplayFrames snap lastLsn (f :: rest) = none := by
  have hb : (f.lsn != lastLsn + 1) = true := bne_iff_ne.mpr hneq; simp [w13WasmReplayFrames, hhdr, hb]

/-- 35.2 Max-LSN boundary: once `lastLsn = DB-U60-MAX`, no further frame can be replayed. -/
theorem w13_wasm_wal_max_lsn_boundary_rejected (snap : Int → Option Int)
    (f : W13WasmWalFrame) (rest : List W13WasmWalFrame) (hhdr : f.hdrCrcOk = true) :
    w13WasmReplayFrames snap W13_U60_MAX (f :: rest) = none := by
  simp [w13WasmReplayFrames, hhdr]

/-- 35.3 Frame header CRC corruption fails closed immediately. -/
theorem w13_wasm_wal_hdr_crc_corrupt_fails_closed (snap : Int → Option Int) (lastLsn : Nat)
    (f : W13WasmWalFrame) (rest : List W13WasmWalFrame) (hbad : f.hdrCrcOk = false) :
    w13WasmReplayFrames snap lastLsn (f :: rest) = none := by
  simp [w13WasmReplayFrames, hbad]

/-- 35.4 Complete frame with corrupt payload CRC fails closed (mid-stream corruption rejected). -/
theorem w13_wasm_wal_mid_stream_payload_crc_fails_closed (snap : Int → Option Int) (lastLsn : Nat)
    (f : W13WasmWalFrame) (rest : List W13WasmWalFrame)
    (hhdr : f.hdrCrcOk = true) (hcomp : f.complete = true) (hbad : f.payloadCrcOk = false) :
    w13WasmReplayFrames snap lastLsn (f :: rest) = none := by
  unfold w13WasmReplayFrames; simp [hhdr, hcomp, hbad]

/-- 35.5 Torn-tail prefix recovery: a valid consecutive prefix followed by an incomplete final frame
    (valid header CRC & next LSN, `complete = false`) recovers the exact prefix state and LSN. -/
theorem w13_wasm_wal_torn_tail_recovers_exact_prefix (snap : Int → Option Int) (lastLsn : Nat)
    (pref : List W13WasmWalFrame) (tail : W13WasmWalFrame) (extra : List W13WasmWalFrame)
    (hpref : w13ValidConsecFrames lastLsn pref)
    (thdr : tail.hdrCrcOk = true) (tlt : lastLsn + pref.length < W13_U60_MAX)
    (tlsn : tail.lsn = lastLsn + pref.length + 1) (tinc : tail.complete = false) :
    w13WasmReplayFrames snap lastLsn (pref ++ tail :: extra) =
      some (w13ApplyWasmFrames snap pref, lastLsn + pref.length) := by
  induction pref generalizing snap lastLsn with
  | nil =>
    have hne : (lastLsn == W13_U60_MAX) = false := beq_false_of_ne (Nat.ne_of_lt (by simpa using tlt))
    have hlsn : (tail.lsn != lastLsn + 1) = false := by simp [bne, tlsn]
    simp [w13WasmReplayFrames, w13ApplyWasmFrames, thdr, hne, hlsn, tinc]
  | cons f rest ih =>
    rcases hpref with ⟨fhdr, fcomp, fpay, flt, flsn, hrest⟩
    have hne : (lastLsn == W13_U60_MAX) = false := beq_false_of_ne (Nat.ne_of_lt flt)
    have hflsn : (f.lsn != lastLsn + 1) = false := by simp [bne, flsn]
    simp only [List.cons_append, w13WasmReplayFrames, w13ApplyWasmFrames,
               fhdr, hne, hflsn, fcomp, fpay, Bool.not_true, Bool.false_or, Bool.false_eq_true, reduceIte]
    simp only [List.length_cons] at tlt tlsn
    have h1 := ih (w13ApplyWasmOps snap f.ops) f.lsn hrest (by omega) (by omega)
    simpa [flsn, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h1

/-- 35.6 Corrupt mandatory checkpoint base fails closed before replaying any tail frames. -/
theorem w13_wasm_wal_base_corrupt_fails_closed (log : W13WasmWalLog) (hbad : log.baseCrcOk = false) :
    w13WasmWalReplay log = none := by
  simp [w13WasmWalReplay, hbad]

/-- 35.7 Checkpoint + tail replay equivalence: replaying `pref ++ tail` from `base` yields the
    exact same result as checkpointing after `pref` and replaying `tail`. -/
theorem w13_wasm_wal_checkpoint_tail_equiv (base : Int → Option Int) (baseLsn : Nat)
    (pref tail : List W13WasmWalFrame) (hpref : w13ValidConsecFrames baseLsn pref) :
    w13WasmWalReplay ⟨base, baseLsn, true, pref ++ tail⟩ =
      w13WasmWalReplay ⟨w13ApplyWasmFrames base pref, baseLsn + pref.length, true, tail⟩ := by
  simp only [w13WasmWalReplay, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  induction pref generalizing base baseLsn with
  | nil => simp [w13ApplyWasmFrames]
  | cons f rest ih =>
    rcases hpref with ⟨fhdr, fcomp, fpay, flt, flsn, hrest⟩
    have hne : (baseLsn == W13_U60_MAX) = false := beq_false_of_ne (Nat.ne_of_lt flt)
    have hflsn : (f.lsn != baseLsn + 1) = false := by simp [bne, flsn]
    simp only [List.cons_append, w13WasmReplayFrames, w13ApplyWasmFrames,
               fhdr, hne, hflsn, fcomp, fpay, Bool.not_true, Bool.false_or, Bool.false_eq_true, reduceIte]
    have h1 := ih (w13ApplyWasmOps base f.ops) f.lsn hrest
    simpa [flsn, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h1

/-- Accounts table snapshot with primary index and secondary `idx_code` index
    (`lib/db/embed_wasm_accounts.aln`). -/
structure W13AccSnap where
  rows    : Int → Option (Int × Int) -- pk -> (code, balance)
  pkIdx   : Int → Bool               -- pk membership
  codeIdx : Int → Int → Bool         -- (code, pk) membership

/-- Primary and secondary index coherence invariant for `W13AccSnap`. -/
def w13AccCoherent (s : W13AccSnap) : Prop :=
  (∀ pk, s.pkIdx pk = (s.rows pk).isSome) ∧
  (∀ code pk, s.codeIdx code pk = match s.rows pk with | some (c, _) => c == code | none => false)

/-- General store upsert (`put-account-row`) updating rows, pkIdx, and codeIdx. -/
def w13PutAccountRow (s : W13AccSnap) (pk code bal : Int) : W13AccSnap :=
  { rows    := fun k => if k == pk then some (code, bal) else s.rows k
    pkIdx   := fun k => if k == pk then true else s.pkIdx k
    codeIdx := fun c k => if k == pk then c == code else s.codeIdx c k }

/-- Exact 1:1 model of `try-insert-integer-row` + `insert-integer-row`: fast-path when PK is new,
    fallback to `put-account-row` when PK already exists. -/
def w13TryInsertIntegerRow (s : W13AccSnap) (pk code bal : Int) : Option W13AccSnap :=
  if (s.rows pk).isSome then none
  else some
    { rows    := fun k => if k == pk then some (code, bal) else s.rows k
      pkIdx   := fun k => if k == pk then true else s.pkIdx k
      codeIdx := fun c k => if k == pk && c == code then true else s.codeIdx c k }

def w13InsertIntegerRow (s : W13AccSnap) (pk code bal : Int) : W13AccSnap :=
  match w13TryInsertIntegerRow s pk code bal with
  | some next => next
  | none      => w13PutAccountRow s pk code bal

/-- Exact 1:1 model of `try-update-balance-row` + `update-balance-row`: reuses both indexes when
    PK exists with unchanged code; otherwise falls back to `put-account-row`. -/
def w13TryUpdateBalanceRow (s : W13AccSnap) (pk code bal : Int) : Option W13AccSnap :=
  match s.rows pk with
  | some (oldCode, _) =>
    if oldCode == code then
      some { s with rows := fun k => if k == pk then some (code, bal) else s.rows k }
    else none
  | none => none

def w13UpdateBalanceRow (s : W13AccSnap) (pk code bal : Int) : W13AccSnap :=
  match w13TryUpdateBalanceRow s pk code bal with
  | some next => next
  | none      => w13PutAccountRow s pk code bal

private theorem w13_put_account_row_coherent (s : W13AccSnap) (pk code bal : Int)
    (h : w13AccCoherent s) : w13AccCoherent (w13PutAccountRow s pk code bal) := by
  cases h; rename_i hpk hcode; constructor
  . intro k; by_cases hk : k = pk
    · subst hk; simp [w13PutAccountRow]
    · simp [w13PutAccountRow, hk, hpk k]
  . intro c k; by_cases hk : k = pk
    . subst hk; by_cases hc : c = code
      · subst hc; simp [w13PutAccountRow]
      . have h1 : (c == code) = false := beq_false_of_ne hc
        have h2 : (code == c) = false := beq_false_of_ne (Ne.symm hc); simp [w13PutAccountRow, h1, h2]
    · simp [w13PutAccountRow, hk, hcode c k]

/-- 35.8 `insert-integer-row` preserves exact primary and secondary index parity on both
    the fast path (new PK) and the fallback path (existing PK). -/
theorem w13_wasm_acc_insert_integer_row_preserves_parity (s : W13AccSnap) (pk code bal : Int)
    (h : w13AccCoherent s) :
    w13AccCoherent (w13InsertIntegerRow s pk code bal) := by
  unfold w13InsertIntegerRow w13TryInsertIntegerRow
  cases hrow : s.rows pk with
  | some p => simp only [Option.isSome_some, reduceIte]; exact w13_put_account_row_coherent s pk code bal h
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, reduceIte]; cases h; rename_i hpk hcode; constructor
    . intro k; by_cases hk : k = pk
      · subst hk; simp
      · simp [hk, hpk k]
    . intro c k; by_cases hk : k = pk
      . subst hk; by_cases hc : c = code
        · subst hc; simp
        · have hprev : s.codeIdx c k = false := by simpa [hrow] using hcode c k
          simp [hc, Ne.symm hc, hprev]
      · simp [hk, hcode c k]

/-- 35.9 `update-balance-row` preserves exact primary and secondary index parity on both
    the index-reusing fast path (unchanged code) and the fallback path (missing PK or changed code). -/
theorem w13_wasm_acc_update_balance_row_preserves_parity (s : W13AccSnap) (pk code bal : Int)
    (h : w13AccCoherent s) :
    w13AccCoherent (w13UpdateBalanceRow s pk code bal) := by
  unfold w13UpdateBalanceRow w13TryUpdateBalanceRow
  cases hrow : s.rows pk with
  | none => exact w13_put_account_row_coherent s pk code bal h
  | some p =>
    cases p; rename_i oldCode oldBal; by_cases hc : oldCode = code
    . subst hc; simp only [beq_self_eq_true, reduceIte]; cases h; rename_i hpk hcode; constructor
      . intro k; by_cases hk : k = pk
        · subst hk; simpa [hrow] using hpk k
        · simp [hk, hpk k]
      . intro c k; by_cases hk : k = pk
        · subst hk; simpa [hrow] using hcode c k
        · simp [hk, hcode c k]
    . have hbc : (oldCode == code) = false := beq_false_of_ne hc; simp only [hbc, Bool.false_eq_true, reduceIte]
      exact w13_put_account_row_coherent s pk code bal h

/-- 35.10 When PK exists with unchanged code, `try-update-balance-row` succeeds, reuses both
    index trees identically, and updates only the balance. -/
theorem w13_wasm_acc_update_balance_same_code_reuses_indexes (s : W13AccSnap)
    (pk code oldBal newBal : Int) (hex : s.rows pk = some (code, oldBal)) :
    ∃ next, w13TryUpdateBalanceRow s pk code newBal = some next ∧
      next.pkIdx = s.pkIdx ∧ next.codeIdx = s.codeIdx ∧ next.rows pk = some (code, newBal) := by
  refine ⟨{ s with rows := fun k => if k == pk then some (code, newBal) else s.rows k }, ?_, rfl, rfl, ?_⟩
  · simp [w13TryUpdateBalanceRow, hex]
  · simp

/-! ==========================================================================
    SECTION 36: Async `direct-items` Fast-Path Guard, Rolling Membership
                & Snapshot-Chunk Rejoin
    (`lib/db/acr_dist_alnr_node.aln`, `lib/db/acr_dist_alnr.aln`)
    ========================================================================== -/

/-- Pipelined request item for the async `direct-items` fast path. -/
inductive W13DirectItem where
  | opRole (isPrimary : Bool) (fols : List Nat)
  | opAddReplica (port : Nat)
  | opPut (k v : Int)

/-- Node state tracked across a pipelined `direct-items` batch. -/
structure W13DirectNodeSt where
  isPrimary        : Bool
  fols             : List Nat
  members          : List Nat
  rf               : Nat
  kv               : Int → Option Int
  localFastCommits : Nat
  replicatedWrites : Nat

/-- Exact 1:1 model of `keep-fols` in `lib/db/acr_dist_alnr_node.aln`:
    retains only attached followers whose port is in `ports` (never attaches new followers). -/
def w13KeepFols (fs ports : List Nat) : List Nat :=
  fs.filter (fun p => ports.contains p)

/-- Exact 1:1 model of `direct-items` in `lib/db/acr_dist_alnr_node.aln`:
    - `opRole` runs via `run-items` -> `do-role`: sets `isPrimary` and attaches followers `fs`
      when primary (or detaches all followers when demoted).
    - `opAddReplica` commits via `group-flush` -> `refresh-members`: updates durable `members`
      and `rf` and filters existing `fols` through `keep-fols` (it never attaches new followers;
      only `OP_ROLE` / `OP_REJOIN` attach followers).
    - Every `opPut` re-checks `s.isPrimary && s.fols.isEmpty` on the CURRENT state `s`:
      if not primary -> status 8 (no mutation); if primary with empty `fols` -> `direct-write`;
      if primary with non-empty `fols` -> `run-items` (replicated commit). -/
def w13DirectStep (s : W13DirectNodeSt) : W13DirectItem → (W13DirectNodeSt × Nat)
  | .opRole prim fs =>
    ({ s with isPrimary := prim, fols := if prim then fs else [] }, 0)
  | .opAddReplica port =>
    if !s.isPrimary then (s, 8)
    else
      let members' := if s.members.contains port then s.members else port :: s.members
      ({ s with
         members := members'
         rf := members'.length
         fols := w13KeepFols s.fols members' }, 0)
  | .opPut k v =>
    if !s.isPrimary then (s, 8)
    else if s.fols.isEmpty then
      ({ s with
         kv := fun x => if x == k then some v else s.kv x
         localFastCommits := s.localFastCommits + 1 }, 0)
    else
      ({ s with
         kv := fun x => if x == k then some v else s.kv x
         replicatedWrites := s.replicatedWrites + 1 }, 0)

/-- Execute a pipelined batch of items in order, returning final state and reply statuses. -/
def w13DirectItems (s : W13DirectNodeSt) : List W13DirectItem → (W13DirectNodeSt × List Nat)
  | [] => (s, [])
  | it :: rest =>
    let (s1, st) := w13DirectStep s it
    let (s2, sts) := w13DirectItems s1 rest
    (s2, st :: sts)

/-- 36.1 Pipelined `[OP_ROLE(0), OP_PUT]` never commits locally on a demoted follower:
    the put returns status 8, leaves `kv` untouched, and performs zero fast commits. -/
theorem w13_direct_items_pipelined_demote_blocks_put (s : W13DirectNodeSt) (k v : Int) :
    let res := w13DirectItems s [.opRole false [], .opPut k v]
    res.2 = [0, 8] ∧ res.1.kv = s.kv ∧ res.1.localFastCommits = s.localFastCommits := by
  simp [w13DirectItems, w13DirectStep]

/-- 36.2 Pipelined `[OP_ROLE(true, [f]), OP_PUT]` on an async fast-path primary never skips
    follower replication (`direct-items` re-checks `s.fols.isEmpty` after `OP_ROLE` attaches `f`,
    so `OP_PUT` performs 0 fast local writes and routes to `run-items` replicated commit);
    and `OP_ADD_REPLICA` updates membership/`rf` via `keep-fols` without ever increasing the
    attached follower count (leaving `fols = []` unchanged while increasing `rf`). -/
theorem w13_direct_items_pipelined_role_attach_never_skips_repl (s : W13DirectNodeSt)
    (f port : Nat) (k v : Int)
    (hprim : s.isPrimary = true) (hnew : port ∉ s.members) :
    let resRole := w13DirectItems s [.opRole true [f], .opPut k v]
    let resAdd  := w13DirectStep s (.opAddReplica port)
    resRole.2 = [0, 0] ∧
      resRole.1.localFastCommits = s.localFastCommits ∧
      resRole.1.replicatedWrites = s.replicatedWrites + 1 ∧
      resAdd.2 = 0 ∧
      resAdd.1.rf = s.members.length + 1 ∧
      resAdd.1.fols.length ≤ s.fols.length ∧
      (s.fols = [] → resAdd.1.fols = []) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [w13DirectItems, w13DirectStep]
  · simp [w13DirectItems, w13DirectStep]
  · simp [w13DirectItems, w13DirectStep]
  · simp [w13DirectStep, hprim]
  · simp [w13DirectStep, hprim, hnew]
  · simp only [w13DirectStep, hprim, Bool.not_true, Bool.false_eq_true, ↓reduceIte, w13KeepFols]
    exact List.length_filter_le _ _
  . intro hnil; simp [w13DirectStep, hprim, w13KeepFols, hnil]

/-- 36.3 Once demoted (`isPrimary = false`), any tail of `opPut` items in the same batch leaves
    `kv` unchanged and answers status 8 for every put. -/
theorem w13_direct_items_demoted_never_commits_any_tail (s : W13DirectNodeSt)
    (puts : List (Int × Int)) (hdem : s.isPrimary = false) :
    let res := w13DirectItems s (puts.map fun p => W13DirectItem.opPut p.1 p.2)
    res.1.kv = s.kv ∧ res.1.localFastCommits = s.localFastCommits ∧
      res.2 = List.replicate puts.length 8 := by
  induction puts with
  | nil => simp [w13DirectItems]
  | cons p rest ih =>
    simp only [List.map_cons, w13DirectItems, w13DirectStep, hdem, Bool.not_false, ↓reduceIte,
               List.length_cons, List.replicate_succ]
    exact ⟨ih.1, ih.2.1, congrArg (8 :: ·) ih.2.2⟩

/-- Durable membership state (`table 6`, row 0 in `acr_dist_alnr_node.aln`). -/
structure W13MemberSt where
  epoch   : Nat
  members : List Nat

/-- Exact 1:1 model of `plan-member` (`OP_ADD_REPLICA` / `OP_REMOVE_REPLICA`):
    repeat of current set -> status 0, same epoch; stale epoch -> status 3, unchanged;
    valid transition -> status 0, `epoch + 1`, updated members. -/
def w13PlanMember (cur : W13MemberSt) (expEpoch : Nat) (want : List Nat) : (W13MemberSt × Nat) :=
  if want == [] then (cur, 2)
  else if want == cur.members then (cur, 0)
  else if expEpoch != cur.epoch then (cur, 3)
  else ({ epoch := cur.epoch + 1, members := want }, 0)

/-- 36.4 Stale epoch fencing: a membership change with `expEpoch ≠ cur.epoch` (and `want ≠ cur.members`)
    is rejected with status 3 and leaves `cur` completely unchanged. -/
theorem w13_member_stale_epoch_fenced (cur : W13MemberSt) (expEpoch : Nat) (want : List Nat)
    (hne : want ≠ []) (hdiff : want ≠ cur.members) (hstale : expEpoch ≠ cur.epoch) :
    w13PlanMember cur expEpoch want = (cur, 3) := by
  have h1 : (want == []) = false := beq_false_of_ne hne
  have h2 : (want == cur.members) = false := beq_false_of_ne hdiff
  have h3 : (expEpoch != cur.epoch) = true := bne_iff_ne.mpr hstale; simp [w13PlanMember, h1, h2, h3]

/-- 36.5 Strict epoch monotonicity: any accepted non-idempotent membership transition strictly
    increments `epoch` by 1. -/
theorem w13_member_epoch_strictly_monotone (cur : W13MemberSt) (expEpoch : Nat) (want : List Nat)
    (hne : want ≠ []) (hdiff : want ≠ cur.members)
    (hok : (w13PlanMember cur expEpoch want).2 = 0) :
    (w13PlanMember cur expEpoch want).1.epoch = cur.epoch + 1 := by
  have h1 : (want == []) = false := beq_false_of_ne hne
  have h2 : (want == cur.members) = false := beq_false_of_ne hdiff
  unfold w13PlanMember at hok ⊢
  simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hok ⊢
  by_cases hep : expEpoch = cur.epoch
  · subst hep; simp
  . have h3 : (expEpoch != cur.epoch) = true := bne_iff_ne.mpr hep; simp [h3] at hok

/-- 36.6 Idempotent replay: replaying an already-applied membership change (`want = cur.members`)
    returns status 0 and leaves both `epoch` and `members` unchanged. -/
theorem w13_member_repeat_idempotent (cur : W13MemberSt) (expEpoch : Nat)
    (hne : cur.members ≠ []) :
    w13PlanMember cur expEpoch cur.members = (cur, 0) := by
  have h1 : (cur.members == []) = false := beq_false_of_ne hne; simp [w13PlanMember, h1]

private theorem w13_nodup_subset_len_le {α : Type} [DecidableEq α] :
    ∀ (xs ys : List α), xs.Nodup → (∀ x, x ∈ xs → x ∈ ys) → xs.length ≤ ys.length := by
  intro xs
  induction xs with
  | nil => intro _ _ _; simp
  | cons a rest ih =>
    intro ys hnd hsub; rw [List.nodup_cons] at hnd
    have ha : a ∈ ys := hsub a (List.mem_cons_self ..)
    have hrest_sub : ∀ x, x ∈ rest → x ∈ ys.erase a := by
      intro x hx
      have hne : x ≠ a := fun heq => hnd.1 (heq ▸ hx)
      exact List.mem_erase_of_ne hne |>.mpr (hsub x (List.mem_cons_of_mem a hx))
    have hle := ih (ys.erase a) hnd.2 hrest_sub
    have hlen_er : (ys.erase a).length + 1 = ys.length := by
      have := List.length_erase_of_mem ha
      have hpos : 0 < ys.length := List.length_pos_of_mem ha; omega
    simp only [List.length_cons]; omega

/-- 36.7 Majority quorum intersection: any two strict majorities of a replica set `members`
    share at least one common replica. -/
theorem w13_member_quorum_majority_intersection (members q1 q2 : List Nat)
    (hnd1 : q1.Nodup) (hnd2 : q2.Nodup)
    (hsub1 : ∀ x, x ∈ q1 → x ∈ members) (hsub2 : ∀ x, x ∈ q2 → x ∈ members)
    (hmaj1 : 2 * q1.length > members.length) (hmaj2 : 2 * q2.length > members.length) :
    ∃ m, m ∈ q1 ∧ m ∈ q2 := by
  by_cases hdisj : ∃ m, m ∈ q1 ∧ m ∈ q2
  · exact hdisj
  · exfalso
    have hnd_app : (q1 ++ q2).Nodup := by
      rw [List.nodup_append]; refine .intro hnd1 (.intro hnd2 ?_); intro a ha b hb hab; subst hab
      exact hdisj (.intro a (.intro ha hb))
    have hsub_app : ∀ x, x ∈ q1 ++ q2 → x ∈ members := by
      intro x hx; rcases List.mem_append.mp hx with h1 | h2
      · exact hsub1 x h1
      · exact hsub2 x h2
    have hle := w13_nodup_subset_len_le (q1 ++ q2) members hnd_app hsub_app; rw [List.length_append] at hle; omega

/-- Follower snapshot-install state (`plan-install` phases 0, 1, 2 in `acr_dist_alnr_node.aln`). -/
structure W13SnapInstallSt where
  seq  : Nat
  rows : Int → Option Int

/-- Apply a single snapshot chunk of `(pk, val)` rows during phase 1 (seq pinned at 0). -/
def w13ApplyChunkRows (m : Int → Option Int) : List (Int × Int) → (Int → Option Int)
  | [] => m
  | (pk, v) :: rest => w13ApplyChunkRows (fun k => if k == pk then some v else m k) rest

def w13InstallPhase0 : W13SnapInstallSt := { seq := 0, rows := fun _ => none }

def w13InstallPhase1Chunk (s : W13SnapInstallSt) (chunk : List (Int × Int)) : W13SnapInstallSt :=
  { seq := 0, rows := w13ApplyChunkRows s.rows chunk }

/-- Promotion eligibility predicate: candidate must have `seq ≥ committedSeq` with `committedSeq > 0`. -/
def w13CanPromote (candSeq committedSeq : Nat) : Prop :=
  committedSeq > 0 ∧ candSeq ≥ committedSeq

private theorem w13_apply_chunk_rows_lookup (m : Int → Option Int) (chunk : List (Int × Int)) (k : Int) :
    w13ApplyChunkRows m chunk k =
      match (chunk.reverse.find? fun p => k == p.1) with
      | some p => some p.2
      | none   => m k := by
  induction chunk generalizing m with
  | nil => simp [w13ApplyChunkRows]
  | cons p rest ih =>
    cases p; rename_i pk v; simp only [w13ApplyChunkRows, List.reverse_cons, ih]; rw [List.find?_append]
    cases hfind : List.find? (fun x => k == x.1) rest.reverse with
    | some q => simp
    | none =>
      simp only [Option.none_or, List.find?_cons, List.find?_nil]; by_cases hk : k = pk
      · subst hk; simp
      . have hb : (k == pk) = false := beq_false_of_ne hk; simp [hb]

/-- 36.8 `OP_SNAP_CHUNK` idempotent install: applying the same snapshot chunk twice produces the
    exact same row map and `seq = 0` as applying it once. -/
theorem w13_snap_chunk_install_idempotent (s : W13SnapInstallSt) (chunk : List (Int × Int)) :
    w13InstallPhase1Chunk (w13InstallPhase1Chunk s chunk) chunk = w13InstallPhase1Chunk s chunk := by
  simp only [w13InstallPhase1Chunk, W13SnapInstallSt.mk.injEq, true_and]; funext k
  rw [w13_apply_chunk_rows_lookup, w13_apply_chunk_rows_lookup]
  cases List.find? (fun p => k == p.1) chunk.reverse <;> rfl

/-- 36.9 Phase 0 wipe and any sequence of phase 1 `OP_SNAP_CHUNK` installs keep `seq = 0`. -/
theorem w13_snap_install_phase01_seq_zero (s : W13SnapInstallSt) (chunk : List (Int × Int)) :
    w13InstallPhase0.seq = 0 ∧ (w13InstallPhase1Chunk s chunk).seq = 0 := by
  exact ⟨rfl, rfl⟩

/-- 36.10 A half-installed replica (`seq = 0` in phase 0 or 1) can never win promotion against
    any cluster with `committedSeq > 0`. -/
theorem w13_snap_half_installed_non_promotable (s : W13SnapInstallSt) (chunk : List (Int × Int))
    (committedSeq : Nat) :
    ¬ w13CanPromote (w13InstallPhase1Chunk s chunk).seq committedSeq := by
  intro ⟨hpos, hge⟩
  simp [w13InstallPhase1Chunk] at hge; omega

/-! ==========================================================================
    SECTION 37: Distributed AQL Scatter-Gather Pushdown Merge Soundness
    (`lib/db/acr_dist_aql_alnr.aln`, `lib/db/acr_dist_aql_push.aln`)
    ========================================================================== -/

/-- Exact `lo < 0` clamp from `scan-states` in `lib/db/acr_dist_aql_alnr.aln`. -/
def w13ClampLo (lo : Int) : Int := if lo < 0 then 0 else lo

/-- 37.1 Negative `lo` clamp equivalence: for any non-negative KV primary key `pk ≥ 0`,
    `pk ∈ [lo, hi]` iff `pk ∈ [clampLo lo, hi]`. -/
theorem w13_aql_scan_neg_lo_clamp_equiv (lo hi pk : Int) (hpk : 0 ≤ pk) :
    (lo ≤ pk ∧ pk ≤ hi) ↔ (w13ClampLo lo ≤ pk ∧ pk ≤ hi) := by
  unfold w13ClampLo; split <;> omega

/-- Sorted 2-way merge under a comparison key `le`. -/
def w13MergeBy {α : Type} (le : α → α → Bool) : List α → List α → List α
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
    if le x y then x :: w13MergeBy le xs (y :: ys)
    else y :: w13MergeBy le (x :: xs) ys

private theorem w13_merge_by_nil_right {α : Type} (le : α → α → Bool) (xs : List α) :
    w13MergeBy le xs [] = xs := by
  cases xs <;> simp [w13MergeBy]

/-- Sortedness predicate for a PK-ordered shard stream (`r1.1 ≤ r2.1`). -/
def w13SortedPk : List (Int × Int) → Prop
  | [] => True
  | x :: xs => (∀ y, y ∈ xs → x.1 ≤ y.1) ∧ w13SortedPk xs

/-- 37.2 Filtered scan merge soundness: filtering two PK-sorted shard streams and merging them
    in PK order equals merging first and filtering. -/
theorem w13_aql_scan_filter_union_equiv (p : (Int × Int) → Bool)
    (xs ys : List (Int × Int)) (hxs : w13SortedPk xs) (hys : w13SortedPk ys) :
    (w13MergeBy (fun a b => decide (a.1 ≤ b.1)) xs ys).filter p =
      w13MergeBy (fun a b => decide (a.1 ≤ b.1)) (xs.filter p) (ys.filter p) := by
  induction xs generalizing ys with
  | nil => simp [w13MergeBy]
  | cons x xs ihx =>
    induction ys with
    | nil => simp [w13_merge_by_nil_right]
    | cons y ys ihy =>
      cases hxs; rename_i hxle hxs'; cases hys; rename_i hyle hys'; simp only [w13MergeBy]; by_cases hxy : x.1 <= y.1
      . simp only [decide_eq_true hxy, reduceIte, List.filter_cons]; cases hpx : p x <;> cases hpy : p y
        · simpa [hpx, hpy] using ihx (y :: ys) hxs' ⟨hyle, hys'⟩
        · simpa [hpx, hpy] using ihx (y :: ys) hxs' ⟨hyle, hys'⟩
        . simp only [Bool.false_eq_true, reduceIte]; have h1 := ihx (y :: ys) hxs' (.intro hyle hys')
          simp only [List.filter_cons, hpy, Bool.false_eq_true, reduceIte] at h1
          cases hysf : ys.filter p with
          | nil => rw [hysf, w13_merge_by_nil_right] at h1; rw [w13_merge_by_nil_right, h1]
          | cons y' ys' =>
            have hy'mem : y' ∈ ys := (List.mem_filter.mp (by rw [hysf]; exact List.mem_cons_self ..)).1
            have hle' : x.1 <= y'.1 := Int.le_trans hxy (hyle y' hy'mem)
            simp only [w13MergeBy, decide_eq_true hle', reduceIte]; rw [hysf] at h1
            exact congrArg (x :: ·) h1
        . simp only [reduceIte, w13MergeBy, decide_eq_true hxy]; have h1 := ihx (y :: ys) hxs' (.intro hyle hys')
          simp only [List.filter_cons, hpy, reduceIte] at h1
          exact congrArg (x :: ·) h1
      . have hxyf : decide (x.1 <= y.1) = false := decide_eq_false hxy
        simp only [hxyf, Bool.false_eq_true, reduceIte, List.filter_cons]; cases hpx : p x <;> cases hpy : p y
        · simpa [hpx, hpy] using ihy hys'
        . simp only [Bool.false_eq_true, reduceIte]; have h1 := ihy hys'
          simp only [List.filter_cons, hpx, Bool.false_eq_true, reduceIte] at h1
          cases hxsf : xs.filter p with
          | nil =>
            rw [hxsf] at h1
            simp only [w13MergeBy] at h1 ⊢
            exact congrArg (y :: ·) h1
          | cons x' xs' =>
            have hx'mem : x' ∈ xs := (List.mem_filter.mp (by rw [hxsf]; exact List.mem_cons_self ..)).1
            have hnotle : ¬ (x'.1 ≤ y.1) := by have := hxle x' hx'mem; omega
            simp only [w13MergeBy, decide_eq_false hnotle, Bool.false_eq_true, reduceIte]; rw [hxsf] at h1
            exact congrArg (y :: ·) h1
        · simpa [hpx, hpy] using ihy hys'
        . simp only [reduceIte, w13MergeBy, hxyf, Bool.false_eq_true]; have h1 := ihy hys'
          simp only [List.filter_cons, hpx, reduceIte] at h1
          exact congrArg (y :: ·) h1

/-- Mergeable partial aggregate (`DaqPart` in `lib/db/acr_dist_aql_push.aln`). -/
structure W13DaqPart where
  rows  : Nat
  count : Nat
  sum   : Int
  minV  : Option Int
  maxV  : Option Int

def w13OptMin : Option Int → Option Int → Option Int
  | none, b => b
  | a, none => a
  | some x, some y => some (if x ≤ y then x else y)

def w13OptMax : Option Int → Option Int → Option Int
  | none, b => b
  | a, none => a
  | some x, some y => some (if x ≥ y then x else y)

/-- Empty partial aggregate (identity element). -/
def w13DaqPartEmpty : W13DaqPart := ⟨0, 0, 0, none, none⟩

/-- Fold one nullable integer value into a partial aggregate (`group-step`). -/
def w13DaqPartStep (p : W13DaqPart) : Option Int → W13DaqPart
  | none   => { p with rows := p.rows + 1 }
  | some v =>
    { rows  := p.rows + 1
      count := p.count + 1
      sum   := p.sum + v
      minV  := w13OptMin p.minV (some v)
      maxV  := w13OptMax p.maxV (some v) }

/-- Exact 1:1 model of `daq-part-merge` in `lib/db/acr_dist_aql_push.aln`. -/
def w13DaqPartMerge (a b : W13DaqPart) : W13DaqPart :=
  { rows  := a.rows + b.rows
    count := a.count + b.count
    sum   := a.sum + b.sum
    minV  := w13OptMin a.minV b.minV
    maxV  := w13OptMax a.maxV b.maxV }

private theorem w13_opt_min_assoc (a b c : Option Int) : w13OptMin (w13OptMin a b) c = w13OptMin a (w13OptMin b c) := by
  cases a <;> cases b <;> cases c <;> simp [w13OptMin]; repeat' split
  all_goals omega

private theorem w13_opt_max_assoc (a b c : Option Int) : w13OptMax (w13OptMax a b) c = w13OptMax a (w13OptMax b c) := by
  cases a <;> cases b <;> cases c <;> simp [w13OptMax]; repeat' split
  all_goals omega

private theorem w13_opt_min_comm (a b : Option Int) : w13OptMin a b = w13OptMin b a := by
  cases a <;> cases b <;> simp [w13OptMin]; split <;> split <;> omega

private theorem w13_opt_max_comm (a b : Option Int) : w13OptMax a b = w13OptMax b a := by
  cases a <;> cases b <;> simp [w13OptMax]; split <;> split <;> omega

/-- 37.3 Associativity of distributed `GROUP BY` partial aggregate merge. -/
theorem w13_aql_part_merge_assoc (a b c : W13DaqPart) :
    w13DaqPartMerge (w13DaqPartMerge a b) c = w13DaqPartMerge a (w13DaqPartMerge b c) := by
  simp only [w13DaqPartMerge, W13DaqPart.mk.injEq]
  refine ⟨Nat.add_assoc .., Nat.add_assoc .., Int.add_assoc ..,
          w13_opt_min_assoc .., w13_opt_max_assoc ..⟩

/-- 37.4 Commutativity of distributed `GROUP BY` partial aggregate merge. -/
theorem w13_aql_part_merge_comm (a b : W13DaqPart) :
    w13DaqPartMerge a b = w13DaqPartMerge b a := by
  simp only [w13DaqPartMerge, W13DaqPart.mk.injEq]
  refine ⟨Nat.add_comm .., Nat.add_comm .., Int.add_comm ..,
          w13_opt_min_comm .., w13_opt_max_comm ..⟩

/-- 37.5 Left identity of `w13DaqPartEmpty` under `w13DaqPartMerge`. -/
theorem w13_aql_part_merge_empty_left (a : W13DaqPart) :
    w13DaqPartMerge w13DaqPartEmpty a = a := by
  cases a; simp [w13DaqPartMerge, w13DaqPartEmpty, w13OptMin, w13OptMax]

/-- 37.6 Fold homomorphism: aggregating `xs ++ ys` on one node equals merging the per-shard
    partials of `xs` and `ys`. -/
theorem w13_aql_part_merge_homomorphism (xs ys : List (Option Int)) :
    (xs ++ ys).foldl w13DaqPartStep w13DaqPartEmpty =
      w13DaqPartMerge (xs.foldl w13DaqPartStep w13DaqPartEmpty)
                      (ys.foldl w13DaqPartStep w13DaqPartEmpty) := by
  have hgen : ∀ (a b : W13DaqPart) (zs : List (Option Int)),
      zs.foldl w13DaqPartStep (w13DaqPartMerge a b) =
        w13DaqPartMerge a (zs.foldl w13DaqPartStep b) := by
    intro a b zs
    induction zs generalizing a b with
    | nil => rfl
    | cons z rest ih =>
      simp only [List.foldl_cons]
      have hstep : w13DaqPartStep (w13DaqPartMerge a b) z =
                   w13DaqPartMerge a (w13DaqPartStep b z) := by
        cases z with
        | none =>
          simp only [w13DaqPartStep, w13DaqPartMerge, W13DaqPart.mk.injEq, and_true]
          exact Nat.add_assoc a.rows b.rows 1
        | some v =>
          simp only [w13DaqPartStep, w13DaqPartMerge, W13DaqPart.mk.injEq]
          exact ⟨Nat.add_assoc a.rows b.rows 1, Nat.add_assoc a.count b.count 1,
                 Int.add_assoc a.sum b.sum v,
                 w13_opt_min_assoc a.minV b.minV (some v),
                 w13_opt_max_assoc a.maxV b.maxV (some v)⟩
      rw [hstep]; exact ih a (w13DaqPartStep b z)
  rw [List.foldl_append]; have h0 := hgen (xs.foldl w13DaqPartStep w13DaqPartEmpty) w13DaqPartEmpty ys
  have hright : w13DaqPartMerge (xs.foldl w13DaqPartStep w13DaqPartEmpty) w13DaqPartEmpty =
                xs.foldl w13DaqPartStep w13DaqPartEmpty := by
    rw [w13_aql_part_merge_comm, w13_aql_part_merge_empty_left]
  simpa [hright] using h0

private theorem w13_merge_take_gen {α : Type} (le : α → α → Bool) :
    ∀ (k n m : Nat) (a b : List α), k ≤ n → k ≤ m →
      (w13MergeBy le (a.take n) (b.take m)).take k = (w13MergeBy le a b).take k := by
  intro k
  induction k with
  | zero => intro _ _ _ _ _ _; simp
  | succ k ih =>
    intro n m a b hn hm
    cases n with
    | zero => omega
    | succ n' =>
      cases m with
      | zero => omega
      | succ m' =>
        cases a with
        | nil => simp only [List.take_nil, w13MergeBy, List.take_take]; rw [Nat.min_eq_left hm]
        | cons x xs =>
          cases b with
          | nil => simp only [List.take_nil, w13_merge_by_nil_right, List.take_take]; rw [Nat.min_eq_left hn]
          | cons y ys =>
            simp only [List.take_succ_cons, w13MergeBy]; split
            . simp only [List.take_succ_cons]; congr 1
              have := ih n' (m' + 1) xs (y :: ys) (by omega) (by omega)
              simpa [List.take_succ_cons] using this
            . simp only [List.take_succ_cons]; congr 1
              have := ih (n' + 1) m' (x :: xs) ys (by omega) (by omega)
              simpa [List.take_succ_cons] using this

/-- 37.7 Distributed `ORDER BY ... LIMIT K` top-K 2-way merge exactness:
    taking the first `k` elements of merging `a.take k` and `b.take k` equals taking the
    first `k` elements of merging full sorted `a` and `b`. -/
theorem w13_aql_topk_two_way_merge_exact {α : Type} (le : α → α → Bool)
    (k : Nat) (a b : List α) :
    (w13MergeBy le (a.take k) (b.take k)).take k = (w13MergeBy le a b).take k :=
  w13_merge_take_gen le k k k a b (Nat.le_refl k) (Nat.le_refl k)

private theorem w13_merge_by_length {α : Type} (le : α → α → Bool) (a b : List α) :
    (w13MergeBy le a b).length = a.length + b.length := by
  induction a generalizing b with
  | nil => simp [w13MergeBy]
  | cons x xs ihx =>
    induction b with
    | nil => simp [w13MergeBy]
    | cons y ys ihy =>
      simp only [w13MergeBy]; split
      · simp [ihx (y :: ys)]; omega
      · simp [ihy]; omega

/-- 37.8 Distributed top-K cardinality: merging per-shard top-K lists and taking `k` yields
    exact cardinality `min k (a.length + b.length)`. -/
theorem w13_aql_topk_cardinality {α : Type} (le : α → α → Bool) (k : Nat) (a b : List α) :
    ((w13MergeBy le (a.take k) (b.take k)).take k).length = min k (a.length + b.length) := by
  rw [w13_aql_topk_two_way_merge_exact, List.length_take, w13_merge_by_length]

/-- Integer-scaled reciprocal rank score `S / (rrfK + rank)` approximating `1.0 / (rrfK + rank)`
    from `aql-rrf` (`lib/db/aql.aln`, called by `dist-aql-rrf` in `acr_dist_aql_alnr.aln`). -/
def w13RrfScaled (S rrfK rank : Nat) : Nat :=
  S / (rrfK + rank)

/-- 37.9 RRF reciprocal-score monotonicity (exact rational cross-multiplication & integer-scaled):
    for any `rrfK > 0`, positive numerator `w > 0`, scale `S`, and strictly better rank `1 ≤ r1 < r2`:
    (1) `0 < rrfK + r1 < rrfK + r2`,
    (2) exact rational strict monotonicity `w * (rrfK + r1) < w * (rrfK + r2)` (proving
        `w / (rrfK + r1) > w / (rrfK + r2)` in `ℚ` without floats),
    (3) integer-scaled RRF score monotonicity `S / (rrfK + r2) ≤ S / (rrfK + r1)`, and
    (4) strict integer-scaled inequality `S / (rrfK + r2) < S / (rrfK + r1)` whenever
        `S ≥ (rrfK + r1) * (rrfK + r2)`. -/
theorem w13_aql_rrf_rank_strict_antitone (S w rrfK r1 r2 : Nat)
    (hk : 0 < rrfK) (hw : 0 < w) (hr1 : 1 ≤ r1) (hlt : r1 < r2) :
    (0 < rrfK + r1 ∧ rrfK + r1 < rrfK + r2) ∧
    (w * (rrfK + r1) < w * (rrfK + r2)) ∧
    (w13RrfScaled S rrfK r2 ≤ w13RrfScaled S rrfK r1) ∧
    ((rrfK + r1) * (rrfK + r2) ≤ S → w13RrfScaled S rrfK r2 < w13RrfScaled S rrfK r1) := by
  have ha : 0 < rrfK + r1 := by omega
  have hb : 0 < rrfK + r2 := by omega
  have hab : rrfK + r1 < rrfK + r2 := by omega
  refine ⟨⟨ha, hab⟩, Nat.mul_lt_mul_of_pos_left hab hw, ?_, ?_⟩
  · unfold w13RrfScaled
    have h1 : S / (rrfK + r2) * (rrfK + r1) <= S / (rrfK + r2) * (rrfK + r2) := Nat.mul_le_mul_left _ (by omega)
    have h2 : S / (rrfK + r2) * (rrfK + r2) ≤ S := Nat.div_mul_le_self S (rrfK + r2)
    exact (Nat.le_div_iff_mul_le ha).mpr (Nat.le_trans h1 h2)
  . intro hS; unfold w13RrfScaled; have hq : rrfK + r1 <= S / (rrfK + r2) := (Nat.le_div_iff_mul_le hb).mpr hS
    have h1 : (S / (rrfK + r2) + 1) * (rrfK + r1) ≤ S / (rrfK + r2) * (rrfK + r1 + 1) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_add (S / (rrfK + r2)) (rrfK + r1) 1, Nat.mul_one]
      exact Nat.add_le_add_left hq _
    have h2 : S / (rrfK + r2) * (rrfK + r1 + 1) <= S / (rrfK + r2) * (rrfK + r2) := Nat.mul_le_mul_left _ (by omega)
    have h3 : S / (rrfK + r2) * (rrfK + r2) ≤ S := Nat.div_mul_le_self S (rrfK + r2)
    exact (Nat.le_div_iff_mul_le ha).mpr (Nat.le_trans h1 (Nat.le_trans h2 h3))

/-- Deterministic RRF ranking comparator (`aql-rrf`): higher score wins, smaller PK breaks ties. -/
def w13RrfBetter (a b : Int × Int) : Prop :=
  a.1 > b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

/-- 37.10 RRF tie-breaking comparator is a strict total order (irreflexive, asymmetric,
    transitive, and trichotomous on distinct `(score, pk)` pairs). -/
theorem w13_aql_rrf_tie_break_strict_total_order :
    (∀ a, ¬ w13RrfBetter a a) ∧
    (∀ a b, w13RrfBetter a b → ¬ w13RrfBetter b a) ∧
    (∀ a b c, w13RrfBetter a b → w13RrfBetter b c → w13RrfBetter a c) ∧
    (∀ a b, a ≠ b → w13RrfBetter a b ∨ w13RrfBetter b a) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ⟨s, pk⟩ h; unfold w13RrfBetter at h; omega
  · intro ⟨s1, p1⟩ ⟨s2, p2⟩ h1 h2; unfold w13RrfBetter at h1 h2; omega
  · intro ⟨s1, p1⟩ ⟨s2, p2⟩ ⟨s3, p3⟩ h1 h2; unfold w13RrfBetter at h1 h2 ⊢; omega
  · intro ⟨s1, p1⟩ ⟨s2, p2⟩ hne
    unfold w13RrfBetter; by_cases hs : s1 = s2
    · subst hs
      have hp : p1 ≠ p2 := fun heq => hne (by rw [heq])
      omega
    · omega

/-! ==========================================================================
    SECTION 38: Live Zero-ETL HTAP Delta Table
    (`lib/db/dw_htap_delta.aln`)
    ========================================================================== -/

/-- OLTP mutation op targeting the watched table in `htap-delta-apply-batch`. -/
inductive W13HtapOp where
  | put (pk val : Int)
  | del (pk : Int)

/-- Collapsed intra-batch per-PK maps `(fput, fdel)` matching `apply-ops-loop` 1:1. -/
structure W13BatchCollapse where
  fput : Int → Option Int
  fdel : Int → Bool

def w13CollapseEmpty : W13BatchCollapse := ⟨fun _ => none, fun _ => false⟩

def w13CollapseStep (c : W13BatchCollapse) : W13HtapOp → W13BatchCollapse
  | .put pk v =>
    { fput := fun k => if k == pk then some v else c.fput k
      fdel := fun k => if k == pk then false else c.fdel k }
  | .del pk =>
    { fput := fun k => if k == pk then none else c.fput k
      fdel := fun k => if k == pk then true else c.fdel k }

def w13CollapseBatch (ops : List W13HtapOp) : W13BatchCollapse :=
  ops.foldl w13CollapseStep w13CollapseEmpty

/-- 38.1 Intra-batch PK collapse (last-write-wins): a trailing `put pk v` sets `fput pk = some v`
    and clears `fdel pk = false`. -/
theorem w13_htap_collapse_last_write_wins (ops : List W13HtapOp) (pk v : Int) :
    (w13CollapseBatch (ops ++ [.put pk v])).fput pk = some v ∧
    (w13CollapseBatch (ops ++ [.put pk v])).fdel pk = false := by
  simp [w13CollapseBatch, List.foldl_append, w13CollapseStep]

/-- 38.2 Intra-batch put-then-delete cancels a new PK: `fput pk = none` and `fdel pk = true`. -/
theorem w13_htap_collapse_put_then_del_cancels (pk v : Int) :
    (w13CollapseBatch [.put pk v, .del pk]).fput pk = none ∧
    (w13CollapseBatch [.put pk v, .del pk]).fdel pk = true := by
  simp [w13CollapseBatch, w13CollapseStep]

/-- 38.3 Disjointness of collapsed maps: for any op batch and any PK, `fput` and `fdel` are
    never both active for the same PK. -/
theorem w13_htap_collapse_disjoint_fput_fdel (ops : List W13HtapOp) (pk : Int) :
    ¬ ((w13CollapseBatch ops).fput pk ≠ none ∧ (w13CollapseBatch ops).fdel pk = true) := by
  have hgen : ∀ (c : W13BatchCollapse) (os : List W13HtapOp),
      (∀ k, ¬ (c.fput k ≠ none ∧ c.fdel k = true)) →
      ∀ k, ¬ ((os.foldl w13CollapseStep c).fput k ≠ none ∧ (os.foldl w13CollapseStep c).fdel k = true) := by
    intro c os
    induction os generalizing c with
    | nil => intro hc k; exact hc k
    | cons op rest ih =>
      intro hc; apply ih; intro k
      cases op with
      | put p v =>
        by_cases hk : k = p
        · subst hk; simp [w13CollapseStep]
        · simpa [w13CollapseStep, hk] using hc k
      | del p =>
        by_cases hk : k = p
        · subst hk; simp [w13CollapseStep]
        · simpa [w13CollapseStep, hk] using hc k
  exact hgen w13CollapseEmpty ops (by intro k; simp [w13CollapseEmpty]) pk

/-- Columnar stripe with PK zone map `[zmin, zmax]` (`DwStripe` in `dw_htap_delta.aln`). -/
structure W13HtapStripe where
  rows : List (Int × Int)
  zmin : Int
  zmax : Int

/-- Zone-map soundness invariant: every row PK in the stripe lies within `[zmin, zmax]`. -/
def w13StripeZoneSound (st : W13HtapStripe) : Prop :=
  ∀ r, r ∈ st.rows → st.zmin ≤ r.1 ∧ r.1 ≤ st.zmax

/-- Exact `int-zone-overlaps-p` + `suppress-stripes` on a single stripe. -/
def w13SuppressStripe (sup : Int → Bool) (mn mx : Int) (st : W13HtapStripe) : W13HtapStripe :=
  if st.zmin ≤ mx && st.zmax ≥ mn then
    { st with rows := st.rows.filter fun r => !sup r.1 }
  else st

def w13SuppressStripes (sup : Int → Bool) (mn mx : Int) (stripes : List W13HtapStripe) :
    List W13HtapStripe :=
  stripes.map (w13SuppressStripe sup mn mx)

/-- All rows across a stripe list. -/
def w13AllRows (stripes : List W13HtapStripe) : List (Int × Int) :=
  stripes.flatMap (fun st => st.rows)

/-- 38.4 Zone-map-pruned suppression exactness: when `sup` keys all lie in `[mn, mx]` and the
    stripe's zone map is sound, zone-map-pruned suppression yields the exact same rows as
    unconditional filtering. -/
theorem w13_htap_zone_prune_suppress_exact (sup : Int → Bool) (mn mx : Int) (st : W13HtapStripe)
    (hzone : w13StripeZoneSound st)
    (hbounds : ∀ pk, sup pk = true → mn ≤ pk ∧ pk ≤ mx) :
    (w13SuppressStripe sup mn mx st).rows = st.rows.filter (fun r => !sup r.1) := by
  unfold w13SuppressStripe; by_cases hov : st.zmin <= mx /\ st.zmax >= mn
  · simp [hov]
  · have hbf : (decide (st.zmin ≤ mx) && decide (st.zmax ≥ mn)) = false := by
      by_cases h1 : st.zmin ≤ mx
      · have h2 : ¬ (st.zmax ≥ mn) := fun h => hov ⟨h1, h⟩
        simp [h1, h2]
      · simp [h1]
    simp only [hbf, Bool.false_eq_true, reduceIte]; symm; apply List.filter_eq_self.mpr; intro r hr
    cases hsup : sup r.1 with
    | false => simp
    | true => have h1 := hzone r hr; have h2 := hbounds r.1 hsup; exfalso; exact hov (.intro (by omega) (by omega))

/-- 38.5 Zero ghost rows: after `suppressStripes`, no row with `sup pk = true` survives in
    any zone-sound stripe. -/
theorem w13_htap_suppress_removes_all_sup_pks (sup : Int → Bool) (mn mx : Int)
    (stripes : List W13HtapStripe)
    (hzones : ∀ st, st ∈ stripes → w13StripeZoneSound st)
    (hbounds : ∀ pk, sup pk = true → mn ≤ pk ∧ pk ≤ mx) :
    ∀ r, r ∈ w13AllRows (w13SuppressStripes sup mn mx stripes) → sup r.1 = false := by
  intro r hr; rw [w13AllRows, w13SuppressStripes, List.mem_flatMap] at hr
  cases hr; rename_i st' h1_; cases h1_; rename_i hst' hr'; rw [List.mem_map] at hst'
  cases hst'; rename_i st h2_; cases h2_; rename_i hst h1_; subst h1_
  rw [w13_htap_zone_prune_suppress_exact sup mn mx st (hzones st hst) hbounds] at hr'; rw [List.mem_filter] at hr'
  simpa using hr'.2

/-- 38.6 Zero double-counting on upsert: suppressing all PKs in `newRows` before appending
    the new delta stripe preserves global PK uniqueness (`Nodup`). -/
theorem w13_htap_upsert_no_double_count (oldRows newRows : List (Int × Int))
    (sup : Int → Bool)
    (hsup : ∀ r, r ∈ newRows → sup r.1 = true)
    (hndOld : (oldRows.map Prod.fst).Nodup)
    (hndNew : (newRows.map Prod.fst).Nodup) :
    (((oldRows.filter fun r => !sup r.1) ++ newRows).map Prod.fst).Nodup := by
  rw [List.map_append, List.nodup_append]; refine .intro ?_ (.intro hndNew ?_)
  · have hsub : ((oldRows.filter fun r => !sup r.1).map Prod.fst).Sublist (oldRows.map Prod.fst) :=
      (List.filter_sublist).map Prod.fst
    exact hndOld.sublist hsub
  . intro pk1 h1 pk2 h2 heq; subst heq; rw [List.mem_map] at h1 h2
    cases h1; rename_i r1 h2_; cases h2_; rename_i hr1 h1_; subst h1_
    cases h2; rename_i r2 h1_; cases h1_; rename_i hr2 hpk; rw [List.mem_filter] at hr1; have ht := hsup r2 hr2
    rw [hpk] at ht; simp [ht] at hr1

/-- Sum of integer values in a row list. -/
def w13RowSum : List (Int × Int) → Int
  | [] => 0
  | (_, v) :: rest => v + w13RowSum rest

private theorem w13_row_sum_append (a b : List (Int × Int)) :
    w13RowSum (a ++ b) = w13RowSum a + w13RowSum b := by
  induction a with
  | nil => simp [w13RowSum]
  | cons r rest ih => cases r; rename_i _ v; simp [w13RowSum, ih, Int.add_assoc]

/-- 38.7 Delete + reinsert exactness: deleting a unique existing row `(pk, oldVal)` from
    `rows` and reinserting `(pk, newVal)` preserves row count and shifts the sum by
    `newVal - oldVal`. -/
theorem w13_htap_delete_reinsert_exact (pre post : List (Int × Int)) (pk oldVal newVal : Int)
    (habsPre : ∀ r, r ∈ pre → r.1 ≠ pk)
    (habsPost : ∀ r, r ∈ post → r.1 ≠ pk) :
    let orig := pre ++ (pk, oldVal) :: post
    let after := orig.filter (fun r => r.1 != pk) ++ [(pk, newVal)]
    after.length = orig.length ∧ w13RowSum after = w13RowSum orig + newVal - oldVal := by
  have hpre : pre.filter (fun r => r.1 != pk) = pre := List.filter_eq_self.mpr fun r hr => bne_iff_ne.mpr (habsPre r hr)
  have hpost : post.filter (fun r => r.1 != pk) = post :=
    List.filter_eq_self.mpr fun r hr => bne_iff_ne.mpr (habsPost r hr)
  simp only [List.filter_append, List.filter_cons, bne_self_eq_false, Bool.false_eq_true, reduceIte, hpre, hpost]
  constructor
  · simp
  · simp only [w13_row_sum_append, w13RowSum]; omega

/-- HTAP delta table state (`HtapDeltaSession` + `DwDeltaTable`). -/
structure W13HtapState where
  base   : List W13HtapStripe
  deltas : List W13HtapStripe
  txId   : Nat
  lsn    : Nat

/-- Monotonic `(tx-id, lsn)` fence of `htap-delta-apply-batch`. -/
def w13HtapApplyBatch (st : W13HtapState) (newTxId newLsn : Nat)
    (newDelta : W13HtapStripe) : Option W13HtapState :=
  if newLsn ≤ st.lsn || newTxId ≤ st.txId then none
  else some { st with deltas := st.deltas ++ [newDelta], txId := newTxId, lsn := newLsn }

/-- Exact `htap-delta-compact`: folds all delta stripes into `base`, clearing `deltas`. -/
def w13HtapCompact (st : W13HtapState) : W13HtapState :=
  { st with base := st.base ++ st.deltas, deltas := [] }

def w13HtapCount (st : W13HtapState) : Nat :=
  (w13AllRows (st.base ++ st.deltas)).length

def w13HtapSum (st : W13HtapState) : Int :=
  w13RowSum (w13AllRows (st.base ++ st.deltas))

/-- 38.8 Strict monotonic LSN fencing: `newLsn ≤ st.lsn` is rejected, leaving state unchanged. -/
theorem w13_htap_stale_lsn_fenced_unchanged (st : W13HtapState) (newTxId newLsn : Nat)
    (d : W13HtapStripe) (hle : newLsn ≤ st.lsn) :
    w13HtapApplyBatch st newTxId newLsn d = none := by
  simp [w13HtapApplyBatch, hle]

/-- 38.9 Strict monotonic `tx-id` fencing: `newTxId ≤ st.txId` is rejected, leaving state unchanged. -/
theorem w13_htap_stale_txid_fenced_unchanged (st : W13HtapState) (newTxId newLsn : Nat)
    (d : W13HtapStripe) (hle : newTxId ≤ st.txId) :
    w13HtapApplyBatch st newTxId newLsn d = none := by
  simp [w13HtapApplyBatch, hle]

/-- 38.10 `htap-delta-compact` preserves exact analytical row count and column sum. -/
theorem w13_htap_compact_preserves_sum_and_count (st : W13HtapState) :
    w13HtapCount (w13HtapCompact st) = w13HtapCount st ∧
    w13HtapSum (w13HtapCompact st) = w13HtapSum st := by
  simp [w13HtapCompact, w13HtapCount, w13HtapSum]

/-!
================================================================================
Section 39: Online Vacuum (`lib/db/pager_vacuum.aln`) & BugSwarm Wave 221
EIO Safety (`lib/db/pager_wb.aln`, `lib/db/pager.aln`)
================================================================================
-/

/-- Filesystem state for `pager-vacuum-at` / `build-vac` / `swap`:
    `walSize = none` models a missing `pager.wal`, `some 0` an empty WAL, and `some (n+1)` a non-empty WAL;
    `sameDir = true` models the `(and (> (len d) 0) (= (fsize (cat d "/pager.db")) bytes))` check. -/
structure W14VacFs where
  dbBytes : List Nat
  vacFile : Option (List Nat)
  walSize : Option Nat
  sameDir : Bool

/-- Error codes of `db.pager_vacuum`. -/
inductive W14VacErr
  | none
  | read
  | count
  | write
  | swap
  | inject
  deriving DecidableEq

/-- Outcome of `pager-vacuum-at`: updated filesystem, `found` flag, and error code. -/
structure W14VacResult where
  fs    : W14VacFs
  found : Bool
  err   : W14VacErr

/-- Exact injection trigger predicate of `pager_vacuum.aln`:
    - `1 ≤ stop < nl`: fails in `leaves` once output leaf `stop` is reached;
    - `stop = -1`: fails in `build-vac` right before `fdatasync(vfd)`;
    - `stop = -2`: fails in `swap` right before `sys-rename`. -/
def w14StopTriggers (stop : Int) (nl : Nat) : Bool :=
  decide ((1 ≤ stop ∧ stop < (nl : Int)) ∨ stop = -1 ∨ stop = -2)

/-- Exact model of `pager-vacuum-at` (`same` check, `build-vac`, `swap`):
    - Any failure (`!sameDir`, `buildErr`, triggered `stop`, missing/non-empty `pager.wal`, or rename error)
      unlinks `pager.db.vac` and preserves `pager.db` byte-for-byte. -/
def w14PagerVacuum (fs : W14VacFs) (vacBytes : List Nat) (nl : Nat) (buildErr : W14VacErr)
    (stop : Int) (renameOk : Bool) : W14VacResult :=
  if !fs.sameDir then
    { fs := { fs with vacFile := none }, found := false, err := W14VacErr.swap }
  else if buildErr ≠ W14VacErr.none then
    { fs := { fs with vacFile := none }, found := false, err := buildErr }
  else if w14StopTriggers stop nl then
    { fs := { fs with vacFile := none }, found := false, err := W14VacErr.inject }
  else if fs.walSize ≠ some 0 then
    { fs := { fs with vacFile := none }, found := false, err := W14VacErr.swap }
  else if !renameOk then
    { fs := { fs with vacFile := none }, found := false, err := W14VacErr.swap }
  else
    { fs := { dbBytes := vacBytes, vacFile := none, walSize := fs.walSize, sameDir := fs.sameDir },
      found := true, err := W14VacErr.none }

/-- 39.1 `pager-vacuum` atomic crash barrier: any pre-rename failure (`!sameDir`, build error,
    injected `stop` in `[1, nl) ∪ {-1, -2}`, missing or non-empty `pager.wal`, or failed rename)
    deletes `pager.db.vac` and preserves the original `pager.db` byte-for-byte. -/
theorem w14_vac_pre_rename_err_preserves_db_and_removes_vac (fs : W14VacFs)
    (vacBytes : List Nat) (nl : Nat) (buildErr : W14VacErr) (stop : Int) (renameOk : Bool)
    (hfail : fs.sameDir = false ∨ buildErr ≠ W14VacErr.none ∨
             ((1 ≤ stop ∧ stop < (nl : Int)) ∨ stop = -1 ∨ stop = -2) ∨
             fs.walSize ≠ some 0 ∨ renameOk = false) :
    let r := w14PagerVacuum fs vacBytes nl buildErr stop renameOk
    r.found = false ∧ r.fs.dbBytes = fs.dbBytes ∧ r.fs.vacFile = none := by
  unfold w14PagerVacuum; by_cases hsame : fs.sameDir = false
  · simp [hsame]
  · have hst : fs.sameDir = true := by cases h0 : fs.sameDir <;> simp_all
    simp only [hst, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases hb : buildErr ≠ W14VacErr.none
    · simp [hb]
    . simp only [hb, reduceIte]; by_cases hs : w14StopTriggers stop nl = true
      · simp [hs]
      · simp only [hs, Bool.false_eq_true, ↓reduceIte]
        by_cases hw : fs.walSize ≠ some 0
        · simp [hw]
        . simp only [hw, reduceIte]; by_cases hr : renameOk = false
          · simp [hr]
          . exfalso; rcases hfail with h1 | h2 | h3 | h4 | h5
            · exact hsame h1
            · exact hb h2
            · have ht : w14StopTriggers stop nl = true := by
                simp only [w14StopTriggers, decide_eq_true_eq]; exact h3
              exact hs ht
            · exact hw h4
            · exact hr h5

/-- 39.2 `pager-vacuum` checks `pager.wal` exists and has size `0` before rename: a missing or
    non-empty WAL fails closed with `PV-ERR-SWAP`, deletes `pager.db.vac`, and leaves `pager.db` untouched. -/
theorem w14_vac_requires_empty_wal_before_rename (fs : W14VacFs) (vacBytes : List Nat) (nl : Nat)
    (renameOk : Bool) (hsame : fs.sameDir = true) (hwal : fs.walSize ≠ some 0) :
    let r := w14PagerVacuum fs vacBytes nl W14VacErr.none 0 renameOk
    r.found = false ∧ r.err = W14VacErr.swap ∧ r.fs.dbBytes = fs.dbBytes ∧ r.fs.vacFile = none := by
  have hstop : w14StopTriggers 0 nl = false := by simp only [w14StopTriggers, decide_eq_false_iff_not]; omega
  simp [w14PagerVacuum, hsame, hstop, hwal]

/-- Pre-vacuum storage entry: `(pk, some v)` is a live key-value pair, `(pk, none)` is a deleted tombstone. -/
abbrev W14RawEntry := Int × Option Int

/-- Lookup key `k` in pre-vacuum storage (returns `some v` for live entries, `none` for tombstones or absent keys). -/
def w14RawLookup : List W14RawEntry → Int → Option Int
  | [], _ => none
  | (pk, ov) :: rest, k => if pk == k then ov else w14RawLookup rest k

/-- Vacuum compaction of storage entries: strips every `none` tombstone and streams only live `(pk, v)` pairs. -/
def w14VacFilterLive : List W14RawEntry → List (Int × Int)
  | [] => []
  | (pk, some v) :: rest => (pk, v) :: w14VacFilterLive rest
  | (_, none) :: rest => w14VacFilterLive rest

/-- Lookup key `k` in compacted live-only storage. -/
def w14LiveLookup : List (Int × Int) → Int → Option Int
  | [], _ => none
  | (pk, v) :: rest, k => if pk == k then some v else w14LiveLookup rest k

private theorem w14_vac_filter_live_not_mem (entries : List W14RawEntry) (k : Int)
    (habs : k ∉ entries.map Prod.fst) :
    (∀ v, (k, v) ∉ w14VacFilterLive entries) ∧ w14LiveLookup (w14VacFilterLive entries) k = none := by
  induction entries with
  | nil =>
    constructor
    · intro v hv; cases hv
    · rfl
  | cons e rest ih =>
    cases e; rename_i pk ov; simp only [List.map_cons, List.mem_cons, not_or] at habs
    cases (ih habs.2); rename_i hnm hlk
    have hne : (pk == k) = false := by simp only [beq_eq_false_iff_ne]; exact Ne.symm habs.1
    cases ov with
    | none => exact ⟨hnm, hlk⟩
    | some v0 =>
      constructor
      . intro v hv; simp only [w14VacFilterLive, List.mem_cons, Prod.mk.injEq] at hv
        rcases hv with ⟨hpk, _⟩ | hrest
        · exact habs.1 hpk
        · exact hnm v hrest
      . simp only [w14VacFilterLive, w14LiveLookup, hne, Bool.false_eq_true, reduceIte]; exact hlk

/-- 39.3 Live-key conservation and zero tombstone resurrection: on unique-key pre-vacuum storage
    containing both live `(k, some v)` and deleted `(k, none)` entries, `w14VacFilterLive`
    (a) preserves every lookup verbatim (`w14LiveLookup (w14VacFilterLive entries) k = w14RawLookup entries k`),
    and (b) never resurrects any deleted key `(k, none) ∈ entries`. -/
theorem w14_vac_live_keys_conserved_no_resurrection (entries : List W14RawEntry)
    (hnd : (entries.map Prod.fst).Nodup) (k : Int) :
    w14LiveLookup (w14VacFilterLive entries) k = w14RawLookup entries k ∧
    ((k, none) ∈ entries → ∀ v, (k, v) ∉ w14VacFilterLive entries) := by
  induction entries with
  | nil => exact .intro rfl (fun h => by cases h)
  | cons e rest ih =>
    cases e; rename_i pk ov; simp only [List.map_cons, List.nodup_cons] at hnd; cases (ih hnd.2); rename_i ihLk ihNoRes
    cases ov with
    | some v0 =>
      constructor
      · by_cases hpk : pk = k
        · subst hpk; simp [w14VacFilterLive, w14LiveLookup, w14RawLookup]
        · have hne : (pk == k) = false := by simp only [beq_eq_false_iff_ne]; exact hpk
          simp only [w14VacFilterLive, w14LiveLookup, w14RawLookup, hne, Bool.false_eq_true, reduceIte]; exact ihLk
      . intro hdel v hv; simp only [List.mem_cons, Prod.mk.injEq] at hdel
        rcases hdel with ⟨_, hcontra⟩ | hdelRest
        · cases hcontra
        · simp only [w14VacFilterLive, List.mem_cons, Prod.mk.injEq] at hv
          rcases hv with ⟨heq, _⟩ | hvRest
          . subst heq; apply hnd.1; rw [List.mem_map]; exact .intro (k, none) (.intro hdelRest rfl)
          · exact ihNoRes hdelRest v hvRest
    | none =>
      constructor
      · by_cases hpk : pk = k
        . subst hpk; simp only [w14VacFilterLive, w14RawLookup, beq_self_eq_true, reduceIte]
          exact (w14_vac_filter_live_not_mem rest pk hnd.1).2
        · have hne : (pk == k) = false := by simp only [beq_eq_false_iff_ne]; exact hpk
          simp only [w14VacFilterLive, w14RawLookup, hne, Bool.false_eq_true, reduceIte]; exact ihLk
      . intro hdel v hv; simp only [List.mem_cons, Prod.mk.injEq] at hdel
        rcases hdel with ⟨heq, _⟩ | hdelRest
        . subst heq; exact (w14_vac_filter_live_not_mem rest k hnd.1).1 v hv
        · exact ihNoRes hdelRest v hv

/-- Leaf page count of a 95%-full bulk-built tree over `m` live entries (`BULKE = 239`). -/
def w14CompactLeaves (m : Nat) : Nat :=
  if m = 0 then 1 else (m + 238) / 239

/-- Internal page count above `n` nodes in a `BULKE = 239` bulk-built tree. -/
def w14CompactInternals (n : Nat) : Nat :=
  if n ≤ 1 then 0
  else
    let parent := (n + 238) / 239
    parent + w14CompactInternals parent
termination_by n
decreasing_by omega

/-- Compact tree page count `leaves(m) + internals(leaves(m))` matching `pager_vacuum.aln:compact-pages`. -/
def w14CompactTreePages (m : Nat) : Nat :=
  w14CompactLeaves m + w14CompactInternals (w14CompactLeaves m)

/-- Compact file page count: 2 meta slots plus `w14CompactTreePages m`. -/
def w14CompactFilePages (m : Nat) : Nat :=
  2 + w14CompactTreePages m

/-- Dead (unreachable) pages in a pager file (`filePages - livePages`). -/
def w14DeadPages (filePages livePages : Nat) : Nat :=
  filePages - livePages

/-- 39.4 Compaction eliminates all dead pages (`deadPages = 0`) and conserves/shrinks file pages:
    setting `filePages := w14CompactFilePages m` with `livePages := w14CompactFilePages m` yields
    `deadPages = 0`, at least 3 pages (2 meta + 1 leaf), and strictly shrinks whenever the pre-vacuum
    file had dead pages (`w14DeadPages oldFilePages (w14CompactFilePages m) > 0`). -/
theorem w14_vac_compact_zero_dead_pages (m oldFilePages : Nat)
    (hle : w14CompactFilePages m ≤ oldFilePages) :
    let cp := w14CompactFilePages m
    w14DeadPages cp cp = 0 ∧
    cp ≥ 3 ∧
    cp ≤ oldFilePages ∧
    (w14DeadPages oldFilePages cp > 0 → cp < oldFilePages) := by
  have hleaves : w14CompactLeaves m >= 1 := by unfold w14CompactLeaves; split <;> omega
  refine ⟨?_, ?_, hle, ?_⟩
  · simp [w14DeadPages]
  · simp only [w14CompactFilePages, w14CompactTreePages]; omega
  . intro hdead; simp only [w14DeadPages] at hdead; omega

/-- Exact `dead_pct` formula from `pager_vacuum.aln:put-stats`. -/
def w14DeadPct (fp cp : Nat) : Nat :=
  if fp > cp then (100 * (fp - cp)) / fp else 0

/-- 39.5 `dead_pct` is bounded in `[0, 100]`, equals `0` whenever `fp ≤ cp`, and is `0` on
    a freshly compacted file (`fp = cp`). -/
theorem w14_vac_dead_pct_bounds_and_zero_after_compact (fp cp : Nat) :
    w14DeadPct fp cp ≤ 100 ∧ (fp ≤ cp → w14DeadPct fp cp = 0) ∧ w14DeadPct cp cp = 0 := by
  refine ⟨?_, ?_, ?_⟩
  . unfold w14DeadPct; split
    . rename_i hgt; have h1 : 100 * (fp - cp) <= 100 * fp := Nat.mul_le_mul_left 100 (Nat.sub_le fp cp)
      have h2 : (100 * (fp - cp)) / fp <= (100 * fp) / fp := Nat.div_le_div_right h1; have hfp : fp > 0 := by omega
      rw [Nat.mul_div_cancel _ hfp] at h2; exact h2
    · omega
  . intro hle; unfold w14DeadPct; have hng : Not (fp > cp) := by omega
    simp [hng]
  · simp [w14DeadPct]

/-- Leaf entry count formula from `pager_vacuum.aln:leaves`: `((k + 1) * m) / nl - (k * m) / nl`. -/
def w14LeafNeed (k m nl : Nat) : Nat :=
  ((k + 1) * m) / nl - (k * m) / nl

/-- Sum of `w14LeafNeed` for `k = 0 .. n - 1`. -/
def w14LeafNeedSum (m nl : Nat) : Nat → Nat
  | 0     => 0
  | n + 1 => w14LeafNeedSum m nl n + w14LeafNeed n m nl

private theorem w14_leaf_need_sum_prefix (m nl n : Nat) : w14LeafNeedSum m nl n = (n * m) / nl := by
  induction n with
  | zero => simp [w14LeafNeedSum]
  | succ k ih =>
    simp only [w14LeafNeedSum, w14LeafNeed, ih]
    have hle : (k * m) / nl ≤ ((k + 1) * m) / nl := by
      apply Nat.div_le_div_right; exact Nat.mul_le_mul_right m (Nat.le_succ k)
    omega

/-- 39.6 Exact entry conservation of `pager_vacuum.aln:leaves`: summing `need(k)` over all
    `nl > 0` output leaves equals `m` exactly. -/
theorem w14_vac_leaf_partition_covers_exact_m (m nl : Nat) (hnl : nl > 0) :
    w14LeafNeedSum m nl nl = m := by
  rw [w14_leaf_need_sum_prefix, Nat.mul_div_cancel_left _ hnl]

/-- Logical write-buffer WAL record types (`15` = buffered put, `16` = flush marker, other). -/
inductive W14StageRec
  | put   (lsn : Nat) (k v : Int)
  | flush (lsn : Nat)
  | other (lsn : Nat)

/-- One WAL block read by `wb/stage-blocks`: `ok = false` models EIO / short read / bad CRC. -/
structure W14WalBlock where
  ok   : Bool
  recs : List W14StageRec

/-- Exact model of `wb/stage-recs`: accumulates puts past `ckpt`, clearing on flush marker past `ckpt`. -/
def w14StageRecs (ckpt : Nat) (acc : List (Int × Int)) : List W14StageRec → List (Int × Int)
  | [] => acc
  | W14StageRec.put lsn k v :: rest =>
    if lsn > ckpt then w14StageRecs ckpt ((k, v) :: acc) rest else w14StageRecs ckpt acc rest
  | W14StageRec.flush lsn :: rest =>
    if lsn > ckpt then w14StageRecs ckpt [] rest else w14StageRecs ckpt acc rest
  | W14StageRec.other _ :: rest => w14StageRecs ckpt acc rest

/-- Exact model of `wb/stage-blocks`: returns `none` on any I/O, short-read, or CRC failure. -/
def w14StageBlocks (ckpt : Nat) (acc : List (Int × Int)) : List W14WalBlock → Option (List (Int × Int))
  | [] => some acc
  | b :: rest =>
    if b.ok then w14StageBlocks ckpt (w14StageRecs ckpt acc b.recs) rest else none

/-- 39.7 BugSwarm Wave 221 `stage-blocks` EIO fencing: any unreadable or corrupt block in
    the WAL forces `stage-blocks` to return `none` rather than silently dropping unread puts. -/
theorem w14_stage_blocks_eio_fails_closed (ckpt : Nat) (acc : List (Int × Int))
    (pre post : List W14WalBlock) (bad : W14WalBlock) (hbad : bad.ok = false) :
    w14StageBlocks ckpt acc (pre ++ bad :: post) = none := by
  induction pre generalizing acc with
  | nil => simp [w14StageBlocks, hbad]
  | cons b rest ih =>
    simp only [List.cons_append, w14StageBlocks]; cases hb : b.ok
    · rfl
    · exact ih _

/-- 39.8 `stage-recs` flush marker past `ckpt` discards all earlier buffered puts and keeps
    only puts following that flush marker. -/
theorem w14_stage_recs_flush_marker_resets_acc (ckpt lsn : Nat) (acc : List (Int × Int))
    (post : List W14StageRec) (hgt : lsn > ckpt) :
    w14StageRecs ckpt acc (W14StageRec.flush lsn :: post) = w14StageRecs ckpt [] post := by
  simp [w14StageRecs, hgt]

/-- Model of `pager.aln:stage-replay`: returns `(errCode, appliedCount)` where `errCode = 3` is `PG-ERR-IO`. -/
def w14StageReplay (priorErr : Nat) (scanRes : Option (List (Int × Int))) : Nat × Nat :=
  if priorErr ≠ 0 then (priorErr, 0)
  else match scanRes with
       | none     => (3, 0)
       | some kvs => (0, kvs.length)

/-- 39.9 `stage-replay` EIO fencing: when `stage-scan` fails with `none`, `stage-replay` sets
    `PG-ERR-IO` (`3`) and applies zero partial writes. -/
theorem w14_stage_replay_eio_sets_err_and_fences :
    w14StageReplay 0 none = (3, 0) := by
  rfl

/-- Exact guard of `pager.aln:mins-replay`: `1 ≤ cnt ≤ 252 ∧ sz = 5 + 2 * cnt` and all entries valid. -/
def w14MinsReplayOk (cnt sz : Nat) (allFixnum : Bool) : Bool :=
  (cnt ≥ 1) && (cnt ≤ 252) && (sz == 5 + 2 * cnt) && allFixnum

/-- 39.10 `mins-replay` bounds safety: any `cnt = 0`, `cnt > 252`, size mismatch `sz ≠ 5 + 2 * cnt`,
    or non-fixnum word is rejected fail-closed (`PG-ERR-WAL`). -/
theorem w14_mins_replay_bounds_guard_rejects_malformed (cnt sz : Nat) (allFixnum : Bool)
    (hbad : cnt = 0 ∨ cnt > 252 ∨ sz ≠ 5 + 2 * cnt ∨ allFixnum = false) :
    w14MinsReplayOk cnt sz allFixnum = false := by
  unfold w14MinsReplayOk; rcases hbad with h1 | h2 | h3 | h4
  · subst h1; simp
  · have hle : ¬(cnt ≤ 252) := by omega
    simp [hle]
  · simp [h3]
  · simp [h4]

/-!
================================================================================
Section 40: Wasm Release Stripping (native `--wasm-strip`, formerly `lib/db/wasm_release.aln`) & Zero-Alloc
Fast Paths (`lib/db/embed_wasm_accounts.aln`, `lib/db/store.aln`)
================================================================================
-/

/-- A Wasm section: `secId = 0` is a custom section with `customName`; `secId > 0` is a standard section. -/
structure W14WasmSec where
  secId      : Nat
  customName : String
  byteSize   : Nat
  deriving DecidableEq

/-- A parsed Wasm binary module. -/
structure W14WasmMod where
  magic : Nat
  ver   : Nat
  secs  : List W14WasmSec

/-- Debug-section predicate of the release strip (the compiler emits only `name`, which `--wasm-strip` omits). -/
def w14IsDebugSec (s : W14WasmSec) : Bool :=
  (s.secId == 0) &&
  (s.customName == "name" || s.customName == "producers" || s.customName == "sourceMappingURL")

/-- Release strip model: drop debug sections, keep every other section verbatim and in order. -/
def w14StripDebug (m : W14WasmMod) : Option W14WasmMod :=
  if m.magic == 1836278016 && m.ver == 1 then
    some { magic := m.magic, ver := m.ver, secs := m.secs.filter (fun s => !w14IsDebugSec s) }
  else
    none

/-- Total encoded byte size of a Wasm module (8-byte header + sections). -/
def w14ModByteSize (m : W14WasmMod) : Nat :=
  8 + (m.secs.map (·.byteSize)).foldl (· + ·) 0

private theorem w14_foldl_add_shift (xs : List Nat) (a : Nat) :
    xs.foldl (· + ·) a = a + xs.foldl (· + ·) 0 := by
  induction xs generalizing a with
  | nil => simp
  | cons x rest ih => simp only [List.foldl_cons, Nat.zero_add]; rw [ih (a + x), ih x, Nat.add_assoc]

private theorem w14_sum_filter_le (secs : List W14WasmSec) (p : W14WasmSec → Bool) :
    ((secs.filter p).map (·.byteSize)).foldl (· + ·) 0 ≤
    (secs.map (·.byteSize)).foldl (· + ·) 0 := by
  induction secs with
  | nil => simp
  | cons s rest ih =>
    simp only [List.filter_cons, List.map_cons, List.foldl_cons, Nat.zero_add]; cases hp : p s
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [w14_foldl_add_shift (rest.map (·.byteSize)) s.byteSize]
      omega
    · simp only [↓reduceIte, List.map_cons, List.foldl_cons, Nat.zero_add]
      rw [w14_foldl_add_shift ((rest.filter p).map (·.byteSize)) s.byteSize,
          w14_foldl_add_shift (rest.map (·.byteSize)) s.byteSize]
      omega

/-- 40.1 `strip-debug-sections` preserves Wasm v1 magic (`0x6d736100`) and version (`1`) verbatim. -/
theorem w14_wasm_strip_preserves_magic_version (m : W14WasmMod)
    (hm : m.magic = 1836278016) (hv : m.ver = 1) :
    ∃ m', w14StripDebug m = some m' ∧ m'.magic = 1836278016 ∧ m'.ver = 1 := by
  refine ⟨{ magic := m.magic, ver := m.ver, secs := m.secs.filter (fun s => !w14IsDebugSec s) }, ?_, hm, hv⟩
  simp [w14StripDebug, hm, hv]

/-- 40.2 `strip-debug-sections` rejects any binary without the Wasm v1 header. -/
theorem w14_wasm_strip_rejects_bad_header (m : W14WasmMod)
    (hbad : m.magic ≠ 1836278016 ∨ m.ver ≠ 1) :
    w14StripDebug m = none := by
  unfold w14StripDebug; rcases hbad with h1 | h2
  · simp [h1]
  · by_cases h1 : m.magic = 1836278016 <;> simp [h1, h2]

/-- 40.3 Every non-debug section (code, memory, export, data, type, func, global, or non-debug
    custom section) is preserved verbatim by `strip-debug-sections`. -/
theorem w14_wasm_strip_preserves_all_non_debug_sections_verbatim (m m' : W14WasmMod)
    (h : w14StripDebug m = some m') (s : W14WasmSec) (hnd : w14IsDebugSec s = false) :
    s ∈ m'.secs ↔ s ∈ m.secs := by
  unfold w14StripDebug at h; split at h
  . injection h with heq; subst heq; simp [List.mem_filter, hnd]
  · contradiction

/-- 40.4 No debug custom section (`name`, `producers`, `sourceMappingURL`) survives stripping,
    and stripping is idempotent. -/
theorem w14_wasm_strip_drops_only_debug_custom_sections (m m' : W14WasmMod)
    (h : w14StripDebug m = some m') :
    (∀ s, s ∈ m'.secs → w14IsDebugSec s = false) ∧ w14StripDebug m' = some m' := by
  unfold w14StripDebug at h; split at h
  . rename_i hhdr; injection h with heq; subst heq; constructor
    . intro s hs; rw [List.mem_filter] at hs; simpa using hs.2
    . simp only [w14StripDebug, hhdr, reduceIte, Option.some.injEq]; congr 1; apply List.filter_eq_self.mpr; intro s hs
      rw [List.mem_filter] at hs; exact hs.2
  · contradiction

/-- 40.5 `strip-debug-sections` never increases binary size. -/
theorem w14_wasm_strip_never_grows_size (m m' : W14WasmMod)
    (h : w14StripDebug m = some m') :
    w14ModByteSize m' ≤ w14ModByteSize m := by
  unfold w14StripDebug at h; split at h
  . injection h with heq; subst heq; simp only [w14ModByteSize]
    have hle := w14_sum_filter_le m.secs (fun s => !w14IsDebugSec s); omega
  · contradiction

/-- A 3-lane staged accounts row `(pk, bal, code)`. -/
structure W14LaneRow where
  pk   : Int
  bal  : Int
  code : Int
  deriving DecidableEq

/-- Strict ascending PK + valid code `[0, 8192)` predicate of `embed_wasm_accounts.aln:collect`. -/
def w14LanesOrderedOk : Option Int → List W14LaneRow → Bool
  | _, [] => true
  | none, r :: rest => (0 ≤ r.code && r.code < 8192) && w14LanesOrderedOk (some r.pk) rest
  | some prev, r :: rest =>
    (prev < r.pk) && (0 ≤ r.code && r.code < 8192) && w14LanesOrderedOk (some r.pk) rest

/-- Accounts snapshot state modeled as `(pkMap, secIdxPairs, schemaOk)`. -/
structure W14AccSnap where
  rows     : List (Int × W14LaneRow)
  secIdx   : List (Int × Int)
  schemaOk : Bool

/-- Exact `empty-accounts-p` guard of `embed_wasm_accounts.aln`. -/
def w14EmptyAccountsP (s : W14AccSnap) : Bool :=
  s.rows.isEmpty && s.schemaOk

/-- General `db-snap-put` fold for accounts rows. -/
def w14GeneralPutAll (s : W14AccSnap) : List W14LaneRow → W14AccSnap
  | [] => s
  | r :: rest =>
    w14GeneralPutAll
      { s with
        rows := (r.pk, r) :: s.rows.filter (fun kv => kv.1 != r.pk),
        secIdx := (r.code, r.pk) :: s.secIdx.filter (fun cp => cp.2 != r.pk) }
      rest

/-- Exact model of `load-ordered-lanes`: requires `empty-accounts-p`, non-empty lanes, and
    strictly ascending PKs with `0 ≤ code < 8192`; builds the exact PK map and secondary index. -/
def w14LoadOrderedLanes (s : W14AccSnap) (lanes : List W14LaneRow) : Option W14AccSnap :=
  if !w14EmptyAccountsP s || lanes.isEmpty || !w14LanesOrderedOk none lanes then none
  else some { s with
    rows := (lanes.map (fun r => (r.pk, r))).reverse,
    secIdx := (lanes.map (fun r => (r.code, r.pk))).reverse }

/-- 40.6 `load-ordered-lanes` fails closed whenever the snapshot is non-empty or schema-mismatched. -/
theorem w14_load_ordered_lanes_requires_empty_snap (s : W14AccSnap) (lanes : List W14LaneRow)
    (hne : w14EmptyAccountsP s = false) :
    w14LoadOrderedLanes s lanes = none := by
  simp [w14LoadOrderedLanes, hne]

/-- 40.7 `load-ordered-lanes` rejects non-strictly-ascending PKs (`r2.pk ≤ r1.pk`). -/
theorem w14_load_ordered_lanes_requires_strictly_ascending_pks (s : W14AccSnap)
    (r1 r2 : W14LaneRow) (rest : List W14LaneRow) (hle : r2.pk ≤ r1.pk) :
    w14LoadOrderedLanes s (r1 :: r2 :: rest) = none := by
  have hnotlt : decide (r1.pk < r2.pk) = false := by simp only [decide_eq_false_iff_not]; omega
  simp [w14LoadOrderedLanes, w14LanesOrderedOk, hnotlt]

private theorem w14_lanes_ordered_gt_all (prev : Int) (lanes : List W14LaneRow)
    (hok : w14LanesOrderedOk (some prev) lanes = true) :
    ∀ r ∈ lanes, prev < r.pk := by
  induction lanes generalizing prev with
  | nil => intro r hr; cases hr
  | cons x rest ih =>
    simp only [w14LanesOrderedOk, Bool.and_eq_true, decide_eq_true_eq] at hok; intro r hr
    rcases List.mem_cons.mp hr with rfl | hmem
    · exact hok.1.1
    . have hlt := ih x.pk hok.2 r hmem; omega

private theorem w14_general_put_disjoint_acc (rowsAcc : List (Int × W14LaneRow))
    (secAcc : List (Int × Int)) (sc : Bool) (lanes : List W14LaneRow)
    (hdisjR : ∀ r ∈ lanes, ∀ kv ∈ rowsAcc, kv.1 ≠ r.pk)
    (hdisjS : ∀ r ∈ lanes, ∀ cp ∈ secAcc, cp.2 ≠ r.pk)
    (hnd : (lanes.map (·.pk)).Nodup) :
    w14GeneralPutAll { rows := rowsAcc, secIdx := secAcc, schemaOk := sc } lanes =
      { rows := (lanes.map (fun r => (r.pk, r))).reverse ++ rowsAcc,
        secIdx := (lanes.map (fun r => (r.code, r.pk))).reverse ++ secAcc,
        schemaOk := sc } := by
  induction lanes generalizing rowsAcc secAcc with
  | nil => simp [w14GeneralPutAll]
  | cons r rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hfR : rowsAcc.filter (fun kv => kv.1 != r.pk) = rowsAcc :=
      List.filter_eq_self.mpr fun kv hkv => bne_iff_ne.mpr (hdisjR r (List.mem_cons_self ..) kv hkv)
    have hfS : secAcc.filter (fun cp => cp.2 != r.pk) = secAcc :=
      List.filter_eq_self.mpr fun cp hcp => bne_iff_ne.mpr (hdisjS r (List.mem_cons_self ..) cp hcp)
    simp only [w14GeneralPutAll, hfR, hfS]; rw [ih ((r.pk, r) :: rowsAcc) ((r.code, r.pk) :: secAcc)]
    · simp [List.reverse_cons, List.append_assoc]
    . intro x hx kv hkv; rcases List.mem_cons.mp hkv with rfl | hkv'
      . intro heq; apply hnd.1; rw [List.mem_map]; exact .intro x (.intro hx heq.symm)
      · exact hdisjR x (List.mem_cons_of_mem _ hx) kv hkv'
    . intro x hx cp hcp; rcases List.mem_cons.mp hcp with rfl | hcp'
      . intro heq; apply hnd.1; rw [List.mem_map]; exact .intro x (.intro hx heq.symm)
      · exact hdisjS x (List.mem_cons_of_mem _ hx) cp hcp'
    · exact hnd.2

private theorem w14_lanes_ordered_nodup (lanes : List W14LaneRow)
    (hok : w14LanesOrderedOk none lanes = true) :
    (lanes.map (·.pk)).Nodup := by
  cases lanes with
  | nil => simp
  | cons r rest =>
    simp only [w14LanesOrderedOk, Bool.and_eq_true] at hok
    have aux : ∀ (p : Int) (xs : List W14LaneRow),
        w14LanesOrderedOk (some p) xs = true → (xs.map (·.pk)).Nodup := by
      intro p xs hxs
      induction xs generalizing p with
      | nil => simp
      | cons y ys ih =>
        simp only [w14LanesOrderedOk, Bool.and_eq_true, decide_eq_true_eq] at hxs; rw [List.map_cons, List.nodup_cons]
        refine .intro ?_ (ih y.pk hxs.2); intro hmem; rw [List.mem_map] at hmem
        cases hmem; rename_i z h1_; cases h1_; rename_i hz hpk; have hgt := w14_lanes_ordered_gt_all y.pk ys hxs.2 z hz
        omega
    rw [List.map_cons, List.nodup_cons]; refine .intro ?_ (aux r.pk rest hok.2); intro hmem; rw [List.mem_map] at hmem
    cases hmem; rename_i z h1_; cases h1_; rename_i hz hpk; have hgt := w14_lanes_ordered_gt_all r.pk rest hok.2 z hz
    omega

/-- 40.8 `load-ordered-lanes` equivalence: on an empty accounts snapshot with valid strictly
    ascending lanes, `load-ordered-lanes` produces the exact same primary PK map and secondary
    index entries as folding general `db-snap-put`. -/
theorem w14_load_ordered_lanes_matches_general_put (s s' : W14AccSnap)
    (lanes : List W14LaneRow) (hsecEmpty : s.secIdx = [])
    (h : w14LoadOrderedLanes s lanes = some s') :
    s' = w14GeneralPutAll s lanes := by
  unfold w14LoadOrderedLanes at h; split at h
  · contradiction
  . rename_i hcond; injection h with heq; subst heq; simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hcond
    have hemp : s.rows = [] := by
      have he : w14EmptyAccountsP s = true := by
        cases h0 : w14EmptyAccountsP s
        · exact absurd h0 hcond.1.1
        · rfl
      simp only [w14EmptyAccountsP, Bool.and_eq_true, List.isEmpty_iff] at he; exact he.1
    have hok : w14LanesOrderedOk none lanes = true := by
      cases h0 : w14LanesOrderedOk none lanes
      · exact absurd h0 hcond.2
      · rfl
    have hnd := w14_lanes_ordered_nodup lanes hok
    cases s with
    | mk rows secIdx sc =>
      simp only at hemp hsecEmpty; subst hemp hsecEmpty
      rw [w14_general_put_disjoint_acc [] [] sc lanes (by simp) (by simp) hnd]; simp

/-- Ordered B-tree (`db.btree/OrdTree`) with cached subtree size. -/
inductive W14OrdTree
  | empty
  | node (sz : Nat) (pk : Int) (left right : W14OrdTree)

/-- Cached subtree size field `bt/ord-size`. -/
def w14OrdSize : W14OrdTree → Nat
  | W14OrdTree.empty => 0
  | W14OrdTree.node sz _ _ _ => sz

/-- True node count of `W14OrdTree`. -/
def w14OrdCount : W14OrdTree → Nat
  | W14OrdTree.empty => 0
  | W14OrdTree.node _ _ l r => w14OrdCount l + 1 + w14OrdCount r

/-- Size-field invariant of `OrdTree`. -/
def w14OrdSizeValid : W14OrdTree → Prop
  | W14OrdTree.empty => True
  | W14OrdTree.node sz _ l r => sz = w14OrdCount l + 1 + w14OrdCount r ∧ w14OrdSizeValid l ∧ w14OrdSizeValid r

/-- In-order PK list specification of `W14OrdTree`. -/
def w14InOrder : W14OrdTree → List Int
  | W14OrdTree.empty => []
  | W14OrdTree.node _ pk l r => w14InOrder l ++ [pk] ++ w14InOrder r

/-- Exact indexed scatter model of `lib/db/store.aln:fill-colseg-pks`:
    places root `pk` at `start + ordSize l`, recurses on `l` at `start`, then `r` at `start + ordSize l + 1`. -/
def w14FillColsegAt : W14OrdTree → Nat → (Nat → Int) → (Nat → Int)
  | W14OrdTree.empty, _, arr => arr
  | W14OrdTree.node _ pk l r, start, arr =>
    let mid := start + w14OrdSize l
    let arr1 := fun idx => if idx == mid then pk else arr idx
    let arr2 := w14FillColsegAt l start arr1
    w14FillColsegAt r (mid + 1) arr2

/-- Strict BST ordering invariant on `W14OrdTree`. -/
def w14OrdBst : W14OrdTree → Prop
  | W14OrdTree.empty => True
  | W14OrdTree.node _ pk l r =>
    (∀ x ∈ w14InOrder l, x < pk) ∧
    (∀ y ∈ w14InOrder r, pk < y) ∧
    w14OrdBst l ∧ w14OrdBst r

/-- Strict ascending list predicate. -/
def w14StrictSorted : List Int → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a < b ∧ w14StrictSorted (b :: rest)

private theorem w14_ord_size_eq_count (t : W14OrdTree) (hv : w14OrdSizeValid t) : w14OrdSize t = w14OrdCount t := by
  cases t with | empty => rfl | node sz pk l r => exact hv.1

private theorem w14_in_order_len_eq_count (t : W14OrdTree) : (w14InOrder t).length = w14OrdCount t := by
  induction t with
  | empty => rfl
  | node _ pk l r ihl ihr => simp only [w14InOrder, w14OrdCount, List.length_append, List.length_singleton, ihl, ihr]

private theorem w14_in_order_len_eq_size (t : W14OrdTree) (hv : w14OrdSizeValid t) :
    (w14InOrder t).length = w14OrdSize t := by
  rw [w14_in_order_len_eq_count, w14_ord_size_eq_count t hv]

private theorem w14_fill_colseg_at_outside (t : W14OrdTree) (hv : w14OrdSizeValid t)
    (start idx : Nat) (arr : Nat -> Int) (hout : idx < start \/ start + w14OrdSize t <= idx) :
    w14FillColsegAt t start arr idx = arr idx := by
  induction t generalizing start arr with
  | empty => rfl
  | node sz pk l r ihl ihr =>
    cases hv; rename_i hsz h1_; cases h1_; rename_i hvl hvr; have hsl := w14_ord_size_eq_count l hvl
    have hsr := w14_ord_size_eq_count r hvr; simp only [w14OrdSize] at hout; simp only [w14FillColsegAt]
    have houtr : idx < start + w14OrdSize l + 1 \/ start + w14OrdSize l + 1 + w14OrdSize r <= idx := by omega
    rw [ihr hvr (start + w14OrdSize l + 1) _ houtr]; have houtl : idx < start \/ start + w14OrdSize l <= idx := by omega
    rw [ihl hvl start _ houtl]
    have hnemid : (idx == start + w14OrdSize l) = false := by simp only [beq_eq_false_iff_ne]; omega
    simp [hnemid]

private theorem w14_fill_colseg_at_eq_in_order (t : W14OrdTree) (hv : w14OrdSizeValid t)
    (start i : Nat) (arr : Nat -> Int) (hi : i < w14OrdSize t) : w14FillColsegAt t start arr (start + i) =
    (w14InOrder t)[i]'(by rw [w14_in_order_len_eq_size t hv]; exact hi) := by
  induction t generalizing start i arr with
  | empty => simp only [w14OrdSize] at hi; omega
  | node sz pk l r ihl ihr =>
    cases hv; rename_i hsz h1_; cases h1_; rename_i hvl hvr; have hsl := w14_ord_size_eq_count l hvl
    have hsr := w14_ord_size_eq_count r hvr
    have hlenL : (w14InOrder l).length = w14OrdSize l := w14_in_order_len_eq_size l hvl
    have hlenR : (w14InOrder r).length = w14OrdSize r := w14_in_order_len_eq_size r hvr; simp only [w14OrdSize] at hi
    simp only [w14FillColsegAt, w14InOrder]; by_cases hlt : i < w14OrdSize l
    · have houtr : start + i < start + w14OrdSize l + 1 ∨
                   start + w14OrdSize l + 1 + w14OrdSize r ≤ start + i := Or.inl (by omega)
      rw [w14_fill_colseg_at_outside r hvr (start + w14OrdSize l + 1) (start + i) _ houtr]; rw [ihl hvl start i _ hlt]
      have hiL : i < (w14InOrder l).length := by omega
      simp [List.append_assoc, List.getElem_append_left hiL]
    · by_cases heq : i = w14OrdSize l
      · subst heq
        have houtr : start + w14OrdSize l < start + w14OrdSize l + 1 ∨
                     start + w14OrdSize l + 1 + w14OrdSize r ≤ start + w14OrdSize l := Or.inl (by omega)
        rw [w14_fill_colseg_at_outside r hvr (start + w14OrdSize l + 1) (start + w14OrdSize l) _ houtr]
        have houtl : start + w14OrdSize l < start ∨
                     start + w14OrdSize l ≤ start + w14OrdSize l := Or.inr (Nat.le_refl _)
        rw [w14_fill_colseg_at_outside l hvl start (start + w14OrdSize l) _ houtl]
        simp only [beq_self_eq_true, reduceIte]; have hgeL : (w14InOrder l).length <= w14OrdSize l := by omega
        simp [List.append_assoc, List.getElem_append_right hgeL, hlenL]
      · have hgt : w14OrdSize l < i := by omega
        let k := i - w14OrdSize l - 1; have hk : k < w14OrdSize r := by omega
        have hidx : start + i = (start + w14OrdSize l + 1) + k := by omega
        rw [hidx, ihr hvr (start + w14OrdSize l + 1) k _ hk]; have hgeL : (w14InOrder l).length <= i := by omega
        have hsub : i - (w14InOrder l).length = k + 1 := by omega
        simp [List.append_assoc, List.getElem_append_right hgeL, hsub]

private theorem w14_strict_sorted_append_mid (l r : List Int) (pk : Int)
    (hl : w14StrictSorted l) (hr : w14StrictSorted r)
    (hlt : ∀ x ∈ l, x < pk) (hgt : ∀ y ∈ r, pk < y) :
    w14StrictSorted (l ++ [pk] ++ r) := by
  induction l with
  | nil =>
    simp only [List.nil_append, List.cons_append]
    cases r with | nil => trivial | cons y ys => exact .intro (hgt y (List.mem_cons_self ..)) hr
  | cons a as ih =>
    cases as with
    | nil =>
      simp only [List.cons_append, List.nil_append]; refine .intro (hlt a (List.mem_cons_self ..)) ?_
      cases r with | nil => trivial | cons y ys => exact .intro (hgt y (List.mem_cons_self ..)) hr
    | cons b bs =>
      simp only [List.cons_append] at *
      exact ⟨hl.1, ih hl.2 (fun x hx => hlt x (List.mem_cons_of_mem _ hx))⟩

private theorem w14_in_order_strict_sorted (t : W14OrdTree) (hbst : w14OrdBst t) : w14StrictSorted (w14InOrder t) := by
  induction t with
  | empty => trivial
  | node _ pk l r ihl ihr =>
    rcases hbst with ⟨hlt, hgt, hbl, hbr⟩
    exact w14_strict_sorted_append_mid _ _ pk (ihl hbl) (ihr hbr) hlt hgt

private theorem w14_strict_sorted_getElem (xs : List Int) (hs : w14StrictSorted xs)
    (i j : Nat) (hij : i < j) (hj : j < xs.length) : xs[i]'(Nat.lt_trans hij hj) < xs[j]'hj := by
  induction xs generalizing i j with
  | nil => simp at hj
  | cons a rest ih =>
    cases rest with
    | nil => simp at hj; omega
    | cons b bs =>
      rcases hs with ⟨hab, hrest⟩
      cases i with
      | zero =>
        cases j with
        | zero => omega
        | succ j' =>
          cases j' with
          | zero => exact hab
          | succ j'' =>
            have hj' : j'' + 1 < (b :: bs).length := by simp only [List.length_cons] at hj |-; omega
            have hbj : (b :: bs)[0]'(by simp) < (b :: bs)[j'' + 1]'hj' := ih hrest 0 (j'' + 1) (by omega) hj'
            simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hbj ⊢
            omega
      | succ i' =>
        cases j with
        | zero => omega
        | succ j' => simp only [List.getElem_cons_succ]; exact ih hrest i' j' (by omega) (by simp at hj; omega)

/-- 40.9 `fill-colseg-pks` indexed scatter exactness: for any size-valid `OrdTree`,
    `w14FillColsegAt t start arr` writes `(w14InOrder t)[i]` at `start + i` for every
    `i < w14OrdSize t`, proving `ordSize`-based index placement matches in-order traversal. -/
theorem w14_fill_colseg_pks_length_exact (t : W14OrdTree) (hv : w14OrdSizeValid t)
    (start : Nat) (arr : Nat → Int) :
    (w14InOrder t).length = w14OrdSize t ∧
    ∀ (i : Nat) (hi : i < (w14InOrder t).length),
      w14FillColsegAt t start arr (start + i) = (w14InOrder t)[i]'hi :=
  ⟨w14_in_order_len_eq_size t hv, fun i hi =>
    w14_fill_colseg_at_eq_in_order t hv start i arr (by rwa [← w14_in_order_len_eq_size t hv])⟩

/-- 40.10 `fill-colseg-pks` indexed scatter on any size-valid BST produces a strictly ascending
    output array slice `[start, start + ordSize t)`. -/
theorem w14_fill_colseg_pks_preserves_sorted_order (t : W14OrdTree)
    (hv : w14OrdSizeValid t) (hbst : w14OrdBst t) (start : Nat) (arr : Nat → Int)
    (i j : Nat) (hij : i < j) (hj : j < w14OrdSize t) :
    w14FillColsegAt t start arr (start + i) < w14FillColsegAt t start arr (start + j) := by
  rw [w14_fill_colseg_at_eq_in_order t hv start i arr (Nat.lt_trans hij hj),
      w14_fill_colseg_at_eq_in_order t hv start j arr hj]
  exact w14_strict_sorted_getElem (w14InOrder t) (w14_in_order_strict_sorted t hbst) i j hij
    (by rw [w14_in_order_len_eq_size t hv]; exact hj)

/-!
================================================================================
Section 41: Distributed AQL Joins (`lib/db/acr_dist_aql_join.aln`,
`acr_dist_aql_push.aln`), Secondary Index `SIDX` & 2PC Coalescing
(`lib/db/acr_dist_alnr_node.aln`)
================================================================================
-/

/-- Probe row `(pk, joinKey, val)` where `joinKey = none` models SQL NULL. -/
structure W14ProbeRow where
  pk   : Int
  jkey : Option Int
  val  : Int
  deriving DecidableEq

/-- Build row `(joinKey, payload)`. -/
structure W14BuildRow where
  jkey    : Option Int
  payload : Int
  deriving DecidableEq

/-- Exact NULL-safe join key equality: `none` never matches `none` (matches `db.aql/aql-hash-join`). -/
def w14KeyMatch (a b : Option Int) : Bool :=
  match a, b with
  | some x, some y => x == y
  | _, _ => false

/-- Per-probe-row INNER join matches against `build` in build order. -/
def w14ProbeInner (p : W14ProbeRow) (build : List W14BuildRow) : List (W14ProbeRow × Option W14BuildRow) :=
  (build.filter (fun b => w14KeyMatch p.jkey b.jkey)).map (fun b => (p, some b))

/-- Per-probe-row LEFT join matches against `build` (pads unmatched probe row with `none`). -/
def w14ProbeLeft (p : W14ProbeRow) (build : List W14BuildRow) : List (W14ProbeRow × Option W14BuildRow) :=
  let ms := w14ProbeInner p build
  if ms.isEmpty then [(p, none)] else ms

/-- Single-node INNER hash join oracle over ordered probe rows. -/
def w14HashJoinInner (probe : List W14ProbeRow) (build : List W14BuildRow) :
    List (W14ProbeRow × Option W14BuildRow) :=
  probe.flatMap (fun p => w14ProbeInner p build)

/-- Single-node LEFT hash join oracle over ordered probe rows. -/
def w14HashJoinLeft (probe : List W14ProbeRow) (build : List W14BuildRow) :
    List (W14ProbeRow × Option W14BuildRow) :=
  probe.flatMap (fun p => w14ProbeLeft p build)

/-- Non-decreasing PK-order predicate on a list with key extractor `pkOf`. -/
def w14PkSorted {α : Type} (pkOf : α → Int) : List α → Prop
  | [] => True
  | x :: rest => (∀ y ∈ rest, pkOf x ≤ pkOf y) ∧ w14PkSorted pkOf rest

/-- Real 2-way PK-ordered merge (left-biased on equal keys, matching `acr_dist_aql_join.aln`). -/
def w14MergeByPk {α : Type} (pkOf : α → Int) : List α → List α → List α
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
    if pkOf x ≤ pkOf y then
      x :: w14MergeByPk pkOf xs (y :: ys)
    else
      y :: w14MergeByPk pkOf (x :: xs) ys

/-- K-way PK-ordered merge over a list of per-shard PK-sorted lists. -/
def w14KWayMergeByPk {α : Type} (pkOf : α → Int) : List (List α) → List α
  | [] => []
  | sh :: rest => w14MergeByPk pkOf sh (w14KWayMergeByPk pkOf rest)

private theorem w14_merge_by_pk_nil_right {α : Type} (pkOf : α → Int) (xs : List α) :
    w14MergeByPk pkOf xs [] = xs := by
  cases xs <;> simp [w14MergeByPk]

private theorem w14_merge_by_pk_mem {α : Type} (pkOf : α → Int) (xs ys : List α) (z : α) :
    z ∈ w14MergeByPk pkOf xs ys → z ∈ xs ∨ z ∈ ys := by
  induction xs generalizing ys with
  | nil => intro hz; simp only [w14MergeByPk] at hz; exact Or.inr hz
  | cons x xs ihx =>
    induction ys with
    | nil => intro hz; rw [w14_merge_by_pk_nil_right] at hz; exact Or.inl hz
    | cons y ys ihy =>
      intro hz; simp only [w14MergeByPk] at hz; split at hz
      · rcases List.mem_cons.mp hz with rfl | hz'
        · exact Or.inl (List.mem_cons_self ..)
        · rcases ihx (y :: ys) hz' with h1 | h2
          · exact Or.inl (List.mem_cons_of_mem _ h1)
          · exact Or.inr h2
      · rcases List.mem_cons.mp hz with rfl | hz'
        · exact Or.inr (List.mem_cons_self ..)
        · rcases ihy hz' with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (List.mem_cons_of_mem _ h2)

private theorem w14_merge_by_pk_sorted {α : Type} (pkOf : α → Int) (xs ys : List α)
    (hxs : w14PkSorted pkOf xs) (hys : w14PkSorted pkOf ys) :
    w14PkSorted pkOf (w14MergeByPk pkOf xs ys) := by
  induction xs generalizing ys with
  | nil => simpa [w14MergeByPk] using hys
  | cons x xs ihx =>
    induction ys with
    | nil => rw [w14_merge_by_pk_nil_right]; exact hxs
    | cons y ys ihy =>
      cases hxs; rename_i hxle hxs'; cases hys; rename_i hyle hys'; simp only [w14MergeByPk]; split
      . rename_i hxy; refine .intro ?_ (ihx (y :: ys) hxs' (.intro hyle hys')); intro z hz
        rcases w14_merge_by_pk_mem pkOf xs (y :: ys) z hz with h1 | h2
        · exact hxle z h1
        · rcases List.mem_cons.mp h2 with rfl | h2'
          · exact hxy
          · have hyz := hyle z h2'; omega
      . rename_i hxy; refine .intro ?_ (ihy hys'); intro z hz
        rcases w14_merge_by_pk_mem pkOf (x :: xs) ys z hz with h1 | h2
        · rcases List.mem_cons.mp h1 with rfl | h1'
          · omega
          · have hxz := hxle z h1'; omega
        · exact hyle z h2

private theorem w14_kway_merge_sorted {α : Type} (pkOf : α → Int) (shards : List (List α))
    (hs : ∀ sh ∈ shards, w14PkSorted pkOf sh) :
    w14PkSorted pkOf (w14KWayMergeByPk pkOf shards) := by
  induction shards with
  | nil => trivial
  | cons sh rest ih =>
    exact w14_merge_by_pk_sorted pkOf sh _ (hs sh (List.mem_cons_self ..))
      (ih (fun s hs' => hs s (List.mem_cons_of_mem _ hs')))

private theorem w14_merge_by_pk_append_left {β : Type} (pkB : β → Int)
    (pre xs ys : List β) (hle : ∀ a ∈ pre, ∀ b ∈ ys, pkB a ≤ pkB b) :
    w14MergeByPk pkB (pre ++ xs) ys = pre ++ w14MergeByPk pkB xs ys := by
  induction pre with
  | nil => rfl
  | cons a rest ih =>
    cases ys with
    | nil => simp [w14_merge_by_pk_nil_right]
    | cons b bs =>
      have hab : pkB a ≤ pkB b := hle a (List.mem_cons_self ..) b (List.mem_cons_self ..)
      simp only [List.cons_append, w14MergeByPk, hab, ↓reduceIte]
      rw [ih (fun x hx y hy => hle x (List.mem_cons_of_mem _ hx) y hy)]

private theorem w14_merge_by_pk_append_right {β : Type} (pkB : β → Int)
    (xs pre ys : List β) (hlt : ∀ b ∈ pre, ∀ a ∈ xs, pkB b < pkB a) :
    w14MergeByPk pkB xs (pre ++ ys) = pre ++ w14MergeByPk pkB xs ys := by
  induction pre with
  | nil => rfl
  | cons b rest ih =>
    cases xs with
    | nil => simp [w14MergeByPk]
    | cons a as =>
      have hba : Not (pkB a <= pkB b) := by have h := hlt b (List.mem_cons_self ..) a (List.mem_cons_self ..); omega
      simp only [List.cons_append, w14MergeByPk, hba, ↓reduceIte]
      rw [ih (fun y hy x hx => hlt y (List.mem_cons_of_mem _ hy) x hx)]

private theorem w14_merge_by_pk_flatMap_comm {α β : Type} (pkA : α → Int) (pkB : β → Int)
    (f : α → List β) (hpk : ∀ a, ∀ b ∈ f a, pkB b = pkA a)
    (xs ys : List α) (hxs : w14PkSorted pkA xs) (hys : w14PkSorted pkA ys) :
    w14MergeByPk pkB (xs.flatMap f) (ys.flatMap f) = (w14MergeByPk pkA xs ys).flatMap f := by
  induction xs generalizing ys with
  | nil => simp [w14MergeByPk]
  | cons x xs ihx =>
    induction ys with
    | nil => simp [w14_merge_by_pk_nil_right]
    | cons y ys ihy =>
      cases hxs; rename_i hxle hxs'; cases hys; rename_i hyle hys'; simp only [w14MergeByPk]; split
      . rename_i hxy; have hstep : (x :: xs).flatMap f = f x ++ xs.flatMap f := List.flatMap_cons
        rw [hstep, List.flatMap_cons (x := x) (xs := w14MergeByPk pkA xs (y :: ys))]
        rw [w14_merge_by_pk_append_left pkB (f x) (xs.flatMap f) ((y :: ys).flatMap f)]
        · rw [ihx (y :: ys) hxs' ⟨hyle, hys'⟩]
        . intro a ha b hb; rw [hpk x a ha]; rw [List.mem_flatMap] at hb
          cases hb; rename_i y' h1_; cases h1_; rename_i hy' hbf; rw [hpk y' b hbf]
          rcases List.mem_cons.mp hy' with rfl | hy''
          · exact hxy
          · have := hyle y' hy''; omega
      . rename_i hxy; have hstep : (y :: ys).flatMap f = f y ++ ys.flatMap f := List.flatMap_cons
        rw [hstep, List.flatMap_cons (x := y) (xs := w14MergeByPk pkA (x :: xs) ys)]
        rw [w14_merge_by_pk_append_right pkB ((x :: xs).flatMap f) (f y) (ys.flatMap f)]
        · rw [ihy hys']
        . intro b hb a ha; rw [hpk y b hb]; rw [List.mem_flatMap] at ha
          cases ha; rename_i x' h1_; cases h1_; rename_i hx' haf; rw [hpk x' a haf]
          rcases List.mem_cons.mp hx' with rfl | hx''
          · omega
          · have := hxle x' hx''; omega

private theorem w14_kway_merge_flatMap_comm {α β : Type} (pkA : α → Int) (pkB : β → Int)
    (f : α → List β) (hpk : ∀ a, ∀ b ∈ f a, pkB b = pkA a)
    (shards : List (List α)) (hs : ∀ sh ∈ shards, w14PkSorted pkA sh) :
    w14KWayMergeByPk pkB (shards.map (·.flatMap f)) =
    (w14KWayMergeByPk pkA shards).flatMap f := by
  induction shards with
  | nil => simp [w14KWayMergeByPk]
  | cons sh rest ih =>
    simp only [List.map_cons, w14KWayMergeByPk]
    have hrest : ∀ s ∈ rest, w14PkSorted pkA s := fun s hs' => hs s (List.mem_cons_of_mem _ hs')
    rw [ih hrest]
    exact w14_merge_by_pk_flatMap_comm pkA pkB f hpk sh (w14KWayMergeByPk pkA rest)
      (hs sh (List.mem_cons_self ..)) (w14_kway_merge_sorted pkA rest hrest)

/-- 41.1 Broadcast INNER hash-join distributed pushdown + real K-way PK-order merge equals
    single-node INNER join oracle on the K-way PK-merged relation (preserving 1:N build-order duplicates). -/
theorem w14_bjoin_inner_distributed_eq_oracle (shards : List (List W14ProbeRow))
    (build : List W14BuildRow) (hsorted : ∀ sh ∈ shards, w14PkSorted (·.pk) sh) :
    w14KWayMergeByPk (·.1.pk) (shards.map (fun sh => w14HashJoinInner sh build)) =
    w14HashJoinInner (w14KWayMergeByPk (·.pk) shards) build := by
  apply w14_kway_merge_flatMap_comm (·.pk) (·.1.pk) (fun p => w14ProbeInner p build)
  . intro p b hb; simp only [w14ProbeInner, List.mem_map] at hb
    cases hb; rename_i _ h2_; cases h2_; rename_i _ h1_; subst h1_; rfl
  · exact hsorted

/-- 41.2 Broadcast LEFT hash-join distributed pushdown + real K-way PK-order merge equals
    single-node LEFT join oracle on the K-way PK-merged relation (preserving NULL-padded unmatched rows). -/
theorem w14_bjoin_left_distributed_eq_oracle (shards : List (List W14ProbeRow))
    (build : List W14BuildRow) (hsorted : ∀ sh ∈ shards, w14PkSorted (·.pk) sh) :
    w14KWayMergeByPk (·.1.pk) (shards.map (fun sh => w14HashJoinLeft sh build)) =
    w14HashJoinLeft (w14KWayMergeByPk (·.pk) shards) build := by
  apply w14_kway_merge_flatMap_comm (·.pk) (·.1.pk) (fun p => w14ProbeLeft p build)
  . intro p b hb; dsimp only [w14ProbeLeft] at hb; split at hb
    · simp only [List.mem_singleton] at hb; subst hb; rfl
    . simp only [w14ProbeInner, List.mem_map] at hb; cases hb; rename_i _ h2_; cases h2_; rename_i _ h1_; subst h1_; rfl
  · exact hsorted

/-- 41.3 NULL join keys never match any build row in INNER or LEFT join; in LEFT join
    they emit exactly one NULL-padded row. -/
theorem w14_bjoin_null_key_never_matches (p : W14ProbeRow) (build : List W14BuildRow)
    (hnull : p.jkey = none) :
    w14ProbeInner p build = [] ∧ w14ProbeLeft p build = [(p, none)] := by
  have hf : build.filter (fun b => w14KeyMatch p.jkey b.jkey) = [] := by
    induction build with | nil => rfl | cons b rest ih => simp [hnull, w14KeyMatch]
  simp [w14ProbeInner, w14ProbeLeft, hf]

private theorem w14_flatMap_congr {α β : Type} (xs : List α) (f g : α → List β)
    (h : ∀ x ∈ xs, f x = g x) : xs.flatMap f = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.flatMap_cons]; rw [h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-- Co-partitioned KV×Doc join on `id`: returns `(id, val, bodyLen)` pairs. -/
def w14CopartJoin (kvs : List (Int × Int)) (docs : List (Int × Nat)) : List (Int × Int × Nat) :=
  kvs.flatMap fun kv =>
    (docs.filter (fun d => d.1 == kv.1)).map (fun d => (kv.1, kv.2, d.2))

/-- 41.4 Co-partitioned KV×Doc shard-local join exactness: when KV and Doc rows are
    partitioned by the same route key (zero cross-shard key overlap), shard-local joins
    equal the global single-node join. -/
theorem w14_cjoin_copart_rows_eq_oracle
    (kv1 kv2 : List (Int × Int)) (doc1 doc2 : List (Int × Nat))
    (h12 : ∀ kv ∈ kv1, ∀ d ∈ doc2, d.1 ≠ kv.1)
    (h21 : ∀ kv ∈ kv2, ∀ d ∈ doc1, d.1 ≠ kv.1) :
    w14CopartJoin kv1 doc1 ++ w14CopartJoin kv2 doc2 =
    w14CopartJoin (kv1 ++ kv2) (doc1 ++ doc2) := by
  unfold w14CopartJoin; rw [List.flatMap_append]; congr 1
  . apply w14_flatMap_congr; intro kv hkv
    have hempty : doc2.filter (fun d => d.1 == kv.1) = [] := by
      induction doc2 with
      | nil => rfl
      | cons d ds ih =>
        have hne : d.1 ≠ kv.1 := h12 kv hkv d (List.mem_cons_self ..)
        have hbeq : (d.1 == kv.1) = false := by simp only [beq_eq_false_iff_ne]; exact hne
        simp only [List.filter_cons, hbeq, Bool.false_eq_true, ↓reduceIte]
        exact ih (fun k hk d' hd' => h12 k hk d' (List.mem_cons_of_mem _ hd'))
    simp [List.filter_append, hempty]
  . apply w14_flatMap_congr; intro kv hkv
    have hempty : doc1.filter (fun d => d.1 == kv.1) = [] := by
      induction doc1 with
      | nil => rfl
      | cons d ds ih =>
        have hne : d.1 ≠ kv.1 := h21 kv hkv d (List.mem_cons_self ..)
        have hbeq : (d.1 == kv.1) = false := by simp only [beq_eq_false_iff_ne]; exact hne
        simp only [List.filter_cons, hbeq, Bool.false_eq_true, ↓reduceIte]
        exact ih (fun k hk d' hd' => h21 k hk d' (List.mem_cons_of_mem _ hd'))
    simp [List.filter_append, hempty]

/-- Partial aggregate `(count, sumVal, sumBodyBytes)` for `dist-aql-copart-agg`. -/
structure W14CopartAgg where
  cnt   : Nat
  sumV  : Int
  bytes : Nat
  deriving DecidableEq

/-- Combine two shard-local `CJOIN` partial aggregates. -/
def w14MergeAgg (a b : W14CopartAgg) : W14CopartAgg :=
  { cnt := a.cnt + b.cnt, sumV := a.sumV + b.sumV, bytes := a.bytes + b.bytes }

/-- Compute `(COUNT, SUM(val), SUM(body_bytes))` over joined rows. -/
def w14EvalCopartAgg : List (Int × Int × Nat) → W14CopartAgg
  | [] => { cnt := 0, sumV := 0, bytes := 0 }
  | (_, v, b) :: rest =>
    let r := w14EvalCopartAgg rest
    { cnt := 1 + r.cnt, sumV := v + r.sumV, bytes := b + r.bytes }

/-- 41.5 Co-partitioned KV×Doc aggregate homomorphism: `w14EvalCopartAgg` distributes across
    shard concatenation via `w14MergeAgg`. -/
theorem w14_cjoin_copart_agg_homomorphism (a b : List (Int × Int × Nat)) :
    w14EvalCopartAgg (a ++ b) = w14MergeAgg (w14EvalCopartAgg a) (w14EvalCopartAgg b) := by
  induction a with
  | nil => simp [w14EvalCopartAgg, w14MergeAgg]
  | cons row rest ih =>
    cases row; rename_i _ h1_; cases h1_; rename_i v nb; simp only [List.cons_append, w14EvalCopartAgg, ih, w14MergeAgg]
    congr 1 <;> omega

/-- Secondary index predicate `SIDX`: `vlo ≤ val ≤ vhi ∧ lo ≤ pk ≤ hi`. -/
def w14SidxFilter (rows : List (Int × Int)) (vlo vhi lo hi : Int) : List (Int × Int) :=
  rows.filter fun kv => decide (lo ≤ kv.1 ∧ kv.1 ≤ hi ∧ vlo ≤ kv.2 ∧ kv.2 ≤ vhi)

private theorem w14_sidx_filter_eq_flatMap (rows : List (Int × Int)) (vlo vhi lo hi : Int) :
    w14SidxFilter rows vlo vhi lo hi =
    rows.flatMap (fun kv => if decide (lo ≤ kv.1 ∧ kv.1 ≤ hi ∧ vlo ≤ kv.2 ∧ kv.2 ≤ vhi) then [kv] else []) := by
  induction rows with
  | nil => rfl
  | cons kv rest ih =>
    unfold w14SidxFilter; rw [List.filter_cons, List.flatMap_cons]
    cases h : decide (lo <= kv.1 /\ kv.1 <= hi /\ vlo <= kv.2 /\ kv.2 <= vhi)
    . simp only [Bool.false_eq_true, reduceIte, List.nil_append]; exact ih
    · simp only [↓reduceIte, List.cons_append, List.nil_append]
      exact congrArg (kv :: ·) ih

/-- 41.6 Lazy per-shard secondary index `SIDX` scatter-gather + real K-way PK-order merge
    equals single-node `SIDX` over the K-way PK-merged relation. -/
theorem w14_sidx_scatter_gather_eq_exact (shards : List (List (Int × Int)))
    (vlo vhi lo hi : Int) (hsorted : ∀ sh ∈ shards, w14PkSorted Prod.fst sh) :
    w14KWayMergeByPk Prod.fst (shards.map (fun sh => w14SidxFilter sh vlo vhi lo hi)) =
    w14SidxFilter (w14KWayMergeByPk Prod.fst shards) vlo vhi lo hi := by
  have hmap : shards.map (fun sh => w14SidxFilter sh vlo vhi lo hi) =
      shards.map (·.flatMap (fun kv => if decide (lo ≤ kv.1 ∧ kv.1 ≤ hi ∧ vlo ≤ kv.2 ∧ kv.2 ≤ vhi) then [kv] else [])) := by
    apply List.map_congr_left; intro sh _; exact w14_sidx_filter_eq_flatMap sh vlo vhi lo hi
  rw [hmap, w14_sidx_filter_eq_flatMap]; apply w14_kway_merge_flatMap_comm Prod.fst Prod.fst _ _ shards hsorted
  intro kv b hb; split at hb
  · simp only [List.mem_singleton] at hb; subst hb; rfl
  · cases hb

/-- 41.7 `dist-aql-sec-idx-eq` (`vlo = vhi = v`) selects exactly rows with `val = v` and `lo ≤ pk ≤ hi`. -/
theorem w14_sidx_eq_is_singleton_range (rows : List (Int × Int)) (v lo hi : Int) (kv : Int × Int) :
    kv ∈ w14SidxFilter rows v v lo hi ↔ kv ∈ rows ∧ lo ≤ kv.1 ∧ kv.1 ≤ hi ∧ kv.2 = v := by
  simp only [w14SidxFilter, List.mem_filter, decide_eq_true_eq]; constructor
  · intro ⟨hmem, h1, h2, h3, h4⟩
    exact ⟨hmem, h1, h2, by omega⟩
  · intro ⟨hmem, h1, h2, h3⟩
    exact ⟨hmem, h1, h2, by omega, by omega⟩

/-- Exact model of `acr_dist_alnr_node.aln:commits-only-p` (every op is 33 = 2PC COMMIT). -/
def w14CommitsOnlyP (ops : List Nat) : Bool :=
  ops.all (· == 33)

/-- Exact model of `acr_dist_alnr_node.aln:next-due` for 1 ms 2PC COMMIT coalescing:
    `inflight : Int` uses `-1` for "no sync in flight" and `≥ 0` for the in-flight sequence
    (matching `(fx>= (pipe-inflight p) 0)` 1:1 with zero mismatch at `inflight = 0`). -/
def w14NextDue (curDue : Nat) (before inflight synced : Int) (nowNs : Nat) (ops : List Nat) : Nat :=
  if !w14CommitsOnlyP ops then 0
  else if curDue > 0 then curDue
  else if before > (if inflight ≥ 0 then inflight else synced) then 0
  else nowNs + 1000000

/-- 41.8 2PC COMMIT coalescing deadline: non-commit batches always demand immediate fdatasync (`0`),
    while a commits-only batch with no prior unsynced writes (`before ≤ effectiveSynced`, where
    `inflight ≥ 0` takes precedence over `synced`, including `inflight = 0`) sets a positive
    coalescing deadline. -/
theorem w14_2pc_coalesce_commits_only_sets_deadline (curDue : Nat) (before inflight synced : Int)
    (nowNs : Nat) (ops : List Nat) :
    (w14CommitsOnlyP ops = false → w14NextDue curDue before inflight synced nowNs ops = 0) ∧
    (w14CommitsOnlyP ops = true → before ≤ (if inflight ≥ 0 then inflight else synced) →
      w14NextDue curDue before inflight synced nowNs ops > 0) := by
  constructor
  · intro hnc; simp [w14NextDue, hnc]
  . intro hc hle; unfold w14NextDue; simp only [hc, Bool.not_true, Bool.false_eq_true, reduceIte]; split
    · assumption
    · have hng : ¬(before > if inflight ≥ 0 then inflight else synced) := by omega
      simp [hng]

/-- Held reply entry `(reqId, commitSeq)` in `pipe-held`. -/
structure W14HeldReply where
  reqId : Nat
  seq   : Nat
  deriving DecidableEq

/-- Exact model of `acr_dist_alnr_node.aln:release`: partitions held replies into `(released, kept)`. -/
def w14PipeRelease (held : List W14HeldReply) (syncedSeq : Nat) :
    List W14HeldReply × List W14HeldReply :=
  (held.filter (fun h => h.seq ≤ syncedSeq), held.filter (fun h => !(h.seq ≤ syncedSeq)))

/-- 41.9 Fdatasync-before-ack invariant under 1 ms 2PC coalescing: every released reply has
    `seq ≤ syncedSeq`, and every reply with `seq > syncedSeq` remains strictly held. -/
theorem w14_2pc_coalesce_holds_replies_until_nsynced (held : List W14HeldReply)
    (syncedSeq : Nat) (h : W14HeldReply) (hmem : h ∈ held) :
    (h ∈ (w14PipeRelease held syncedSeq).1 → h.seq ≤ syncedSeq) ∧
    (h.seq > syncedSeq → h ∈ (w14PipeRelease held syncedSeq).2) := by
  constructor
  . intro hr; simp only [w14PipeRelease, List.mem_filter, decide_eq_true_eq] at hr; exact hr.2
  . intro hgt; simp only [w14PipeRelease, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
    exact .intro hmem (by omega)

/-- Pipeline state for `on-synced`. -/
structure W14PipeSt where
  synced : Nat
  held   : List W14HeldReply
  dead   : Bool

/-- Exact model of `acr_dist_alnr_node.aln:on-synced`: `rc < 0` fails all held replies with
    status 4 and marks the pipe dead; `rc ≥ 0` advances `synced` and releases `seq ≤ synced`. -/
def w14OnSynced (p : W14PipeSt) (seq : Nat) (rc : Int) : W14PipeSt × List W14HeldReply × List W14HeldReply :=
  if rc < 0 then
    ({ p with held := [], dead := true }, [], p.held)
  else
    let res := w14PipeRelease p.held seq
    ({ p with synced := seq, held := res.2 }, res.1, [])

/-- 41.10 Failed `fdatasync` (`rc < 0`) marks the pipe dead, releases zero replies as OK,
    and fails every held 2PC COMMIT reply with status 4. -/
theorem w14_2pc_coalesce_sync_err_fails_all_held (p : W14PipeSt) (seq : Nat) (rc : Int)
    (hrc : rc < 0) :
    let out := w14OnSynced p seq rc
    out.1.dead = true ∧ out.1.held = [] ∧ out.2.1 = [] ∧ out.2.2 = p.held := by
  simp [w14OnSynced, hrc]

/-!
================================================================================
Section 42: Live Multi-Shard Reactive Change Streams & Leaderless-Window
Rediscovery (`lib/db/acr_dist_stream.aln`, `lib/db/acr_dist_alnr_node.aln`)
================================================================================
-/

/-- A committed change event `(gid, seq, op, key, val)`. -/
structure W14StreamEv where
  gid : Nat
  seq : Nat
  op  : Nat
  key : Int
  val : Int
  deriving DecidableEq

/-- Exact `acr_dist_stream.aln:fresh` deduplication filter. -/
def w14Fresh (evs : List W14StreamEv) (w : Nat) : List W14StreamEv :=
  evs.filter (fun e => e.seq > w)

/-- Shard reply outcome `Got` of `acr_dist_stream.aln`. -/
inductive W14StreamGot
  | events (evs : List W14StreamEv) (upto hw : Nat)
  | gap    (why : String)
  | retry

/-- Per-shard watermark update of `acr_dist_stream.aln:apply-got`. -/
def w14StreamStepWm (w : Nat) : W14StreamGot → Nat
  | W14StreamGot.events _ upto _ => if upto > w then upto else w
  | W14StreamGot.gap _           => w
  | W14StreamGot.retry           => w

/-- 42.1 Per-shard watermark monotonicity: `wm'[g] ≥ wm[g]` on every poll outcome. -/
theorem w14_stream_wm_monotone (w : Nat) (got : W14StreamGot) :
    w ≤ w14StreamStepWm w got := by
  cases got with
  | events evs upto hw =>
    by_cases h : upto > w
    · simp only [w14StreamStepWm, h, ↓reduceIte]; omega
    · simp only [w14StreamStepWm, h, ↓reduceIte]; exact Nat.le_refl w
  | gap _ => exact Nat.le_refl w
  | retry => exact Nat.le_refl w

/-- 42.2 Strict watermark advancement whenever `GEvents` covers `upto > w`. -/
theorem w14_stream_wm_strict_advance_on_fresh (w upto hw : Nat) (evs : List W14StreamEv)
    (hgt : upto > w) :
    w14StreamStepWm w (W14StreamGot.events evs upto hw) = upto ∧
    w < w14StreamStepWm w (W14StreamGot.events evs upto hw) := by
  simp [w14StreamStepWm, hgt]

/-- 42.3 Exactly-once deduplication per `(gid, seq)`: every delivered event has `seq > w`,
    duplicates are `evs.length - fresh.length`, and re-polling the same batch after advancing
    `wm` to `upto` (where all events have `seq ≤ upto`) delivers `[]`. -/
theorem w14_stream_fresh_dedup_exact (evs : List W14StreamEv) (w upto : Nat)
    (hbound : ∀ e ∈ evs, e.seq ≤ upto) :
    (∀ e ∈ w14Fresh evs w, e.seq > w) ∧
    (w14Fresh evs w).length ≤ evs.length ∧
    w14Fresh evs upto = [] := by
  refine ⟨?_, ?_, ?_⟩
  . intro e he; simp only [w14Fresh, List.mem_filter, decide_eq_true_eq] at he; exact he.2
  · exact List.length_filter_le _ _
  · induction evs with
    | nil => rfl
    | cons e rest ih =>
      have hle : e.seq ≤ upto := hbound e (List.mem_cons_self ..)
      have hng : decide (e.seq > upto) = false := by simp only [decide_eq_false_iff_not]; omega
      simp only [w14Fresh, List.filter_cons, hng, Bool.false_eq_true, ↓reduceIte]
      exact ih (fun x hx => hbound x (List.mem_cons_of_mem _ hx))

/-- Shard node state for `acr_dist_alnr_node.aln:cdc-read`. -/
structure W14CdcNode where
  isPrimary  : Bool
  rf         : Nat
  hasQuorum  : Bool
  hw         : Nat
  oldestRet  : Nat
  log        : List W14StreamEv

/-- Reply of `cdc-read`: `(status, events)` where `0 = ok`, `1 = older than window`,
    `2 = bad req`, `3 = past hw`, `4 = no quorum`, `8 = not primary`. -/
def w14CdcRead (nd : W14CdcNode) (fromSeq maxN : Nat) : Nat × List W14StreamEv :=
  if maxN < 1 ∨ maxN > 4096 then (2, [])
  else if nd.isPrimary = false then (8, [])
  else if nd.rf > 1 ∧ nd.hasQuorum = false then (4, [])
  else if fromSeq > nd.hw then (3, [])
  else if fromSeq < nd.hw ∧ (fromSeq + 1) < nd.oldestRet then (1, [])
  else
    let hi := if fromSeq + maxN > nd.hw then nd.hw else fromSeq + maxN
    (0, nd.log.filter (fun e => decide (fromSeq < e.seq ∧ e.seq ≤ hi)))

/-- 42.4 Non-primary nodes reject `CDC_SINCE` with status `8` and emit zero events. -/
theorem w14_stream_cdc_non_primary_rejected (nd : W14CdcNode) (fromSeq maxN : Nat)
    (hnp : nd.isPrimary = false) (hn : 1 ≤ maxN ∧ maxN ≤ 4096) :
    w14CdcRead nd fromSeq maxN = (8, []) := by
  have h1 : ¬(maxN < 1 ∨ maxN > 4096) := by omega
  simp only [w14CdcRead, h1, ↓reduceIte, hnp]

/-- 42.5 Replicated primaries without an attached majority reject `CDC_SINCE` with status `4`. -/
theorem w14_stream_cdc_quorum_required_for_replicated (nd : W14CdcNode) (fromSeq maxN : Nat)
    (hp : nd.isPrimary = true) (hrf : nd.rf > 1) (hnq : nd.hasQuorum = false)
    (hn : 1 ≤ maxN ∧ maxN ≤ 4096) :
    w14CdcRead nd fromSeq maxN = (4, []) := by
  have h1 : ¬(maxN < 1 ∨ maxN > 4096) := by omega
  have h3 : nd.rf > 1 ∧ nd.hasQuorum = false := ⟨hrf, hnq⟩
  simp only [w14CdcRead, h1, ↓reduceIte, hp, Bool.true_eq_false, h3, and_self]

/-- 42.6 Every event served by `cdc-read` (status `0`) is committed (`fromSeq < e.seq ≤ hw`). -/
theorem w14_stream_cdc_only_serves_committed_le_hw (nd : W14CdcNode) (fromSeq maxN : Nat)
    (evs : List W14StreamEv) (hok : w14CdcRead nd fromSeq maxN = (0, evs)) :
    ∀ e ∈ evs, fromSeq < e.seq ∧ e.seq ≤ nd.hw := by
  unfold w14CdcRead at hok; split at hok; . simp at hok
  split at hok; · simp at hok
  split at hok; · simp at hok
  split at hok; · simp at hok
  split at hok; · simp at hok
  simp only [Prod.mk.injEq] at hok; cases hok; rename_i _ h1_; subst h1_; intro e he
  simp only [List.mem_filter, decide_eq_true_eq] at he
  have hhi : (if fromSeq + maxN > nd.hw then nd.hw else fromSeq + maxN) <= nd.hw := by split <;> omega
  exact ⟨he.2.1, Nat.le_trans he.2.2 hhi⟩

/-- 42.7 Out-of-window gap detection (cursor older than retained log): fails closed with status `1`. -/
theorem w14_stream_cdc_gap_older_than_retained_fails_closed (nd : W14CdcNode)
    (fromSeq maxN : Nat) (hp : nd.isPrimary = true) (hq : nd.rf ≤ 1 ∨ nd.hasQuorum = true)
    (hn : 1 ≤ maxN ∧ maxN ≤ 4096) (hlt : fromSeq < nd.hw) (hold : fromSeq + 1 < nd.oldestRet) :
    w14CdcRead nd fromSeq maxN = (1, []) := by
  have h1 : ¬(maxN < 1 ∨ maxN > 4096) := by omega
  have h3 : ¬(nd.rf > 1 ∧ nd.hasQuorum = false) := by
    rcases hq with hle | ht
    · omega
    · simp [ht]
  have h4 : ¬(fromSeq > nd.hw) := by omega
  have h5 : fromSeq < nd.hw ∧ fromSeq + 1 < nd.oldestRet := ⟨hlt, hold⟩
  simp only [w14CdcRead, h1, ↓reduceIte, hp, Bool.true_eq_false, h3, h4, h5, and_self]

/-- 42.8 Out-of-window gap detection (cursor ahead of high water): fails closed with status `3`. -/
theorem w14_stream_cdc_gap_ahead_of_hw_fails_closed (nd : W14CdcNode)
    (fromSeq maxN : Nat) (hp : nd.isPrimary = true) (hq : nd.rf ≤ 1 ∨ nd.hasQuorum = true)
    (hn : 1 ≤ maxN ∧ maxN ≤ 4096) (hgt : fromSeq > nd.hw) :
    w14CdcRead nd fromSeq maxN = (3, []) := by
  have h1 : ¬(maxN < 1 ∨ maxN > 4096) := by omega
  have h3 : ¬(nd.rf > 1 ∧ nd.hasQuorum = false) := by
    rcases hq with hle | ht
    · omega
    · simp [ht]
  simp only [w14CdcRead, h1, ↓reduceIte, hp, Bool.true_eq_false, h3, hgt]

/-- Exact model of `acr_dist_stream.aln:missing-group-p`: true when some watermarked shard
    group `g ∈ wmGroups` is absent from `viewGroups`. -/
def w14MissingGroupP (wmGroups viewGroups : List Nat) : Bool :=
  wmGroups.any (fun g => !viewGroups.contains g)

/-- Exact rediscovery trigger of `dist-stream-poll`:
    `(or (pacc-retry a) (null gs) (missing-group-p wm view))`. -/
def w14ShouldRediscover (retry : Bool) (gs wmGroups viewGroups : List Nat) : Bool :=
  retry || gs.isEmpty || w14MissingGroupP wmGroups viewGroups

/-- 42.9 Leaderless-window rediscovery: whenever any watermarked shard `g` is dropped from
    `view` during a kill-to-promote window, `w14ShouldRediscover` remains `true` on every poll
    round (even when `retry = false` and other shards succeed). -/
theorem w14_stream_missing_group_triggers_rediscover (retry : Bool)
    (gs wmGroups viewGroups : List Nat) (g : Nat)
    (hwm : g ∈ wmGroups) (hmiss : g ∉ viewGroups) :
    w14ShouldRediscover retry gs wmGroups viewGroups = true := by
  have hmg : w14MissingGroupP wmGroups viewGroups = true := by
    unfold w14MissingGroupP; rw [List.any_eq_true]; exact .intro g (.intro hwm (by simp [hmiss]))
  simp only [w14ShouldRediscover, hmg, Bool.or_true]

/-- 42.10 Post-failover continuity: while a shard is in `GRetry` its watermark `w` is preserved
    unchanged, and once the promoted primary appears with `w < hw'`, polling from `w` delivers
    every post-failover event `e` in `(w, hw']`. -/
theorem w14_stream_rediscovery_resumes_from_preserved_wm (w : Nat) (nd : W14CdcNode)
    (hp : nd.isPrimary = true) (hq : nd.rf ≤ 1 ∨ nd.hasQuorum = true)
    (hwin : w + 1 ≥ nd.oldestRet) (hle : w ≤ nd.hw) (hspan : nd.hw - w ≤ 4096)
    (e : W14StreamEv) (hlog : e ∈ nd.log) (he1 : w < e.seq) (he2 : e.seq ≤ nd.hw) :
    let wAfterRetry := w14StreamStepWm w W14StreamGot.retry
    let res := w14CdcRead nd wAfterRetry 4096
    wAfterRetry = w ∧ res.1 = 0 ∧ e ∈ res.2 := by
  have hrw : w14StreamStepWm w W14StreamGot.retry = w := rfl
  have h1 : ¬((4096 : Nat) < 1 ∨ (4096 : Nat) > 4096) := by omega
  have h3 : ¬(nd.rf > 1 ∧ nd.hasQuorum = false) := by
    rcases hq with hle' | ht
    · omega
    · simp [ht]
  have h4 : ¬(w > nd.hw) := by omega
  have h5 : ¬(w < nd.hw ∧ w + 1 < nd.oldestRet) := by omega
  have hhi : (if w + 4096 > nd.hw then nd.hw else w + 4096) = nd.hw := by split <;> omega
  refine ⟨hrw, ?_, ?_⟩
  · simp only [hrw, w14CdcRead, h1, ↓reduceIte, hp, Bool.true_eq_false, h3, h4, h5]
  · simp only [hrw, w14CdcRead, h1, ↓reduceIte, hp, Bool.true_eq_false, h3, h4, h5,
               hhi, List.mem_filter, decide_eq_true_eq]
    exact ⟨hlog, he1, he2⟩

/-!
================================================================================
Section 43: Multi-Shard HTAP Vector Watermarks (`lib/db/dw_dist_htap.aln`) &
`ADBE` v1 AEAD/GCM-SIV Encryption (`lib/db/backup_enc.aln`)
================================================================================
-/

/-- Inclusive primary-key range owned by one OLTP shard (`dw_dist_htap.aln:ShardRange`). -/
structure W14ShardRange where
  shardId : Nat
  pkMin   : Int
  pkMax   : Int

/-- Exact `pk-in-range-p` predicate. -/
def w14PkInRangeP (sr : W14ShardRange) (pk : Int) : Bool :=
  (sr.pkMin ≤ pk) && (pk ≤ sr.pkMax)

/-- Exact `ranges-overlap-p` predicate. -/
def w14RangesOverlapP (a b : W14ShardRange) : Bool :=
  (a.pkMin ≤ b.pkMax) && (b.pkMin ≤ a.pkMax)

/-- 43.1 Disjoint `ShardRange` ownership prevents cross-shard PK collisions. -/
theorem w14_dist_htap_disjoint_ranges_no_pk_collision (a b : W14ShardRange) (pk : Int)
    (hdisj : w14RangesOverlapP a b = false) :
    ¬(w14PkInRangeP a pk = true ∧ w14PkInRangeP b pk = true) := by
  intro ⟨ha, hb⟩
  simp only [w14PkInRangeP, Bool.and_eq_true, decide_eq_true_eq] at ha hb
  simp only [w14RangesOverlapP, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hdisj; omega

/-- Pure multi-shard HTAP state: per-shard LSN vector watermark and unified PK -> val map. -/
structure W14DistHtapState where
  wm   : Nat → Nat
  rows : Int → Option Int

/-- Apply a list of `(pk, Option Int)` ops (`some v` = put, `none` = del) to a row map. -/
def w14ApplyOpsMap (rows : Int → Option Int) : List (Int × Option Int) → (Int → Option Int)
  | [] => rows
  | (pk, ov) :: rest => w14ApplyOpsMap (fun k => if k == pk then ov else rows k) rest

/-- Exact model of `dist-htap-apply-shard-batch`: enforces strict per-shard LSN monotonicity
    and shard ownership range validation before updating state. -/
def w14DistHtapApply (ranges : Nat → W14ShardRange) (st : W14DistHtapState)
    (sid lsn : Nat) (ops : List (Int × Option Int)) : Option W14DistHtapState :=
  if lsn ≤ st.wm sid then none
  else if !(ops.all (fun op => w14PkInRangeP (ranges sid) op.1)) then none
  else some {
    wm := fun s => if s == sid then lsn else st.wm s,
    rows := w14ApplyOpsMap st.rows ops }

private theorem w14_apply_ops_other_pk (rows : Int → Option Int) (ops : List (Int × Option Int))
    (k : Int) (habs : ∀ op ∈ ops, op.1 ≠ k) :
    w14ApplyOpsMap rows ops k = rows k := by
  induction ops generalizing rows with
  | nil => rfl
  | cons op rest ih =>
    rcases op with ⟨pk, ov⟩
    have hne : pk ≠ k := habs (pk, ov) (List.mem_cons_self ..)
    rw [w14ApplyOpsMap, ih _ (fun x hx => habs x (List.mem_cons_of_mem _ hx))]
    have hkb : (k == pk) = false := by simp only [beq_eq_false_iff_ne]; exact hne.symm
    simp [hkb]

private theorem w14_apply_ops_pointwise (f g : Int → Option Int) (ops : List (Int × Option Int))
    (k : Int) (hfg : f k = g k) :
    w14ApplyOpsMap f ops k = w14ApplyOpsMap g ops k := by
  induction ops generalizing f g with
  | nil => exact hfg
  | cons p ps ih =>
    cases p; rename_i pk ov; apply ih; by_cases hkp : k = pk
    · subst hkp; simp
    · have hkb : (k == pk) = false := by simp only [beq_eq_false_iff_ne]; exact hkp
      simp [hkb, hfg]

private theorem w14_apply_ops_comm_disjoint (rows : Int → Option Int)
    (ops1 ops2 : List (Int × Option Int))
    (hdisj : ∀ op1 ∈ ops1, ∀ op2 ∈ ops2, op1.1 ≠ op2.1) (k : Int) :
    w14ApplyOpsMap (w14ApplyOpsMap rows ops1) ops2 k =
    w14ApplyOpsMap (w14ApplyOpsMap rows ops2) ops1 k := by
  by_cases h1 : ∃ op1 ∈ ops1, op1.1 = k
  · rcases h1 with ⟨op1, hop1, rfl⟩
    have habs2 : ∀ op2 ∈ ops2, op2.1 ≠ op1.1 := fun op2 hop2 => (hdisj op1 hop1 op2 hop2).symm
    rw [w14_apply_ops_other_pk _ ops2 op1.1 habs2]
    exact w14_apply_ops_pointwise rows (w14ApplyOpsMap rows ops2) ops1 op1.1
      (w14_apply_ops_other_pk rows ops2 op1.1 habs2).symm
  · have habs1 : ∀ op1 ∈ ops1, op1.1 ≠ k := fun op1 hop1 heq => h1 ⟨op1, hop1, heq⟩
    rw [w14_apply_ops_other_pk _ ops1 k habs1]
    exact w14_apply_ops_pointwise (w14ApplyOpsMap rows ops1) rows ops2 k (w14_apply_ops_other_pk rows ops1 k habs1)

/-- 43.2 Out-of-order inter-shard batch arrival commutes for disjoint shard ranges: applying
    shard `s1` then `s2` produces the exact same watermarks and unified row map as `s2` then `s1`. -/
theorem w14_dist_htap_disjoint_batches_commute (ranges : Nat → W14ShardRange)
    (st st12 st21 : W14DistHtapState) (s1 s2 lsn1 lsn2 : Nat)
    (ops1 ops2 : List (Int × Option Int))
    (hne : s1 ≠ s2)
    (hdisj : w14RangesOverlapP (ranges s1) (ranges s2) = false)
    (h12 : (w14DistHtapApply ranges st s1 lsn1 ops1).bind
             (fun st1 => w14DistHtapApply ranges st1 s2 lsn2 ops2) = some st12)
    (h21 : (w14DistHtapApply ranges st s2 lsn2 ops2).bind
             (fun st2 => w14DistHtapApply ranges st2 s1 lsn1 ops1) = some st21) :
    (∀ s, st12.wm s = st21.wm s) ∧ (∀ k, st12.rows k = st21.rows k) := by
  cases ha1 : w14DistHtapApply ranges st s1 lsn1 ops1 with
  | none => simp [ha1] at h12
  | some st1 =>
    rw [ha1, Option.bind_some] at h12
    cases ha2 : w14DistHtapApply ranges st s2 lsn2 ops2 with
    | none => simp [ha2] at h21
    | some st2 =>
      rw [ha2, Option.bind_some] at h21; unfold w14DistHtapApply at ha1; split at ha1; . simp at ha1
      split at ha1; · simp at ha1
      rename_i _ hops1; injection ha1 with hst1; subst hst1; unfold w14DistHtapApply at ha2; split at ha2; . simp at ha2
      split at ha2; · simp at ha2
      rename_i _ hops2; injection ha2 with hst2; subst hst2; unfold w14DistHtapApply at h12; split at h12; . simp at h12
      injection h12 with heq12; subst heq12; unfold w14DistHtapApply at h21; split at h21; . simp at h21
      injection h21 with heq21; subst heq21; constructor
      . intro s; by_cases hs1 : s = s1
        . subst hs1; have hne' : (s == s2) = false := by simp only [beq_eq_false_iff_ne]; exact hne
          simp [hne']
        · by_cases hs2 : s = s2
          . subst hs2; have hne' : (s == s1) = false := by simp only [beq_eq_false_iff_ne]; exact Ne.symm hne
            simp [hne']
          · have h1' : (s == s1) = false := by simp only [beq_eq_false_iff_ne]; exact hs1
            have h2' : (s == s2) = false := by simp only [beq_eq_false_iff_ne]; exact hs2
            simp [h1', h2']
      · intro k
        have hop1All : ops1.all (fun op => w14PkInRangeP (ranges s1) op.1) = true := by
          cases h0 : ops1.all (fun op => w14PkInRangeP (ranges s1) op.1)
          · exact absurd (by simp [h0]) hops1
          · rfl
        have hop2All : ops2.all (fun op => w14PkInRangeP (ranges s2) op.1) = true := by
          cases h0 : ops2.all (fun op => w14PkInRangeP (ranges s2) op.1)
          · exact absurd (by simp [h0]) hops2
          · rfl
        have hdisjOps : ∀ op1 ∈ ops1, ∀ op2 ∈ ops2, op1.1 ≠ op2.1 := by
          intro op1 h1 op2 h2 heq; have hr1 := List.all_eq_true.mp hop1All op1 h1
          have hr2 := List.all_eq_true.mp hop2All op2 h2; rw [heq] at hr1
          exact w14_dist_htap_disjoint_ranges_no_pk_collision _ _ op2.1 hdisj (.intro hr1 hr2)
        exact w14_apply_ops_comm_disjoint st.rows ops1 ops2 hdisjOps k

/-- 43.3 Stale LSN (`lsn ≤ wm[sid]`) or out-of-range PK in `dist-htap-apply-shard-batch`
    is rejected fail-closed (`none`), leaving state unchanged. -/
theorem w14_dist_htap_stale_or_oob_rejected_unchanged (ranges : Nat → W14ShardRange)
    (st : W14DistHtapState) (sid lsn : Nat) (ops : List (Int × Option Int))
    (hbad : lsn ≤ st.wm sid ∨ ∃ op ∈ ops, w14PkInRangeP (ranges sid) op.1 = false) :
    w14DistHtapApply ranges st sid lsn ops = none := by
  unfold w14DistHtapApply
  rcases hbad with hle | ⟨op, hop, hoob⟩
  · simp [hle]
  · by_cases hle : lsn ≤ st.wm sid
    · simp [hle]
    · have hall : ops.all (fun o => w14PkInRangeP (ranges sid) o.1) = false := by
        cases h0 : ops.all (fun o => w14PkInRangeP (ranges sid) o.1)
        · rfl
        . have ht := List.all_eq_true.mp h0 op hop; rw [hoob] at ht; contradiction
      simp [hle, hall]

/-- Analytical `(count, sum)` fold over integer row values. -/
def w14HtapSumCount : List Int → Nat × Int
  | [] => (0, 0)
  | v :: rest =>
    let r := w14HtapSumCount rest
    (1 + r.1, v + r.2)

/-- 43.4 Union-rebuild analytical `COUNT` and `SUM` parity across multi-shard snapshots. -/
theorem w14_dist_htap_union_rebuild_sum_count_parity (shards : List (List Int)) :
    w14HtapSumCount shards.flatten =
    shards.foldl (fun acc sh =>
      let r := w14HtapSumCount sh
      (acc.1 + r.1, acc.2 + r.2)) (0, 0) := by
  suffices ∀ (acc : Nat × Int) (ss : List (List Int)),
      (acc.1 + (w14HtapSumCount ss.flatten).1, acc.2 + (w14HtapSumCount ss.flatten).2) =
      ss.foldl (fun a sh => let r := w14HtapSumCount sh; (a.1 + r.1, a.2 + r.2)) acc by
    have h := this (0, 0) shards; simpa using h
  intro acc ss
  induction ss generalizing acc with
  | nil => simp [w14HtapSumCount]
  | cons sh rest ih =>
    simp only [List.flatten_cons, List.foldl_cons]
    have happ : ∀ (a b : List Int),
        w14HtapSumCount (a ++ b) =
        ((w14HtapSumCount a).1 + (w14HtapSumCount b).1,
         (w14HtapSumCount a).2 + (w14HtapSumCount b).2) := by
      intro a b
      induction a with
      | nil => simp [w14HtapSumCount]
      | cons v vs iha => simp only [List.cons_append, w14HtapSumCount, iha]; ext <;> omega
    rw [happ sh rest.flatten, <- ih (acc.1 + (w14HtapSumCount sh).1, acc.2 + (w14HtapSumCount sh).2)]; ext <;> omega

/-- Exact `suite-valid-p` predicate of `lib/db/backup_enc.aln`. -/
def w14AdbeSuiteValidP (suite : Nat) : Bool :=
  (suite == 1) || (suite == 2)

/-- 43.5 `ADBE` v1 suite dispatch accepts ONLY suite `1` (ChaCha20-Poly1305) and suite `2`
    (AES-256-GCM-SIV), rejecting all other suite IDs fail-closed. -/
theorem w14_adbe_suite_dispatch_only_1_or_2 (suite : Nat) :
    w14AdbeSuiteValidP suite = true ↔ suite = 1 ∨ suite = 2 := by
  simp [w14AdbeSuiteValidP]

/-- Little-endian `k`-byte encoding of a `Nat` into `List Nat` (bytes in `0..255`). -/
def w14EncLe : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, n => (n % 256) :: w14EncLe k (n / 256)

/-- Little-endian decoding of a byte list back into `Nat`. -/
def w14DecLe : List Nat → Nat
  | [] => 0
  | b :: rest => b + 256 * w14DecLe rest

private theorem w14_enc_le_len (k n : Nat) : (w14EncLe k n).length = k := by
  induction k generalizing n with | zero => rfl | succ k ih => simp [w14EncLe, ih]

private theorem w14_dec_enc_le (k n : Nat) (h : n < 256 ^ k) : w14DecLe (w14EncLe k n) = n := by
  induction k generalizing n with
  | zero => simp only [Nat.pow_zero] at h; simp [w14EncLe, w14DecLe]; omega
  | succ k ih =>
    simp only [w14EncLe, w14DecLe]
    have hdiv : n / 256 < 256 ^ k := by have hp : 256 ^ (k + 1) = 256 ^ k * 256 := Nat.pow_succ 256 k; omega
    rw [ih (n / 256) hdiv]; omega

/-- 64-byte `ADBE` v1 header fields serialized by `backup_enc.aln:encode-header`. -/
structure W14AdbeHdr where
  magic      : List Nat
  version    : Nat
  suite      : Nat
  generation : Nat
  baseLsn    : Nat
  salt       : List Nat
  chunkSize  : Nat
  chunkCount : Nat
  ptLen      : Nat
  deriving DecidableEq

/-- Exact field-width validity predicate for a 64-byte `ADBE` v1 header. -/
def w14AdbeHdrValid (h : W14AdbeHdr) : Prop :=
  h.magic.length = 4 ∧
  h.version < 256 ^ 2 ∧
  h.suite < 256 ^ 2 ∧
  h.generation < 256 ^ 8 ∧
  h.baseLsn < 256 ^ 8 ∧
  h.salt.length = 16 ∧
  h.chunkSize < 256 ^ 4 ∧
  h.chunkCount < 256 ^ 8 ∧
  h.ptLen < 256 ^ 8

/-- Exact byte-level 64-byte little-endian `ADBE` v1 header serialization matching `encode-header`:
    `magic(4) || le16(ver) || le16(suite) || le64(gen) || le64(baseLsn) || salt(16) ||
     le32(csize) || le64(ccnt) || le64(ptlen) || le32(0)`. -/
def w14EncodeHeader (h : W14AdbeHdr) : List Nat :=
  h.magic ++
  w14EncLe 2 h.version ++
  w14EncLe 2 h.suite ++
  w14EncLe 8 h.generation ++
  w14EncLe 8 h.baseLsn ++
  h.salt ++
  w14EncLe 4 h.chunkSize ++
  w14EncLe 8 h.chunkCount ++
  w14EncLe 8 h.ptLen ++
  w14EncLe 4 0

/-- Explicit left-inverse byte-level decoder for a 64-byte `ADBE` v1 header. -/
def w14DecodeHeader (bs : List Nat) : Option W14AdbeHdr :=
  if bs.length != 64 then none
  else
    let magic := bs.take 4
    let r1 := bs.drop 4
    let version := w14DecLe (r1.take 2)
    let r2 := r1.drop 2
    let suite := w14DecLe (r2.take 2)
    let r3 := r2.drop 2
    let generation := w14DecLe (r3.take 8)
    let r4 := r3.drop 8
    let baseLsn := w14DecLe (r4.take 8)
    let r5 := r4.drop 8
    let salt := r5.take 16
    let r6 := r5.drop 16
    let chunkSize := w14DecLe (r6.take 4)
    let r7 := r6.drop 4
    let chunkCount := w14DecLe (r7.take 8)
    let r8 := r7.drop 8
    let ptLen := w14DecLe (r8.take 8)
    some {
      magic := magic, version := version, suite := suite,
      generation := generation, baseLsn := baseLsn, salt := salt,
      chunkSize := chunkSize, chunkCount := chunkCount, ptLen := ptLen }

private theorem w14_take_append_exact {α : Type} (xs ys : List α) (n : Nat) (h : xs.length = n) :
    (xs ++ ys).take n = xs := by
  subst h; exact List.take_left

private theorem w14_drop_append_exact {α : Type} (xs ys : List α) (n : Nat) (h : xs.length = n) :
    (xs ++ ys).drop n = ys := by
  subst h; exact List.drop_left

private theorem w14_encode_header_len (h : W14AdbeHdr) (hv : w14AdbeHdrValid h) : (w14EncodeHeader h).length = 64 := by
  rcases hv with ⟨hm, _, _, _, _, hs, _, _, _⟩
  simp only [w14EncodeHeader, List.length_append, w14_enc_le_len, hm, hs]

private theorem w14_decode_encode_header (h : W14AdbeHdr) (hv : w14AdbeHdrValid h) :
    w14DecodeHeader (w14EncodeHeader h) = some h := by
  have hlen := w14_encode_header_len h hv
  rcases hv with ⟨hm, hver, hsuite, hgen, hlsn, hs, hcs, hcc, hpt⟩
  unfold w14DecodeHeader; simp only [hlen, bne_self_eq_false, Bool.false_eq_true, reduceIte]; unfold w14EncodeHeader
  simp only [List.append_assoc]; rw [w14_take_append_exact _ _ 4 hm, w14_drop_append_exact _ _ 4 hm]
  rw [w14_take_append_exact _ _ 2 (w14_enc_le_len 2 _), w14_drop_append_exact _ _ 2 (w14_enc_le_len 2 _)]
  rw [w14_take_append_exact _ _ 2 (w14_enc_le_len 2 _), w14_drop_append_exact _ _ 2 (w14_enc_le_len 2 _)]
  rw [w14_take_append_exact _ _ 8 (w14_enc_le_len 8 _), w14_drop_append_exact _ _ 8 (w14_enc_le_len 8 _)]
  rw [w14_take_append_exact _ _ 8 (w14_enc_le_len 8 _), w14_drop_append_exact _ _ 8 (w14_enc_le_len 8 _)]
  rw [w14_take_append_exact _ _ 16 hs, w14_drop_append_exact _ _ 16 hs]
  rw [w14_take_append_exact _ _ 4 (w14_enc_le_len 4 _), w14_drop_append_exact _ _ 4 (w14_enc_le_len 4 _)]
  rw [w14_take_append_exact _ _ 8 (w14_enc_le_len 8 _), w14_drop_append_exact _ _ 8 (w14_enc_le_len 8 _)]
  rw [w14_take_append_exact _ _ 8 (w14_enc_le_len 8 _)]
  rw [w14_dec_enc_le 2 _ hver, w14_dec_enc_le 2 _ hsuite, w14_dec_enc_le 8 _ hgen,
      w14_dec_enc_le 8 _ hlsn, w14_dec_enc_le 4 _ hcs, w14_dec_enc_le 8 _ hcc, w14_dec_enc_le 8 _ hpt]

/-- ASCII bytes of `"aliendb-backup-v1"` bound into HKDF `info`. -/
def w14AdbeDomainLabel : List Nat :=
  [97, 108, 105, 101, 110, 100, 98, 45, 98, 97, 99, 107, 117, 112, 45, 118, 49]

/-- Exact byte-level HKDF `info` binding `"aliendb-backup-v1" || encodeHeader(h)` of `derive-backup-keys`. -/
def w14AdbeHkdfInfo (h : W14AdbeHdr) : List Nat :=
  w14AdbeDomainLabel ++ w14EncodeHeader h

/-- 43.6 Byte-level injectivity of the 64-byte little-endian `ADBE` v1 header and HKDF `info`:
    for any two distinct valid headers `h1 ≠ h2`, their serialized 64-byte encodings differ and
    their concatenated HKDF `info` byte strings `"aliendb-backup-v1" || encodeHeader(h)` differ. -/
theorem w14_adbe_hkdf_info_header_domain_separation (h1 h2 : W14AdbeHdr)
    (hv1 : w14AdbeHdrValid h1) (hv2 : w14AdbeHdrValid h2) (hne : h1 ≠ h2) :
    w14EncodeHeader h1 ≠ w14EncodeHeader h2 ∧ w14AdbeHkdfInfo h1 ≠ w14AdbeHkdfInfo h2 := by
  have henc : w14EncodeHeader h1 ≠ w14EncodeHeader h2 := by
    intro heq; have hd := congrArg w14DecodeHeader heq
    rw [w14_decode_encode_header h1 hv1, w14_decode_encode_header h2 hv2] at hd; injection hd with h12; exact hne h12
  refine .intro henc ?_; intro hinfo; unfold w14AdbeHkdfInfo at hinfo; exact henc (List.append_cancel_left hinfo)

/-- Exact `all-zero-bytes-p` predicate of `lib/db/backup_enc.aln`. -/
def w14AllZeroBytesP (bs : List Nat) : Bool :=
  bs.all (· == 0)

/-- Exact key/salt precondition check of `derive-backup-keys`. -/
def w14DeriveKeysValid (masterKey salt : List Nat) : Bool :=
  (masterKey.length == 32) && (!w14AllZeroBytesP masterKey) &&
  (salt.length == 16) && (!w14AllZeroBytesP salt)

/-- 43.7 `derive-backup-keys` rejects all-zero 32-byte master keys and all-zero 16-byte salts. -/
theorem w14_adbe_all_zero_key_or_salt_rejected (masterKey salt : List Nat)
    (hbad : w14AllZeroBytesP masterKey = true ∨ w14AllZeroBytesP salt = true) :
    w14DeriveKeysValid masterKey salt = false := by
  unfold w14DeriveKeysValid; rcases hbad with h1 | h2
  · simp [h1]
  · simp [h2]

/-- Exact length pre-guard of `backup-enc-open` (lines 407-409 of `lib/db/backup_enc.aln`):
    `ptlen ≤ bodyAvail ∧ ccnt ≤ bodyAvail / 16 ∧ bodyAvail - ptlen = ccnt * 16`. -/
def w14OpenLengthGuard (ptlen ccnt bodyAvail : Nat) : Bool :=
  (ptlen ≤ bodyAvail) && (ccnt ≤ bodyAvail / 16) && (bodyAvail - ptlen == ccnt * 16)

/-- 43.8 `backup-enc-open` length pre-guard prevents 61-bit fixnum wrap before `ccnt * 16`:
    whenever the guard passes, `ccnt * 16 ≤ bodyAvail` and `ptlen + ccnt * 16 = bodyAvail`. -/
theorem w14_adbe_open_length_preguard_prevents_wrap (ptlen ccnt bodyAvail : Nat)
    (hok : w14OpenLengthGuard ptlen ccnt bodyAvail = true) :
    ccnt * 16 ≤ bodyAvail ∧ ptlen + ccnt * 16 = bodyAvail := by
  simp only [w14OpenLengthGuard, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  cases hok; rename_i h1_ heq; cases h1_; rename_i hpt hcc; constructor
  . have h1 : ccnt * 16 <= (bodyAvail / 16) * 16 := Nat.mul_le_mul_right 16 hcc
    have h2 : (bodyAvail / 16) * 16 <= bodyAvail := Nat.div_mul_le_self bodyAvail 16; exact Nat.le_trans h1 h2
  · omega

/-- Exact per-chunk XOR nonce derivation of `backup_enc.aln:chunk-nonce`:
    `baseLo XOR (idx % 2^32)` and `baseHi XOR ((idx / 2^32) % 2^32)`. -/
def w14ChunkNonce (baseLo baseHi idx : Nat) : Nat × Nat :=
  (baseLo ^^^ (idx % 4294967296), baseHi ^^^ ((idx / 4294967296) % 4294967296))

private theorem w14_nat_xor_left_inj (a x y : Nat) (h : a ^^^ x = a ^^^ y) : x = y := by
  have h1 : a ^^^ (a ^^^ x) = a ^^^ (a ^^^ y) := congrArg (fun z => a ^^^ z) h
  rw [<- Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, <- Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at h1; exact h1

/-- 43.9 Per-chunk XOR nonce uniqueness: for all distinct chunk indices `i ≠ j` below `2^60`,
    `chunk-nonce(base, i) ≠ chunk-nonce(base, j)`. -/
theorem w14_adbe_chunk_nonce_unique (baseLo baseHi i j : Nat)
    (hi : i < 2 ^ 60) (hj : j < 2 ^ 60) (hne : i ≠ j) :
    w14ChunkNonce baseLo baseHi i ≠ w14ChunkNonce baseLo baseHi j := by
  intro heq; unfold w14ChunkNonce at heq; simp only [Prod.mk.injEq] at heq
  have hlo : i % 4294967296 = j % 4294967296 := w14_nat_xor_left_inj baseLo _ _ heq.1
  have hhiMod : (i / 4294967296) % 4294967296 = (j / 4294967296) % 4294967296 := w14_nat_xor_left_inj baseHi _ _ heq.2
  have hiDiv : i / 4294967296 < 4294967296 := by omega
  have hjDiv : j / 4294967296 < 4294967296 := by omega
  rw [Nat.mod_eq_of_lt hiDiv, Nat.mod_eq_of_lt hjDiv] at hhiMod; have hij : i = j := by omega
  exact hne hij

/-- Exact anti-rollback check of `backup-enc-open`: requires `gen ≥ minExpectedGen`. -/
def w14AdbeOpenGenCheck (gen minExpectedGen : Nat) : Option Nat :=
  if gen < minExpectedGen then none else some gen

/-- 43.10 Anti-rollback fencing: any backup with `generation < minExpectedGen` fails closed. -/
theorem w14_adbe_anti_rollback_fencing (gen minExpectedGen : Nat) (hlt : gen < minExpectedGen) :
    w14AdbeOpenGenCheck gen minExpectedGen = none := by
  simp [w14AdbeOpenGenCheck, hlt]

#print axioms empty_wellKeyed
#print axioms put_wellKeyed
#print axioms del_wellKeyed
#print axioms index_coherent_empty
#print axioms index_coherent_del
#print axioms index_coherent_put
#print axioms index_coherent_apply_ops
#print axioms replayFrames_append
#print axioms replay_opFrames_accum
#print axioms replay_encodeTxn_idle
#print axioms replay_encodeTxns_idle
#print axioms wal_fsm_rejects_nested_begin
#print axioms wal_recovery_atomic
#print axioms wal_uncommitted_tail_preserves_committed
#print axioms wal_torn_tail_preserves_committed
#print axioms wal_strict_fails_on_corrupt
#print axioms wal_nonvacuity_torn_tail
#print axioms mvcc_snapshot_immutable
#print axioms mvcc_read_monotonic
#print axioms si_fcw_overlap_rejected
#print axioms si_missing_lease_rejected
#print axioms si_schema_mismatch_rejected
#print axioms si_fcw_disjoint_preserves_both
#print axioms filter_fusion_sound
#print axioms filter_commute_sound
#print axioms index_seek_sound
#print axioms graphDelEdge_not_mem
#print axioms graphDelEdge_len_absent
#print axioms graph_count_exact_add_new
#print axioms graph_count_exact_del
#print axioms graph_count_exact_overwrite
#print axioms graph_inverse_symmetric_same_shard
#print axioms graph_inverse_symmetric_self
#print axioms graph_follower_invalidation_fresh
#print axioms graph_refill_fence_prevents_stale_cache
#print axioms graph_refill_fence_accepts_fresh
#print axioms graph_flush_all_clears_cache
#print axioms graph_post_flush_refill_fence_safe
#print axioms twopc_all_yes_required_for_commit
#print axioms twopc_any_no_forces_abort
#print axioms applyPartCmd_prepared_commit
#print axioms applyPartCmd_prepared_abort
#print axioms recoverCohort_commit_all_prepared
#print axioms recoverCohort_no_decision_aborts
#print axioms applyPartCmd_idempotent
#print axioms applyDirToAll_idempotent
#print axioms twopc_conservation_all_outcomes
#print axioms twopc_recovery_conservation
#print axioms recoverCohort_complete_noop
#print axioms recoverCohort_preserves_length
#print axioms mmap_handle_encode_decode_roundtrip
#print axioms mmap_alloc_close_reuse_rejects_stale_handle
#print axioms mmap_valid_read_within_st_size
#print axioms mmap_finish_munmap_blocked_by_active_reader
#print axioms mmap_begin_close_blocks_acquire_reader
#print axioms mmap_release_restores_munmap_eligibility
#print axioms delta_empty_identity
#print axioms delta_apply_preserves_outside
#print axioms delta_apply_single
#print axioms delta_apply_single_key
#print axioms diffKeys_fst_eq
#print axioms diffKeys_mem_fst
#print axioms delta_apply_covers_all_keys
#print axioms delta_plus_wal_replay_eq
#print axioms lz4_rejects_overcap
#print axioms lz4_rejects_bad_crc
#print axioms lz4_rejects_bad_xxh
#print axioms lz4_accepts_valid
#print axioms ssi_concurrent_symm
#print axioms ssi_no_self_concurrent
#print axioms ssi_committed_before_snap_not_concurrent
#print axioms ssi_rw_requires_concurrent
#print axioms ssi_dangerous_structure_aborts_pivot
#print axioms ssi_write_skew_2txn_impossible
#print axioms ssi_doctor_oncall_invariant_preserved
#print axioms ssi_pred_range_phantom_detected
#print axioms ssi_pred_table_phantom_detected
#print axioms ssi_read_only_anomaly_prevented
#print axioms ssi_fcw_ww_conflict_rejected
#print axioms ssi_disjoint_single_key_zero_false_abort
#print axioms ssi_one_way_rw_no_false_abort
#print axioms ssi_committed_rw_graph_no_3cycle
#print axioms ssi_potential_strict_mono
#print axioms ssi_serializability_acyclic
#print axioms ssi_gc_safe_no_concurrent_active
#print axioms ssi_gc_preserves_sticky_out_conflict
#print axioms bstar_shift_right_sorted
#print axioms bstar_shift_left_sorted
#print axioms bstar_shift_right_conserves_len
#print axioms bstar_shift_right_conserves_mem
#print axioms bstar_shift_right_lookup_exact
#print axioms pitr_prefix_monotone
#print axioms pitr_restore_excludes_post_disaster
#print axioms pitr_restore_exact_target
#print axioms pitr_restore_ts_excludes_post_disaster
#print axioms pitr_archive_contiguous_no_gap
#print axioms pitr_corrupt_manifest_rejected
#print axioms split_partition_disjoint
#print axioms split_dual_write_preserves_key
#print axioms split_cutover_read_equivalence
#print axioms split_stale_epoch_rejected
#print axioms split_epoch_strictly_monotone
#print axioms notify_rollback_silent
#print axioms notify_commit_delivers_all
#print axioms notify_unlisten_stops_delivery
#print axioms notify_channel_isolation
#print axioms notify_no_premature_delivery
#print axioms dist_topk_eq_global
#print axioms dist_topk_empty_shard_identity
#print axioms dist_topk_reshard_invariant
#print axioms dist_topk_sorted
#print axioms dist_topk_length_and_sound
#print axioms shard_partition_perm
#print axioms coloc_join_eq_global
#print axioms coloc_left_join_eq_global
#print axioms broadcast_inner_join_eq_global
#print axioms broadcast_left_join_eq_global
#print axioms left_join_null_padding_exact
#print axioms dist_ssi_local_rw_lifts
#print axioms dist_ssi_path_respects_order
#print axioms dist_ssi_cross_shard_pivot_aborted
#print axioms dist_ssi_cross_shard_write_skew_impossible
#print axioms dist_ssi_disjoint_zero_false_abort
#print axioms dist_ssi_local_check_insufficient
#print axioms merge_conserves_all_keys
#print axioms merge_cutover_read_equivalence
#print axioms merge_epoch_monotone_stale_rejected
#print axioms split_then_merge_roundtrip
#print axioms auto_rebalance_respects_bounds
#print axioms cidx_tag_strict_order
#print axioms cidx_enc_int_strict_mono
#print axioms cidx_enc_int_payload_fits_15hex
#print axioms cidx_enc_int_injective
#print axioms cidx_escape_no_nul
#print axioms cidx_escape_injective
#print axioms cidx_escape_lex_mono
#print axioms cidx_escape_terminated_lex_mono
#print axioms cidx_float_neg_zero_eq_pos_zero
#print axioms cidx_float_strict_order
#print axioms cidx_float_finite_lt_nan
#print axioms cidx_prefix_bounds_include_matching
#print axioms cidx_prefix_bounds_exclude_nonmatching
#print axioms aql_hash_inner_eq_nl
#print axioms aql_hash_left_eq_nl
#print axioms aql_inner_excludes_null_key
#print axioms aql_left_preserves_null_key
#print axioms aql_merge_inner_eq_nl
#print axioms aql_filter_conj
#print axioms aql_filter_map_commute
#print axioms aql_col_sum_ge_eq_foldl
#print axioms aql_agg_merge_assoc
#print axioms aql_agg_merge_comm
#print axioms aql_agg_merge_homomorphism
#print axioms aql_matview_stale_and_refresh_idempotent
#print axioms adbw_header_fail_closed
#print axioms gc_batch_apply_eq_sequential
#print axioms gc_batch_durability_all_or_nothing
#print axioms gc_torn_tail_recovers_valid_prefix
#print axioms gc_empty_batch_identity
#print axioms gc_append_homomorphism
#print axioms gc_transfer_conserves_balance
#print axioms gc_transfer_batch_conserves_balance
#print axioms gc_transfer_wal_crash_conserves_balance
#print axioms apg1_empty_wf
#print axioms apg1_w4_bounds_and_roundtrip
#print axioms apg1_redist_right_preserves_wf_and_count
#print axioms apg1_redist_left_preserves_wf_and_count
#print axioms slotted_page_insert_wf
#print axioms slotted_page_delete_and_compact_wf
#print axioms pager_secidx_update_removes_old_key
#print axioms pager_secidx_update_coherent
#print axioms pager_secidx_batch_put_update_del_coherent
#print axioms alnr_stage_group_linearizable
#print axioms alnr_commit_group_publish_linearizable
#print axioms alnr_commit_strict_durable_prefix
#print axioms alnr_commit_io_err_fences_no_publish
#print axioms alnr_commit_encode_err_no_publish_no_fence
#print axioms alnr_fenced_rejects_all_subsequent_writes
#print axioms alnr_pipe_reply_preserves_budget
#print axioms alnr_pipeline_never_overflows_frame_limit
#print axioms wal_writer_close_once_invalidates_all_copies
#print axioms wal_writer_stale_token_rejected_on_reuse
#print axioms wal_sync_always_zero_buffered_and_synced
#print axioms wal_sync_buffered_flush_drains_all
#print axioms wal_writer_offset_monotone
#print axioms build_ord_pk_inorder_exact
#print axioms build_ord_pk_bst_and_log_height
#print axioms bulk_put_rows_rejects_dup_and_preserves_meta
#print axioms dan_resolve_unreachable_never_aborts
#print axioms dan_resolve_committed_primary_never_aborts
#print axioms dan_resolve_abort_requires_primary_confirmation
#print axioms dan_quorum_strict_majority_intersection
#print axioms dan_isolated_primary_never_acks_ok
#print axioms dan_move_conserves_row_count
#print axioms dan_move_conserves_balance_sum
#print axioms dan_hybrid_empty_fts_preserves_vec_hits
#print axioms opt_bounds_sound_for_pred
#print axioms opt_access_residual_filter_exact
#print axioms opt_pk_aligned_seek_exact
#print axioms opt_hash_join_swap_preserves_rows
#print axioms opt_source_order_restores_projection
#print axioms opt_sort_merge_join_eq_nl_join
#print axioms opt_histogram_bucket_count_conservation
#print axioms branch_fork_commit_isolates_parent
#print axioms branch_commit_strictly_monotone_lsn
#print axioms branch_as_of_exact
#print axioms branch_merge_disjoint_commutes
#print axioms branch_merge_convergent_idempotent
#print axioms branch_merge_conflict_zero_partial_mutation
#print axioms stream_count_delta_conservation
#print axioms stream_sum_delta_conservation
#print axioms stream_unsubscribe_lsn_barrier
#print axioms wf_frame_offset_non_overlap
#print axioms wf_disk_off_exact
#print axioms wf_sync_durable_before_visible
#print axioms wf_put_io_error_fences_and_no_publish
#print axioms wf_retire_one_shot_prevents_double_close
#print axioms wf_stale_token_rejected_after_reuse
#print axioms wf_torn_tail_recovers_exact_committed_prefix
#print axioms wf_mid_log_corruption_fails_closed
#print axioms wf_checkpoint_crash_equiv
#print axioms gin_extract_monotone_contains
#print axioms gin_zero_false_negatives
#print axioms gin_fast_path_sound
#print axioms gin_zero_false_positives
#print axioms gin_contains_exact_iff
#print axioms gin_put_preserves_old_snapshot_and_coherence
#print axioms gin_del_preserves_old_snapshot_and_removes_pk
#print axioms cover_integral_float_canonical
#print axioms cover_tuple_injective_up_to_numeric_canon
#print axioms pipe_durable_read_never_exceeds_synced
#print axioms pipe_held_released_only_after_synced
#print axioms pipe_sync_error_fail_stop
#print axioms commit_la_fenced_by_abort_tombstone
#print axioms commit_la_commit_blocks_late_abort
#print axioms paged_move_dirty_delta_exact
#print axioms paged_move_mig_commit_conserves_rows_and_sum
#print axioms rejoin_install_phase01_cannot_win_promotion
#print axioms tls_read_msg_none_closes_exactly_once
#print axioms ai_mem_graph_namespace_meta_isolation
#print axioms ai_mem_future_timestamp_clamped_zero
#print axioms ai_mem_recency_decay_monotone
#print axioms ai_mem_better_strict_total_order
#print axioms ai_mem_fork_episode_isolated
#print axioms ai_mem_commit_episode_conflict_no_partial_mutation
#print axioms dw_partition_cover_and_disjoint
#print axioms dw_validate_next_enforces_strict_lsn_tx_mono
#print axioms dw_incremental_dirty_rebuild_exact_parity
#print axioms import_allowlist_transitive_closure
#print axioms import_disallowed_heavy_unreachable
#print axioms import_acr_net_isolated_from_embedded
#print axioms wasm_stage_overflow_poisons_and_aborts_commit
#print axioms wasm_commit_dup_pk_atomic_abort
#print axioms wasm_rollback_leaves_snap_identical
#print axioms wasm_stage_row_rejects_null_misaligned_oob
#print axioms wasm_stage_row_non_overlapping_24b
#print axioms w13_wb_read_your_writes
#print axioms w13_wb_put_other_key_preserved
#print axioms w13_wb_flush_get_equiv
#print axioms w13_wb_flush_clears_buffer
#print axioms w13_wb_flush_idempotent
#print axioms w13_wb_scan_range_flush_equiv
#print axioms w13_nowal_fdatasync_err_short_circuits_wal
#print axioms w13_nowal_fdatasync_err_preserves_pre_session_ckpt
#print axioms w13_pager_mmap_get_err_fenced
#print axioms w13_pager_wb_pool_budget
#print axioms w13_wasm_wal_nonconsecutive_lsn_rejected
#print axioms w13_wasm_wal_max_lsn_boundary_rejected
#print axioms w13_wasm_wal_hdr_crc_corrupt_fails_closed
#print axioms w13_wasm_wal_mid_stream_payload_crc_fails_closed
#print axioms w13_wasm_wal_torn_tail_recovers_exact_prefix
#print axioms w13_wasm_wal_base_corrupt_fails_closed
#print axioms w13_wasm_wal_checkpoint_tail_equiv
#print axioms w13_wasm_acc_insert_integer_row_preserves_parity
#print axioms w13_wasm_acc_update_balance_row_preserves_parity
#print axioms w13_wasm_acc_update_balance_same_code_reuses_indexes
#print axioms w13_direct_items_pipelined_demote_blocks_put
#print axioms w13_direct_items_pipelined_role_attach_never_skips_repl
#print axioms w13_direct_items_demoted_never_commits_any_tail
#print axioms w13_member_stale_epoch_fenced
#print axioms w13_member_epoch_strictly_monotone
#print axioms w13_member_repeat_idempotent
#print axioms w13_member_quorum_majority_intersection
#print axioms w13_snap_chunk_install_idempotent
#print axioms w13_snap_install_phase01_seq_zero
#print axioms w13_snap_half_installed_non_promotable
#print axioms w13_aql_scan_neg_lo_clamp_equiv
#print axioms w13_aql_scan_filter_union_equiv
#print axioms w13_aql_part_merge_assoc
#print axioms w13_aql_part_merge_comm
#print axioms w13_aql_part_merge_empty_left
#print axioms w13_aql_part_merge_homomorphism
#print axioms w13_aql_topk_two_way_merge_exact
#print axioms w13_aql_topk_cardinality
#print axioms w13_aql_rrf_rank_strict_antitone
#print axioms w13_aql_rrf_tie_break_strict_total_order
#print axioms w13_htap_collapse_last_write_wins
#print axioms w13_htap_collapse_put_then_del_cancels
#print axioms w13_htap_collapse_disjoint_fput_fdel
#print axioms w13_htap_zone_prune_suppress_exact
#print axioms w13_htap_suppress_removes_all_sup_pks
#print axioms w13_htap_upsert_no_double_count
#print axioms w13_htap_delete_reinsert_exact
#print axioms w13_htap_stale_lsn_fenced_unchanged
#print axioms w13_htap_stale_txid_fenced_unchanged
#print axioms w13_htap_compact_preserves_sum_and_count
#print axioms w14_vac_pre_rename_err_preserves_db_and_removes_vac
#print axioms w14_vac_requires_empty_wal_before_rename
#print axioms w14_vac_live_keys_conserved_no_resurrection
#print axioms w14_vac_compact_zero_dead_pages
#print axioms w14_vac_dead_pct_bounds_and_zero_after_compact
#print axioms w14_vac_leaf_partition_covers_exact_m
#print axioms w14_stage_blocks_eio_fails_closed
#print axioms w14_stage_recs_flush_marker_resets_acc
#print axioms w14_stage_replay_eio_sets_err_and_fences
#print axioms w14_mins_replay_bounds_guard_rejects_malformed
#print axioms w14_wasm_strip_preserves_magic_version
#print axioms w14_wasm_strip_rejects_bad_header
#print axioms w14_wasm_strip_preserves_all_non_debug_sections_verbatim
#print axioms w14_wasm_strip_drops_only_debug_custom_sections
#print axioms w14_wasm_strip_never_grows_size
#print axioms w14_load_ordered_lanes_requires_empty_snap
#print axioms w14_load_ordered_lanes_requires_strictly_ascending_pks
#print axioms w14_load_ordered_lanes_matches_general_put
#print axioms w14_fill_colseg_pks_length_exact
#print axioms w14_fill_colseg_pks_preserves_sorted_order
#print axioms w14_bjoin_inner_distributed_eq_oracle
#print axioms w14_bjoin_left_distributed_eq_oracle
#print axioms w14_bjoin_null_key_never_matches
#print axioms w14_cjoin_copart_rows_eq_oracle
#print axioms w14_cjoin_copart_agg_homomorphism
#print axioms w14_sidx_scatter_gather_eq_exact
#print axioms w14_sidx_eq_is_singleton_range
#print axioms w14_2pc_coalesce_commits_only_sets_deadline
#print axioms w14_2pc_coalesce_holds_replies_until_nsynced
#print axioms w14_2pc_coalesce_sync_err_fails_all_held
#print axioms w14_stream_wm_monotone
#print axioms w14_stream_wm_strict_advance_on_fresh
#print axioms w14_stream_fresh_dedup_exact
#print axioms w14_stream_cdc_non_primary_rejected
#print axioms w14_stream_cdc_quorum_required_for_replicated
#print axioms w14_stream_cdc_only_serves_committed_le_hw
#print axioms w14_stream_cdc_gap_older_than_retained_fails_closed
#print axioms w14_stream_cdc_gap_ahead_of_hw_fails_closed
#print axioms w14_stream_missing_group_triggers_rediscover
#print axioms w14_stream_rediscovery_resumes_from_preserved_wm
#print axioms w14_dist_htap_disjoint_ranges_no_pk_collision
#print axioms w14_dist_htap_disjoint_batches_commute
#print axioms w14_dist_htap_stale_or_oob_rejected_unchanged
#print axioms w14_dist_htap_union_rebuild_sum_count_parity
#print axioms w14_adbe_suite_dispatch_only_1_or_2
#print axioms w14_adbe_hkdf_info_header_domain_separation
#print axioms w14_adbe_all_zero_key_or_salt_rejected
#print axioms w14_adbe_open_length_preguard_prevents_wrap
#print axioms w14_adbe_chunk_nonce_unique
#print axioms w14_adbe_anti_rollback_fencing

end AlienDbSafety
