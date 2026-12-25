# Alien Multi-Core Correctness, Resilience, and Scaling Testing Design

Status: approved (3/3 cross-family design review, 0C/0H/0M/0L).

## 1. Purpose and Scope

Multi-core defects across compilers, runtimes, storage engines, query engines, and network
servers fall into three failure classes that single-threaded suites rarely catch:

- **Correctness and memory-ordering defects:** data races, ABA hazards, futex lost wakeups,
  StoreLoad and weak-memory reorderings, non-deterministic parallel reductions, GC root-barrier
  corruption, and cross-thread use-after-free.
- **Resilience and overload defects:** HTTP response truncation under pipelined credit
  exhaustion, zero-window slow-reader slot leaks, head-of-line starvation, abrupt `RST`/EOF
  cleanup leaks, supervisor crash-storm livelocks, WAL/pager durability bugs, and mid-flight
  exception-unwind deadlocks.
- **Scaling and tail-latency regressions:** serial copy-back bottlenecks (`rt_w2p_pool_dec_out`
  / `rt_w2p_xfer_pack`), cache-line false sharing (64 B on x86-64, 128 B on Apple Silicon),
  futex wake jitter, cold worker-pool spawn stalls, platform CPU-count detection bugs, and
  allocator/LOS `mmap` p95 spikes across `x86-64` and `AArch64`.

This document specifies Alien's canonical multi-core testing architecture, runtime-accurate
invariants, negative controls, cross-target litmus protocol, 4-tier execution matrix, and
wave plan. It covers:

- Raw ACR (`--acr` M:N preemptive runtime) and stock OS-thread actors (`!actors`).
- Fork-join parallel pool, parallel GC, allocator, external-bytes registry, and hosted `--lib`
  lifecycle ([`src/air/rt/`](../../../src/air/rt/)).
- AlienWeb and AlienOS (`uk_web`, HTTP/1.1, HTTP/2, QUIC, VirtIO-Net, SPSC).
- AlienDB (WAL ownership, durability tiers, ALNR/dist-ALNR actors, HNSW pools, snapshots).
- AlienDW and Parquet (parallel queries, float reduction determinism, Tier-2 overflow, codecs).
- Secondary subsystems (AlienFS coordinator, ML-CPU/ANN, media/audio, read-only crypto checks).

## 2. Standing Constraints and Verification Contract

- **Pure-Alien Harnesses and Runtime-Emitted C-ABI Host Callers:**
  - All checked-in test suites under `tests/multicore/` and scaling harnesses under
    `bench/multicore/` are 100% Pure Alien (`.aln`), keeping `size.tests_non_aln.loc <= +0`
    (`abs_limit_bytes = 0` in `make check-perf-guard-quick`).
  - Every `.aln` file stays `<= 2,000` LOC, every function `<= 150` LOC, pure ASCII, formatted
    by `build/alien-fmt --check` (`<= 95` cols for `.aln` code), with zero hardcoded
    `/usr/local/bin/*` paths.
  - Narrow C-ABI interop exemption ([`AGENTS.md`](../../../AGENTS.md)): hosted `--lib` lifecycle
    and `rt_lib_*` tests needing external native `pthread_create` callers (unavailable in Typed
    Alien-S per [`docs/alien-s.md`](../../alien-s.md)) are driven by Pure-`.aln` harnesses that
    emit the minimal C caller into an isolated temp directory and compile it at test runtime
    (matching [`tests/multi_target/runtime/r2_ext_bytes_test.aln`](../../../tests/multi_target/runtime/r2_ext_bytes_test.aln)),
    leaving zero checked-in `.c` files under `tests/multicore/`.
- **Fail-Closed Test Hygiene and CI Sync:**
  - Wave W1 extends [`tools/scripts/check-test-hygiene.aln`](../../../tools/scripts/check-test-hygiene.aln)
    to audit `tests/multicore/*_test.aln` against `tests/multicore/run_multicore_tests.aln`,
    verify `Makefile` `test-multicore:` wiring, and validate byte-exact parity between
    [`.github/workflows/multi-target.yml`](../../../.github/workflows/multi-target.yml) and
    [`tools/ci/multi-target.yml`](../../../tools/ci/multi-target.yml).
  - Non-vacuity of the hygiene extension is verified in W1 by confirming a deliberately omitted
    manifest entry fails `make check-test-hygiene` with a semantic unwired-test diagnostic.
  - Parallel test sub-jobs use session-unique temp directories (isolated `sh/run-parallel`
    workspaces) and propagate child `[SKIP]` markers rather than converting skips into silent
    passes.
- **Non-Vacuity, Deterministic Controls, and Probabilistic Sensitivity (`NULL_CONTROL = 0`):**
  - Every parity comparator and overload oracle requires: (1) a passing unmodified baseline,
    (2) a deterministic semantic mutation (1-bit payload flip, element-order swap, dropped item,
    or 1-byte HTTP truncation), and (3) verification of BOTH exact exit disposition AND a
    specific semantic failure marker (rejecting compile, CLI, missing-tool, or timeout errors as
    false kills, per [`AGENTS.md`](../../../AGENTS.md)). These deterministic controls block
    Tier A.
  - Hardware weak-memory litmus twins (Section 4.2) are inherently probabilistic and run in
    Tier B (not Tier A), reporting attempted rounds, overlapping rounds, and weak-outcome count.
    When a weakened hardware twin fails to exhibit the expected weak/bad outcome, the harness
    exits with dedicated code `2` (`INCONCLUSIVE`, never silently `PASS`), retrying up to a
    bounded Tier B budget (`3` attempts) before escalating to a Tier B diagnostic failure
    (except the microarchitecture-dependent IRIW weakened twin in Section 4.2, which records
    its observed count as diagnostic only without escalating). Any forbidden outcome in a
    correctly ordered baseline fails immediately with exit code `1` in both Tier A and Tier B.
- **Worker-Width, Runtime Caps, and Participation Accounting:**
  - Every multi-worker run records separately: requested width `T`, effective runtime cap,
    allowed logical CPUs (via OS affinity; note cgroup CPU quotas are not read by the runtime),
    physical-core topology (for Tier D), actual spawned worker count, and participating worker
    IDs.
  - Stock fork-join pool caps (`rt_w2p_pool_cap_of` in
    [`src/air/rt/xa_air_rt_w2_par_tcp.aln`](../../../src/air/rt/xa_air_rt_w2_par_tcp.aln)):
    returns `1` when `ncpu <= 1` (while positive-width pool init has a separate single-allowed-CPU
    serial path in [`src/air/rt/xa_air_rt_w2_par_pool.aln`](../../../src/air/rt/xa_air_rt_w2_par_pool.aln));
    otherwise `min(ncpu - 1, 15)` additional workers (16 total threads) on Linux static ELF, and
    `min(ncpu - 1, 7)` (8 total threads) on `portable` targets (macOS Mach-O, Android, `--lib`).
    `ALIEN_POOL_MAX_WORKERS` only clamps downward (`min(env - 1, base)`).
  - Exact participant-count assertions (`active == min(T, effective_cap + 1)`) apply ONLY to
    dedicated concurrency-witness fixtures that enforce participation via static assignment or a
    bounded cross-worker rendezvous barrier. Ordinary dynamic workloads (`pmap`, `pmap-vec`,
    `future`, subject to API eligibility and future growth limits) assert legal bounds
    (`1 <= active <= min(T, effective_cap + 1)`), paired with a positive `active >= 2`
    concurrency witness whenever `min(T, effective_cap + 1) >= 2` and `ncpu >= 2`. Widths
    exceeding `effective_cap + 1` (or `T > 1` on single-CPU hosts) are reported explicitly as
    `[SKIP]`, never silently aliased to a lower width.
  - **Darwin `envp`/CPU-count and `--lib` env limitations:** standalone Darwin `_main`
    ([`src/be/a64/xa_be_a64_tramp.aln`](../../../src/be/a64/xa_be_a64_tramp.aln)) currently does
    not store `x2` (`envp`) into `rt_cli_envp`, disabling EVERY runtime env var read via
    `rt_w2p_env_get` (including `ALIEN_POOL_MAX_WORKERS`, `ALIEN_ACR_WORKERS`,
    `ALIEN_ACR_BUDGET`, `ALIEN_ACR_STACK_KB`, `ALIEN_ACR_TC_CACHE`, and `ALIEN_ACR_SIM_SEED`),
    and `rt_w2p_count_online_cpus` falls back to 4 when Linux `/sys` is absent. Both Darwin
    fixes are Wave W1 prerequisites ahead of enabling env-driven macOS CI rows (which must
    assert observed worker count matches requested width, or report `[SKIP]` fail-closed if the
    prerequisite is absent). Hosted `--lib` builds also have `rt_cli_envp == 0`, so `--lib`
    tests never rely on env vars to select worker width.
- **Reproducible Seeds vs Real Multi-Worker Stress:**
  - **Deterministic single-worker ACR simulator (`ALIEN_ACR_SIM_SEED != 0`):** forces `nw = 1`,
    disables work stealing (`steal_en = 0`) and lock-free multi-worker fast paths, and enables
    simulator-only hooks (`ALIEN_ACR_SIM_TC_OOM` detached-receiver reattachment). Explicitly
    exempt from `T > 1` thread checks.
  - **Real multi-worker stress (`ALIEN_ACR_SIM_SEED=0` or unset, `ALIEN_ACR_WORKERS > 1`):**
    uses `ALIEN_MC_SEED=<u64>` solely to reproduce workload inputs, key distributions, and fault
    injection choices (never claiming deterministic OS thread scheduling across cores), and
    enforces `T > 1` OS-thread participation.
- **Cross-Platform Timeout Watchdogs:**
  - Timeout enforcement reuses `gtimeout`/`timeout` discovery (as in [`Makefile`](../../../Makefile)
    and [`tests/acr/run-acr-darwin-tests.aln`](../../../tests/acr/run-acr-darwin-tests.aln)) or
    `sh/exec-timeout`, failing closed when no timeout tool is present.
  - Child suites append progress checkpoints (sub-suite, width `T`, seed, elapsed ms, step) to
    a parent-owned checkpoint file so that if a hung child is terminated with `SIGKILL`, the
    parent prints the exact last checkpoint and configuration.
- **Cross-Target Platform Scope:**
  - **Tier A PR CI targets:** Linux `x86-64` (`ubuntu-24.04`), Linux `AArch64`
    (`ubuntu-24.04-arm`), and macOS Apple Silicon `AArch64` (`macos-15`).
  - **Wasm32:** sequential-fallback semantic parity for supported parallel APIs (`pmap-vec`,
    `par-let`/`par-run`, `pfold`, and eligible `future`/`force` per
    [`docs/concurrency-guide.md`](../../concurrency-guide.md)) against native `T=1` checksums,
    plus `pmap` as a negative capability-control fixture verifying non-zero compiler exit and
    the diagnostic `capability not supported on target: actors`
    ([`tests/multi_target/wasm32/wasm32_serial_par_r6_test.aln`](../../../tests/multi_target/wasm32/wasm32_serial_par_r6_test.aln),
    Wave W1/W5).
  - **Android (`aarch64-linux-android`):** Linux `epoll` reactor + `portable` pool cap (`lim=7`);
    device-runner parity deferred to Wave W5.
  - **Win64 (`x86_64-windows`):** currently COFF `.obj` only, where stock PAL
    `rt_pal_spawn_thread` returns `-ENOSYS` ([`src/xa_air_rt_pal_win.aln`](../../../src/xa_air_rt_pal_win.aln));
    stock Win64 thread-pool spawn and native Windows ACR (MS-ABI XMM6-XMM15, TIB stack switch,
    IOCP) are tracked separately in Wave W5.

## 3. Subsystem Edge-Case Matrix and Invariants

Each item below is tagged `[existing]` (covered in tree today), `[extend]` (extend existing
suite), or `[new]` (net-new suite/check).

### 3.1 Raw ACR (`--acr` M:N Preemptive Runtime)

Target modules: [`src/acr/xa_acr_runtime_sched.aln`](../../../src/acr/xa_acr_runtime_sched.aln),
[`src/acr/xa_acr_runtime.aln`](../../../src/acr/xa_acr_runtime.aln),
[`src/acr/xa_acr_runtime_core.aln`](../../../src/acr/xa_acr_runtime_core.aln),
[`src/acr/xa_acr_par.aln`](../../../src/acr/xa_acr_par.aln),
[`src/acr/xa_acr_links.aln`](../../../src/acr/xa_acr_links.aln),
[`src/acr/xa_acr_dirty_io_pool.aln`](../../../src/acr/xa_acr_dirty_io_pool.aln),
[`src/acr/xa_acr_reactor_core.aln`](../../../src/acr/xa_acr_reactor_core.aln),
[`src/acr/xa_acr_reactor_uring.aln`](../../../src/acr/xa_acr_reactor_uring.aln),
[`lib/acr_ets.aln`](../../../lib/acr_ets.aln),
[`lib/acr_supervisor.aln`](../../../lib/acr_supervisor.aln),
[`lib/acr_reload.aln`](../../../lib/acr_reload.aln),
[`lib/acr_cluster.aln`](../../../lib/acr_cluster.aln).

- **Split Chase-Lev Deque and Remote Inbox Stealing (`[existing]` `t09`, `t72`; `[extend]` W1/W3):**
  - Real structures: fixed 256-slot Split Chase-Lev deque (`CL_SPLIT` +128000, `CL_BOT` +128064,
    `CL_TOP`, spilling overflow to a locked FIFO; `xa-acr-cl-pop-bottom-form` and
    `xa-acr-cl-steal-victim-form` in [`src/acr/xa_acr_compile.aln`](../../../src/acr/xa_acr_compile.aln))
    plus a separate lock-free MPSC remote inbox (`+130304`) stolen via `xchg` in
    `rt_acr_inbox_steal` ([`src/acr/xa_acr_links.aln`](../../../src/acr/xa_acr_links.aln)).
  - Edge cases: private/public `CL_SPLIT` publication (including the 200 us delay threshold vs
    `vlen >= 256`), singleton reclaim CAS (`pop` vs `steal` StoreLoad barrier on `CL_SPLIT` ->
    `(fence)` -> `CL_TOP`), `CL_SPLIT` vs `acr_idle_sleepers`/`acr_idle_nappers` Dekker wakeup,
    256-slot FIFO overflow and drain, `rt_acr_inbox_steal` `xchg` racing with remote push,
    `runnext` (`victim+80`) rescue, and ABA on actor slots recycled via `ALIEN_ACR_TC_CACHE` /
    `ALIEN_ACR_POOL_CAP`.
  - Invariant: an actor-incarnation execution ledger proves every runnable actor executes
    exactly once per schedule event (zero duplicate execution, zero lost actors, zero livelock).
- **Preemption, Cross-Scheduler Migration, and Stack Switching (`[existing]` `t02`, `t03`, `t07`,
  `t10`, `t16`, `run-acr-darwin-tests.aln`; `[extend]` W1/W5):**
  - Edge cases: `ALIEN_ACR_BUDGET=1` and `16` CPU-hog fairness, cross-worker migration under
    `ALIEN_ACR_FSGSBASE=0/1` (x86-64) and `TPIDR_EL0`/register-pinned TC (AArch64), guard-page
    headroom (`ALIEN_ACR_GUARD_PAGES`, `ALIEN_ACR_STACK_KB`), callee-saved integer/SIMD register
    preservation (`xa_acr_x64_switch.aln`, `xa_acr_a64_switch.aln`).
  - Wire [`tests/acr/run-acr-darwin-tests.aln`](../../../tests/acr/run-acr-darwin-tests.aln)
    into `Makefile` and `macos-15` CI in Wave W1 after the Darwin `rt_cli_envp` prerequisite,
    verifying observed worker counts match requested `ALIEN_ACR_WORKERS`.
  - Invariant: exact checksum parity across `ALIEN_ACR_WORKERS=1, 2, 4, 8, 16`, bounded hog
    fairness latency, and zero corrupted callee-saved registers or stack frames.
- **Mailboxes, Selective `recv-match`, Per-Actor GC, and Park Evacuation (`[existing]` `t04`,
  `t15`, `t39`; `[new]` W1/W3):**
  - Real structures: spin-locked (`act.mbox_lock`, `+64`) FIFO actor mailbox (`mbox_lock ->
    w.lock` ordering), direct-delivery path (`btc+122960`), and native-main `mlane`
    (`acr_mlane_head` / per-worker rings).
  - Edge cases: N senders racing with receiver stash/park/wake (zero lost wakeups), `mlane`
    spill ordering, `ALIEN_ACR_MAX_MBOX` backpressure, per-actor nursery GC
    (`ALIEN_ACR_NURSERY_KB`, `ALIEN_ACR_NURSERY_MAX`, `ALIEN_ACR_MSG_POOL_CAP`,
    `ALIEN_ACR_OLD_POOL_CAP`) during active `recv-match` stashing, and stack-detached park
    evacuation/rebasing (`rt_acr_park_evac`, `rt_acr_park_restore`, `rt_acr_rebase_range`,
    `rt_acr_dimg_*`) under `ALIEN_ACR_SLAB=0` and `1` with cross-worker resume.
  - Invariant: per-sender FIFO order holds, stashed messages and rebased pointers survive GC and
    migration verbatim, and zero messages are dropped or duplicated.
- **ACR Parallel Futures and Zero-Copy `send-move` (`[existing]` `t15_acr_par_future`; `[new]` W3):**
  - Edge cases (`src/acr/xa_acr_par.aln`, `src/acr/xa_acr_runtime.aln`): stack-pinned waiter
    list under concurrent multi-waiter `force` vs completion, cancelled/killed waiters, abandoned
    futures collected by GC before completion, repeated `force` after error, and `rt_acr_send_move`
    (`mv_detach`/`mv_adopt`/`mv_drop`) under `acr_mv_pin_budget` saturation, admission failure,
    and receiver death before adoption.
  - Invariant: every moved region and future refcount reconciles to 0 at teardown with zero UAF
    or pinned-memory leaks.
- **Links, Monitors, `demonitor`, and Supervision Storms (`[existing]` `t05`, `t12`, `t30`;
  `[extend]` W2/W3):**
  - Separate local vs remote monitor state machines:
    - Local monitors (`xa_acr_links.aln`): simultaneous bidirectional `link`/`unlink` + crash
      (AB-BA lock-order check), `monitor` vs exit race (`DOWN` or `noproc`), `ALIEN_ACR_TEST_HOOKS=1`
      (`test_mon_fail`, `lid_seed` ID wraparound).
    - Remote monitors (`lib/acr_cluster.aln`, `t30_acr_dist_v2.aln`): reference-bearing monitors;
      successful `demonitor` MUST suppress subsequent notification, while an exit winning the
      race delivers at most ONE notification; connection loss delivers `:noconnection` (verifying
      exact ref, PID, connection generation, and reconnect/stale-notice suppression).
  - Supervision (`lib/acr_supervisor.aln`): `one-for-one`, `one-for-all`, and `rest-for-one`
    crash storms hitting max-restart intensity under active multi-worker traffic.
  - Invariant: zero deadlocks, zero double-DOWN deliveries, zero leaked monitor nodes, and clean
    supervisor shutdown on intensity trips without orphaned actors.
- **ETS Shards, Timers, and Versioned Behavior Reload (`[existing]` `t33`, `t45`; `[extend]`
  W1/W2):**
  - Real structures: `EtsTable` (string keys) and `EtsI64Table` (packed `i64` keys) implemented
    as actor-owned sharded open-addressed hash tables (`lib/acr_ets.aln`), paired with an affine
    single-owner 5-level TTL wheel (`lib/acr_ets_wheel.aln`); `lib/acr_reload.aln` provides
    actor-level GenServer versioned behavior migration with XAO1/XAO7 validation, FIFO call
    queuing, and rollback (building on `t33_acr_otp_ets_wss.aln` and `t45_acr_hot_reload.aln`).
  - Edge cases: concurrent multi-client rehash, tombstone churn, TTL expiry racing with
    update/delete, expired-slot reuse, shard crash/stale-reply handling, per-shard snapshots
    (explicitly per-shard, not global atomic snapshots); scheduler timer cancel-vs-fire race
    (verifying exact winner semantics); live `acr_reload` migration and rollback under concurrent
    multi-worker callers.
  - Invariant: zero torn entries, deterministic shard convergence, and zero dropped calls or
    stale-version UAF across reload/rollback.
- **Reactors and Dirty-IO Pools (`[existing]` `t11`, `t13`, `t14`, `t_w11c_uring_p3_udp_sendzc`;
  `[extend]` W2/W3):**
  - Real structures: sharded Linux `epoll` / `io_uring` (automatic multishot vs explicit
    `ALIEN_ACR_REACTORS` dedicated oneshot rings, `ALIEN_ACR_IO_URING=0/1`,
    `ALIEN_ACR_IO_URING_DEFER`, `ALIEN_ACR_TEST_URING_GEN`, `ALIEN_ACR_TEST_URING_FAIL_AFTER`),
    macOS `kqueue` (`EVFILT_USER`), and two bounded dirty-IO pools (`ALIEN_ACR_DIRTY_WORKERS`).
  - Edge cases: positive backend execution and completion counters (proving `io_uring` actually
    processed work rather than silently falling back to `epoll`), setup fallback and mid-flight
    migration, closing an FD while armed + immediate OS FD reuse (generation-tag check), delayed
    zero-copy `SEND_ZC` notifications vs buffer lifetime, actor killed while blocked in dirty-IO,
    dirty-lane handoff, and subprocess reaping.
  - Invariant: zero cross-actor FD mis-wakeups, zero buffer UAF on delayed completions, and CPU
    schedulers stay unblocked under dirty-IO saturation.

### 3.2 Stock OS-Thread Actors (`!actors` Default Runtime) (`[existing]` `act_tcp_check`,
`act_auth_check`, `act2_oom_check`; `[extend]` W1/W3)

Target modules: [`src/air/rt/xa_air_rt_w2_par.aln`](../../../src/air/rt/xa_air_rt_w2_par.aln),
[`src/air/rt/xa_air_rt_w2_par_lock.aln`](../../../src/air/rt/xa_air_rt_w2_par_lock.aln),
[`src/air/rt/xa_air_rt_w2_par_tcp.aln`](../../../src/air/rt/xa_air_rt_w2_par_tcp.aln).

- Separate from ACR: spawns one OS thread per actor with a lock-free MPSC mailbox (`rt_w2p_actor_*`),
  shared-binary refcounting (`rt_w2p_sbin_*`), and direct TCP node framing (`ALIEN_NODE_COOKIE`).
- Edge cases: concurrent `send` racing with receiver exit (`rt_w2p_actor_send_if_alive`),
  `monitor` vs exit (`rt_mon_freelist`), `recv-timeout` deadline vs concurrent arrival,
  dead-thread stack/TC reclamation (`rt_w2p_dead_push`/`rt_w2p_reap_dead_threads`), frozen spawn
  captures (`rt_w2p_copy_capture`), shared-binary refcount 1->0 teardown across threads, remote
  TCP auth/disconnect/reset (`rt_w2p_nsec_*`), and `sys-exec`/clone while peer threads hold
  runtime locks (`rt_perm_lock`, `rt_sym_lock`, `rt_actor_lock`).
- Invariant: zero UAF on actor exit/reap, zero leaked messages or shared binaries, and zero
  post-exec lock deadlocks.

### 3.3 Fork-Join Runtime, Parallel GC, External Bytes, and Hosted `--lib` Lifecycle

Target modules: [`src/air/rt/xa_air_rt_w2_par_pool.aln`](../../../src/air/rt/xa_air_rt_w2_par_pool.aln),
[`src/air/rt/xa_air_rt_w1_sys_gc.aln`](../../../src/air/rt/xa_air_rt_w1_sys_gc.aln),
[`src/air/rt/xa_air_rt_w1_sys_gc_b.aln`](../../../src/air/rt/xa_air_rt_w1_sys_gc_b.aln),
[`src/air/rt/xa_air_rt_pal.aln`](../../../src/air/rt/xa_air_rt_pal.aln),
[`src/xa_air_rt_pal_lib.aln`](../../../src/xa_air_rt_pal_lib.aln).

- **Deterministic Parity, L0/L1 Paths, Arenas, and Futures (`[new]` W1/W3):**
  - Exact bit-for-bit parity across eligible widths (`T=1, 2, 4, 8`, plus `T=16` on static Linux
    with `nproc >= 16`) for `pmap`, `pmap-vec`, `par-let`, `pfold`, and `future`/`force`.
  - L0/L1 execution witnesses: note `rt_b_pmap` and `rt_b_pmap_vec` run serially inside a pool
    worker (`non-main == 2`), while `rt_b_par_run` (`n <= 16`) uses `L1` helpers (`rt_pool_l1_job`
    / per-slot `helpers` at `slot+384`). Tests assert real `L1` helper participation on nested `par-let` and
    exercise multi-thread `--lib` L0 lock CAS contention.
  - `(with-arena ...)` + `pmap`/`par-let` steal-save and unwind (`rt_w2p_pool_enter_steal` /
    `exit_steal`, up to 64 saved arena stack frames, `remset`, `old_alt`, Darwin reuse slots).
  - `rt_pool_fut_ring` overflow under 1,000+ concurrent futures, simultaneous `force` of a
    trapped future, GC collecting unforced in-flight futures (`rt_w1s_fut_weak_reg` /
    `rt_w1s_fut_weak_release_all`), and `--caps` / `rt_opt_sbworker` capability enforcement inside
    worker threads.
- **Exception Unwind, Terminal Aborts, and Hosted `--lib` Shutdown (`[new]` W1/W3):**
  - Recoverable worker traps: single-worker and simultaneous multi-worker `error` inside `pmap`,
    `pmap-vec`, `pfold`, `par-let`, and `future` (`rt_w2p_pool_check_traps`,
    `rt_w2p_pfold_take_err`, `rt_w2p_actor_catch`) verifying zero leaked `rt_w2p_msg_*` /
    `rt_w2p_xf_blk_*` buffers, unlocked `L0`/`L1` locks, and clean subsequent `pmap` execution.
  - Terminal paths (run in isolated child processes): `rt_w2p_pool_init_abort` (`noreturn`) under
    tight `RLIMIT_AS`.
  - Hosted `--lib` lifecycle (runtime-emitted C host caller via Pure-`.aln` driver; separate
    cases for static no-op, hosted stock, and hosted ACR per [`docs/multi-target.md`](../../multi-target.md)
    and [`docs/acr.md`](../../acr.md)): concurrent `rt_lib_ensure_init` /
    `rt_lib_attach_tc_slow`, `pthread_key` destructor (`rt_lib_tc_destroy`), `rt_lib_leaf_gate`
    / `rt_lib_err_active`, `rt_ffi_handle_bad_thread` cross-thread rejection, recoverable `EBUSY`
    (`-1`) while attached host threads remain plus permitted retry after quiescence (distinct
    from terminal stop failure / poisoned state), clean drain of parked pool workers, idempotent
    `rt_lib_shutdown()` returning `0` once `rt_lib_init_state == -2`, fail-closed same-image
    re-initialization (`rt_lib_init()` returning `-1` with `rt_d_lib_shutdown_msg`), and fresh
    repeated lifecycle cycles across an unload/reload boundary (`dlclose`/`dlopen`, as in
    [`tests/multi_target/lib_objects/acr_lib_mobile_test.aln`](../../../tests/multi_target/lib_objects/acr_lib_mobile_test.aln))
    or isolated child processes.
- **External-Bytes Registry (`[existing]` `r2_ext_bytes_test.aln`; `[extend]` W3):**
  - Follows [`docs/designs/compiler/alien-ext-bytes-r2-design.md`](alien-ext-bytes-r2-design.md)
    and `rt_lib_eb_revoke_slot` ([`src/xa_air_rt_pal_lib.aln`](../../../src/xa_air_rt_pal_lib.aln)):
    `force_p = 1` bypasses the `pin_count > 0` check while `quar_p` is independently passed from
    validated flags. Test all four outcomes separately:
    - Ordinary `rt_lib_ext_bytes_revoke` (`force_p = 0`) fails while `pin_count > 0` (pinned
      views stay valid until unpinned).
    - Forced revoke (`force_p = 1`) with successful unmap clears the descriptor and footprint.
    - Forced revoke (`force_p = 1`) with failed unmap and `quar_p = 0` retains the retryable
      failed state.
    - Forced revoke (`force_p = 1`) with failed unmap and `quar_p = 1` quarantines the footprint
      and clears the owner slot.
  - Test harnesses MUST NEVER dereference a raw mapping after forced revocation. Also cover
    stale generation rejection, cross-TC footprint contention, busy detach, and
    `rt_ext_bytes_prescan_no_host` enforcement across `pmap`/`spawn`.
- **Platform Futexes, Parallel GC, and Zero-Copy/Disjoint-Slice Safety Contract (`[new]` W1/W3/W4):**
  - Platform futexes: Linux `futex`, macOS 64-bucket `pthread_mutex`/`pthread_cond_broadcast`
    table (`(addr >> 3) & 63` in [`src/air/rt/xa_air_rt_pal.aln`](../../../src/air/rt/xa_air_rt_pal.aln)),
    and Win64 hashed SRW/CV ([`src/xa_air_rt_pal_win.aln`](../../../src/xa_air_rt_pal_win.aln)).
    Test cross-address bucket hash collisions, broadcast herds, low-32-bit comparison of 64-bit
    words, 32-bit `rt_pool_wake_seq` wraparound, done-word waiter-bit races, and predicate
    rechecks after unrelated wakeups.
  - Parallel GC and symbols: tight `--gc-size 65536` nursery/old-gen/LOS waves, `rt_lib_thread_trim`,
    and concurrent `string->symbol` (`rt_intern_buf_miss`, `rt_w2p_freeze_sym_bkt`) racing with
    major GC symbol sweeping (`rt_w1s_gc_sweep_syms_2gen`, `rt_const_frozen`).
  - Zero-copy / disjoint-slice W4 prerequisite (per
    [`docs/designs/compiler/alien-disjoint-slice-par-write-design.md`](alien-disjoint-slice-par-write-design.md)
    and [`docs/air.md`](../../air.md) P1, R1-R4): restrict the new W4 zero-copy path strictly to
    certified-unique, writable, pointer-free typed vectors (explicitly excluding boxed
    polymorphic pointer-bearing vector outputs, which must verify safe fallback/rejection on
    aliases, pointer-bearing outputs, and unsupported nesting). Require: (1) independent
    activation witnesses for existing `rt_w2p_pool_decode_par` vs the new zero-copy disjoint
    path, (2) a negative control disabling the zero-copy path (counter drops to `0`) without
    disabling ordinary parallel decode, and (3) safety tests for caller-heap quiescence, helper
    departure, publication ordering, borrowed roots, young-to-old promotion, old-to-young write
    barriers/remembered sets, immediate post-join FBIP mutation, moving GC before and after
    join, and partial-init cleanup on worker trap.

### 3.4 AlienWeb and AlienOS (`uk_web`, HTTP/1.1, HTTP/2, QUIC, VirtIO-Net, SPSC)

Target modules: [`lib/web/h1.aln`](../../../lib/web/h1.aln),
[`lib/acr_http.aln`](../../../lib/acr_http.aln),
[`lib/acr_h2.aln`](../../../lib/acr_h2.aln),
[`lib/acr_quic.aln`](../../../lib/acr_quic.aln),
[`bench/alien_os/uk_web/uk_wire_probe.aln`](../../../bench/alien_os/uk_web/uk_wire_probe.aln),
[`tests/os/run_os_uk_web_test.aln`](../../../tests/os/run_os_uk_web_test.aln),
[`tests/web/h1_engine_test.aln`](../../../tests/web/h1_engine_test.aln),
[`tests/os/uk_h1_fast_test.aln`](../../../tests/os/uk_h1_fast_test.aln).

- **Protocol-Specific Overload and Multiplexing Oracles (`[existing]` `uk_overload_unit`,
  `h1_engine_test`, `uk_h1_fast_test`; `[new]` W2):**
  - Track every request ID through admission -> consumption -> response commitment -> terminal
    state, defining legal terminal outcomes strictly by protocol, admission state, and
    initiating event:
  - **HTTP/1.1 (`lib/web/h1.aln`):** `200+` pipelined clients saturating admission credits and
    POST reserve (`U`), zero-window / 1-byte slow readers mixed with fast pipelined siblings,
    split headers, `HEAD` vs body framing, `10x` bursts, abrupt `RST`/EOF, and bounded RSS/FD
    counts after `10,000+` cycles. Legal outcomes: complete `200`, `400` (incomplete body),
    `408` (head/body deadline), `413`/`503` (overload reject), unconsumed parked request on
    refuse, cause-qualified `closed-before-first-response-byte` (zero transport-accepted
    response bytes on write timeout, write error, or insufficient control-reply reserve after a
    zero-byte write per `lib/web/h1.aln:1164-1182` `emit-ctrl-reply`, with evidence of the
    matching timeout/error/reserve shortfall and full credit reclamation, matching the paired
    zero-byte/one-byte boundary in
    [`tests/web/h1_engine_test.aln`](../../../tests/web/h1_engine_test.aln) and extended to a
    paired zero-byte/one-byte control-reserve check in W2 `mc_web_overload_test`), or
    deliberate transport abort (`RST`, never clean FIN) once `>= 1` response byte has been
    accepted when cutting a started stalled response
    (`lib/web/h1.aln:702,847,1096-1099,1164-1182,1676,1814-1826`). Illegal outcomes: truncated
    committed body followed by clean FIN, unexplained drop of an admitted request, pipeline
    reordering, or leaked slot/FD.
  - **HTTP/2 (`lib/acr_h2.aln:1656-1678`):** stream-local `RST_STREAM` terminates only the
    target stream; `GOAWAY(last-sid)` fails streams `> last-sid` and queued requests and forbids
    new streams while preserving completion eligibility for active streams `<= last-sid`, with
    exact per-request terminal delivery, connection-level (`sid == 0`) vs stream-level
    (nonzero `sid`) window backpressure, and HPACK dynamic-table synchronization across
    interleaved frames.
  - **QUIC (`lib/acr_quic.aln`):** flow-control credit exhaustion and credit return, stream reset
    and final-size verification, out-of-order/loss bursts, and duplicate-delivery accounting.
- **AlienOS KVM Multi-vCPU, VirtIO-Net, and Guest SPSC Topologies (`[existing]`
  `run_os_uk_web_test.aln`; `[extend]` W2/Tier C):**
  - Host unit checks in Tier A: `w7o/poll-any-rotations-and-blocked-siblings` (`203+203`
    rotations in `tests/os/run_os_uk_web_test.aln:2722-2726`) and `uk_h1_fast_test.aln`.
  - Live KVM topologies in Tier C: exercise BOTH `nq >= nv` (`1v3q`, `1v5q`, `2v6q`, `4v4q`,
    plus new `2v8q` expansion) AND `nq < nv` (`5v3q`, where `ncpu > mdev` activates guest SPSC
    helper threads per `bench/alien_os/uk_web/uk_guest_os.aln:503-506`).
  - Assert nonzero SPSC helper counters on `nq < nv`, balanced submissions/completions across
    ring wraparound, stale connection-generation rejection, credit reclamation on disconnect,
    and zero loss of admitted valid application traffic (with separate expected-drop counters
    for intentional malformed-packet and flood tests).

### 3.5 AlienDB (WAL Ownership, Durability Tiers, ALNR Actors, HNSW Pools, Snapshots)

Target modules: [`lib/db/wal.aln`](../../../lib/db/wal.aln),
[`lib/db/storage.aln`](../../../lib/db/storage.aln),
[`lib/db/store.aln`](../../../lib/db/store.aln),
[`lib/db/pager.aln`](../../../lib/db/pager.aln),
[`lib/db/pager_mmap.aln`](../../../lib/db/pager_mmap.aln),
[`lib/db/acr_alnr_srv.aln`](../../../lib/db/acr_alnr_srv.aln),
[`lib/db/acr_dist_alnr.aln`](../../../lib/db/acr_dist_alnr.aln),
[`lib/db/vector_acr.aln`](../../../lib/db/vector_acr.aln).

- **Actual Concurrency Boundaries (Single-Owner vs Multi-Actor Layers):**
  - `lib/db/pager.aln` and `lib/db/pager_mmap.aln` hold state in a single affine `!i64-vec`
    with exclusive `flock` where supported (`lib/db/pager.aln:1833-1855` accepts `-ENOSYS` and
    runs unlocked when the platform lacks `flock`, such as Win64 `rt_pal_sys_flock` returning
    `-38`); `lib/db/btree.aln`, `lib/db/fts.aln`, and `lib/db/ssi.aln` are pure immutable
    (`--caps none`). Multi-core concurrency runs across the storage-owner actor
    (`acr_alnr_srv.aln`), multi-shard distributed coordinator (`acr_dist_alnr*.aln`),
    replicated/shared-slab HNSW pools (`vector_acr.aln` `VecAcrPool`/`VecSlabPool`), and
    multi-process `flock`/WAL boundaries.
- **WAL Handle Ownership, Durability Tiers, and 2PC Recovery (`[existing]` `w11_dist_alnr_jepsen_test`,
  `pager_chaos_test`; `[new]` W1/W2):**
  - WAL handle-generation fencing: verify stale pre-PUT writer handles and stale post-checkpoint
    handles cannot overwrite synchronized commits or release the active database lock (direct
    regression for acknowledged-write data loss).
  - Durability-tier-specific crash oracles (`lib/db/storage.aln`): maintain a transaction-ID
    decision ledger distinguishing sync-durable commits, buffered commits, uncertain writes, and
    2PC `TxInDoubt` (`acr_dist_alnr.aln`) across prepare -> durable decision -> participant
    apply -> lost ACK -> idempotent repeated recovery and checkpoint/manifest replacement.
  - Separate first-committer-wins SI (`lib/db/store.aln`) conflict tests from serializable
    execution, validating permitted transaction histories under hot-key `Zipf >= 1.2` skew rather
    than demanding identical final state for unconstrained conflicting write schedules.
- **Snapshot Publication, `flock`/`mmap` Activation, and Live Index Pools (`[extend]` W1/W2):**
  - Require positive activation witnesses for BOTH `flock` acquisition (reporting `[SKIP]` /
    capability limitation when `flock` returns `-ENOSYS`, never inferring cross-process exclusion
    from a successful pager open) AND `fd-mmap-ro` on Linux before claiming remap coverage in
    `pager_mmap.aln` (explicitly noting Apple PAL `-ENOSYS` pool fallback).
  - Verify immutable snapshot membership/ordering consistency, reader-lease expiry and
    reclamation after readers leave, and concurrent `VecSlabPool` generation swap vs active HNSW
    search in `vector_acr.aln`.

### 3.6 AlienDW and Parquet (Parallel Queries, Determinism, Overflow, Codecs)

Target modules: [`lib/dw/exec_par.aln`](../../../lib/dw/exec_par.aln),
[`lib/dw/exec_agg.aln`](../../../lib/dw/exec_agg.aln),
[`lib/dw/exec_join.aln`](../../../lib/dw/exec_join.aln),
[`lib/dw/codec_parquet.aln`](../../../lib/dw/codec_parquet.aln),
[`lib/dw/parquet_scan.aln`](../../../lib/dw/parquet_scan.aln),
[`lib/dw/parquet_footer_fast.aln`](../../../lib/dw/parquet_footer_fast.aln),
[`lib/data/parquet.aln`](../../../lib/data/parquet.aln),
[`lib/data/parquet_pages.aln`](../../../lib/data/parquet_pages.aln),
[`lib/zstd.aln`](../../../lib/zstd.aln).

- **Deterministic Parity and Width-Independent Float Reduction (`[existing]` `dw_par_q3_test`;
  `[extend]` W1/W3):**
  - Contract: `dw-par-q2`, `dw-par-q3-topn` and `dw-par-q4-star-join` reduce over a fixed
    tree. Contiguous chunk ranges form logical lanes, and the lane count depends only on the
    input (chunks, rows, group capacity), never on `threads`. Each lane is a serial left fold.
    Lane sums are left-folded in ascending lane order.
  - With `strict-float-det`, results at `T=1, 2, 3, 4, 8, 16, 64` are bit-for-bit identical for
    every `f64` input, including `NaN`, signed zero, infinities and catastrophic cancellation.
    `dw-par-q2` takes no config and always follows the tree.
  - The tree is not the serial linear fold: `((2^53 + 1) + 1) != 2^53 + (1 + 1)`. When rounding
    crosses a lane boundary, a strict result may differ from `dw-exec-*` over the same rows.
    Without `strict-float-det`, Q3 and Q4 at `T=1` take the single-table `dw-exec-*` fast path
    while `T > 1` keeps the tree.
  - Overflow fallback, tile layout and memory-budget routing never depend on `threads` in a way
    that changes values. Q3 uses at most eight lanes, which bounds Phase 1 at 9 MiB of tables.
    At `T=1`, sparse Q3 counts distinct keys per lane and per merge partition in its one table, so
    it takes the serial fallback on exactly the inputs that overflow at `T > 1`.
  - Known costs of the fixed tree in Q3:
    - Eight lanes do not divide evenly over 5 to 7 threads. Some worker always runs two lanes, so
      these widths run at about the speed of `T=4`. Use 4, 8 or more threads.
    - Strict `T=1` folds each key once per lane. Sparse input with few rows per key pays most: 42K
      keys over 1M rows take about 1.7x the serial fold, and 1.2x over 8.4M rows.
      Random key order costs more than sequential order, because each lane revisits keys in
      scattered table slots.
    - An overflow that only shows in the last chunks costs one wasted scan before the serial
      fallback, at every width. Set `strict-float-det` off when `T=1` speed matters more than
      matching other widths.
  - Fixed: the final `p3-pos-tiles` / `p3-gen-tiles` tile no longer overflows `i64` at max key
    `2^60 - 1`. `dw_par_q3_test` places cancellation terms in different lanes and checks that
    neither the linear fold nor the reversed lane order gives the same sums. It passes explicit
    `threads` arguments (not `ALIEN_PAR_WORKERS`).
  - Test NaN canonicalization, `-0.0` vs `+0.0`, NULL handling, negative/extreme `i64` keys,
    `65,536`-slot and `131,070+` LOS tile boundaries, empty/1-row partitions, and deterministic
    Top-N tie-breaking independently.
- **Tier-2 Overflow Witnesses (`[extend]` W1):**
  - Require distinct activation witnesses for: (1) worker-local 70% HT overflow in `exec_par.aln`,
    (2) merge-phase overflow delegating to serial aggregation, and (3) serial radix skew-salt
    retries (`<= 4`, probe-chain `<= 16`) in `exec_agg.aln`.
- **Parallel Parquet Decode and Per-Worker `ZCtx` (`[extend]` W1/W4):**
  - Test existing multi-row-group Parquet `V1`/`V2` decode (`NONE`, `SNAPPY`, `LZ4_RAW`/
    `LZ4_HADOOP` in `lib/data/parquet_pages.aln`, `ZSTD` + dictionary pages in
    `lib/dw/parquet_footer_fast.aln` / `lib/data/parquet.aln`) across `T=1..8` for bit-exact
    column parity and malformed/truncated page error cleanup.
  - Note: `parquet_footer_fast.aln` currently calls `zstd/decompress-range`; per-worker reusable
    `ZCtx` (`lib/zstd.aln` `ZCtx` / `lib/data/parquet.aln` `ZCtxEnv`) and mid-query cancellation
    witnesses are tracked in Wave W4 alongside zero-copy scaling.

### 3.7 Secondary Multi-Core Subsystems (`[new]` W5)

- **AlienFS Coordinator (`lib/os/fs_service.aln`, `fs_store.aln`, `fs_log.aln`):** concurrent
  multi-client actor RPC floods against the serialized coordinator verifying object-version
  visibility, publication order, capability revocation, `os-fs-svc-list-handoffs` teardown, and
  crash/log replay across all four persistence outcome classes (`OK`, `COMMITTED-REPAIR`,
  `ERR-CLEAN`, `INDETERMINATE`).
- **ML-CPU and ANN (`bench/ann/`, `bench/scicomp/`):** parallel exact ANN search, GEMM, and
  SpMV entrypoints (distinguishing parallel exact ANN from serial HNSW in `bench/ann/alien_arm.aln`)
  verified for full ordered-result parity across `T=1..8` and discriminating consecutive scratch
  workloads (catching stale scratch reuse).
- **Media, Browser, and Audio (`lib/media_par.aln`, `lib/browser/`, `tests/audio_rt/`):**
  parallel tile decode/filter pixel parity in `lib/media_par.aln`, reference state-machine
  cancellation/teardown in `lib/browser/net_svc.aln` (explicitly separate from live workers, as
  `net_svc.aln` forbids `acr_*` and `web_audio_dsp.aln` is pure), and real threaded audio
  callback thread-safety under `tests/audio_rt/`.
- **Crypto (Read-Only Functional and Lifecycle Verification):** independent known-answer
  fixtures across `T=8` concurrent threads (`lib/crypto*.aln`), OS-entropy availability checks
  (`lib/crypto_secret.aln`), and independent single-owner TLS sessions (`lib/acr_tls.aln`
  per-socket owner epochs) with concurrent teardown. Claims are scoped strictly to observed
  functional correctness and lifecycle isolation (not exhaustive proof of race freedom); any
  defect in `@crypto` modules is reported to the crypto owner without unilateral edits.

## 4. Weak-Memory-Model Litmus and Runtime Ordering Verification

### 4.1 Architecture Memory Models and Lowering Verification

- **x86-64 TSO:** permits **StoreLoad** reordering (store buffering); hides LoadLoad,
  StoreStore, and LoadStore. Both ordinary AIR-L `(fence)`/`(fence sc)` AND `ffi-atomic-fence!`
  lower via `l.fence (ord "sc")` to `mfence`
  ([`src/be/x64/xa_be_x64_isel_a.aln`](../../../src/be/x64/xa_be_x64_isel_a.aln), verified in
  [`tests/multi_target/ffi/ffi_cptr_atomics_test.aln`](../../../tests/multi_target/ffi/ffi_cptr_atomics_test.aln)).
  Typed Alien-S hardware I/O `(fence-seq)` -> `(fence io-seq)`
  ([`src/air/rt/xa_air_rt_expand.aln`](../../../src/air/rt/xa_air_rt_expand.aln)) also lowers to
  `mfence` on x86-64, but to `dsb sy` (not `dmb ish`) on AArch64. Because
  `ffi-atomic-fence!` shares the runtime's exact SC fence lowering, user-space litmus probes directly
  exercise the production fence path.
- **AArch64 (ARMv8.0 LL/SC and ARMv8.1+ LSE):** weakly ordered (permits LoadLoad, LoadStore,
  StoreStore, and StoreLoad unless ordered by `ldar`/`stlr`/`dmb ish`). Note that `stlr`
  followed by `ldar` is RCsc-ordered on ARMv8, so testing `stlr + fence + ldar` CANNOT detect a
  missing fence!
- **Deterministic Site-Specific Lowering Checks (Blocking in Tier A, Wave W3):** compile and
  verify disassembly at key runtime synchronization sites under BOTH `--a64-lse` and
  `--no-a64-lse` (confirming `casal`/`ldaddal` vs `ldaxr`/`stlxr`, `mfence` / `dmb ish`
  for `l.fence (ord "sc")` vs `mfence`/`dsb sy` for `io-seq`, Split Chase-Lev
  `xa-acr-cl-pop-bottom-form` / `xa-acr-cl-steal-victim-form`, and `isb` on cross-thread JIT
  install).

### 4.2 Canonical Litmus Suite and Non-Vacuity Controls (`mc_litmus_test.aln`, Wave W3)

User-space litmus harnesses spawn stock OS threads via `spawn` (`!actors !ffi`, NOT `pmap`
whose worker must be pure) sharing an `ffi-alloc-buf` buffer and `ffi-atomic-*` ops, with a
per-round cross-thread spin start-barrier, per-round state reset, and a simultaneous-overlap
counter. Correctly ordered baselines run in Tier A and Tier B (any forbidden outcome fails
immediately with exit code `1`); weakened hardware twins run in Tier B (`INCONCLUSIVE` exits
with code `2` after bounded retries, never `PASS`):

- **Store-Buffering (SB) matching Split Chase-Lev (live on BOTH x86-64 and AArch64):**
  - Thread A executes plain `ffi-write-i64` (`CL_SPLIT`), then `ffi-atomic-fence!`, then
    `ffi-atomic-load-acq-i64` (`CL_TOP`); Thread B mirrors (`CL_TOP` / `CL_SPLIT`). Forbidden
    outcome: `(0, 0)`. Weakened twin omits `ffi-atomic-fence!` (Tier B expects `(0, 0)` >= 1).
- **Two-Element Split Chase-Lev Reclaim Model (`xa-acr-cl-pop-bottom-form` vs
  `xa-acr-cl-steal-victim-form`):**
  - Starts with 2 public elements (`CL_TOP = 0`, `CL_SPLIT = 2`): owner stores `CL_SPLIT = 1`,
    executes `ffi-atomic-fence!`, loads `CL_TOP` (`load-acq`), and claims item 1 without a CAS
    when `CL_TOP < 1` (falling back to CAS only when `CL_TOP == 1`); thief runs the steal loop
    twice (`load-acq top -> fence -> load-acq split -> eligibility check -> CAS top`). Forbidden
    outcome: any item claimed twice or lost. Weakened Tier B twin omits the owner fence.
- **One-Element Singleton CAS Arbitration Baseline:**
  - Models a one-element deque (`CL_TOP = 0`, `CL_SPLIT = 1`) where both owner and thief
    arbitrate through CAS on `CL_TOP`, paired with a deterministic semantic mutation that
    incorrectly treats a failed CAS as ownership (no fence-removal twin).
- **RMW-Then-Load Store-Buffering:**
  - Thread A executes a successful `ffi-atomic-xadd-i64!` setting `x = 1` followed by
    `ffi-atomic-load-acq-i64` on `y`; Thread B executes plain `ffi-write-i64` setting `y = 1`,
    then `ffi-atomic-fence!` (or an RMW), then `ffi-atomic-load-acq-i64` on `x`, compiled under
    both `--a64-lse` and `--no-a64-lse`. Forbidden outcome: both final loads return `0` (never
    counting the RMW's returned old value as an observation). Weakened Tier B twin omits Thread
    B's fence (observing `(0, 0)`). Retain site-specific LSE and LL/SC lowering checks.
- **Message-Passing (MP, informative on AArch64):**
  - Producer writes multi-word payload then `ffi-atomic-store-rel-i64!` flag; consumer reads
    `ffi-atomic-load-acq-i64` flag then validates payload. Forbidden: flag seen with stale
    payload. Weakened Tier B twin on AArch64 uses plain store/load.
- **IRIW (Independent Reads of Independent Writes, AArch64):**
  - Writers W1/W2 publish `x=1`, `y=1` via `store-rel`; readers R1/R2 read `(x, y)` and `(y, x)`
    via `load-acq`. Forbidden: R1 sees `(1, 0)` while R2 sees `(1, 0)`. Weakened Tier B twin on
    AArch64 uses plain stores/loads (microarchitecture-dependent; recorded as Tier B diagnostic
    count only, exempt from `INCONCLUSIVE` escalation and Tier A gating).
- **Contended Atomic RMW and Primitive-Level ABA Self-Test:**
  - 8 `spawn` threads execute `ffi-atomic-cas-i64!` and `ffi-atomic-xadd-i64!` on one cache line
    under `--a64-lse` and `--no-a64-lse` asserting exact final sum. Weakened twin uses non-atomic
    read-modify-write and must lose updates.
  - Primitive-level ABA self-test: Thread A snapshots `(ptr, gen)` and pauses at a barrier;
    Thread B pops, recycles, and re-pushes `ptr` with `gen + 1`; Thread A's generation-tagged
    CAS MUST fail, while the weakened twin omitting `gen` deterministically suffers ABA
    corruption (runtime actor/slot reuse is covered end-to-end by the Section 3.1 execution
    ledger).

### 4.3 Mapping All 11 [`docs/air.md`](../../air.md) Section 8 Ordering Obligations

Every numbered obligation in [`docs/air.md`](../../air.md) (lines 1047-1064) maps to a concrete
verification test and AArch64 lowering check:

- **1. Spinlock unlock (`store.rel`):** contended spinlock handoff & protected-payload visibility
  torture + AArch64 `stlr` site check (W3).
- **2. Mailbox push CAS (release) and drain `xchg` (acquire):** stock OS-thread actor MPSC
  mailbox storm (`mc_actor_parity_test`, W3) + AArch64 release/acquire lowering check (W3).
- **3. Pool job generation and descriptor reads (`load.acq`):** 10,000-burst 8-way `pmap`
  publication storm (`mc_pool_parity_test`) + AArch64 `ldar` site check (W1/W3).
- **4. Double-checked init (pool init, `rt_multicore_active`, `rt_const_frozen`):** concurrent
  N-thread cold-init race test (W3).
- **5. Future/result publish before counter bump or futex wake (release) / joiner (acquire):**
  concurrent `future`/`force` and `pmap` completion storm (W1/W3).
- **6. Refcount decrement (`acq_rel`) before free (`rt_w2p_sbin_*`, `xa_acr_par`, `send-move`):**
  concurrent drop/adopt lifetime torture (W3).
- **7. `lock` ops used as full fences near futex wait/wake (RMW + `fence.sc`):** 100,000-cycle
  futex wait/wake storm under `--a64-lse` and `--no-a64-lse` + site lowering check (W3).
- **8. Symbol interning (`rt_sym_lock` `store.rel` publish vs lock-free `load.acq` lookup, never
  `load.vol`):** concurrent `string->symbol` vs major GC sweep torture + `ldar` check (W3).
- **9. Perm-heap objects (`rt_perm_alloc`, frozen `spawn` args, `--jit-aln`
  `rt_w2s_freeze_chain_gc`/`rt_w2s_jit_init_freeze`) release/acquire publication:** concurrent
  perm-symbol and frozen-constant publication stress (W3).
- **10. Cross-thread JIT code publication (consumer `isb` / `membarrier` SYNC_CORE):** W3
  AArch64 `isb` lowering check + W5 real AArch64 hardware cross-thread JIT compile-and-invoke
  parity test.
- **11. Error/sandbox lock release (`rt_sb_unlock_locks` unlocking `rt_perm_lock`, `rt_sym_lock`,
  and both pool locks via `store.rel`, plus pool scratch-heap publication):** concurrent worker
  trap/error-unwind followed by immediate pool/symbol/perm reuse torture (W1/W3).
- **Additional runtime ordering checks (beyond 1-11):** Split Chase-Lev `CL_SPLIT`/`CL_TOP`
  Dekker fence (`t72_acr_chaselev_steal_stress.aln` + Section 4.2 two-element reclaim litmus)
  and cross-heap transfer pack/unpack visibility under `--gc-size 65536` (W1/W3).

## 5. Four-Tier Execution Matrix

- **Tier A -- Fast PR CI Gate (`make test-multicore`, `< 3 min` cap on 4-core runners, target
  `< 45s` typical):**
  - Runs on `ubuntu-24.04` (x86-64), `ubuntu-24.04-arm` (native Linux ARM64), and `macos-15`
    (native Apple Silicon ARM64) in `.github/workflows/multi-target.yml`.
  - **Linux ARM64 (`ubuntu-24.04-arm`) execution contract (settled by W1 spike):**
    `bootstrap-and-crossbuild` cross-builds the native `stage1_a64` toolchain (mirroring
    `stage1_macos.o` for `macos-15`) so `ubuntu-24.04-arm` runs `make test-multicore` natively;
    if `stage1_a64` exceeds CI budget, fallback is cross-building the Tier A static ELF test
    binaries in `bootstrap-and-crossbuild`, uploading them in `multi-target-artifacts`, and
    running them natively on `ubuntu-24.04-arm` via a pure-Alien driver.
  - 100% deterministic, fixed `ALIEN_MC_SEED`, zero flaky wall-clock or probabilistic weak-twin
    assertions. Optional `MULTICORE_ARGS=--scaling-check` runs local CPU-bound scaling sanity
    outside PR CI.
  - **Per-wave Tier A contents:**
    - Wave W1: Darwin `rt_cli_envp` (`x2` save) + `rt_w2p_count_online_cpus` prerequisite;
      `mc_common`, `mc_pool_parity_test`, `mc_acr_parity_test`, `mc_gc_parity_test`,
      `mc_dw_db_parity_test`, host `203+203` rotation check, deterministic negative mutation
      controls, `check-test-hygiene` extension, and wiring `tests/acr/run-acr-darwin-tests.aln`
      on `macos-15` (with observed-width verification).
    - Wave W2 adds: `mc_web_overload_test` (fast deterministic mode) and
      `mc_chaos_contention_test` (fast deterministic mode).
    - Wave W3 adds: `mc_litmus_test` (ordered baseline + deterministic site-specific lowering
      checks), `mc_actor_parity_test` (stock OS-thread actors), and runtime-emitted C-ABI
      hosted `--lib` shutdown and external-bytes tests.
    - Wave W5 adds: secondary subsystem suites (AlienFS, ML-CPU/ANN, Media/Audio, read-only
      Crypto) and Wasm32 sequential-fallback checks.
- **Tier B -- Deep Sanitizer, Randomized Interleaving, and Weak-Memory Stress
  (`MULTICORE_ARGS=--stress`):**
  - Runs nightly and before runtime/ACR/GC landings on dedicated devservers and real Apple
    Silicon / Linux ARM64 hardware.
  - **Sanitizer scope:** ASan/UBSan/TSan apply strictly to C-compiled boundaries
    (`tools/bootstrap/stage0_vm.c`, runtime-emitted `--lib` C-ABI host callers, C/ObjC shims).
    Alien-compiled native code uses raw Linux `clone`/`futex` and inline atomics invisible to
    TSan interceptors; native Alien concurrency is verified by Tier A/B/C weak-memory litmus,
    tight-GC, and chaos suites rather than TSan.
  - Runs TWO distinct seeded modes: (1) deterministic single-worker ACR simulation
    (`ALIEN_ACR_SIM_SEED != 0`, `ALIEN_ACR_SIM_TC_OOM`), and (2) true multi-worker randomized
    stress (`ALIEN_ACR_SIM_SEED=0`, rotating `ALIEN_MC_SEED`, `ALIEN_ACR_BUDGET=1`,
    `--gc-size 65536`, `ALIEN_ACR_TEST_HOOKS=1`, `ALIEN_ACR_IO_URING=0/1`), plus 1M-round
    weakened-twin litmus trials under `--a64-lse` and `--no-a64-lse`.
- **Tier C -- Overload, Chaos, and KVM Soak:**
  - Runs on KVM-capable hosts: `tests/os/run_os_uk_web_test.aln --require-kvm` (`1v3q`, `1v5q`,
    `2v6q`, `4v4q`, `5v3q`, planned `2v8q`), `bench/alien_os/uk_web/uk_wire_probe.aln`,
    `mc_web_overload_test.aln --stress`, and `mc_chaos_contention_test.aln --stress` (200+
    pipelined clients, credit exhaustion, zero-window, `RST`/EOF, 10x bursts, 10k-cycle RSS/FD
    bounds, supervisor crash storms, `Zipf >= 1.2` skew, WAL crash recovery).
- **Tier D -- Dual-Arch Scaling Floors (`bench/multicore/` + Perf-Guard Integration):**
  - **Workloads:** `pmap_compute`, `pmap_vec_large_ret`, `par_let_8way`, `pfold_sum_i64`,
    `dw_q1..q4`, `parquet_par_read`, `db_multi_shard`, `acr_worker_throughput` (each with fixed
    input hash and exact `T=1 == T=4 == T=8` checksum parity).
  - **Platform measurement protocols:**
    - **Linux `x86-64` and Linux `AArch64` (verified homogeneous physical-core scaling):**
      strictly serialized on quiet, pinned physical cores (never SMT siblings, via
      `/sys/devices/system/cpu/cpu*/topology/thread_siblings_list`), `PR_SET_THP_DISABLE=0`
      symmetric reset, paired interleaved arms (`>= 7` timed rounds after warmup,
      `med/min <= 1.08`), and whole-process `perf_event_open` `instructions:u` (`insn_ratio_8`
      gated ONLY on coarse spin-free workloads with tolerance `<= 1.05`).
    - **macOS Apple Silicon `AArch64` (scheduler-managed heterogeneous scaling):** real hardware
      only (zero QEMU timings), recorded P-core/E-core counts and high QoS class, evaluated
      against separate machine-specific macOS baselines up to P-core count (NEVER claiming
      exclusive P-core pinning without a validated placement witness, and never applying Linux
      homogeneous 8-core floors to unverified placement). Tail-latency gate (`p95/p50 <= 2.5x`,
      catching 16 KiB `mmap` spikes) requires `>= 100` measured iterations per arm after warmup.
  - **Allocation Accounting Boundary:**
    - The allocation counters used for `alloc_ratio_8` in `ALIEN_GC_STATS=1`
      ([`src/xa_comp_mod_tramp.aln`](../../../src/xa_comp_mod_tramp.aln),
      [`src/be/a64/xa_be_a64_prog_a.aln`](../../../src/be/a64/xa_be_a64_prog_a.aln)) currently
      cover only the main TC (whereas globals such as `rt_weak_swept` are process-wide), and
      standalone Darwin `_main` omits the GC-stats epilogue. Current `ALIEN_GC_STATS=1`
      allocation output is therefore recorded strictly as a **main-TC-only diagnostic** (no
      process-wide `alloc_ratio_8` gate). Enabling any process-wide allocation gate in Wave W4
      requires worker-inclusive counters (aggregating active workers, retired workers, and
      scratch heaps, validated by a worker-only allocation positive control) plus the Darwin
      epilogue.
  - **Floors, Perf-Guard, and Waiver Expiry:**
    - Initial homogeneous target floors on verified `>= 8` pinned physical cores (Linux):
      `scale_4 >= 2.8x` / `scale_8 >= 5.0x` (compute-bound) and `scale_4 >= 2.2x` /
      `scale_8 >= 3.5x` (memory-bound); macOS baselines are recorded per machine class.
    - `bench/multicore/floors.json` holds both `ratchet_floor` (blocking regression gate wired
      into `tools/scripts/check_perf_guard.aln` alongside `bench/perf_guard/budgets.json` and
      [`docs/tradeoff-framework.md`](../../tradeoff-framework.md) Layers 1-5) and `target_floor`
      (never lowered to hide a stall; active stalls carry `"status": "stall_active_wip"` with a
      mandatory owner and expiry wave, expiring into a failing gate if unresolved).

## 6. Wave Plan and Recorded Deferrals

- **Wave W1 (Darwin Env/CPU Prerequisite, Tier A Core Foundation, Hygiene, and CI Wiring):**
  - Land Darwin `x2 -> rt_cli_envp` (`xa-be-a64-emit-darwin-main-sized`) +
    `rt_w2p_count_online_cpus` prerequisite so Darwin runtime env vars and CPU caps are live
    before enabling env-driven macOS CI rows (fail-closed `[SKIP]` if absent).
  - Land `tests/multicore/` core parity suite (`mc_common`, `mc_pool_parity_test`,
    `mc_acr_parity_test`, `mc_gc_parity_test`, `mc_dw_db_parity_test`, `run_multicore_tests`),
    `Makefile` `test-multicore:`, `docs/cli-and-tooling.md` docs entry,
    `tools/scripts/check-test-hygiene.aln` `tests/multicore/` + `multi-target.yml` parity checks,
    and `.github/workflows/multi-target.yml` integration (including `ubuntu-24.04-arm` spike
    settlement and `tests/acr/run-acr-darwin-tests.aln` on `macos-15`).
  - Land immediate `lib/` root-cause fixes for AlienDB WAL handle ownership/lock-fencing and
    AlienDW terminal tile overflow + width-independent `strict-float-det` Q2/Q3/Q4 parity.
  - Settle by spike/test in W1: `ubuntu-24.04-arm` `stage1_a64` vs cross-built ELF CI budget
    and cross-platform `gtimeout`/checkpoint watchdog helper.
- **Wave W2 (Pillar 2 Overload and Chaos Resilience):**
  - Land `tests/multicore/mc_web_overload_test.aln` (HTTP/1.1, HTTP/2, QUIC, 200+ pipelined
    clients, credit exhaustion, zero-window, `RST`/EOF, protocol-specific terminal oracles,
    1-byte truncation negative control) and `tests/multicore/mc_chaos_contention_test.aln`
    (Zipf `>= 1.2` skew, supervisor crash storms, WAL/2PC durability & `TxInDoubt` recovery,
    `pmap` error-unwind storms) plus Tier C KVM `5v3q`/`2v8q` SPSC hooks.
- **Wave W3 (Runtime Race Fixes, Weak-Memory Litmus, Stock Actors, and `--lib` Lifecycle):**
  - Fix every Critical/High/Medium race, futex lost-wakeup, ABA, and AArch64 ordering bug found
    in runtime/ACR/GC audits.
  - Land `tests/multicore/mc_litmus_test.aln` (SB/Dekker, two-element Split Chase-Lev reclaim,
    singleton CAS arbitration, RMW-then-load SB, MP, IRIW, RMW, primitive-level ABA self-test +
    Tier B weakened twins + Tier A `--a64-lse`/`--no-a64-lse` site lowering checks + all 11
    `docs/air.md` obligations), `tests/multicore/mc_actor_parity_test.aln` (stock OS-thread
    actors), ACR `send-move`/futures/park-evac tests, and Pure-`.aln`-driven runtime-emitted
    C-ABI hosted `--lib` shutdown and external-bytes tests.
- **Wave W4 (Pillar 3 Systemic Scaling Fixes and Dual-Arch Floors):**
  - Conditional on the Section 3.3 eligible-representation + GC/rooting/FBIP safety test suite
    and independent zero-copy activation witness passing: land general-purpose runtime scaling
    fixes (zero-copy disjoint-slice `pmap` typed-vector returns per
    `alien-disjoint-slice-par-write-design.md`, empirically verified per-target cache-line
    padding 64 B x86-64 / 128 B Apple Silicon, bounded spin-before-futex, cold pool spawn cut,
    ACR nursery tuning, reusable per-worker Parquet `ZCtx`, and worker-inclusive allocation
    counters + Darwin GC-stats epilogue), and ratify dual-arch floors in
    `bench/multicore/floors.json` wired to Perf-Guard.
- **Wave W5 (Secondary Subsystems, Wasm32, Android, JIT `isb`, and Native Win64):**
  - Expand `tests/multicore/` to AlienFS coordinator, ML-CPU/ANN, Media/Audio (`tests/audio_rt/`),
    read-only Crypto, Wasm32 sequential-fallback parity, Android device-runner parity, AArch64
    cross-thread JIT `isb` hardware parity (Obligation 10), and Win64 stock pool spawn + native
    Windows ACR (MS-ABI XMM6-XMM15, TIB stack switch, IOCP).
