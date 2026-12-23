<p>
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/alien-os-banner-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/alien-os-banner-light.svg">
    <img src="assets/alien-os-banner-light.svg" alt="AlienOS: Three-Layer Capability Microkernel and SDK" width="440">
  </picture>
</p>

# AlienOS App API & SDK: Capability-Injected Two-Tier Application Interface

- **Status**: Normative specification (v4.4), including canonical bytewise `map-keys` snapshot pagination, strict `AppSpec.roles` launch intersection, staged-transfer sequence reservation and quarantine, and the section 1.4 security guarantees.
- **Companion**:
  - [`docs/designs/os/alien-os-design.md`](designs/os/alien-os-design.md): Layer 0/1/2 architecture and the 15 Layer-0 syscalls.
  - [`docs/os-formal.md`](os-formal.md): 38/38 headline invariants, 215 public / 389 total theorems in Init-only Lean 4.36.0 (`0 sorry`).
  - [`examples/alien_os/README.md`](../examples/alien_os/README.md): runnable prototype.
- **Scope**: the official programming interface for AlienOS applications (Tier 1), the system and driver interface (Tier 2), a portable reference microkernel, a capability-gated VFS, a stateful kernel-service ABI for multi-domain hosts, a host adapter, and three sample applications.
- **Invariants**: zero ambient authority; every SDK module except the host adapter compiles under `--caps none`; zero external dependencies; repo size caps (`lib/**/*.aln <= 2,000` LOC, every function `<= 150` LOC, `max-waivers 0`); general-purpose open-source content only.

---

---

## Headline Benchmarks (Microkernel, Bare-Metal `/dev/kvm` & Wasm32)

<p align="center">
  <picture><source media="(prefers-color-scheme: dark)" srcset="assets/bench/os/os-1-dark.svg"><source media="(prefers-color-scheme: light)" srcset="assets/bench/os/os-1-light.svg"><img src="assets/bench/os/os-1-light.svg" alt="AlienOS Microkernel Benchmark 1" width="390"></picture>
  <picture><source media="(prefers-color-scheme: dark)" srcset="assets/bench/os/os-2-dark.svg"><source media="(prefers-color-scheme: light)" srcset="assets/bench/os/os-2-light.svg"><img src="assets/bench/os/os-2-light.svg" alt="AlienOS Microkernel Benchmark 2" width="390"></picture>
  <picture><source media="(prefers-color-scheme: dark)" srcset="assets/bench/os-kvm-1-dark.svg"><source media="(prefers-color-scheme: light)" srcset="assets/bench/os-kvm-1-light.svg"><img src="assets/bench/os-kvm-1-light.svg" alt="AlienOS Bare-Metal KVM Boot Benchmark 1" width="390"></picture>
  <picture><source media="(prefers-color-scheme: dark)" srcset="assets/bench/os/os-kvm-2-dark.svg"><source media="(prefers-color-scheme: light)" srcset="assets/bench/os/os-kvm-2-light.svg"><img src="assets/bench/os/os-kvm-2-light.svg" alt="AlienOS Bare-Metal KVM Benchmark 2" width="390"></picture>
</p>

- **Bare-metal `/dev/kvm` & Wasm32 parity:** Runs identically across the reference microkernel, scoped POSIX host, `/dev/kvm` bare-metal Ring-3 target ([Boot Guide](os-boot.md), [Bare-Metal Boot GIF](assets/alien-os-metal-boot-showcase.gif)), and a **96.2 KiB** gzip zero-import Wasm32 kernel ([Desktop Guide](os-desktop.md) | [Wireless Guide](os-wireless.md)).
- **Sub-microsecond capability IPC & proven access:** Mechanically extracted Lean 4 decision kernels (`0 sorry`) enforce provenance, filesystem (`AlienFS`), networking (`AlienNet`), and credential vault (`AlienKey`) isolation across every domain boundary.

---

## 1. Goals, Non-Goals & Trust Model

### 1.1 Goals

1. **No ambient authority.** An application receives everything it may touch in one injected context. There is no global filesystem, environment, clock, console or network.
2. **Two tiers.** Tier 1 (`os`) is the application API. Tier 2 (`os.sys`) is the typed system and driver API over the 15 Layer-0 syscalls plus named service calls.
3. **Pluggable drivers.** The same unmodified application runs on three backends:
   - The portable reference microkernel `os.ref` (pure; native and `wasm32-web`).
   - The AlienOS Layer-1 demo kernel in `examples/alien_os/` (pure; native and `wasm32-web`).
   - The host adapter `os.host` over a scoped host directory on Linux and macOS.
4. **Multi-domain hosts.** A stateful kernel service (`os.service`) with a declarative boot manifest lets any multi-domain application suite describe its topology as data and drive the kernel through a bounded, retry-safe request ABI.

### 1.2 Non-Goals

POSIX compatibility, file descriptors, `fork`, signals, blocking I/O, and hardware isolation (Layer 0 MMU/IOMMU enforcement is tracked in [`docs/designs/os/alien-os-design.md`](designs/os/alien-os-design.md)).

### 1.3 Trust Model

- **Kernel driver (`os.ref`, the demo driver)**:
  - *Trusted for*: All authorization decisions.
  - *Holds kernel state*: Yes (it is the state).
- **Tier 1 scheduler (`os-run` in `os`)**:
  - *Trusted for*: Executing app requests, the per-run handle registry, console capture.
  - *Holds kernel state*: Yes, never exposed to the app.
- **Launchers, service, host adapter, shell (Tier 2 callers)**:
  - *Trusted for*: Minting the initial grants they were configured with.
  - *Holds kernel state*: Yes (explicitly threaded).
- **Broker host of the stateful service**:
  - *Trusted for*: Mapping callers (for example Web Workers) to domains, supplying fresh boot ids.
  - *Holds kernel state*: No (opaque compartment, section 10).
- **Applications**:
  - *Trusted for*: Nothing.
  - *Holds kernel state*: **Never**.

Key trust invariants:

- **Applications never hold kernel state.**
  - An app is a pure *program* that returns requests and continuations (section 4.1); the scheduler applies each request through the driver and feeds the result to the continuation.
  - A continuation can capture old results (for example a moved frame handle) and submit them again, which answers `ERR_MOVED`. Because the app never holds a state value, it cannot fork, roll back, or replay kernel transitions.
- **Handles are registered names.**
  - A handle is a value naming a kernel slot plus SDK attenuation (path, mask, fixed destination).
  - The scheduler only accepts handles it issued in this run (launch grants and handles returned by earlier requests), compared by value; any app-constructed or modified handle fails `ERR_PERM` before reaching the driver.
  - The driver independently re-checks owner, liveness, epochs, generation, rights, and prefix.
- **Pure Tier 2 callers can fork.**
  - Code that threads kernel state explicitly (launchers, tests, the shell) is trusted system code, where forkable pure simulation enables deterministic replay and property tests.
  - Irreversible transitions are enforced where one party owns the state: the scheduler for apps and the kernel compartment for the service.

### 1.4 Security Guarantees (Summary)

Each guarantee below is normative, specified in the section named, and pinned by a negative regression in [`tests/os/os_app_api_test.aln`](../tests/os/os_app_api_test.aln):

- **Borrowed authority stays borrowed (section 4.7)**: a child derived from a launcher-borrowed handle through `os-derive`, `os-subdir` or `os-derive-oneshot` (`DirCap` and `TxCap`) has `K` (64) cleared, so an app can never bump the epoch of an object it was only lent.
- **No `G`-only stat oracle (section 4.7)**: `os-derive-oneshot` on a `DirCap` needs SDK `R` or `W` before its `fs_stat`, the same rule `os-open-at` applies.
- **Hosts survive faulting apps (sections 4.1 and 11.3)**: `os-host-run` runs each app behind an `xa-try` boundary, and the scheduler ends any malformed or forged program with exit `1` and `ERR_ARG`; in both cases nothing is committed.
- **No single domain exhausts physical frames (section 9.3)**:
  - Every domain (including a zero-capability `sandbox`) is charged for frames it owns, has staged, or has sent and not yet seen received, capped at half the frame table (128 of 256 frames).
  - `ipc_recv` refuses to push a receiver past its quota, so neither parking frames in another domain's queue nor receiving can starve sibling domains.
- **No single sender monopolizes a channel queue with reservations (section 6.2)**: a sender holds at most half of the queue bound (32 of 64) in uncommitted staged reservations.
- **Foreign frames are opaque (section 6.3)**: a frame handle presented by a domain instance that never handed the frame on fails one uniform `ERR_PERM`, whatever the frame's state, existence or move count; only the owner and the tombstoned former owner instances are told `ERR_MOVED`.

---

---

## 4. Tier 1: Standard App API (`os`)

### 4.1 Programs, Results and Entry Contract

```lisp
(data OsProg (OsDone (code i64) (msg str)) (OsStep (req OsReq) (k (fn (OsRes) OsProg))))
(struct OsReq (op str) (args (vec any)))
(struct OsRes (ok bool) (val any) (err str))
(struct AppCtx (role str) (args (list str)) (bag (map str any)))
(struct AppSpec (name str) (doc str) (roles (list str)) (main (fn (AppCtx) OsProg)))
```

- **Combinators**: `(os-do req k)` builds a step; `(os-exit code msg)` ends the program.
  - `(os-let ((x req) ...) body...)` binds each successful value in sequence and exits with code `1` and the error on the first failure.
  - `(os-try (r req) body...)` binds the full `OsRes` so the app can handle expected errors (used by the negative proofs in section 12).
- **Scheduler:**
  - `(os-run drv kst launch spec fuel) -> RunOut` (`code`, `console`, `kst'`, `effects`, `steps`), charging one unit of `fuel` per step (default 10,000; exhaustion returns `ERR_LIMIT`).
  - `launch` maps each role to `#(principal bag borrowed)`. `os-run` intersects `launch` strictly with `spec.roles` (`build-roles`), and `os-launch-for` filters undeclared host rows before deriving capabilities.
  - Invalid rows or grants (including non-boolean `derive` values or missing explicit `mask`) roll back atomically to pre-launch `kst` (Lean 4 T17 [`launch_role_intersection_containment`](os-formal.md#vfs-launcher--scheduler-rollback-invariants-t15-through-t18-kernelinvariantslean)).
- **Atomic step rollback & O(1)-amortized accumulation:**
  - `trap`, `run-loop`, `oneshot-dir`, and compound `advance` (`yield` + `clock_ns`) roll back atomically to pre-step state and effects on any failure or `> 1,024` effect-log overflow (Lean 4 T18 [`atomic_step_rollback_consistency`](os-formal.md#vfs-launcher--scheduler-rollback-invariants-t15-through-t18-kernelinvariantslean)).
  - Effects and console chunks use O(1)-amortized reversed-list accumulation (`push-effects`, `rev-list-to-vec`) without redundant bag-name sorting; `os-arg-or` guards `i >= 0` before indexing launch args.
- **Context:** an `AppCtx` carries launch arguments (never authority), the role name, and the role's CapBag. Handle registry keys (`hkey`) use length-prefixed injective field encoding (`enc-field`) to prevent delimiter collisions.
- **Fault boundary:**
  - A runtime error raised by app code aborts the run like a domain fault; the pure scheduler has no catch boundary, so launchers hosting untrusted apps run them behind an effectful `xa-try`.
  - The host adapter catches faults (section 11.3), returning exit `1` with `ERR_STATE: app faulted: <first 200 bytes>` and committing nothing.
- **Malformed programs fail closed:**
  - Because structs and ADTs are plain tagged vectors, the scheduler validates every step and exits with code `1` and `ERR_ARG: app returned a malformed program` instead of trapping.
  - Rejects non-`OsProg` values, `OsDone` with non-integer code or non-string message, and `OsStep` with malformed `OsReq` (`op` not string, `args` not vector) or non-function continuation.
- **Request allowlist**:
  - The scheduler accepts only the Tier 1 ops of sections 4.4 to 4.7 and `switch-role`, each with a fixed argument schema and required handle kinds and rights (list below).
  - Any other op name, including every raw Tier 2 syscall or service-call name, fails `ERR_NOSYS` before reaching the driver, so time, frames and lifecycle calls are reachable only through injected handles.

Tier 1 op allowlist:

- **`open-at`, `create-at`**: `DirCap` (`R` or `W`; `W` for create) -> Tier 2 `fs_stat` (open only).
- **`read`, `write`**: `FileCap` (`R` / `W`) -> Tier 2 `fs_read` / `fs_write`.
- **`list`**: `DirCap` (`R`) -> Tier 2 `fs_list`.
- **`attenuate-ro`, `subdir`, `derive`, `derive-oneshot`**: any slot handle (`G`; `derive-oneshot` on a `DirCap` also needs `R` or `W`) -> Tier 2 `cap_derive` (and `fs_stat` for `derive-oneshot` on a `DirCap`).
- **`revoke-slot`, `revoke-obj`, `inspect`**: any slot handle (`revoke-obj`: `K`) -> Tier 2 `cap_revoke`, `cap_inspect`.
- **`alloc-frame`, `read-frame`, `release-frame`**: none, `FrameCap`, `FrameCap` -> Tier 2 `mem_alloc_pages`, `frame_read`, `ipc_release_frame`.
- **`send-move`, `recv`, `pending`**: `TxCap` + `FrameCap` (`S`), `RxCap` (`V`), `RxCap` (`V`) -> Tier 2 `ipc_send_move`, `ipc_recv`, `ipc_wait`.
- **`now`, `timer-due`, `advance`, `timer`**: `ClockCap` (`R`, `R`, `X`, `X`) -> Tier 2 `clock_ns`, `yield`.
- **`print`, `println`, `console-text`**: `ConsoleCap` (`W`) -> Tier 2 none.
- **`inspect-domains`**: `InspectCap` (`R`) -> Tier 2 `dom_info`.

### 4.2 CapBag (Explicit Injection)

- **`"root"`** (`DirCap`): Directory with rights `R`, `RW` or `RWG`.
- **`"tx"` / `"rx"`** (`TxCap` / `RxCap`): Send endpoint with fixed destination; receive endpoint.
- **`"clock"`** (`ClockCap`): `R` reads time; `X` advances and arms timers.
- **`"console"`** (`ConsoleCap`): `W` appends to the captured console.
- **`"inspect"`** (`InspectCap`): `R` reads domain health and own-slot validity.

Typed lookups `os-bag-dir`, `os-bag-tx`, `os-bag-rx`, `os-bag-clock`, `os-bag-console`, `os-bag-inspect` return `(? Handle)`. There is no other source of handles.

**Roles.** `AppSpec.roles` lists the package's roles (for example `("main" "worker")`); the launcher binds each to a domain and a bag.

- `(os-switch-role name)` returns that role's `AppCtx`; subsequent requests run under that role's principal and registry partition.
- A role switch never adds authority to a role; it models two domains' threads interleaved in one deterministic schedule.

### 4.3 Handles

- **`DirCap`** (`slot path rights`): Kernel enforces slot rights and slot prefix; scheduler enforces `path` under prefix and `rights` mask.
- **`FileCap`** (`slot path rights rev boot create`): Kernel enforces slot, prefix, and CAS; scheduler enforces mask.
- **`TxCap` / `RxCap`** (`slot dst rights` / `slot rights`): Kernel enforces `S`/`V` and `allowed_dst`; scheduler enforces fixed `dst`.
- **`FrameCap`** (`handle`): Kernel enforces per-transfer id (section 6.3).
- **`ClockCap`, `ConsoleCap`** (`rights`): Enforced by scheduler (clock and console are unprivileged at Layer 0; tokens prevent ambient time or output).
- **`InspectCap`** (`slot rights`): Kernel `dom_info` (`R` on a `sysinfo` object) on the reference kernel; API-level token checked for principal liveness on the demo driver.
- **`Timer`** (`deadline`): Pure data.

Scheduler enforcement is trusted because the scheduler, not the app, holds the registry (section 1.3).

### 4.4 os-fs

- `(os-open-at dir rel mask)`: `rel` must pass the relative canonicalizer (section 7.1) or `ERR_PATH` before any trap. File rights are `dir.rights & mask`. The scheduler stats the file (`fs_stat`, needs `R` or `W`) to capture `rev` and `boot`; a missing file is `ERR_ENOENT`.
- `(os-create-at dir rel)`: `rel` is validated like `os-open-at` (`ERR_PATH`); no stat; `create = t`, `rev = 0`, rights `dir.rights & W`.
- `(os-read file)` (`R`) returns the text. `(os-write file text)` (`W`) is a CAS `fs_write` with `(file.boot, file.rev, file.create)` and returns a successor `FileCap` (`create = nil`, new `rev`). Concurrent writers, reboots or an existing file on create give `ERR_CAS` / `ERR_EXIST`.
- `(os-list dir)` (`R`) returns sorted child names.
- `(os-attenuate-ro dir)` derives a child slot with mask `R` (needs `G`). `(os-subdir dir rel mask)` validates `rel` (`ERR_PATH`) and derives a child slot whose kernel prefix is `dir.path/rel` (needs `G`); on drivers without prefix support it returns `ERR_NOSYS`.

### 4.5 os-ipc

- `(os-alloc-frame label data)` (`mem_alloc_pages`, 1 page, payload `<= 4096` or `ERR_SIZE`) returns a `FrameCap`, or fails `ERR_LIMIT` at the domain's live-frame quota (section 9.3). `(os-recv rx)` likewise fails `ERR_LIMIT` (leaving the frame queued) for a full receiver.
- `(os-send-move tx frame)` moves the frame to `tx.dst` (section 6.1) and returns the sequence number. The old handle is dead (`ERR_MOVED`).
- `(os-recv rx)` returns the oldest queued frame for the caller as a fresh `FrameCap`, or `nil`. `(os-pending rx)` returns the queue length (`ipc_wait`).
- `(os-read-frame frame)` returns the payload; `(os-release-frame frame)` frees it.

### 4.6 os-clock, os-console

- `(os-now clock)` (`R`) returns `clock_ns`. `(os-advance clock n)` (`X`, `1 <= n <= 10^6`) yields `n` virtual millisecond ticks and returns the new time, rolling back atomically if `clock_ns` fails after `yield`.
- `(os-timer clock n)` (`X`) checks that `now + n` fits the 52-bit counter bound (`ERR_LIMIT` on overflow) and returns `Timer(now + n)`; `(os-timer-due clock timer)` (`R`) returns a bool.
- `(os-print con s)` / `(os-println con s)` (`W`) append to the run's console (bounded to 64 KiB, `ERR_LIMIT` beyond). `(os-console-text con)` (`W`) returns the captured text. Output never reaches a host stream from inside an app; `RunOut.console` carries it to the launcher.

### 4.7 os-cap

- Tier 1 derivation always targets the caller's own domain (apps cannot name other domains; cross-domain grants are launcher or Tier 2 work).
- `(os-derive h mask)`: same handle kind, new slot, rights `h.rights & mask` (needs `G`).
- `(os-derive-oneshot h mask arg)`: one-shot slot (section 5.3).
  - On a `DirCap`, `arg` is a relative path; the scheduler stats it through the durable parent slot and returns a one-shot `FileCap` carrying that `rev` (`create = t` when absent), so the single read or CAS write needs no further stat.
  - The `DirCap` form needs SDK `R` or `W` (as `os-open-at` does) before the stat; a `G`-only handle fails `ERR_RIGHTS` for existing and absent files alike and mints no slot, so it learns neither existence nor revision.
  - On a `TxCap`, `arg` is a `FrameCap` and the result is a one-shot `TxCap`.
- `(os-revoke-slot h)` revokes `h`'s slot and, through the ancestor rule, all descendants; `(os-revoke-obj h)` (needs `K` and an unnarrowed prefix) bumps the object epoch.
  - A launcher-borrowed slot (passed through without deriving, such as a manifest receive slot) cannot be revoked by the app (`ERR_PERM`); borrowed authority is keyed run-wide by `(principal, kernel slot)` (`borrow-key`).
  - Derived children inherit that restriction: `os-derive`, `os-subdir`, and `os-derive-oneshot` (`DirCap`/`TxCap`) on a borrowed handle clear `K` (64) via `derive-mask`, so children cannot revoke the shared object. Launcher-derived handles keep `K`.
- `(os-inspect h)` returns `{slot, obj, rights, prefix, valid, reason}` for a slot the caller owns. `(os-inspect-domains insp)` returns `{name, state, gen, restarts, sup}` rows.

---

<a id="5-tier-2-system--driver-api-os_sys"></a>
## 5. Tier 2: System & Driver API (`os.sys`)

### 5.1 The 15 Layer-0 Syscalls

Typed wrapper `sys-<name>`; positional arguments. Rights are checked on the named slot after principal verification:

1. **`mem_alloc_pages`** `(n label data) -> (vec handle)`: `1 <= n <= 16`, frames owned by caller; the caller's live frames plus `n` must fit its per-domain quota (section 9.3, `ERR_LIMIT`).
2. **`mem_unmap`** `(handle) -> t`: Owner, state `owned`; frame freed, handle tombstoned.
3. **`dma_alloc_pinned`** `(slot n) -> (vec handle)`: `W` on a `dma` object; frames pinned and charged to the same per-domain quota.
4. **`cap_derive`** `(slot to mask flags arg prefix) -> slot'`: Section 5.3.
5. **`cap_revoke`** `(slot mode) -> t`: `"slot"`: the owner, an operator, or the owner of a valid ancestor slot (the grantor chain). `"obj"`: owner, `K`, prefix `/` or object-wide.
6. **`cap_inspect`** `(slot) -> map`: Owner (stale and consumed slots stay inspectable until evicted).
7. **`ipc_send_move`** `(slot handle dst) -> seq`: Section 6.1.
8. **`ipc_recv`** `(slot) -> handle or nil`: Durable `V` on the channel; pops the caller's oldest queued frame.
9. **`ipc_wait`** `(slot) -> count`: Durable `V`; non-blocking.
10. **`domain_spawn`** `(name role) -> Principal`: Caller is an operator or has manifest role `supervisor`; child supervised by caller; names are never reused within a boot, so `FAILED` domains keep their entry and the 64-entry table is an operator-visible bound (`ERR_LIMIT`).
11. **`domain_kill`** `(name) -> t`: Caller supervises the target; performs `domain_begin_crash`.
12. **`irq_register`** `(slot) -> irq-id`: `I` on an `irq` object.
13. **`irq_ack`** `(slot) -> t`: IRQ registered by the caller through that slot's object.
14. **`clock_ns`** `(none) -> ns`: Unprivileged; `tick * 10^6`, saturating.
15. **`yield`** `(n) -> new tick`: Unprivileged; `1 <= n <= 10^6`.

### 5.2 Service Calls

- **VFS & memory**: `fs_read slot path`, `fs_stat slot path` (`{rev, size}`), `fs_write slot path data boot expected_rev create`, `fs_list slot path`, `frame_read handle`, `dom_info slot`.
- **Staged IPC**: `ipc_reserve_move slot handle dst`, `ipc_commit_detach xfer`, `ipc_abort_move xfer`, `ipc_release_frame handle`.
- **Lifecycle & service**: `domain_begin_crash dom`, `domain_begin_recovery dom`, `domain_finish_respawn dom`, `domain_fail dom`, `latch_ro`, `reboot boot_id` (service only), `snapshot slot table after` (service only).
- **Device (HW-HAL Tier-2):** `dev_mmio_map slot map_off map_len perm`, `dev_dma_map slot frame iova len perm`, `dev_dma_unmap slot iova len`, `dev_dma_lend slot frame iova len perm` (kernel lender only), `dev_reset slot`.
  - Each returns a `DevOutcome` payload `(tag error_token value diag)`. Typed wrappers live in [`lib/os/dev.aln`](../lib/os/dev.aln); drivers without these services return `ERR_NOSYS` ([HW-HAL design](designs/os/alien-os-hw-hal-design.md) Sections 4.2 and 7.3).

### 5.3 Slots, Validity, Derivation & One-Shot Caps

Slot record: `id obj obj_epoch owner owner_gen boot_id rights slot_epoch flags arg prefix parent depth active`.

- `prefix` is the **resource confinement**: a canonical path for `vfs` objects (`/` is the whole VFS), `""` for other objects. It is allowed on durable slots.
- `arg` is the **one-shot argument**, non-empty iff `flags & CAP_FLAG_ONESHOT` (`CAP_FLAG_ONESHOT = 1`). A slot is **durable** iff `flags == 0`.

**Validity**, checked in this order with the first failure reported:

1. **Existence & owner**: the slot exists (`ERR_REVOKED` if unknown or evicted) and `owner == caller.dom` (`ERR_PERM`), so a non-owner learns nothing about foreign slots.
2. **Ancestor chain (depth `<= 8`)**: for the slot and each ancestor up to the root:
   - Exists (`ERR_REVOKED` if evicted) and is `active` (`ERR_REVOKED`).
   - Matches kernel `boot_id`, its owner's current `owner_gen`, and an owner domain that is not `FAILED` (`ERR_STALE`); its object exists, is not retired, and matches `obj_epoch` (`ERR_STALE`).
   - Checking ancestors in full means a grantor's crash (generation bump) or revocation invalidates every descendant, including slots held by other domains.
3. **Rights**: `rights & req == req` (`ERR_RIGHTS`).
4. **Scope**: VFS paths must be segment-exactly under `prefix` (`ERR_PATH`); one-shot slots must match `arg` exactly (`ERR_ONESHOT`).

**`cap_derive(slot, to, mask, flags, arg, prefix)`**:

- **Preconditions**: parent is valid with `G` and durable (one-shot parents fail `ERR_ONESHOT`); `to` is a `RUNNING` domain; parent depth `< 8` (`ERR_LIMIT`).
- **Child fields**: inherits `obj` and `obj_epoch` from parent, sets `owner = to`, `owner_gen = to.gen`, current `boot_id`, `parent = slot`, `depth + 1`, and rights `parent.rights & mask`.
- **Prefix**: child `prefix` defaults to parent's (a given prefix must be canonical and segment-exactly under parent's, `ERR_PATH`; non-VFS requires `""`).
- **One-shot**: with `CAP_FLAG_ONESHOT`, `G` and `K` are stripped (`rights & ~96`), and `arg` must be non-empty (canonical path under child prefix for VFS, or frame handle id for channels).

**One-shot use table.** A one-shot slot is consumed (`active = false`, `slot_epoch + 1`) in the same transition as its first *authorized and successful* use; a failed or unauthorized use does not consume it:

- **`fs_read`, `fs_write`**: one-shot accepted (`yes`), scoped argument `path`, consumes `yes`.
- **`ipc_send_move`, `ipc_reserve_move`**: one-shot accepted (`yes`, sender slot), scoped argument `handle`, consumes `yes`.
- **`fs_stat`, `fs_list`, `ipc_recv`, `ipc_wait`, `cap_derive`, `cap_revoke "obj"`, `dom_info`, `snapshot`, `dma_alloc_pinned`, `irq_*`**: one-shot rejected (`ERR_ONESHOT`).
- **`cap_inspect`, `cap_revoke "slot"`**: one-shot accepted (`yes`), scoped argument none, consumes `no`.

Destination receive authority is always a durable `V` slot; one-shot slots never count for it. Under `framed_ro`, consuming uses fail `ERR_RO` (consumption is a state write).

**Revocation:**

- **`cap_revoke "slot"`**:
  - Deactivates one slot and always increments `slot_epoch` (including on an already consumed one-shot slot, so revocation between reserve and commit quarantines the staged frame); descendants fail rule 2.
  - Allowed for the owner, an operator, or the owner of any valid ancestor slot; any other caller gets `ERR_PERM` without learning slot state.
- **`cap_revoke "obj"`**: requires `K` and a prefix of `/` (VFS) or `""`; bumps the object epoch (retiring it at the 52-bit limit).
- **Operator revocation marks**: when called by an operator, `revoke "obj"` marks the object `op_revoked`, and `revoke "slot"` on a manifest `default_caps` slot records `(dom, index)` in `op_revoked_slots`. Non-operator revocations set no marks (section 8).

**Eviction:**

- The cap table holds `<= 512` slots, and `cap_derive` fails `ERR_LIMIT` when the target domain already holds 128 valid slots (hydration is exempt), so no single domain can fill the table.
- When full, invalid slots (inactive, stale or consumed) are evicted oldest id first, except slots named by a live staged reservation (never evicted); a descendant of an evicted slot fails rule 2 as `ERR_REVOKED`.
- Ids are never reused. If nothing is evictable, derive and hydration fail `ERR_LIMIT`.

---

## 6. Linear IPC

Frame states: `owned`, `queued`, `staged`, `free`, `reclaimed`. A channel object has `allowed_dst` (list of domains; empty means every domain except the sender) and `max_bytes` (default 4096), and a bounded queue (`<= 64` entries, counting reservations).

### 6.1 Direct Move

`ipc_send_move(slot, handle, dst)` validates preconditions, commits atomically, and delivers via `ipc_recv`:

- **Preconditions**: live principal; sender slot valid with `S` (one-shot: `arg == handle`); `handle` is current, owned by caller, state `owned` (tombstoned id: `ERR_MOVED`; a frame the caller neither owns nor formerly owned: `ERR_PERM`, section 6.3); `dst != caller` (`ERR_ARG`); `dst` in `allowed_dst` (`ERR_DST`).
- **Size & queue bounds**: payload `<= max_bytes` (`ERR_SIZE`); queue not full, `moves + 2 <= 2^52 - 1`, and `next_ipc + map-len(xfers) < 2^52 - 1` (`send-seq-room-p`, reserving one sequence number per outstanding staged transfer; `ERR_LIMIT` beyond).
- **Receiver check**: `dst` is `RUNNING` and holds a valid durable `V` slot on the same channel object (`ERR_PERM`; this discloses to a sender with `S` whether a listed destination can receive, accepted since `allowed_dst` is already known).
- **Atomic commit**: tombstones the handle (records the sending instance and its last generation in the frame's `tombs` map), increments `moves + 1`, sets `owner = dst` and `state = queued`, and appends `(seq, fid, dst)` to the channel queue. The frame stays charged to the sender (section 9.3) until it is received.
- **Queued frames**: inaccessible while queued (`frame_read`, `ipc_send_move`, `ipc_release_frame`, `mem_unmap` fail `ERR_STATE` for `dst`, `ERR_MOVED` for the sender's old handle, and `ERR_PERM` for every other domain).
- **Receive (`ipc_recv`):**
  - Pops `dst`'s oldest entry, verifies `queued` + `owner == dst` (dropping stale entries), sets `state = owned`, issues `fid@moves`, and transfers the quota charge from sender to `dst`.
  - If `dst` is already at its quota, fails `ERR_LIMIT` unchanged (leaving the frame queued). Old sender handles fail `ERR_MOVED`; guessed successors fail `ERR_PERM`.

### 6.2 Staged Two-Phase Move

For hosts that move the backing memory externally (a `Transferable` buffer between Workers, or DMA):

1. **`ipc_reserve_move(slot, handle, dst)`:**
   - Runs every direct-move check (including `send-seq-room-p` sequence headroom), tombstones the handle, sets `state = staged`, records `{xfer, fid, src, src_gen, dst, dst_gen, chan, chan_epoch, slot, slot_epoch}`, and reserves one queue entry.
   - **Per-sender cap:** A sender holding its cap of pending reservations (half the queue bound, 32 of 64 across all channels; section 9.3) fails `ERR_LIMIT` unchanged so no single sender pins a shared queue; commit, abort, quarantine, or sender crash releases its share. Direct sends are not subject to this cap.
   - `owner` stays `src` while staged, every sender handle fails `ERR_MOVED`, and the call returns transfer id `x:fid@k` and emits `ipc_transfer`.
2. **External move:** the broker performs the external move only after reserve succeeded.
3. **`ipc_commit_detach(xfer)`:**
   - **Pre-ownership checks** (fail retryably with state unchanged and frame still `staged`): invalid principal (`ERR_PRINCIPAL`), caller other than the reserving instance or unknown/foreign id (`ERR_PERM` / `ERR_STATE`), or full effect queue (`ERR_LIMIT`).
   - **Re-validation:** recorded sender slot and ancestors pass rule 2 (including one-shot consumption matched via `slot_epoch`) and retain `SEND` (`ERR_RIGHTS` otherwise); `dst` is `RUNNING` with `gen == dst_gen` and a valid durable `V` slot; channel epoch matches.
   - **On pass**: if `next_ipc` is at the 52-bit ceiling (possible only on legacy overcommitted states), fails retryably with `ERR_LIMIT`; otherwise atomically sets `owner = dst`, `state = queued`, `moves + 1`, turns the reservation into `(seq, fid, dst)`, and returns `{outcome: "committed", seq}`.
   - **On failure**: moves the frame to kernel custody (`state = reclaimed`, payload cleared, reservation dropped, effect `ipc_quarantine`) without consuming an IPC sequence number (so ceiling states can still quarantine), and **succeeds** with `{outcome: "quarantined", error}` so there is never a second owner.
4. **`ipc_abort_move(xfer)`** (sender principal, only while `staged`): atomically deletes the transfer record, releases its reserved queue entry, and sets `state = owned` under fresh handle `fid@(k+1)` (`moves + 1`).
   - A successful or quarantining commit likewise retires the transfer id; replaying a retired id fails `ERR_STATE` with no change.
   - The broker MUST only abort when it has not started the external move (a broker obligation the kernel cannot observe).
5. **`ipc_release_frame(handle)` / `mem_unmap(handle)`**: current owner, state `owned`; `state = free`, payload cleared, handle tombstoned.
6. **Latch interaction**: commit and abort are not on the `framed_ro` allowlist, so latching freezes staged transfers (fail closed, never a second owner) until a reboot or a crash of the sender domain reclaims them.

### 6.3 Per-Transfer Handle Ids

A frame handle id is `fid@k`, where `k` is the frame's move count at issue. A handle is *current* iff the frame is `owned`, the caller owns it, and `k == moves`. Ownership is checked first, so the answers below never depend on state the caller is not entitled to see:

- **Owner**: any older id fails `ERR_MOVED`; an id with `k > moves` was never issued and fails `ERR_PERM`; a freed (or, for the kernel, reclaimed) frame fails `ERR_MOVED` for every id; a staged frame fails `ERR_MOVED` and a frame queued for the caller fails `ERR_STATE`.
- **Former owner:**
  - Each hand-off by a live instance to a different owner (direct send, commit, or non-self commit quarantine) records `(dom, instance_gen, last_frame_gen)` in the frame's `tombs` map (one entry per domain).
  - That same instance presenting an id with `k <= last_frame_gen` fails `ERR_MOVED` regardless of current frame state; any later `k` fails `ERR_PERM` so it learns nothing about later moves.
  - Crash reclaims write no tombstone, and a respawned successor (new generation) is a distinct instance whose predecessor's frames answer `ERR_PERM`.
- **Any other domain:**
  - Returns one uniform `ERR_PERM` (`frame handle ... is not held by caller`) for every id regardless of frame state, existence, or move count.
  - Enforced across `frame_read`, `mem_unmap`, `ipc_release_frame`, and `ipc_send_move` / `ipc_reserve_move` (after sender slot checks).
- **Eviction**: an evicted frame keeps no tombstone, so after eviction every id on it fails `ERR_PERM`, including for its last owner.
- Ids are never reused, so a frame returning to its first owner arrives under a new id and the old one keeps trapping.

### 6.4 Crash Interaction

When a domain begins crashing:

- Owned and incoming queued frames move to kernel custody (`reclaimed`, `owner = kernel`, no tombstone) with queue entries dropped and charges cleared.
- Outgoing frames still queued for a live receiver remain deliverable and stay charged to the crashing domain name until received.
- Staged transfers it sent are reclaimed; staged transfers addressed to it stay `staged` with a dead reservation, so commit fails (reclaim) and abort returns the frame to the sender.

---

<a id="7-canonical-capability-gated-vfs-os_vfs"></a>
## 7. Canonical Capability-Gated VFS (`os.vfs`)

### 7.1 Canonical Paths

- **Syntax**: Absolute `/` or `/seg(/seg)*`; relative `seg(/seg)*`. Each `seg` is 1..255 bytes of printable ASCII (`0x20..0x7e`), none `/` or `\`, and not `.` or `..`; total `<= 1024` bytes, `<= 32` segments. Validated in a single pass (`segs-ok-p`).
- **Rejection & containment:**
  - The canonicalizer **rejects** (never rewrites) `..`, `.`, `//`, trailing `/`, NUL, or control bytes. Containment is segment-exact: `p` is under `q` iff `q == "/"`, `p == q`, or `p` starts with `q + "/"`.
  - Manifest initialization (`init-files`) checks ancestor conflicts in one pass (Lean 4 T15 [`vfs_ancestor_conflict_order_independent`](os-formal.md#vfs-launcher--scheduler-rollback-invariants-t15-through-t18-kernelinvariantslean)).
  - Fused 12-guard `os-vfs-write` guarantees zero mutation on rejection (Lean 4 T16 [`vfs_write_no_mutation_on_reject_and_quota`](os-formal.md#vfs-launcher--scheduler-rollback-invariants-t15-through-t18-kernelinvariantslean)).

### 7.2 Mounts, Quotas & Root

- **Immutable prefixes** (manifest, for example `/etc`): writes under them fail `ERR_RO`. `initial_vfs` populates them at boot (revision `1`).
- **Root is list-only**: `/` can be listed, never read or written (`ERR_ARG`). Directories are implicit.
- **Shape**: a write fails `ERR_EXIST` if `path` is a proper prefix directory of an existing file or a proper ancestor of `path` is a file; `initial_vfs` is checked the same way.
- **Quotas**: `quota_file` (default 65,536 bytes), `quota_total` (default 1 MiB) and `max_files` (default 256) are checked on post-write values (`ERR_QUOTA`).
- `fs_list` of a missing directory is `ERR_ENOENT`; of a file is `ERR_ARG`.

### 7.3 Access Rules & CAS

All `fs_*` ops require a VFS slot whose prefix contains `path` (segment-exact): `fs_read` needs `R`, `fs_stat` needs `R` or `W`, `fs_list` needs `R`, and `fs_write` needs `W`.

- **CAS preconditions**: `fs_write(slot, path, data, boot, expected_rev, create)` succeeds only if `boot` equals the kernel boot id (`ERR_CAS`) and either `create` with the file absent and `expected_rev == 0`, or not `create` with the file present at `rev == expected_rev` (`ERR_EXIST`, `ERR_ENOENT`, `ERR_CAS`).
- **Commit effect**: sets `rev` to the next VFS-global revision (never repeated within a boot) and emits `{kind: "vfs_write", path, rev, size}`.

---

## 8. Domain Lifecycle

- **`domain_begin_crash dom`** *(operator, or `dom`'s supervisor via `domain_kill`)*:
  - `RUNNING` -> `QUIESCING`: `gen + 1` (exhausted: `FAILED`); section 6.4 frame handling; effect `crash_domain`.
  - `QUIESCING` or `RECOVERING` -> `FAILED`: a crash during recovery is terminal; effect `fail_domain`.
- **`domain_begin_recovery dom`** *(`init` only)*:
  - `QUIESCING` -> `RECOVERING` or `FAILED`: if `restarts >= restart_budget` (default 8), requires effect-queue room (`ERR_LIMIT` if full) and transitions to `FAILED` (`fail_domain`, `{outcome: "FAILED"}`). Otherwise hydrates with zero effect records and returns `{outcome: "RECOVERING"}` even under effect-queue pressure.
- **`domain_finish_respawn dom`** *(`init` only)*:
  - `RECOVERING` -> `RUNNING`: `restarts + 1`; returns the new `Principal`; effect `respawn_domain`.
- **`domain_fail dom`** *(`init` only)*:
  - any state except `FAILED` -> `FAILED`: effect `fail_domain`.

Lifecycle invariants:

- **Every transition to `FAILED`** (crash during recovery, budget exhausted, generation exhausted, `domain_fail` from any state) runs section 6.4 frame, transfer, and queue cleanup in the same transition. Rule 2 treats all slots owned by a `FAILED` domain as stale (and evictable), so its delegations die too.
- Protected domains `kernel` and `init` cannot be targeted (`ERR_PERM`). Lifecycle ops from any other caller fail `ERR_PERM`; from a wrong state `ERR_STATE`.
- The generation bump makes every slot owned by the old instance stale; descendants die by the ancestor rule.
- **Hydration** (inside `domain_begin_recovery`):
  - Re-mints the domain's manifest `default_caps` at the new generation, bound to each object's current epoch, skipping objects marked `op_revoked` and `(dom, index)` pairs in `op_revoked_slots`.
  - Object epochs and `framed_ro` are never reset; hydration is manifest-derived so it is allowed under `framed_ro`.
  - The successor principal is released only by `domain_finish_respawn`, so no request can run as the new instance while it is `RECOVERING`.

---

---

## 12. Sample Applications (`examples/alien_os/os_apps.aln`)

- **`app-cat [path]`**:
  - *Grants*: `root` `DirCap` `RWG`, `console`.
  - *Behavior & proofs*: attenuates `root` to read-only, reads `path` (default `etc/motd`), then proves a write through the RO handle fails `ERR_RIGHTS` and `../etc/motd` fails `ERR_PATH`.
- **`app-pipe [text]`**:
  - *Grants*: `main`: `tx` (dst = worker), `console`; `worker`: `rx`.
  - *Behavior & proofs*: allocates a frame, moves it to the worker, receives and reads it there, then proves `main` re-reading and re-sending the old handle fail `ERR_MOVED`.
- **`app-monitor [n]`**:
  - *Grants*: `clock` `RX`, `inspect`, `console`.
  - *Behavior & proofs*: prints domain state, generation and restarts, the clock before and after advancing `n` ticks, and a timer that is not due before and due after.

Apps import only `os` and `str`. The test suite checks the import list and compiles the module under `--caps none`.

---

---

## Building Capability-Isolated AlienOS Apps with AlienMVC (`mvc.os`)

Rather than hand-writing raw `OsProg` plumbing for stateful or graphical AlienOS applications, you can build them with **[Universal AlienMVC (`mvc.os`)](mvc.md#95-alienos-capability-isolated-domains-mvcos)** directly on top of `os` and `os.ref`:

- **Disjoint 2-domain isolation**:
  - `os-mvc-run-app` and `os-mvc-run-compositor` launch the untrusted `app` domain (`rights = 3` R|W on `/app`, zero `G`/`K` revoke rights, send-only `TxCap` to `compositor`) and the `compositor` domain (recv-only `RxCap`, zero VFS access) in **separate `os-run` calls**.
  - `(os-switch-role "compositor")` deterministically fails with `ERR_ARG`.
- **Capability-scoped AlienDB persistence**: `os-mvc-save-state` and `os-mvc-load-state` persist compact versioned AlienDB snapshots (`<= 65,536 B`) under `/app` via `FileCap` CAS, surfacing `ERR_CAS`, `ERR_PATH`, `ERR_RIGHTS`, and `ERR_QUOTA` fail-closed.
- **Zero-copy GUI frames & click round-trips**:
  - `defui-view` trees lower via [`mvc.display`](../lib/mvc/display.aln) into renderable `CompactDisplayFrame` payloads (`<= 48` commands, `<= 3,900 B`).
  - Frames move zero-copy via `os-send-move` (trapping re-read/re-send with `ERR_MOVED`), paint in `compositor` via [`browser.paint`](../lib/browser/paint.aln), and feed validated `(frame-seq, hit-idx)` clicks back into `app` via `os-mvc-step`.

See the **[AlienMVC User Guide](mvc.md)**, **[Alien App Builder Guide](app-builder.md)**, **[Universal AlienMVC Design](designs/web/alien-mvc-universal-design.md)**, and runnable **[Universal AlienPic on AlienOS](../examples/alienpic/mvc/alienos_app.aln)**.

---

## 15. Desktop Service Calls (`ui_*`, Profile Bit 128)

Applications running on the `T3` desktop profile call the composite desktop driver ([`lib/os/ui_svc.aln`](../lib/os/ui_svc.aln), profile `127 | 128 = 255`) through Tier 2 typed wrappers in [`lib/os/ui_sys.aln`](../lib/os/ui_sys.aln) (`OS-PROFILE-DESKTOP = 128`; [`lib/os/sys.aln`](../lib/os/sys.aln) and `os-profile-all = 127` stay unchanged). Stateful JSON transport over `os_k_boot` / `os_k_exec` / `os_k_read` (`ui_version = 1`) lives in [`lib/os/ui_service.aln`](../lib/os/ui_service.aln) without modifying [`lib/os/service.aln`](../lib/os/service.aln). Full protocol semantics and error precedence live in [AlienOS Desktop Shell Specification](designs/os/alien-os-desktop-shell-design.md) Sections 3.3-3.5 and Appendix C.

- **Surfaces & buffers:** `svc-ui-surface-create`, `svc-ui-buf-reserve` (`FRAME` or `AUDIO` transfer primitive), `svc-ui-commit` (`FMT-COMPACT` or reserved `FMT-PIXEL` with seqlock `DisplayCopySlot` publication), `svc-ui-surface-geometry`, `svc-ui-surface-reserve-rects`, `svc-ui-surface-derive` (fenced cross-domain derivation with recipient provenance merge), `svc-ui-surface-destroy`, `svc-ui-surface-revoke`, `svc-ui-configure-ack`, and `svc-ui-object-tile` (in-sink `dom=17` decode without exposing pixels).
- **Input & focus:** `svc-ui-input-recv` (cursor-retiring transient read over `ev_seq`, exempt from replay and reset-generation checks) and `svc-ui-focus-request` (gesture-gated Root 9).
- **Consent & Photo Picker:** `svc-ui-consent-request` (two-stage Root 12 admission with TCB disclosure fit check), `svc-ui-consent-poll` (non-destructive outcome read; `ERR_PERM` for foreign handles before global fence checks), `svc-ui-result-read` (full result read for minimal fallback records), `svc-ui-tile-export` (owner-only candidate export gated by AlienFS `A14` sink `16`), `svc-ui-consent-complete` (owner Root 13 completion arming the `P4` publication ticket), and `svc-ui-sys-confirm-request` (`os.init` only).
- **Media & speaker:** `svc-ui-media-place` (protected camera preview bound to requester window), `svc-ui-media-recv` (Root 14 + `AOSCP1` capture permit + DMA freeze + atomic `os-acc-hwm-recv` merge), `svc-ui-media-close` (power-off and indicator linger), and `svc-ui-audio-play` (48 kHz 16-bit PCM with per-source queue isolation and generation-fenced flush).
- **Inspector & confinement:** `svc-ui-inspect` (cursor-paginated `< 8 KiB` redacted metadata for `dom=11` only), `svc-ui-inspect-revoke` (TCB-confirmed single-target revocation request), `svc-ui-clock-now`, and `svc-ui-sched-yield`. Domains `11` (Inspector) and `17` (`ui-decode`) enforce permanent confinement; `T0..T2` profiles link `0 B` of desktop modules.

---

## Technical Internals & Service ABI Appendix

Low-level module layouts, `framed_ro` conformance rules, stateful kernel-service wire ABIs, and host adapter plumbing live in **[`docs/os-internals.md`](os-internals.md)**:

- **[Module Architecture & Common `os.sys` Conventions](os-internals.md#2-module-architecture)**
- **[`framed_ro`, Effects, Retention & Stateful `os.service` ABI](os-internals.md#9-framed_ro-effects-retention--conformance)**
- **[Drivers, Host Adapter, File Plan, Verification & Risks](os-internals.md#11-drivers-host-adapter--shell-integration)**
