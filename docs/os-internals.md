<a id="alienos-app-api-technical-internals--service-abi-os_sys--os_service"></a>
# AlienOS App API Technical Internals & Service ABI (`os.sys` / `os.service`)

> **Looking for the developer App API (`os`), Linear IPC, VFS, Sample Apps, and AlienMVC guide?** Start with the **[AlienOS App API Guide](os.md)** (plus **[Desktop Guide](os-desktop.md)** and **[Wireless Guide](os-wireless.md)**).

This technical appendix holds the low-level module layout, `os.sys` ABI conventions, `framed_ro` retention rules, stateful `os.service` binary ABI, host adapter/driver plumbing, file plan, and open risks extracted verbatim from [`docs/os.md`](os.md).

---

## 2. Module Architecture

- **[`lib/os/sys.aln`](../lib/os/sys.aln)** *(Tier 2, caps `none`)*:
  - Rights, error codes, 52-bit counters, `Principal`, `OsDriver`, typed wrappers for the 15 syscalls and service calls, and `os-trap` immutability enforcement on failed traps.
  - Zero-cons `os-vec-push` backed by builtin `vec-push` (single allocation and block copy).
- **[`lib/os.aln`](../lib/os.aln)** *(Tier 1, caps `none`)*:
  - Handles, `AppCtx`, `OsProg` programs, request constructors, sequencing macros, and role-intersecting launchers (`os-launch` / `os-launch-for`).
  - Scheduler `os-run` with O(1)-amortized effect and console accumulation.
- **[`lib/os/vfs.aln`](../lib/os/vfs.aln)** *(driver, caps `none`)*:
  - Single-pass strict canonicalizer (`segs-ok-p`), segment-exact scopes, immutable prefixes, order-independent manifest loader (`init-files`), fused 12-guard CAS writes, quotas, and list-only root.
  - Single-pass segment scanning, ancestor-skip bounds, and affine map builds run [`bench/alien_os/vfs.aln`](../bench/alien_os/vfs.aln) (50 manifest boots + 1,500 CAS rewrites, digests `38400 2269`) in **1.138 ms** native `-O2` and **23.573 ms** on Node WASI.
- **[`lib/os/ref.aln`](../lib/os/ref.aln), [`lib/os/ref_index.aln`](../lib/os/ref_index.aln), [`lib/os/ref_ipc.aln`](../lib/os/ref_ipc.aln), [`lib/os/ref_life.aln`](../lib/os/ref_life.aln)** *(driver, caps `none`)*:
  - Reference microkernel: manifest boot, principals, slots, unified capability index (`ci/slot-valid-p`), one-shot caps, shifted 64-entry audit ring (`ref-audit` via `vec-tail`/`vec-push`), and first-byte op-family trap dispatch.
  - Affine vector IPC queues with single-pass sorted `evq-merge`, direct and staged IPC with sequence reservation and ceiling quarantine, frame tombstones, per-domain frame quota, per-sender reservation cap, effect-free recovery hydration, `framed_ro`, effects, and launcher.
  - The 100-cycle crash, reclaim, and rehydration simulator in [`bench/alien_os/results/results.json`](../bench/alien_os/results/results.json) runs in **0.724 ms** native and **7.416 ms** on Wasm32.
- **[`lib/os/service.aln`](../lib/os/service.aln)** *(service, caps `none`)*: Pure stateful dispatcher behind `os_k_boot` / `os_k_exec` / `os_k_read`, paginated snapshots.
- **[`lib/os/host.aln`](../lib/os/host.aln)** *(adapter, caps `!fs-ro !fs !try`)*: Loads a scoped host directory into the reference kernel, runs an app, commits its VFS writes back.
- **[`examples/alien_os/os_app_driver.aln`](../examples/alien_os/os_app_driver.aln)** *(driver, caps `none`)*: Trap binding for the AlienOS Layer-1 demo kernel (`os_kernel.aln`) and its launcher.
- **[`examples/alien_os/os_apps.aln`](../examples/alien_os/os_apps.aln)** *(apps, caps `none`)*: `app-cat`, `app-pipe`, `app-monitor`, importing only `os` and `str`.

Dependencies (acyclic): `os.sys <- os <- apps`; `os.sys <- os.vfs <- os.ref <- os.ref_ipc <- os.ref_life`; `os.ref* <- os.service`; `os.ref* + os <- os.host`; `os_kernel + os.sys + os <- os_app_driver`.

The reference kernel keeps a private [capability index](../lib/os/ref_index.aln) on live state:

- Derive quota checks, durable receive lookups, and selection of the oldest invalid unreserved slot no longer sort or scan the capability table, and `ref-slot-valid-p` delegates directly to `ci/slot-valid-p` so validity scans avoid allocating error strings.
- Revocation visits the affected slots and their descendants, and changing eviction eligibility can walk the ordered queue (at most 512 slots).
- The index is excluded from service replies and diagnostic snapshots (which are not kernel checkpoints); a state without a matching index falls back to plain table checks.
- Indexed vs unindexed differential verification passes with 0 diffs across 106,237 transitions, using a plain-scan reference implementation of the section 6.3 and 9.3 frame rules plus a lockstep probe of every rule.

---

<a id="3-common-conventions-os_sys"></a>
## 3. Common Conventions (`os.sys`)

### 3.1 Rights

`R=1` read, `W=2` write, `X=4` advance or arm, `S=8` IPC send, `V=16` IPC receive, `G=32` grant (derive), `K=64` revoke, `I=128` IRQ. Matches the demo kernel. A mask outside `0..255` is `ERR_ARG`.

### 3.2 Error Codes

Every failure string is `CODE: detail` with one registry code. `(os-err-code s)` returns the code. Drivers MUST map native messages onto the registry and MUST NOT emit other codes.

- **`ERR_ARG`:** Malformed argument (type, range, length bound, empty name).
- **`ERR_PATH`:** Path rejected by the canonicalizer, or outside the slot prefix.
- **`ERR_RIGHTS`:** Slot is valid but lacks a required right, or `revoke-obj` through a narrowed prefix.
- **`ERR_REVOKED`:** The slot or an ancestor was revoked, evicted, or (one-shot) consumed.
- **`ERR_STALE`:** The slot or an ancestor no longer matches an object epoch, owner generation or boot id.
- **`ERR_PRINCIPAL`:** Caller principal does not name a live domain instance (`boot_id`, `dom`, `gen`).
- **`ERR_STATE`:** Operation invalid in the current lifecycle, frame or transfer state.
- **`ERR_MOVED`:** Frame handle used after move, release, unmap, abort or reclamation (told only to the frame's owner or a tombstoned former owner, section 6.3).
- **`ERR_PERM`:** Not the owner, not the required principal, a handle not issued by the scheduler, or a frame handle the caller does not hold.
- **`ERR_ENOENT` / `ERR_EXIST`:** Missing file, directory, or DNS name; file exists on create, or file/directory conflict.
- **`ERR_CAS`:** `(boot_id, expected_rev)` precondition failed.
- **`ERR_QUOTA`:** Per-file, total byte, or file-count quota exceeded.
- **`ERR_RO`:** Immutable prefix or the `framed_ro` latch forbids the operation.
- **`ERR_ONESHOT`:** One-shot slot used for delegation, a non-consuming op, or outside its argument.
- **`ERR_DST` / `ERR_SIZE`:** IPC destination not in `allowed_dst`, or payload over `max_bytes` (direct and staged).
- **`ERR_LIMIT`:** Bounded table, effect queue, step budget, per-domain frame quota, per-sender reservation cap, or 52-bit counter exhausted.
- **`ERR_NOSYS`:** Op not implemented by this driver profile (section 9.4).
- **`ERR_KIND`:** Handle kind does not fit the request.
- **`ERR_CORRUPT`:** On-media checksum, AEAD tag, wire framing, policy floor, or manifest integrity check failed.
- **`ERR_SIG`:** A required signature is missing, below threshold, of a disabled role, or a trusted key's signature fails ([boot, packages & keystore design](designs/os/alien-os-boot-pkg-keystore-design.md)).
- **`ERR_ROLLBACK`:** A floor, epoch or freshness record would move backwards, or a same-generation fork or an unauthorized successor was presented.
- **`ERR_DEV_FAULT`:** Device-reported failure, bus or IOMMU fault, or quarantine ([HW-HAL design](designs/os/alien-os-hw-hal-design.md) Section 4.2).
- **`ERR_DEV_TIMEOUT`:** A bounded device wait expired (HW-HAL design Section 4.2).
- **`ERR_NET_RESET`:** A network transport, TLS handshake, or interface reset or refused the connection ([AlienNet](designs/os/alien-os-networking-design.md) Section 11).
- **`ERR_NET_TIMEOUT`:** A network resolution, connect, handshake, read, write, or persist deadline expired.
- **`ERR_NET_PROTO`:** A network peer or resolver violated a protocol or framing rule.

### 3.3 Exact 52-bit Counters & Length Bounds

Ids, epochs, generations, revisions, ticks, sequence numbers, boot ids and request ids are integers in `0 .. 2^52 - 1` (exact in JSON and JavaScript):

- **Overflow behavior**: `(os-ctr-next n)` returns `n + 1` or `-1` at the limit; callers fail closed with `ERR_LIMIT` and leave state unchanged, except object epochs (which retire the object permanently) and domain generations (which move the domain to `FAILED`).
- **String bounds (`ERR_ARG` beyond)**: domain, object, role and label names `<= 64` bytes of `[A-Za-z0-9._-]`; paths `<= 1024`; frame payloads `<= 4096`; audit lines `<= 256` (truncated).

### 3.4 Principals

`(struct Principal (boot-id i64) (dom str) (gen i64))`. Every trap verifies the principal before reading any other argument; `kernel` and `init` are the **operator** principals:

- **Liveness**: a principal is *live* iff `boot-id` equals the kernel boot id, `dom` exists and `gen` equals its current generation; otherwise `ERR_PRINCIPAL`.
- **State check**: a live principal whose domain is not `RUNNING` gets `ERR_STATE` except for the lifecycle ops that name it as target.

### 3.5 Driver Interface

```lisp
(struct OsDriver
  (name str) (profile i64)
  (trap (fn (any Principal str (vec any)) (vec any)))   ; (kst p op args) -> #(kst' ok payload)
  (drain (fn (any) (vec any))))                          ; (kst) -> #(kst' effects)
```

- **`trap` contract**: pure and deterministic; arguments are positional (wrong count or type is `ERR_ARG`; unknown op is `ERR_NOSYS`).
  - On failure (`ok = nil`) it MUST return the input `kst` unchanged, with no exception (drivers whose native kernel logs denials discard that state).
  - An operation whose *outcome* is an unexpected state change (a quarantined staged commit, section 6.2; a recovery ending in `FAILED`, section 8) is reported as success with a structured outcome map.
- **`drain`**: returns and clears the pending effect records (section 9.2).
- **`os-trap`**: validates the result shape and enforces input `kst` immutability on failed driver traps; a malformed driver result becomes `ERR_STATE` with the original input state unchanged.

---

---

## 9. `framed_ro`, Effects, Retention & Conformance

### 9.1 `framed_ro`

`latch_ro` (operator only) or manifest `framed_ro: true` (or boot flag bit 0) sets the latch; there is no unlatch.

- **Monotonic across reboots**: once any boot of a service instance has latched, every later `reboot` boots latched as well (section 10.2), so a reboot can never clear it.
- **Admitted ops while set**: `clock_ns`, `cap_inspect`, `ipc_wait`, `fs_read`/`fs_list`/`fs_stat` (durable slots only), `frame_read`, `dom_info`, `snapshot`, `domain_begin_crash`, `domain_begin_recovery`, `domain_finish_respawn`, `domain_fail`, and `latch_ro` (no-op).
- **Denied ops**: every other op fails `ERR_RO` before any change, including `yield` (time is frozen).

### 9.2 Effects

Committed mutating ops append effect records `{id, kind, ...}` to a bounded kernel queue (`<= 64`); an op that would overflow it fails `ERR_LIMIT` before committing.

- **Kinds & IDs**: `vfs_write`, `crash_domain`, `fail_domain`, `respawn_domain`, `ipc_transfer`, `ipc_quarantine`, `latch_ro`, `reboot`. Ids are `boot_id.seq` (52-bit `seq`; exceeding the limit fails `ERR_LIMIT`), stable across retries.
- **Delivery**: the scheduler drains after every trap into `RunOut.effects` (bounded to 1,024; overflow ends the run with `ERR_LIMIT`); the service stores a response's effects with it. Hosts deduplicate by id, so retried reads are safe. Effects are data, never callbacks.

### 9.3 Bounded Retention

Reference kernel bounds (configurable lower via `limits` keys `caps`, `frames`, `queue`):

- Domains `<= 64`, objects `<= 64`, cap slots `<= 512`, frames `<= 256` (freed/reclaimed evicted oldest first).
- Channel queue `<= 64`, effects `<= 64`, audit `<= 64` lines, service responses `<= 64`.

Per-principal shares of the shared tables, so no single domain can deny service to the others:

- **Cap slots:** `cap_derive` fails `ERR_LIMIT` when the target domain already holds 128 valid slots (section 5.3).
- **Live frames:**
  - A domain is charged for every frame it owns (`owned` or `staged`) plus every frame it sent that is still `queued` (tombstone holds previous generation). `ipc_recv` moves the charge from sender to receiver; freed and reclaimed frames are uncharged.
  - Default quota is `limits.dom_frames` (capped at `limits.frames`), else half of `limits.frames` rounded up (128 of 256).
  - `mem_alloc_pages` and `dma_alloc_pinned` fail `ERR_LIMIT` (`<dom> holds <n> of its <q> frames`) when exceeding quota, and `ipc_recv` fails unchanged when the receiver is already at quota.
  - Sends, commits, and aborts keep the sender's charge, so staging, parking frames in queues, or receiving cannot bypass the quota. Checking is O(1) while the table or held-frame index fits the quota, else counts indexed held frames (or scans unindexed states).
- **Pending reservations:** `ipc_reserve_move` fails `ERR_LIMIT` when the sender holds `limits.dom_xfers` pending reservations (capped at `limits.queue`), else half of `limits.queue` rounded up (32 of 64).

### 9.4 Conformance Profiles

`OsDriver.profile` bits: `1` core Tier 1, `2` generations, prefixes and one-shot caps, `4` lifecycle state machine, `8` staged IPC, `16` CAS VFS with mounts and quotas, `32` `framed_ro`, `64` effects. `os.ref` and the host adapter implement `127`. The demo driver implements `1` (section 11.2).

---

<a id="10-stateful-kernel-service-abi-os_service"></a>
## 10. Stateful Kernel-Service ABI (`os.service`)

### 10.1 Pure Dispatcher

```lisp
(os-service-boot boot-id flags manifest)   -> #(svc response-json)    ; manifest: parsed map or nil
(os-service-exec svc endpoint req-json)    -> #(svc status)           ; status >= 0 committed req_id; < 0 pre-commit
(os-service-read svc req-id endpoint)      -> #(status response-json) ; read-only
```

- `svc` holds the kernel state, boot inputs, sticky latch bit, `last_req_id` (initially `-1`), and a ring of the last 64 responses, each recorded with its submitting endpoint and a trusted `ok` boolean (checked via shared `endpoint-response` on lifecycle refreshes instead of substring-scanning JSON).
- A failed boot (invalid `boot_id` or manifest) returns an **unbooted** `svc`, so `exec` answers `-5` and a corrected boot is accepted.
- Live multi-domain binaries built on this service must never export the stateless `os_step_json`; [`examples/alien_os/os_wasm.aln`](../examples/alien_os/os_wasm.aln) keeps `os_boot_json` / `os_step_json` for the existing single-user demo only.
- `endpoint` is an opaque id supplied only by the trusted broker (never parsed from the request): exec records it with the response, and read answers `-2` unless the reading endpoint matches.
- `(os-service-run svc reqs)` is the pure reference compartment: a tail-recursive loop over `#(endpoint request-json)` pairs, used by tests.

### 10.2 Normative ABI

- **Return-code ranges**: every response is at least 16 bytes, so the resize convention `-1 - len` is always `<= -17`; status codes use `-1 .. -16`.
- **`os_k_boot(boot_id, flags, man_ptr, man_len, out_ptr, out_cap) -> i64`**:
  - `boot_id` (`1 .. 2^52 - 1`) comes from the broker's persisted monotonic counter, so every boot and reboot uses a strictly larger id; `man_len == 0` selects the default topology.
  - Response `{ok, boot_id, principals: {dom: {boot_id, dom, gen}}, effects}`; returns length or `-1 - len` when `out_cap` is too small.
  - Re-calling with byte-identical inputs before any accepted request returns the stored response (resize retry); any other call after boot returns `-6` (already booted). Restarting uses the `reboot` op.
- **Broker obligations** (normative, modelled by `os-broker-*` in `os.service` and tested):
  - Authenticates each client endpoint (for example one Worker port per domain) and binds it to one principal, replacing any client-supplied principal.
  - Allocates `req_id` from one global monotonic counter (never accepting a client-supplied id), forwards response reads only to the endpoint recorded for that `req_id`, and refreshes principals only from boot, reboot, or `domain_finish_respawn` responses.
- **`os_k_exec(req_ptr, req_len) -> i64`**:
  - Request `{req_id, principal: {boot_id, dom, gen}, op, args}` parsed with `json/parse-unique` (duplicate keys rejected); `args` is a positional JSON array; `req_len <= 512 KiB`.
  - `req_id` is in `0 .. 2^52 - 1` strictly greater than `last_req_id`; an id equal to `last_req_id` with identical bytes answers with that id without re-executing (at-most-once).
  - Pre-commit statuses (no change, nothing stored): `-1` malformed, `-2` non-monotonic `req_id`, `-3` too large, `-4` same id with different bytes, `-5` not booted.
  - Otherwise **committed**: sets `last_req_id = req_id`, runs the op, stores its response (`ok`, `output` or `error`, `effects`) even on op failure (post-commit errors leave kernel state unchanged, section 3.5), and returns `req_id`.
- **`os_k_read(req_id, out_ptr, out_cap) -> i64`**:
  - Copies the stored response with the resize convention; read-only and idempotent; `-2` for an unknown, evicted, or foreign id.
  - The live compartment binds the endpoint per message channel and passes it to `os-service-read`, so the message ABI carries no endpoint argument.
- **`reboot`** (`args [new_boot_id]`, operator; broker overwrites `new_boot_id` with its next counter value, just like `req_id`):
  - Handled at the service boundary before the kernel's latch gate (allowed while latched); requires `new_boot_id > boot_id` or `ERR_ARG`.
  - Replaces the kernel with a fresh boot of the stored manifest and flags (latched if the sticky latch bit is set), keeps `last_req_id` monotonic across reboots, emits `reboot`, and returns new principals; all old principals, slots, and CAS tokens then fail (`ERR_PRINCIPAL`, `ERR_STALE`, `ERR_CAS`).
- **`snapshot`** (`args [slot, table, after]`):
  - Needs a valid `R` slot on a `sysinfo` object (granted to operators by the default manifest), giving global *metadata* visibility; only `caps` is filtered for non-operators.
  - Tables & schemas: `domains {name, state, gen, restarts, sup}`, `objects {id, kind, name, epoch, active}`, `caps {id, obj, owner, rights, prefix, flags, valid}` (own slots for non-operators), `frames {id, owner, state, moves, size}`, `vfs {path, rev, size}`, `audit {seq, line}`.
  - Rows never include file contents, frame payloads, or labels.
  - Pagination: rows in canonical bytewise `map-keys` order after cursor `after` (`""` for start), using cursor-first lazy projection (`page` / `page-table`) bounded to `< 8 KiB` JSON envelopes, returning `{rows, next}` (`null` at end). Printable-ASCII paths keep every row `< 2.5 KiB` so every page makes progress.

### 10.3 Kernel Compartment (State Ownership) & Deliverable Scope

Alien has no mutable globals, so authoritative state is owned by a compartment that calls the pure dispatcher and keeps `svc` private.

- **Current normative surface (implemented and tested):**
  - (a) the pure triple `os-service-boot` / `os-service-exec` / `os-service-read`;
  - (b) the exact request and response JSON, status codes, replay and reboot rules of section 10.2;
  - (c) the pure reference compartment `os-service-run`;
  - (d) the pure broker model `os-broker-*` enforcing the broker obligations.
- **Follow-up (non-normative here):**
  - The pointer/length signatures of section 10.2 define the compartment *message* ABI for a live compartment.
  - Natively this is a service process whose tail-recursive loop carries `svc`; in `wasm32-web` it is either a dedicated kernel Worker forwarding `os_k_*` messages, or direct `os_k_*` Wasm exports once a runtime-owned persistent cell exists.
  - No `!ffi` wrapper currently exports `os_k_*` directly.

### 10.4 Boot Manifest

```json
{"domains": [{"name": "kernel", "sup": "", "role": "microkernel"}, ...],
 "objects": [{"id": "o1", "kind": "vfs", "name": "root", "owner": "ramfs"},
             {"id": "o2", "kind": "ipc-chan", "name": "bus", "owner": "nic", "allowed_dst": [], "max_bytes": 4096}, ...],
 "default_caps": [{"obj": "o1", "owner": "shell", "rights": 99, "prefix": "/"}, ...],
 "immutable_prefixes": ["/etc"], "initial_vfs": {"/etc/motd": "..."}, "framed_ro": false,
 "quota_file": 65536, "quota_total": 1048576, "max_files": 256, "restart_budget": 8}
```

The manifest is parsed with `json/parse-unique` (duplicate keys rejected), and nothing is published unless every check passes (`ERR_ARG` fails the boot):

- **Structure & names**: rejects unknown keys, duplicate names, dangling references, supervision cycles, missing `kernel`/`init`, non-root `kernel`, non-canonical paths, out-of-bounds strings (section 3.3) or tables (section 9.3), and unknown object kinds (`vfs`, `ipc-chan`, `uart`, `irq`, `sysinfo`, `dma`, `clock`).
- **Quotas & initial VFS**: validates ranges (`quota_file 0..65536`, `quota_total 0..4194304`, `max_files 0..256`, `restart_budget 0..1000000`, `max_bytes 1..4096`) and ensures `initial_vfs` respects per-file, total, and file-count quotas plus the shape rule (section 7.2).
- **Default topology**: omitting the manifest selects the demo's seven domains and objects `o1..o4`, plus `o5` (`sysinfo`) and `o6` (`dma`), with default caps mirroring the demo kernel plus `sysinfo R` for `kernel`, `init` and `shell` and `dma W` for `nic`. The SDK contains no application-specific names.

---

## 11. Drivers, Host Adapter & Shell Integration

### 11.1 Reference Driver

`(os-ref-driver)` wraps `os.ref`. `(os-ref-launch kst grants)` derives fresh attenuated slots for each role from operator-held or named parent slots, records them as the role's bag, and returns `#(kst' launch)`.

### 11.2 AlienOS Layer-1 Demo Driver

[`examples/alien_os/os_app_driver.aln`](../examples/alien_os/os_app_driver.aln) maps traps onto `os_kernel` transitions only (no table writes), after its own checks:

- **Principal**: boot id is the constant `1`; `gen` is the domain's restart count; checked on every trap.
- **Slot checks**: reads the slot, requires `owner == principal.dom`, then calls `os-cap-check` with the needed rights (`G` for derive, `K` for `revoke-obj`, owner for `revoke-slot`) before invoking `os-cap-derive`, `os-cap-revoke-*`, `os-fs-*`. A forged `c1` from `sandbox` fails `ERR_PERM`.
- **Prefixes**: the demo RamFS is one object (`o1`); every demo slot has prefix `/` and `os-subdir` returns `ERR_NOSYS`.
- **CAS**: revisions are content-derived (`1 + FNV-1a-32(content)`), detecting any content change from when the token was taken, though not an intervening write restoring identical content (ABA on content), which this limited profile accepts. `boot` is `1`.
- **IPC**:
  - `ipc_send_move` calls `os-ipc-send-move`. Because the demo lacks a `queued` state and has a fixed snapshot schema, driver state wraps the kernel snapshot as `{kernel, ipc_start, run_doms, seen}` (`ipc_start` = launch IPC seq, `run_doms` = domains in this run).
  - `ipc_recv` and `ipc_wait` consider only IPC log entries with `seq >= ipc_start` from a run domain to the caller whose frame the caller still owns, skipping `seen` handles (frames moved before the run never surface). Handles are `fid@moves` from the demo frame table.
- **Unsupported (`ERR_NOSYS`)**:
  - Staged IPC, one-shot derive, derive with a non-`/` prefix, `mem_unmap`, `ipc_release_frame`, `dma_alloc_pinned`, `irq_*`, `domain_spawn`, `latch_ro`, and lifecycle service calls except `domain_kill` (mapped to `os-crash-domain`, which restarts immediately).
  - `dom_info` is served from the demo domain table for an API-level `InspectCap`.
- **Launch & limits**:
  - Demo-driver launches run `main` in `shell` with loader-derived slots (`root` from `c1`, `tx` from `c7`), while `app-pipe`'s worker runs in `ramfs` on its `V` slot `c4`. `aod-launch-rows` returns `nil` on empty role lists, and `os_app_driver.aln` + `os_apps.aln` are exercised directly by `examples/alien_os/test_os_apps.aln` (`os_shell.aln` runs compact built-in capability-checked equivalents directly over `os_kernel` + `os.vfs` to keep `alien_os.wasm` lean).
  - Multi-page `mem_alloc_pages` checks every `os-frame-alloc` call so crossing the 9-digit snapshot ID ceiling (`< 10^9`) rolls back atomically; `map-err` passes canonical Tier 2 error codes verbatim.
  - `os_kernel.aln` enforces 9-digit snapshot ID ceilings on caps, frames, and crashes, `0..255` rights masks, 1..64 B labels, 4,096 B payloads, UTF-8-safe 256 B audit truncation (`utf8-safe-cut`), and `os.vfs`-backed RamFS paths and quotas (64 KiB file, 256 files, 512 KiB total).
  - The registry keeps every other slot unreachable from the app, and every state stays a valid `os_wasm.aln` snapshot.
  - Disclosed limits: the demo IPC log keeps 20 entries (at most the last 20 moves are receivable), and demo frames allocate without eviction up to the 9-digit snapshot ID ceiling.

### 11.3 Host Adapter

`(os-host-run root spec args rights)` (`!fs-ro !fs !try`):

1. **Scoped load into `/host`**:
   - Resolves `root` canonically and loads up to 192 accepted regular files (each `<= 64 KiB`, total `<= 4 MiB`), mounted at `/host` in a fresh reference kernel (leaving 64 creatable entries under `max_files = 256`).
   - Skips hidden entries (names starting with `.`, as `fs_safe/walk-files-safe` does), symlinks, special files, and non-printable-ASCII names (reported, never loaded, preventing macOS Unicode normalization aliases), and fails closed on unreadable directories (`search-without-read-p`) and `lstat` errors (`dir-entry-err`).
   - Re-validates every relative path with the canonicalizer and fails closed if two paths collide under ASCII case folding.
2. **Run**: executes the app with the scheduler (`launch-rows` binds only roles declared in `AppSpec.roles`); `root` is a `DirCap` on `/host` with rights `rights` (for example `R` or `RWG`), plus `console`.
   - **Fault boundary**: the run happens inside `xa-try` (`run-guarded`), so a runtime error raised by app code returns `#(1 "" report "ERR_STATE: app faulted: <first 200 bytes>")` instead of aborting the host, and like any nonzero exit commits nothing. A malformed or forged program also ends with exit `1` (section 4.1).
3. **All-or-nothing per-file commit (exit code `0` only; nonzero commits nothing)**:
   - Commits the final content of every path named by a `vfs_write` effect (`root/a/b` for `/host/a/b`; effects outside `/host` cannot occur and are ignored).
   - Refuses per path (`ERR_PATH`): hidden or empty segments (`has-hidden-segment-p`, `path-entry-err`), symlink or non-directory parents, case-fold aliases of existing entries, non-regular targets, and existing host files that were not loaded.
   - Re-resolves targets with `fs_safe` (rejecting paths outside `root` or case-fold collisions), creates missing parent directories under `root` after the same check, and writes with `sh` `write-atomic`; returns per-path success or error.
4. **Concurrency**: commit is advisory against concurrent host writers (the same TOCTOU disclosure as `fs_safe`).

Unreadable files are skipped and reported, never fatal. Returns `#(exit-code console-text commit-report msg)`.

### 11.4 Shell, Wasm and Web

- `examples/alien_os/os_shell.aln` adds `apps` and `run <app> [args]`, executing compact built-in capability-checked `app-cat`, `app-pipe`, and `app-monitor` apps directly over `os_kernel` + `os.vfs` with loader-derived capabilities (while `os_apps.aln` + `os_app_driver.aln` remain the full Tier 1 App SDK conformance driver tested in `test_os_apps.aln`).
  - Also adds `(os-exec-cmd-fx st line) -> #(st output effects)`, returning structured effects for every command (`crash` -> `crash_domain`, `write` -> `vfs_write`, `reset` -> `reboot`, `run` forwards app effects). `os-exec-cmd` is unchanged.
- `os_wasm.aln` keeps its JSON snapshot ABI (`run` executes inside `os_step_json`), rejects null output pointers with nonzero capacity (`-1`), preserves zero-capacity (`out-cap == 0`) size probes, and maintains 0-import determinism.
- The browser demo includes an "SDK Apps" scenario button, and `test_os_wasm.aln` runs all three apps inside compiled Wasm. `tests/os/os_wasm_live_test.aln` runs 60 stateful iterations (up to 80 if needed) with reset-survival verification above the `>= 60,000` forced-GC stress floor.

---

---

## 13. File Plan & Verification

- **`lib/os/sys.aln`, `lib/os.aln`, `lib/os/vfs.aln`:** ~250, ~700, ~250
- **`lib/os/ref.aln`, `os/ref_index.aln`, `os/ref_ipc.aln`, `os/ref_life.aln`:** ~700, ~350, ~500, ~500
- **`lib/os/service.aln`, `lib/os/host.aln`:** ~450, ~250
- **`examples/alien_os/os_app_driver.aln`, `os_apps.aln`:** ~450, ~200
- **`tests/os/os_app_api_test.aln`:** ~700

Verification gates:

- **`tests/os/os_app_api_test.aln`**: reference driver, scheduler registry and forgery rejection, service ABI (pre/post-commit and reboot replay), host adapter over a scoped temp dir, and the demo driver via a child run of `examples/alien_os/test_os_apps.aln`.
  - Covers positive/negative cases for derive widening (rights and prefix), one-shot delegation/consumption, traversal, RO denial, CAS, quotas, immutable prefixes, direct and staged use-after-move, slot/object/generation revocation, lifecycle, `framed_ro`, snapshot auth, 52-bit limits, and `--caps none`.
  - Section 1.4 regressions (each fails on a kernel without the rule):
    - `test-sdk-borrowed-k-strip`, `test-sdk-borrowed-k-oneshot-strip`, `test-sdk-oneshot-stat-rights`, `test-sdk-malformed-programs` and `test-host-fault-boundary` for the SDK and host rules.
    - `test-frame-quota-hog` (`sandbox` fills 128 frames while `shell` and `ramfs` continue), `test-frame-quota-accounting` (staged, in-flight, received, DMA, refused receive, overrides), and `test-frame-quota-inflight` (queue parking, full receiver, crash interplay).
    - `test-sdk-frame-hog`: a grantless Tier 1 app in `sandbox` stops at `128 ERR_LIMIT`.
    - `test-foreign-frame-nondisclosure`: uniform `ERR_PERM` for strangers and successor instances across every generation and frame state, `ERR_MOVED` for former owner instances only up to the last generation they held.
    - `test-reservation-cap`: the 33rd pending reservation fails while other senders still reserve.
- **`tests/os/os_ref_index_diff.aln`**: 0 diffs between the indexed kernel and the scan-based reference of section 6.3 and 9.3 rules, plus a scripted lockstep probe of every rule on indexed and unindexed states.
- **Additional suites & lints**:
  - Runtime & Wasm: `test_os_native.aln`, `test_os_fuzz.aln`, `test_os_wasm.aln`, `tests/os/os_wasm_live_test.aln` (60-iteration GC-pressure stress).
  - Formal & hygiene: `tests/run_os_formal_test.aln` (38/38 headline invariants, `0 sorry`, 344 source anchors for T19..T38; see [`docs/os-formal.md`](os-formal.md)), `alien-fmt --check`, `alien-test --only 0`, `sync-doc-links.aln --check`, and `node --check`.

---

## 14. Risks & Open Work

- **Forged handles:** Scheduler registry rejects unissued handles; driver re-checks owner and validity. Tested.
- **Demo kernel lacks generations per slot, prefixes, CAS and staged IPC:** Profile `1` with `ERR_NOSYS`; full semantics on `os.ref` and the host adapter.
- **Live stateful Wasm:** Kernel compartment (section 10.3); runtime cell is follow-up work.
- **Host commit races:** Advisory, re-resolved per file, documented like `fs_safe`.
- **Snapshot growth:** Bounded retention and `< 8 KiB` cursor pages.
- **Frame-table exhaustion:**
  - Per-domain live-frame quota covers owned, staged, and in-flight frames with quota-checked `ipc_recv` (half the table, section 9.3).
  - Colluding domains or a spawning `supervisor` can still combine shares (operator crashes reclaim hogs), and a receiver that never drains keeps in-flight frames charged to its senders.
- **Channel queue monopolization:** Per-sender reservation cap (half the queue bound, section 6.2). Direct sends to a receiver that never drains can still fill a shared channel; the receiver controls that by draining, and per-destination shares or reservation deadlines are open work.
- **Cap-table quota is per target, not per grantor:** One `G` holder can fill the 512-slot table with valid slots across several targets, so hydration fails `ERR_LIMIT` (retryable) until an operator revokes the grantor's root or crashes it. Open work.
- **Foreign frame probing:** Owner-first handle checks with tombstones: strangers get one uniform `ERR_PERM` (section 6.3).
- **Snapshot metadata visibility:** Any `R` holder on `sysinfo` sees all VFS paths, frame owners and move counts, and audit lines (section 10.2); intended for operators and granted only to `kernel`, `init` and `shell` by default.

---
