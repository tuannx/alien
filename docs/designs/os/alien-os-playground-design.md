# AlienOS Playground: Rebuilding AlienPic Full-Stack Playground on Top of AlienOS

- **Status**: v2.3 (Implemented & verified 15/15 E2E against [`docs/os.md`](../../os.md) v4.2, `lib/os*.aln`, and `examples/alien_os/os_wasm_live.aln`)
- **Target Live URL**: `https://alienlang.github.io/alien/playground/` (zero-server static GitHub Pages; root `index.html` and `/alienpic/` untouched)
- **Builds On**: [`docs/designs/os/alien-os-design.md`](alien-os-design.md) & `docs/os.md` (AlienOS App SDK); [`docs/designs/touch/alienpic-playground-design.md`](../touch/alienpic-playground-design.md) (Playground v2 4-tab IDE, AlienDB, AlienDW, Alien-ML, AlienAI Mini-GPT)
- **Core Repo Impact**: zero edits to `src/`, `lib/`, `examples/alien_os/`; boots the 10-domain suite via a pure Section 10.4 declarative JSON manifest (`buildPlaygroundOsManifest`). Wave R0 caps (`<= 2,000` LOC/file, `<= 150` LOC/fn, adjacent `;;` docblocks); Profile B `<meta>` CSP; zero `innerHTML`; `IP_HITS=0`.

## 1. Motivation, Architectural Thesis & Honest Threat Model

### 1.1 Architectural Thesis

- Playground v2 (`f63cd88aa`) runs six pure-Alien Wasm engines (`alien_touch_vm_dev.wasm`, `alien_touch_compiler.wasm`, `alienpic_backend.wasm`, `alienpic_warehouse.wasm`, `alienpic_ml.wasm`, `alienpic_llm.wasm`) glued by ad-hoc JS.
- AlienOS (`2ef6722de`, `examples/alien_os/`) is a pure-Alien (`--caps none`) capability/actor microkernel (`alien_os.wasm`, ~283 KiB gzipped: domains, supervision trees, `ObjectTable` epochs, attenuated `CapTable` slots, `ERR_MOVED` linear IPC, gated RamFS, crash reclamation). Hosting the Playground on it yields:

1. **Authoritative in-Wasm kernel** over `lib/os/service.aln` + `lib/os/ref*.aln` exporting ONLY `os_k_boot`, `os_k_exec`, `os_k_read` (Section 3.2).
2. **Capability-enforced AI**: `dom:alienai` starts read-only (`ZERO WRITE`, `ZERO GRANT`, `ZERO REVOKE`, `ZERO IPC`); approved `like_post` consumes a `workbench`-derived `CAP_FLAG_ONESHOT` (`flags=1`) cap on `o_db` scoped to `/dev/db/tx` (atomic CAS `fs_write` in `alien_os.wasm`); `draft_caption` consumes a one-shot `W` cap on `o_ui` (`/dev/ui/composer`), never minting `o_db` `WRITE` (Section 4.4).
3. **Linear IPC across Workers**: `ALNDW1` packs/deltas to `dom:aliendw` and `ALNM1` bundles to `dom:alienml` via staged reserve-post-detach-release-ack plus Transferable `ArrayBuffer` moves (`postMessage(..., [buf])`, `buf.byteLength === 0`), with per-transfer `ERR_MOVED` tombstones (Section 4.3).
4. **Serialized crash recovery** invalidating old-generation caps and preserving operator revocations and all acknowledged committed AlienDB WAL + media (Section 4.1).
5. **Canonical VFS** for editable sources (`/apps/alienpic/{ui,backend,model}.aln`, `/apps/alienpic/aql/{console,warehouse}.aql`) with `(boot_id, expected_rev)` CAS, immutable `/etc` and `/data/packs`, bidirectional IDE/Shell sync (Section 3.3).

### 1.2 Honest Browser Isolation Boundary & Threat Model

- **Browser TCB (explicitly trusted)**: `alien_os.wasm`; `playground_os_host.mjs` (main-thread kernel broker and domain supervisor); audited static bootstrap/RPC Workers (`playground_wh_worker.mjs`, `playground_ml_worker.mjs`, `playground_llm_worker.mjs`).
- Same-origin Workers reach origin storage (`IndexedDB`, `Cache API`, `fetch`), so Worker-side untrusted execution is confined to untrusted data (`.alndw`, `.alnm`, AlienQL, LLM prompts/tool proposals) inside compiled pure-Alien Wasm with a reviewed minimal import surface, NOT user-supplied Worker JS.
- **Enforced properties**:
  1. **No forged kernel state**: only `os_k_*` application exports (Section 3.2).
  2. **Preemptive Worker isolation**: `dom:aliendw`, `dom:alienml`, `dom:alienai` run in dedicated Worker heaps with hard `worker.terminate()` and zero-copy Transferable hops.
  3. **Cooperative main-thread restart**: `dom:aliendb`, `dom:alienpic-ui` share the main loop; lock-serialized restart and caught-trap recovery under existing Wasm budgets (NOT hard preemption of an infinite synchronous loop).
  4. **Host-mediated authorization**: every VFS read/write, DB/DW/ML op, IPC transfer, AI approval, and crash passes a `(boot_id, caller_dom, caller_gen)`-bound `KernelPort` checked by `alien_os.wasm` BEFORE the side effect commits.
  5. **Profile B `<meta>` CSP** `default-src 'none'; script-src 'self' 'wasm-unsafe-eval'; worker-src 'self'; connect-src 'self'; img-src 'self' data: blob:; style-src 'self'; frame-src 'self'; base-uri 'none'; form-action 'none'` and **zero `innerHTML`/`outerHTML`/`insertAdjacentHTML`** in all Playground and AlienOS UI modules.
  6. **Hardware isolation non-goal**: Worker heaps + kernel mediation stand in for Ring-0 MMU/IOMMU (Phase S2 bare-metal); a compromised main-thread JS runtime or DevTools session is out of scope.

## 2. Domain Topology, ObjectTable, Generation-Bound Capabilities & Operation Matrix

### 2.1 Supervised Domains & Exact Counter Semantics

`boot_profile("playground", framed_ro, init_files)` assigns a monotonic `boot_id` and creates 10 domains (id `name`: role, supervisor, crashable; boundary):

- 0 `kernel`: `microkernel`, `none`, no; `alien_os.wasm`. 1 `init`: `supervisor`, `kernel`, no; `AlienOsHost` supervisor. 2 `vfs`: `service`, `init`, no; in-kernel VFS (`/etc`, `/apps/alienpic`, `/data/packs`).
- 3 `aliendb`: `service`, `init`, yes (cooperative); main-thread `alienpic_backend.wasm` + atomic IDB WAL/media.
- 4 `aliendw` / 5 `alienml`: `service`, `init`, yes (preemptive); Worker `playground_wh_worker.mjs` + `alienpic_warehouse.wasm` / `playground_ml_worker.mjs` + `alienpic_ml.wasm` (lazy).
- 6 `alienai`: `untrusted`, `init`, yes (preemptive); Worker `playground_llm_worker.mjs` + `alienpic_llm.wasm` (on-demand).
- 7 `alienpic-ui`: `app`, `init`, yes (cooperative); main-thread `alien_touch_vm_dev.wasm` + `alien_touch_compiler.wasm`.
- 8 `workbench`: `app`, `init`, no; 4-tab IDE (`Web | DB | Warehouse | ML`). 9 `shell`: `service`, `init`, no; AlienOS Terminal & Kernel Inspector.
- Crashing `kernel`, `init`, `vfs`, `workbench`, or `shell` fails closed with `ERR_NOT_CRASHABLE`.
- Domain record `{id, name, role, supervisor, status, restarts, domain_gen, heap_kb}`; `status` in `"running"`, `"quiescing"`, `"recovering"`, `"failed"`; `domain_gen` starts at `1`, +1 on every crash.
- **Counters**: `boot_id`, `obj.epoch`, `cap.obj_epoch`, `cap.slot_epoch`, `domain_gen`, `next_cap`, `next_frame`, `next_ipc`, `file_rev`, `req_id`, `db_incarnation` are **checked 52-bit exact integers** (`1 <= n <= 4503599627370495`, i.e., `2^52 - 1`), bit-identical in Alien 61-bit fixnums, JS IEEE-754 `Number`, and JSON.
- Overflow fails closed with `ERR_EPOCH_EXHAUSTED` (permanently retiring the object/slot), never wrapping; malformed/out-of-range identity fields fail closed with `ERR_INVALID_ID`, NEVER coerced to defaults or truncated with `| 0`.

### 2.2 Authoritative ObjectTable (Section 10.4 Canonical SDK Object Kinds)

Only the 7 kinds accepted by `lib/os/ref.aln` (`vfs`, `ipc-chan`, `uart`, `irq`, `sysinfo`, `dma`, `clock`); each subsystem is an independent `vfs` object with its own monotonic `epoch`, `op_revoked` flag, and strict path-prefix isolation (object: kind, name, owner, scope; purpose):

- `o_vfs`: `vfs`, `root`, `vfs`, `/` (`/etc`, `/data/packs` immutable); VFS (`/apps/alienpic/*`).
- `o_db` / `o_dw` / `o_ml`: `vfs`, `aliendb` / `aliendw` / `alienml` (each owned by itself), `/dev/db` (`/dev/db/status`, `/dev/db/tx`) / `/dev/dw` (`/dev/dw/status`, `/dev/dw/catalog`) / `/dev/ml` (`/dev/ml/status`, `/dev/ml/weights`); AlienDB OLTP + one-shot `like_post` gate / AlienDW query-import-delta gate / Alien-ML scoring-training-import gate.
- `o_ui`: `vfs`, `composer`, `alienpic-ui`, `/dev/ui` (`/dev/ui/composer`); one-shot `draft_caption` gate (zero `o_db` `W`).
- `o_ipc`: `ipc-chan`, `pack_bus`, `workbench`, `allowed_dst=[aliendw,alienml,workbench,aliendb,alienpic-ui]`, `max_bytes=4096`; staged linear IPC.
- `o_sysinfo`: `sysinfo`, `sysinfo`, `kernel`; paginated `< 8 KiB` `snapshot` (`domains`, `objects`, `caps`, `frames`, `vfs`, `audit`) + `dom_info`. `o_tty`: `uart`, `console`, `shell`; `alien-os>` console. `o_dma`: `dma`, `dma0`, `aliendw`; pinned Warehouse staging pages.

Entry `{id, kind, name, owner, epoch, active, op_revoked}`. Operator `init` `cap_revoke(slot, "obj")` bumps `epoch` AND sets `op_revoked` (`true`), so **crash/watchdog respawn preserves operator revocations** (`ref-mint-defaults` skips `op_revoked` objects and `op_revoked_slots`); only explicit `init` recovery (`restoreDefaults` / `reboot`) restores them, keeping `framed_ro` sticky.

### 2.3 Generation-Bound Request Identity, `CapSlot` & Anti-Escalation Rules

- Rights (as `os_kernel.aln`): `1=READ (R), 2=WRITE (W), 4=EXEC (X), 8=SEND (S), 16=RECV (V), 32=GRANT (G), 64=REVOKE (K), 128=IRQ (I)`.
- `CapSlot` `{id, boot_id, obj_id, obj_epoch, owner, owner_gen, rights, slot_epoch, flags, scope, active}`: `flags` `0` = durable, `1` = `CAP_FLAG_ONESHOT`; `scope` `""` = unscoped, else SHA-256 hex of the bound operation.
- **Request identity**: every `KernelPort` carries `(boot_id, caller_dom, caller_gen)`; before ANY cap check `os-app-verify-caller(st, req)` requires `req.boot_id == st.boot_id`, `domains[req.caller_dom]` exists AND `req.caller_gen == domains[req.caller_dom].domain_gen`, and (normal ops) `domains[req.caller_dom].status == "running"` (`init` recovery steps: Section 4.1). Stale-port callbacks fail with `ERR_STALE_GEN` even after a replacement starts.
- **`os-app-cap-verify`** (`cid`, object `oid`, rights `req`) requires ALL: `c.active == true` AND `c.boot_id == st.boot_id`; `c.owner == caller_dom` AND `c.owner_gen == caller_gen`; `c.obj_id == oid` AND `objects[oid].active == true` AND `c.obj_epoch == objects[oid].epoch`; `(c.rights & req) == req`.
- **Ambient checks** (`os-app-domain-has-durable-cap-p(st, dom, dom_gen, oid, req)`) additionally REQUIRE `c.flags == 0` AND `c.scope == ""`: a one-shot or scoped cap NEVER satisfies an ambient VFS, IPC, revocation, or service check.
- **`os-app-cap-consume(st, caller_dom, caller_gen, cid, oid, req, expected_scope)`** REQUIRES verify + `c.flags == 1` + `c.scope != ""` + `c.scope == expected_scope`, and **atomically sets `c.active = false` and increments `c.slot_epoch`** in the same pure transition.
- **`os-app-cap-derive`** (monotonic, anti-escalation):
  1. Verify `parent_cid` via `os-app-cap-verify(st, caller_dom, caller_gen, parent_cid, parent.obj_id, 32)` (`GRANT`); reject `parent.flags != 0` OR `parent.scope != ""` (`ERR_CAP_NON_DELEGABLE`).
  2. `child_rights = parent.rights & mask`; `child.owner_gen` = `domains[to_dom].domain_gen`, `child.boot_id` = `st.boot_id`.
  3. **Untrusted invariant**: if `domains[to_dom].role == "untrusted"` (`alienai`) and `(child_rights & (2 | 32 | 64)) != 0`, derivation MUST set `oneshot = true` AND non-empty `scope` (else `ERR_UNTRUSTED_DURABLE_WRITE`), and `child_rights & ~96` strips `GRANT (32)` + `REVOKE (64)`; the same stripping applies whenever `oneshot == true` or `scope != ""`.
  4. **Revocation**: `cap_revoke_obj(oid)` and `cap_revoke_slot(cid)` require a durable cap on `oid` with `REVOKE (64)`; `cap_revoke_slot` kills one slot; `cap_revoke_obj` bumps `ObjectTable[oid].epoch` O(1) and sets `revoked_by_op = true`, invalidating root and ALL derived caps.

### 2.4 Initial CapTable & Complete Operation Authorization Matrix

- **Double-latched `framed_ro`**: detected at boot (`try { framed = window.self !== window.top } catch { framed = true }`, fail-closed) and latched in non-writable `const HOST_FRAMED_RO = ...` (`playground_os_host.mjs`, survives Wasm re-instantiation) AND monotonic `(defvar *k-framed-ro-locked* nil)` (`os_kernel_wasm.aln`, `nil -> t` once, NEVER back across reboots).
- **Initial caps** (normal | framed `framed_ro=true`):
  - `workbench`: `o_vfs`, `o_db`/`o_dw`/`o_ml`/`o_ui_composer` `R+W+G+K`, `o_ipc_db`/`dw`/`ml`/`ai` `S+V+G+K` | `o_vfs`, `o_db`/`o_dw`/`o_ml` `R`, `o_ipc_db`/`dw`/`ml`/`ai` `S+V`.
  - `shell`: `o_vfs` `R+W+G+K`, `o_db`/`o_dw`/`o_ml` `R+G+K`, `o_ipc_*` `S+V+G+K` | `o_vfs`, `o_db`/`o_dw`/`o_ml` `R`.
  - `alienpic-ui`: `o_vfs` `R`, `o_db` `R+W`, `o_ml` `R`, `o_ui_composer` `R+W`, `o_ipc_db`/`ml` `S+V` | same with `o_db` `R` and no `o_ui_composer`.
  - `aliendb`: `o_vfs` `R`, `o_db` `R+W`, `o_ipc_db` `S+V`, `o_ipc_dw` `S` | `o_vfs` `R`, `o_db` `R`, `o_ipc_db` `S+V`.
  - `aliendw`: `o_dw` `R+W`, `o_ipc_dw` `S+V`, `o_ipc_ml` `S` | `o_dw` `R`, `o_ipc_dw` `S+V`. `alienml`: `o_ml` `R+W`, `o_ipc_ml` `S+V` | `o_ml` `R`, `o_ipc_ml` `S+V`.
  - `alienai` (both): `o_db`, `o_dw`, `o_ml` `R`, `o_ipc_ai` `S+V`; ZERO `W`/`G`/`K`.
- **Operation matrix** (checked BEFORE effect commits; raw engine/storage/Worker methods private behind `KernelPort`-checked adapters; op: principal; check; framed):
  - `GET`/`HEAD` API, private `POST /api/auth/session` (Symbol token), read-only `POST /api/aql`: `alienpic-ui` / `workbench` / `alienai`; `o_db` `READ (1)` + quote-aware single-form AlienQL parser (`query`/`tables`/`render-sql`/`render-ddl` only) + zero-mutation output check; allowed (memory-only DB, ephemeral session, 0 storage writes).
  - Mutating HTTP (`POST /api/posts`, `like`, `DELETE`), mutating `POST /api/aql`, `resetDb`, `setBackendSrc`, `saveMedia`: `alienpic-ui` / `workbench`; `o_db` `WRITE (2)` (+ `o_vfs` `WRITE` for `backend.aln`); **DENIED (`403` / `ERR_CAP_DENIED`)**.
  - Starter Warehouse hydration (`users_dim_200`, `account_events_500`, `engagement_events_1500`) & read-only AlienQL/funnel: `init` / `workbench` -> `aliendw`; private `BOOTSTRAP_STARTER` (SHA-256 verified against static `packs/manifest.json`) + `o_dw` `READ (1)` + `o_ipc_dw` `S`/`V`; allowed (in-memory, 0 IDB/Cache writes).
  - OLTP delta append, `.alndw` import (`VALIDATE_IMPORT`), 50K pack download, Warehouse reset: `workbench` / `aliendb` -> `aliendw`; `o_dw` `WRITE (2)` (BEFORE `appendAtomic` / Cache write) + `o_ipc_dw` `S`/`V`; **DENIED**.
  - Pretrained ML hydration (`recsys_pretrained.alnm`), offline eval, online scoring: `init` / `workbench` / `alienpic-ui` -> `alienml`; private `BOOTSTRAP_PRETRAINED` (SHA-256 verified) + `o_ml` `READ (1)` + `o_ipc_ml` `S`/`V`; allowed (in-memory, 0 Cache writes).
  - AdamW training, `model.aln` edit, `.alnm` import, reset weights: `workbench` -> `alienml`; `o_ml` `WRITE (2)` + `o_ipc_ml` `S`/`V`; **DENIED**.
  - AI read-only tools (`query_warehouse_preset`, `query_db_preset`, `inspect_ml`, `filter_world`): `alienai`; `o_db`/`o_dw`/`o_ml` `READ (1)`; 0 optional downloads.
  - AI Confirm `like_post(post_id)` / `draft_caption(world, caption)`: `workbench` -> `alienai` -> `aliendb` / `alienpic-ui`; immutable approval record + `cap_derive` + atomic `cap_consume(o_db, WRITE, oneshot, canonical_scope)` inside `withDbLock` / `cap_consume(o_ui_composer, WRITE, oneshot, canonical_scope)` (ZERO `o_db` `WRITE`); **DENIED**.
  - VFS `fs_read` / `fs_list`: caller port; `o_vfs` `READ (1)`; allowed. `fs_write` (`.aln`/`.aql` edits): `workbench` / `shell`; `o_vfs` `WRITE (2)` + canonical path + non-immutable prefix + `(boot_id, expected_rev)` CAS; **DENIED** (read-only AlienQL in `DB`/`Warehouse` runs the editor buffer WITHOUT `fs_write`).
  - `crash <dom>`: `shell`; `framed_ro == false` + crashable target; **DENIED (`ERR_FRAMED_READONLY`)**. Watchdog recovery: `init` port only, preserving `framed_ro` & operator revocations; allowed (memory-only).
  - Restore Default Caps: `init` (`supervisor_restore_defaults`); `init` port + `framed_ro == false`, clears `revoked_by_op`, restores exact Section 2.4 defaults (never `W/G/K` to `alienai`); **DENIED (`ERR_FRAMED_READONLY`)**.

## 3. Adopting the Official AlienOS App SDK (`lib/os*.aln`) & Canonical Stateful Wasm ABI

### 3.1 Clean SDK Layering (Zero Parallel Shims)

- **SDK** (`docs/os.md` v4.2): `lib/os/ref.aln`, `os/ref_ipc.aln`, `os/ref_life.aln`, `os/vfs.aln`, `os/sys.aln`, `os/service.aln` provide the generation-bound kernel, `CAP_FLAG_ONESHOT` caps, `RUNNING -> QUIESCING -> RECOVERING -> RUNNING|FAILED` lifecycle, 2-phase IPC (`ipc_reserve_move` / `ipc_commit_detach` / `ipc_abort_move` / `ipc_release_frame`), CAS VFS, sticky `framed_ro`, structured effects, `< 8 KiB` paginated `snapshot`, 52-bit counters.
- ONE stateful entrypoint `examples/alien_os/os_wasm_live.aln`.
- **Playground**: `examples/alienpic/playground/build_playground.aln` compiles it into `alien_os.wasm`; `buildPlaygroundOsManifest` (`examples/alienpic/playground/web/playground_os_host.mjs`) boots the 10-domain, 9-object, 40-cap topology (zero Playground names in `lib/os*.aln` or `examples/alien_os/`).

### 3.2 Normative Three-Function Stateful Wasm ABI (`docs/os.md` Section 10.2)

Toolchain exports (`memory`, `alien_wasm_alloc`, `alien_wasm_free`) are private to `playground_os_host.mjs`; the ONLY application exports are:

```lisp
;; Boot from Section 10.4 declarative JSON manifest; returns bytes written, -1..-16 status, or <= -17 resize (-1 - len).
os_k_boot(boot_id: i64, flags: i64, man_ptr: i32, man_len: i64, out_ptr: i32, out_cap: i64) -> i64

;; Execute one broker-authenticated {req_id, principal, op, args} JSON request parsed with json/parse-unique.
;; Returns committed req_id (>= 0) on commit, or -1..-5 pre-commit error (zero kernel state change).
os_k_exec(req_ptr: i32, req_len: i64) -> i64

;; Pure idempotent read of stored response for req_id from bounded 64-entry response ring; <= -17 resize.
os_k_read(req_id: i64, out_ptr: i32, out_cap: i64) -> i64
```

- Broker obligations: (1) fail closed at startup if `alien_os.wasm` exports `os_step_json` or `os_boot_json` or omits any of `os_k_boot` / `os_k_exec` / `os_k_read`; (2) allocate monotonic 52-bit `req_id` and `boot_id` centrally (never caller-supplied); (3) refresh principals only from `os_k_boot`, `reboot`, `domain_finish_respawn` responses.
- (4) Recreate `Uint8Array(memory.buffer, ...)` after every call and handle `-1 - len` (`rc <= -17`) resizing on pure `os_k_boot` / `os_k_read` without re-executing `os_k_exec`.

### 3.3 Canonical VFS Rules & Bounded Kernel Retention

- **Path validator** (boot, `fs_read`, `fs_write`, `fs_list`): `fs_read`/`fs_write` paths start with `/`, length `1..256`, printable ASCII `0x21..0x7E` only (no whitespace, NUL, controls, `\`), no trailing `/`, no `//`, no `.`/`..` segments. `fs_list` also accepts `"/"` (list-only) and matches on segment boundaries (`prefix == "/"` OR `path == prefix` OR `path` starts with `prefix + "/"`).
- Exact `/etc`, `/data/packs` and anything under `/etc/...` or `/data/packs/...` reject `fs_write` with `ERR_EROFS`. Per-file `<= 65,536` B; total `<= 524,288` B across `<= 64` files.
- **Mandatory CAS**: files are `{text, rev}`; updates REQUIRE `(boot_id, expected_rev)` == live `(st.boot_id, file.rev)` (else `ERR_CONFLICT`); creation needs `create: true` (`ERR_EEXIST` if present).
- **Retention**: `caps` max **128**, evicting the oldest **effectively invalid** slot (`!active || boot_id != st.boot_id || obj_epoch != objects[oid].epoch || owner_gen != domains[owner].domain_gen`), `ERR_CAP_TABLE_FULL` only if all 128 are live (`revoke-obj` / `restore` cycles never exhaust slots).
- `frames` max **64** (`in_flight` and unreleased `delivered` frames with live handles NEVER evicted; only `reclaimed` / `released`); `retired_handles` ring max **128** `handle_id`s (`fid@moves`, `TRAP ERR_MOVED`; older ones `ERR_HANDLE_EXPIRED`, never `OK`); `ipc` max **20**; `audit` max **40** (`<= 160` chars each).
- **Snapshot budget**: `os-app-snapshot` takes `{audit_limit: 20, cap_offset: 0, cap_limit: 40}` and redacts ONLY VFS metadata when `shell` lacks `o_vfs READ (1)` (`Domains`, `Caps`, `Restore Defaults` stay usable after `Revoke VFS`); default Inspector polls stay `< 8 KiB`.

## 4. Runtime Coordination, Linear IPC, AI Confirmation & Crash Recovery

### 4.1 `AlienOsHost` Principal Ports & `RUNNING -> QUIESCING -> RECOVERING -> RUNNING/FAILED` Supervisor

`examples/alienpic/playground/web/playground_os_host.mjs` owns `alien_os.wasm` and issues `KernelPort`s (`boot_id`, `caller_dom`, `caller_gen`, typed opcode allowlist); restart issues a `new_gen` port and old ports fail with `ERR_STALE_GEN`. Serialized per-domain (Promise lock `crashChains[dom]`):

1. **Barrier (no self-deadlock)**: close admission and abort any `runWithRecovery` attempt (`noRetry = true`) **before** awaiting the exclusive queue; `aliendb` also takes `withDbLock("alienpic_db_lock_v2")` (`framed_ro`: latched memory-only adapter, zero IndexedDB calls).
2. **Phase A -- `domain_begin_crash(dom, caller, caller_gen)`**: `dom` crashable, caller `shell` non-framed OR `init` watchdog; `status = "quiescing"`, `domains[dom].domain_gen` -> `new_gen`, **deactivate ALL old-gen caps owned by `dom`**, reclaim frames with `owner == dom` OR `in_flight` with `src == dom || dst == dom`.
3. **Phase B -- Teardown**: terminate the Worker (`aliendw`, `alienml`, `alienai`) or discard `bExp`/`AlienWebHost` (`aliendb`, `alienpic-ui`), clearing stale closures and pending approvals while `dom` holds zero caps.
4. **Phase C -- `domain_begin_recovery(dom, new_gen)` (`init` only)**: requires `status == "quiescing"`, `domain_gen == new_gen`; sets `status = "recovering"`, mints `new_gen` caps from hardcoded Section 2.4 defaults **respecting BOTH `*k-framed-ro-locked*` AND `objects[oid].revoked_by_op`**.
   - While recovering, user requests get `ERR_DOMAIN_RECOVERING`; only `init` bootstrap hydration (`ipc_reserve_move` of `BOOTSTRAP_*` into a `"recovering"` `dst`; `fs_read` by `init` or recovering `aliendb`/`alienpic-ui` holding `new_gen` `o_vfs READ`) is admitted.
5. **Phase D -- Re-hydration**:
   - `aliendw`: stays lazy if never opened; else fresh Worker on `new_gen` re-hydrated with the last-ACKed base catalog (incl. local `.alndw` imports) + both delta stripes from immutable copies via `transferLinearBuffer`, keeping `(workerGen, resetEpoch, catalogRev, stateRev)` fences.
   - `alienml`: cancel continuations via `(boot_id, ml_gen, model_rev, wh_reset_epoch)`, clear derived scores/metrics; if active, fresh Worker + re-transfer `recsys_pretrained.alnm`. `alienai`: stays unloaded; pending approvals cancelled.
   - `aliendb`: re-instantiate `alienpic_backend.wasm`, reload committed `db_bundle` + media from IndexedDB (`framed_ro`: memory seed; distinguish `missing` vs `corrupt`/`io_error`), read `/apps/alienpic/backend.aln`, re-establish session, sync `alienpic-ui`.
   - `alienpic-ui`: read `/apps/alienpic/alienpic.aln`, recompile with `alien_touch_compiler.wasm`, mount a fresh `AlienWebHost`.
6. **Phase E -- `domain_finish_respawn(dom, new_gen, ok)` (`init` only)**: requires `status == "recovering"`, `domain_gen == new_gen`. `ok == true`: `status = "running"`, `restarts`+1, fresh respawn frame, publish `KernelPort(boot_id, dom, new_gen)`, log `SUPERVISOR(init): restarted <dom>`. `ok == false`: `status = "failed"`, **deactivate all `new_gen` caps**, reclaim `in_flight` recovery frames, show failure banner (never a half-ready domain).

### 4.2 Stage-Then-Publish Atomic `aliendb` Persistence & DB Incarnation

- **Stage-then-publish**: `playground_engine.mjs` builds candidate `{manifestB64, ckptB64, walBytes, txId, mediaAdd, bundleVer}` privately and commits `db_bundle` + media keys (`media:<id>`) in ONE IndexedDB `readwrite` transaction, checking `stored.bundleVer === expectedBundleVer` inside it (compare-and-commit fence when `navigator.locks` is unavailable; fail closed on conflict/abort).
- Memory is published ONLY after `tx.oncomplete`; on abort/conflict the candidate is dropped and memory reloads from storage.
- `resetDb` atomically replaces `db_bundle`, clears/namespaces media keys, and increments durable `db_incarnation` (`tx_id` never aliases across resets).
- Latched `HOST_FRAMED_RO` selects a memory-only adapter on cold boot AND recovery (zero IndexedDB/Cache/localStorage access).
- `isReadOnlyAql(text)` skips `;` comments and `"..."` literals (`\` escapes), requires exactly one balanced top-level S-expression, allows ONLY `query`, `tables`, `render-sql`, `render-ddl`; raw SQL, multi-form input, and DML (`insert`, `update`, `delete`) fail closed; responses are checked mutation-free. SQL exists only as rendered export (`db.sql_render`, `dw.sql_render`).
- BroadcastChannel is a wake-up hint only (`loadPersistedDb()` inside `withDbLock`; never advances `tx_id` from payload).

### 4.3 Staged Two-Phase Linear IPC Transfer (`transferLinearBuffer`) & Binary Worker Protocol

1. Callers keep immutable base copies; host sends disposable `const txBuf = bytes.slice().buffer`.
2. **Reserve (`ipc_reserve_move`)**: verify `(boot_id, src, src_gen)` `SEND (8)` + `(boot_id, dst, dst_gen)` `RECV (16)` on `chan_oid`, `chan.allowed_dst == dst`, `byte_len <= chan.max_bytes`, `dst.status in {"running", "recovering"}`; allocate `fid`, `handle_id = fid + "@0"`, `xid` (`state = "in_flight"`, storing `src_gen`, `dst_gen`, `chan_epoch`, `op_tag`).
3. **Post & detach**: `worker.postMessage(msg, [txBuf])` with `{type, stageOnly: true, transferBuf: txBuf, xid, fid, dstGen}`; the Worker **stages** without applying until `{type: "IPC_RELEASE", xid}`.
   - Throw before detach (`txBuf.byteLength > 0`) -> `ipc_abort_move(xid)`. Detached (`txBuf.byteLength === 0`) -> `ipc_commit_detach(xid)`: ownership to `dst`, new handle `fid + "@1"`, `fid + "@0"` into `retired_handles` (`TRAP ERR_MOVED`).
   - Commit failure or ambiguous throw -> abort the Worker attempt (terminate/recover `dst`, reclaim `xid` by either endpoint), never letting it apply an unrecorded transfer.
4. **Release & apply**: after confirmed commit, send `IPC_RELEASE`; the Worker copies the buffer into Wasm memory (base64 fallback only for legacy unit tests) and ACKs `{xid, dstGen}`; host calls `ipc_release_frame(xid)`.

Zero-copy holds only **across the main-thread to Worker hop**; the Worker then copies into Wasm linear memory.

### 4.4 Hardened AlienAI One-Shot Scoped Confirm Protocol

1. **Approval record**: `workbench` checks proposals (`like_post(post_id)`, `draft_caption(world, caption)`) against the v2 allowlist and creates immutable `{proposal_id, tool, normalized_args, boot_id, ai_gen, ui_gen, llm_gen_id, acting_explorer, db_incarnation, preview_tx_id, backend_rev, state: "PENDING", cancelled: false}`; `canonical_scope = sha256Hex(canonicalJsonTuple)` binds ALL fields (zero delimiter ambiguity, zero FNV).
2. **Cancellation**: Cancel, Stop, Unload, new prompt (`llm_gen_id++`), explorer switch, WAL commit, DB reset, `alienai`/`alienpic-ui` crash, or reboot sets `rec.cancelled = true` on `PENDING` AND `EXECUTING` records (until the irreversible commit).
3. **Execution**: on Confirm, synchronously require `rec.state === "PENDING" && !rec.cancelled`, set `rec.state = "EXECUTING"`.
   - **`like_post`**: (a) `withDbLock("alienpic_db_lock_v2")` then ONE `loadPersistedDb()`; (b) re-check `!rec.cancelled`, live `boot_id`, `ai_gen`, `llm_gen_id`, `acting_explorer`, `db_incarnation`, `tx_id === rec.preview_tx_id`, `backend_rev === rec.backend_rev`, else `rec.state = "STALE"`.
     - (c) **Three synchronous Wasm calls, zero `await` between**, in a private Confirm-only adapter deriving scope and request from `rec`: `cap_derive(wbPort, wb_db_cap, "alienai", mask=2, oneshot=true, scope=canonical_scope)` -> `cid`; `cap_consume(aiPort, cid, "o_db", req=2, scope=canonical_scope)`; non-reentrant no-reload `runRequestDirectUnlocked("POST", "/api/posts/" + rec.normalized_args.post_id + "/like", ...)`.
     - (d) Await `tx.oncomplete`, publish, `rec.state = "CONSUMED"`, then report success.
   - **`draft_caption`**: same freshness check (`!rec.cancelled`, `boot_id`, `ai_gen`, `ui_gen`, `llm_gen_id`, `acting_explorer`), consume a one-shot scoped **`o_ui_composer` (`WRITE`)** cap (NEVER `o_db` `WRITE`), pre-fill the Upload Composer, `rec.state = "CONSUMED"`.

## 5. AlienOS Desktop Chrome & Zero-`innerHTML` Kernel Inspector UI

- **System Bar**: AlienOS + AlienPic lockup, kernel `t=<N>` tick badge, health pills `db`, `dw`, `ml`, `ai`, `ui` (running / lazy / recovering / `!` failed + `g<domain_gen>`), workspaces `Playground` | `Split OS` | `AlienOS`, `iOS 26` / `Android 15` skins, `Cosmic Dark` / `Crisp Light` themes, `Reboot OS` (kernel-blocked in `framed_ro`).
- **Terminal & 5-tab Inspector (`playground_os_ui.mjs`)**: pure DOM (`document.createElement` + `textContent` + `replaceChildren`), ZERO `innerHTML`; `alien-os>` scenarios `Crash AlienDW`, `Crash AlienDB (WAL)`, `Linear IPC + ERR_MOVED`, `Revoke VFS`, `Restore Defaults`, `V1 MIR Demo` (mutators disabled in `framed_ro`).
- Inspector tabs `Domains` (`Crash & Respawn`), `Caps & Objects` (`Revoke Obj`, `Revoke Slot`, `Restore Defaults`), `Linear Frames` (`handle_id`, `owner`, `tombstones`), `VFS` (`rev`), `Audit`.

## 6. Concrete File Plan, Byte Budget & Verification Gates

### 6.1 Concrete File Plan (Zero edits to `src/`, `lib/`, or `examples/alien_os/`)

- NEW `docs/designs/os/alien-os-playground-design.md` (this spec). EDIT `examples/alienpic/playground/build_playground.aln`: `examples/alien_os/os_wasm_live.aln -> alien_os.wasm`, copy `alien-os-icon*.svg` & `playground_os_{host,ui}.mjs`.
- NEW `examples/alienpic/playground/web/playground_os_host.mjs` (manifest, `os_k_*` broker, supervisor, `transferLinearBuffer`, AI Confirm) and `examples/alienpic/playground/web/playground_os_ui.mjs` (Section 5).
- EDIT `examples/alienpic/playground/web/playground_wh_worker.mjs` & `playground_ml_worker.mjs`: staged `ArrayBuffer` receive, `IPC_RELEASE` / `IPC_DISCARD`, `BOOTSTRAP_*` vs `VALIDATE_IMPORT`.
- NEW `examples/alienpic/playground/web/playground_wasm_rt.mjs`: fail-closed Wasm32 bridge (unsigned pointer-bounds & overlap validation, bounded resize, trap/OOM recycling) + CSP-pinned Trusted Types policies (`alien-pg-worker`, `alien-pg-ssr`).
- NEW `examples/alienpic/playground/web/playground_live_host.mjs`: AlienPic host mount, SVG charts, upload helpers split from `playground_app.mjs` (with `alien_touch_web.mjs`).
- EDIT `examples/alienpic/playground/web/{index.html,playground.css,playground_engine.mjs,playground_wh_client.mjs,playground_app.mjs}`: route via `osHost` & `playground_wasm_rt.mjs`, atomic IDB WAL+media, `db_incarnation`, AlienQL lexer, `forceCrashAndRespawn`, VFS CAS sync, Trusted Types CSP, `<= 640px` mobile layout, workspace switcher.
- NEW `examples/alienpic/playground/web/playground_share.mjs`: `#pg1=`/`#pg1z=` permalink codec (`<= 32 KiB` decoded cap, baseline-relative, streaming zip-bomb rejection, allowlisted schema, read-only hydration).
- NEW `examples/alienpic/playground/native_oracle.aln`: Native vs Wasm32 oracle: bit-exact AlienDW Wave 9 parity on all 5 `WAREHOUSE_PRESETS`, Gate A Mini-GPT (`--llm-parity`, `< 1e-4`), Gate B ML incl. 3-step stateful AdamW (`--ml-parity`).
- NEW `bench/verify/playground/PlaygroundGuardProofs.lean`: 34 Init-only zero-`sorry` Lean 4.36.0 proofs: `wh_guard` bounds (`<= 512` AST nodes, `<= 4,096` dim rows, `sr.rows * rightRowBytes <= 16 MiB`), trap recovery (`opRevokedObjs` & `opRevokedSlots`) vs operator reboot (incl. post-reboot snapshot fault), Wasm32 bounds/disjointness.
  - Exact-byte cache soundness & non-poisoning, `HashStr2` NULL isolation, `PlanFilter` cardinality, `fe_sexpr` depth caps, Star-Join slot disjointness, `ChunkStrDict` load factor, `f32-vec` AD indexing, custom-section stripping.
- EDIT `tests/web/alienpic_playground_e2e_test.aln`: Groups 1-16 + **Group 17** (500-case PRNG fuzz over AlienDB/AlienDW/ALNM1, Native-vs-Wasm32 oracle, cache invalidation & non-poisoning, `#pg1=`/`#pg1z=` roundtrip/zip-bomb; Node v24 and Bun 1.3.11).
- NEW `bench/playground/{run_bench.mjs,results.json}` (size, initial RAM, cold+warm latency; Node v24, Bun 1.3.11). EDIT `README.md`, `examples/alienpic/README.md`, `examples/alienpic/playground/README.md`.

### 6.2 Byte Budget

- `alien_os.wasm` (`-O1 --verify-ir --wasm-compact --wasm-strip --wasm-min-pages 16 --wasm-stack-size 512`): **`269.6 KiB` raw / `101.6 KiB` gz9** (`1.0 MiB` init RAM, 0 imports, 0 custom sections), loaded in parallel with `alienpic_backend.wasm` (`185.0 KiB` gz9) and `alien_touch_compiler.wasm` (`76.5 KiB` gz9), each `1.0 MiB` RAM. 7-module bundle: **`0.98 MiB` gz9** (`2.67 MiB` raw; `10.75 MiB` total / `3.31 MiB` eager cold-boot linear RAM).
- Lazy: `alienpic_warehouse.wasm` (`342.3 KiB` gz9) and `alienpic_ml.wasm` (`107.8 KiB` gz9), `1.0 MiB` init RAM, `-O1 --verify-ir --wasm-compact --wasm-strip --wasm-min-pages 16 --wasm-stack-size 256`; `alienpic_llm.wasm` (`144.6 KiB` gz9) `-O1 --verify-ir --wasm-strip --wasm-min-pages 16 --wasm-stack-size 256`; plus 50K packs and the `q8` LLM.

### 6.3 Mandatory Verification Gates

1. **Legacy golden compatibility**: `./build/alien-run --lib-dir lib examples/alien_os/test_os_native.aln` and `./build/alien-run --lib-dir lib examples/alien_os/test_os_wasm.aln` -> **PASS** (stateless `os_boot_json`/`os_step_json` goldens + resize-retry untouched, plus `os_kernel_wasm` stateful tests).
2. **Bundle build gate**: `ALIEN_NO_MACRO_CACHE=1 ./build/alien-run --lib-dir lib examples/alienpic/playground/build_playground.aln --out-dir dist/alienpic-playground` -> **PASS** (`--verify-ir --warn=non-exhaustive`, local `build/alien`, canonical sections, 0 imports in all 7 binaries, stripped, 0 host/compiler provenance substrings, `alien_os.wasm` exports ONLY `os_k_*`).
3. **E2E & proofs**: `./build/alien-run --lib-dir lib tests/web/alienpic_playground_e2e_test.aln dist/alienpic-playground`, `NODE_BIN=$(which bun) ./build/alien-run --lib-dir lib tests/web/alienpic_playground_e2e_test.aln dist/alienpic-playground`, and `lean bench/verify/playground/PlaygroundGuardProofs.lean`. **Groups 1-13** unchanged PASS.
   - **Group 14 (AlienOS Kernel Governance, VFS & AI One-Shot Security)**: `ERR_NOT_BOOTED`, duplicate-key JSON, non-monotonic `req_id`, `framed_ro` downgrade (`*k-framed-ro-locked*` + `HOST_FRAMED_RO`); negative pre-commit return leaves state untouched, `os_k_read(req_id)` retryable; `ERR_STALE_GEN`, `ERR_CAP_NON_DELEGABLE`, `ERR_UNTRUSTED_DURABLE_WRITE`; `revoke-obj` survives respawn until `supervisor_restore_defaults`.
   - Group 14 VFS: `..`, `.`, `//`, `\`, NUL, `> 256` B rejected, `/` list-only, `ERR_EROFS` on `/etc` & `/data/packs` subtrees, `(boot_id, expected_rev)` CAS, `revoke-obj o_vfs` blocks writes with Inspector usable.
   - Group 14 AI: `like_post` consumes one-shot `o_db` `WRITE` with full context (`explorer`, `db_incarnation`, `tx_id`, `backend_rev`, `llm_gen_id`, `ai_gen`); replay -> `ERR_CAP_REVOKED_SLOT`; tampered args/explorer/incarnation rejected; cancel in `EXECUTING` aborts pre-commit; `draft_caption` uses `o_ui_composer` and blocks double-click replay; `domain_begin_crash("alienai")` invalidates derived caps before `cap_consume`.
   - Group 14 framed/retention: shell allowlist, `(query :from posts :where (= caption "a)b;c"))`, raw-SQL rejection, `sql_render` export, starter previews (incl. after framed watchdog restart), 0 IndexedDB/Cache/localStorage writes; 150+ grant/revoke/transfer/crash cycles within limits with `< 8 KiB` snapshots; 52-bit saturation boundary.
   - **Group 15 (Staged Linear IPC Detachment & Live Crash/Supervisor Recovery)**: `ArrayBuffer.byteLength === 0` on detach, pre-detach throw -> `ipc_abort_move`, staging until `IPC_RELEASE`, `ipc_release_frame`, `TRAP ERR_MOVED` across multi-hop return, revoked `o_ipc_dw` blocks BEFORE `postMessage`.
   - Group 15 lifecycle for `aliendw`, `alienml`, `alienai`, `alienpic-ui`: real Worker termination, `domain_gen` bump, non-crashable targets (`kernel`/`init`/`vfs`/`workbench`/`shell`) rejected, lazy domains preserved, `.alndw` imports survive, zero active caps on recovery failure (`status="failed"`).
   - Group 15 `crashDomain("aliendb")` inside `withDbLock`: re-instantiates `alienpic_backend.wasm`, replays IndexedDB WAL + media; acknowledged likes and uploads survive; aborted IDB transactions never corrupt memory.
4. **Repo Gates**: `./build/alien-test --only 0` (Phase 0), `./build/alien-fmt --check examples/alien_os/*.aln examples/alienpic/playground/*.aln`, `./build/alien-run --lib-dir lib tools/scripts/sync-doc-links.aln --check`, `IP_HITS=0`, `git diff origin/main -- src/ lib/` empty, Profile B CSP + zero `innerHTML` scan, independent adversarial review (`APPROVE`).
5. **Live Deployment**: `/playground/` on `origin/gh-pages` (root `index.html`, `/alienpic/` untouched), live HTTP `200`.
