<p>
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/alien-web-banner-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/alien-web-banner-light.svg">
    <img src="assets/alien-web-banner-light.svg" alt="AlienWeb and AlienMVC: Verified Full-Stack Web Framework" width="440">
  </picture>
</p>

# AlienMVC User Guide (`mvc`)

**AlienMVC ([`lib/mvc/`](../lib/mvc/), 58 modules)** is a compile-time universal MVC framework across Web, AlienTouch (iOS/Android/Web PWA), Native Desktop, and AlienOS. It builds directly on [AlienWeb](web.md), [AlienDB](db.md), [AlienTouch](touch.md), [AlienOS](os.md), and [ACR](acr.md):

- **Compile-time macros**: hygienic macros (`defschema`, `defmodel`, `defmigration`, `defview`, `deflayout`, `deflive`, `defcontroller`, `defroutes`, `defapp`, `defadmin`, `defauth-tables`, `defauth`) expand into monomorphic `--strict-types` Alien code with zero runtime reflection, zero raw-HTML escape hatches, and zero external dependencies.
- **Compact application code**: on the matched feature-parity Multi-User Board benchmark ([`bench/web/mvc/`](../bench/web/mvc/README.md)), AlienMVC expresses the complete application in **211 LOC**, **2.1x smaller** than manual Raw AlienWeb (`437 LOC`), **2.4x smaller** than Go (`509 LOC`), and **1.9x smaller** than Bun/Node.js (`396 LOC`) and Python (`393 LOC`).

AlienMVC's pure state-transition invariants are modeled and checked by **143 public Lean 4.36.0 theorems** across 8 abstract models ([`bench/verify/mvc/AlienMvcSafety.lean`](../bench/verify/mvc/AlienMvcSafety.lean)) with zero `sorry`, zero `admit`, and zero custom axioms.

These proofs verify properties over abstract state-transition models rather than extracted Alien code; escaping, decoding, authentication, atomic DB commits, and broker mailbox serialization are explicit boundary assumptions.

For a top-level overview of building apps in Alien, start with the **[Alien App Builder Guide](app-builder.md)**; for architectural rationale and threat models, see [AlienMVC Design](designs/web/alien-mvc-design.md) and [Universal AlienMVC Design](designs/web/alien-mvc-universal-design.md).

---

---

## Headline Benchmarks (6-Arm Multi-User Board MVC Suite)

<p align="center">
  <picture><source media="(prefers-color-scheme: dark)" srcset="assets/bench/mvc-1-dark.svg"><source media="(prefers-color-scheme: light)" srcset="assets/bench/mvc-1-light.svg"><img src="assets/bench/mvc-1-light.svg" alt="AlienMVC M1: SSR Index (req/s)" width="390"></picture>
  <picture><source media="(prefers-color-scheme: dark)" srcset="assets/bench/web/mvc-2-dark.svg"><source media="(prefers-color-scheme: light)" srcset="assets/bench/web/mvc-2-light.svg"><img src="assets/bench/web/mvc-2-light.svg" alt="AlienMVC M2: JSON REST API (req/s)" width="390"></picture>
  <picture><source media="(prefers-color-scheme: dark)" srcset="assets/bench/mvc-3-dark.svg"><source media="(prefers-color-scheme: light)" srcset="assets/bench/mvc-3-light.svg"><img src="assets/bench/mvc-3-light.svg" alt="AlienMVC M3: Form POST Create (req/s)" width="390"></picture>
  <picture><source media="(prefers-color-scheme: dark)" srcset="assets/bench/web/mvc-4-dark.svg"><source media="(prefers-color-scheme: light)" srcset="assets/bench/web/mvc-4-light.svg"><img src="assets/bench/web/mvc-4-light.svg" alt="AlienMVC M4: Validation 422 (req/s)" width="390"></picture>
  <picture><source media="(prefers-color-scheme: dark)" srcset="assets/bench/web/mvc-5-dark.svg"><source media="(prefers-color-scheme: light)" srcset="assets/bench/web/mvc-5-light.svg"><img src="assets/bench/web/mvc-5-light.svg" alt="AlienMVC: Feature-Parity App LOC" width="390"></picture>
  <picture><source media="(prefers-color-scheme: dark)" srcset="assets/bench/web/mvc-6-dark.svg"><source media="(prefers-color-scheme: light)" srcset="assets/bench/web/mvc-6-light.svg"><img src="assets/bench/web/mvc-6-light.svg" alt="AlienMVC: Peak Read RSS (VmHWM)" width="390"></picture>
</p>

- **Full-Stack MVC Throughput & Footprint ([`bench/web/mvc/results.json`](../bench/web/mvc/results.json)):** Leads Go, Bun, Node.js, Python, and Rails/Django-class stacks across M1 SSR Index, M2 JSON REST API, M3 Form POST Create, and M4 `422` validation SSR while cutting app LOC and peak RSS.
- **Universal Verification:** Backed by **143** public machine-checked Lean 4.36.0 abstract-model theorems (`0 sorry`). Full testing, proof inventory, and per-arm metrics live in **[`docs/mvc-internals.md`](mvc-internals.md#13-benchmarks--performance-profile)**.

---

## 1. 60-Second Quickstart

Run from the repository root with `build/alien` available (see the [repository quickstart](../README.md#quickstart) if you need to build the compiler first).

### Run the Complete Real-Time Board Example

[`examples/mvc/alienmvc_board.aln`](../examples/mvc/alienmvc_board.aln) is a **195-LOC** full-stack board with MVCC models, forward-only migrations, CSRF-bound forms, auto-escaped SSR layouts, Bearer JSON API, and live SSE fan-out.

Note that compared to [`examples/web/alienweb_fullstack.aln`](../examples/web/alienweb_fullstack.aln) at `1,036 LOC`, the two examples cover different feature subsets: the board includes CSRF, JWT, and migrations, whereas the fullstack demo includes binary RPC, WebSockets, and Wasm static hosting:

```bash
./build/alien --acr --strict-types -O2 --lib-dir lib \
  --file examples/mvc/alienmvc_board.aln --out-elf /tmp/alienmvc-board

# Exercise real loopback HTTP + CSRF rejection + XSS escaping + SSE fan-out + Bearer API:
/tmp/alienmvc-board -- --self-test
# alienmvc_board self-test: PASS

# Start the live loopback server and print a 15-minute read-only Bearer token:
/tmp/alienmvc-board -- --print-token
```

### Scaffold a New Application with `alien-mvc`

Build the pure-Alien CLI scaffolder ([`tools/mvc/alien_mvc.aln`](../tools/mvc/alien_mvc.aln)) once via `make`:

```bash
make build/alien-mvc

# Create a starter MVC app (or --template web-api for a JSON-only API):
./build/alien-mvc new myboard --template mvc --dir /tmp
./build/alien-mvc routes --file /tmp/myboard/app.aln
./build/alien-mvc dev --file /tmp/myboard/app.aln --port 8080

# Code generators write checked Alien source to stdout:
./build/alien-mvc gen scaffold Article title:str body:str published:bool --table-id 10
./build/alien-mvc gen model Comment post-id:i64 body:str --table-id 11
./build/alien-mvc gen migration add-articles --version 2
./build/alien-mvc gen touch-schema Article title:str body:str --table-id 10
```

Custom applications that define `xa-cli-main` also support `./build/alien-mvc db:status --file app.aln` and `./build/alien-mvc db:migrate --file app.aln`.

### Generate and check OpenAPI artifacts

Use `alien-mvc gen openapi --file api_meta.aln` for OpenAPI 3.1 JSON, or `alien-mvc gen client --lang ts|aln --file api_meta.aln` for a client. The metadata is a plain top-level, pure Alien file that defines `mvc-openapi-cfg` returning `mvc.openapi/MvcApiCfg` (or select another entry with `--fn`).

Put reusable types and schemas in imported modules, one module per file. When routes live in an effectful app, pass `--routes-from app.aln` to copy its literal route tables and API field projections without running the app.

Redirect stdout to write the artifact, then run the same command with `--check <artifact>` in CI. The check compares exact bytes (including one final newline) to catch artifact drift. Use `mvc-openapi-conformance` with both the spec and emit options to validate recorded responses against the declared status, media type, and body shape.

- **Secret fields:** `:secret t` columns must use `:expose nil` and are omitted from request/response schemas and generated types.
  - Use `cs-errors->json-redacted` with the model's `-api-secret-names` to redact validation messages for secret fields (hand-written descriptions and runtime bodies are not scanned).
  - Private non-secret columns can appear in request schemas if permitted; only string fields with `(required)` are marked required on creation.
- **Serialization & REST inference:** `<model>s->json` serializers return bare arrays. REST inference is a convention rather than controller analysis, so bind operations that differ.
  - Strict mode (default) rejects unbound operations; non-strict mode omits them instead of guessing (for example, an HTML redirect does not inherit the JSON `create` contract).
  - TypeScript emits `number` for `int64`, so values outside the JavaScript safe integer range can lose precision.
- **Media-type conformance:** conformance checks the exact normalized media type. Shape-aware clients accept any JSON media type for JSON bodies and ignore the body of an empty success. Legacy object-only clients keep their original behavior (TypeScript throws `SyntaxError` for a non-JSON body; Alien's parser returns `Err`).
- **Serving policy:** serving is off by default. Use the same policy for both the JSON artifact and the explorer, passing verified caller and actual bound deployment facts.
  - Listing a safe session route as public is a documentation override, not an auth change; keep authenticated and development docs out of public static bundles.
  - Development serving requires a loopback bind, no trusted proxies, a loopback HTTP origin, and a verified operator (a port forward does not prove the caller is local or authenticated).

---

## 2. Architecture: Pure Core vs. Impure ACR Shell

AlienMVC enforces a strict compile-time split between a **100% pure core** (`--caps none --strict-types`: zero sockets, zero disk, zero actors) and a thin **impure ACR + storage shell** across `lib/mvc/`:

- **Zero-Dep Pure Leaf**
  - **Module**: [`core.aln`](../lib/mvc/core.aln)
  - **Effects / Caps**: `!pure` (imports ONLY `result`)
  - **Responsibility**: shared ADTs for native, AOT mobile & Wasm: `(BeforeOutcome ctx resp)`, `FieldErr`, `(Changeset a)`, `RawParams`, `PermittedParams`, `Page`, `RouteDoc`, `RepoErr`
- **Pure Core**
  - **Modules (schema & web)**: [`changeset.aln`](../lib/mvc/changeset.aln), [`schema.aln`](../lib/mvc/schema.aln), [`types.aln`](../lib/mvc/types.aln), [`params.aln`](../lib/mvc/params.aln), [`view.aln`](../lib/mvc/view.aln)
  - **Modules (forms, auth & tests)**: [`form.aln`](../lib/mvc/form.aln), [`session.aln`](../lib/mvc/session.aln), [`router.aln`](../lib/mvc/router.aln), [`controller.aln`](../lib/mvc/controller.aln), [`test_pure.aln`](../lib/mvc/test_pure.aln)
  - **Modules (admin console core)**: [`admin_core.aln`](../lib/mvc/admin_core.aln) (also `--target wasm32`)
  - **Modules (AlienLive)**: [`live_core.aln`](../lib/mvc/live_core.aln), [`live_diff.aln`](../lib/mvc/live_diff.aln) (also `--target wasm32`)
  - **Modules (SaaS auth core)**: [`auth_cbor.aln`](../lib/mvc/auth_cbor.aln), [`auth_core.aln`](../lib/mvc/auth_core.aln), [`auth_mfa_core.aln`](../lib/mvc/auth_mfa_core.aln), [`auth_oidc.aln`](../lib/mvc/auth_oidc.aln) (also `--target wasm32`)
  - **Effects / Caps**: `!pure` (`--caps none`)
  - **Responsibility**: `defschema`, validation, bounded request decoding, `defview`/`deflayout`, CSRF forms, HKDF/AEAD/CSRF codecs, `defroutes` + `BearerScopeTable`, `defcontroller` + `mvc-dispatch-pure`, socket-free test client
- **Impure ACR & Storage Shell**
  - **Modules (storage, streams & live)**: [`migrate.aln`](../lib/mvc/migrate.aln), [`model.aln`](../lib/mvc/model.aln), [`stream.aln`](../lib/mvc/stream.aln), [`stream_live.aln`](../lib/mvc/stream_live.aln), [`live_registry.aln`](../lib/mvc/live_registry.aln), [`live.aln`](../lib/mvc/live.aln)
  - **Modules (jobs, app, admin & auth)**: [`job.aln`](../lib/mvc/job.aln), [`app.aln`](../lib/mvc/app.aln), [`admin.aln`](../lib/mvc/admin.aln), [`auth_session.aln`](../lib/mvc/auth_session.aln), [`auth_flows.aln`](../lib/mvc/auth_flows.aln), [`test_acr.aln`](../lib/mvc/test_acr.aln)
  - **Effects / Caps**: `!io !actors !fs !fs-ro !try`
  - **Responsibility**: `DiskDb` + `defmigration`, `defmodel` + data-only delta-replicated `MvcRepo`, typed `StreamBroker` + SSE + `/mvc/stream.js`, expiry-fenced durable jobs & cron, `mvc-serve` + HTTP/1.1 keep-alive + graceful drain, loopback test fixtures

Key engineering invariants across every `lib/mvc/` module:

- **Zero generated imports & hygienic macros**: every emitted reference is fully qualified (`mvc.core/Changeset`, `web.html/html-sb-open`, etc.); caller files predeclare imports.
- **Zero closures across actor boundaries**: `MvcRepo`, `StreamBroker`, and `mvc.job` communicate exclusively via pure data ADTs (`RepoWriteOp`, `ReadSubOp`, `StreamOp` with materialized `SafeHtmlFragment`, `JobInsert`).
- **Zero hand-rolled cryptography**: all HKDF, ChaCha20-Poly1305 AEAD cookies, BREACH-masked CSRF HMACs, and HS256/HS512/Ed25519 JWT checks delegate directly to `crypto`, [`web.mw`](../lib/web/mw.aln), [`web.auth`](../lib/web/auth.aln), and `webauth`.

---

## 3. Pure Schemas, Models & Delta-Replicated `MvcRepo`

### `defschema` & `defmodel`

[`mvc.schema`](../lib/mvc/schema.aln) compiles pure schema definitions with **zero** `web.*` or `acr_*` imports. [`mvc.model`](../lib/mvc/model.aln) wraps `defschema` with `defmodel` to generate typed `MvcRepo` CRUD, indexed queries, and batch association preloaders:

```lisp
(mdl/defmodel Comment
  (:table-id 11)
  (:pk id i64 :auto t :expose t)
  (:col post-id i64 :permit (create) :expose t :index :ordered)
  (:col author str  :permit (create) :expose t :validate ((required) (length 1 64)))
  (:col body str    :permit (create) :expose t :validate ((required) (length 1 500))))

(mdl/defmodel Post
  (:table-id 10)
  (:pk id i64 :auto t :expose t)
  (:col title str         :permit (create update) :expose t   :validate ((required) (length 1 140)))
  (:col body str          :permit (create update) :expose t   :validate ((required) (length 1 2000)))
  (:col author-id i64     :permit ()              :expose t   :index :ordered)
  (:col internal-note str :permit ()              :expose nil :default "staff-only")
  (:col created-at i64    :permit ()              :expose t   :index :ordered)
  (:unique-index title)
  (:has-many comments Comment :fk post-id))
```

Compile-time guarantees enforced by `defschema` / `defmodel`:

- **Mandatory opt-in `:permit (...)` and `:expose t|nil`**: omitting either on any non-PK column is a **compile-time macro error**.
  - `post-permit-create` and `post-permit-update` drop unpermitted parameters (eliminating mass assignment) and fail closed with `400` on duplicate scalar keys.
  - `post->json` and `posts->json` serialize **only** `:expose t` columns into a single pre-sized buffer, so `internal-note` can never leak into JSON APIs.
- **Key and column metadata**: `(post-pk-auto-p)` returns the `:auto` flag of the `:pk` clause (a sequence key versus a caller-chosen one), and `post-changeset-update-only existing permitted cols` assigns, type-checks and validates only the listed update-permitted columns, keeping every other column of `existing`.
- **Identifier & collision hygiene**: column names must match `[a-z][a-z0-9-]*`, cannot start with `u-` or `_` (keeping HTML `u-` normalization injective), and macro expansion rejects any duplicate generated function/accessor symbol.
- **Automatic `row-ver` optimistic CAS**: every schema gains an unpermitted, unexposed `(row-ver i64)` column initialized to `1` on create and incremented atomically on every update.
  - `post-changeset-update` records `expected-ver`, and `post-update!` / `post-destroy!` send a `RowPrecondition` checked atomically inside the `MvcRepo` write transaction, failing closed with `RepoErrConflict` (`409`) on concurrent overwrites or ownership races:

```lisp
;; Optimistic CAS update: fails closed with RepoErrConflict (409) if another writer updated row-ver first.
(match (post-find repo id)
  ((res/Err e) (ctl/render-repo-err ctx e))
  ((res/Ok existing)
   (match (post-permit-update (mvc/mvcctx-body-params ctx))
     ((res/Err e) (ctl/render-status 400 (core/param-err-msg e)))
     ((res/Ok fields)
      (let ((cs (post-changeset-update existing fields)))
        (if (not (chg/cs-valid-p cs))
          (ctl/render-json 422 (chg/cs-errors->json cs))
          (match (post-update! repo id cs)
            ((res/Ok updated) (ctl/render-json 200 (post->json updated)))
            ((res/Err e) (ctl/render-repo-err ctx e)))))))))
```
- **Writer-owned uniqueness**: `TableMeta` registers unique columns at startup; the `MvcRepo` Writer checks uniqueness atomically against the live transaction batch instead of trusting caller-supplied checks.

### Pure Changeset Validators (`mvc.changeset`)

Changesets carry `(model-tag, op-kind, expected-ver, data, errors, valid)` where `valid` is true iff `errors` is empty and adding any error irreversibly clears `valid`.

Built-in combinators: `validate-required`, `validate-length` (bytes), `validate-utf8-length`, `validate-range-i64`, `validate-inclusion`, `validate-format` (linear-time `regex`, capped at `256 B` pattern / `16 KiB` input), `validate-custom`, and `cs-errors->json`.

### Data-Only `MvcRepo`, `O(|ops|)` Delta Replication & `AmortizedLease`

`MvcRepo` separates writes and reads cleanly without copying full `DbSnap` trees per commit:

- **1 Writer Actor** exclusively owns `DiskDb`, executes `RepoWriteOp` batches atomically (`OpPutRow`, `OpDelRow`, `OpAllocSeq`, `OpInsertOutboxJob`, `OpBumpStreamWatermark`, `OpRevokeSid`, `OpBumpUserEpoch`, job/cron ops), and pushes only the compact **`O(|ops|)` committed delta** to each Reader Actor.
- **`R = 0..4` Reader Actors**: each Reader applies incoming deltas to its local `DbSnap` and maintains an [`web.data/AmortizedLease`](../lib/web/data.aln), avoiding per-request `LeaseAuthority` actor round-trips while still fencing stale reads.
  - Callers needing strict read-your-writes pass the committed `tx-id` via `post-find-at` or `repo-compound-read-at`.
- **Bounded `O(log N + limit)` scans & startup FK checks**:
  - Pagination (`post-paginate-after repo after-pk lim`) uses exclusive keyset scans capped at `1..200` rows.
  - `:has-many` preloaders (`post-preload-comments`) use ordered FK indexes (`SubPreloadByFk`, serving dense parent key sets with a single grouped range scan) verified at startup, failing closed at boot if an FK index is missing.
  - `SubIndexRangeAfter (table-id idx-name lo hi after-val after-pk limit)` is a keyset page over an ordered index: rows strictly after `(after-val, after-pk)` in `(val, pk)` order inside `[lo, hi]`, so a page can continue inside one value (never cached).
- **Writer-side expiry (`OpAssertNotExpired table-id pk col-idx`)**: refuses the whole batch with `DbErrConflict "expired pk=<pk>"` unless the row exists and its `DbInt` Unix-seconds column satisfies `0 <= v <= 2^50` with the Writer clock at or before `1000 * v`.
  - The clock is sampled when the op executes (including under `repo-set-test-clock-ms!`); the op writes nothing and works in ordinary, grouped, and pinned batches.
- **Fail-closed `DiskDb` fencing**: after every `disk-db-exec-txn-checked`, Writer adopts the returned `DiskDb` handle on **both** `DiskTxnOk` and `DiskTxnErr` and checks `diskdb-fenced-p`. Once fenced, all subsequent writes return `Err(RepoErrFenced ...)` (`503`) until operator recovery.

---

## 4. Forward-Only Migrations & Durability (`mvc.migrate`)

Because [`db.store`](../lib/db/store.aln) enforces fixed schema arity per table ID, AlienMVC v1 uses **strictly forward-only migrations** (new-table and copy-and-switch).

System table IDs `1..9` are reserved (`1` `_mvc_migrations`, `2` `_mvc_seq`, `3` `_mvc_jobs`, `4` `_mvc_job_dlq`, `5` `_mvc_cron_state`, `6` `_mvc_revoked_sids`, `7` `_mvc_user_epochs`, `8` `_mvc_stream_watermarks`, `9` reserved); user models must use `table-id >= 10`.

```lisp
(mig/defmigration m-board-init (:version 1) (:schema-key "board-posts:v1")
  (:up (lambda ((tx db/DbTxn)) -> (res/Result db/DbTxn dbt/DbErr)
         (db/db-txn-create-table tx (post-schema)))))
```

- **Macro-time SHA-256 checksums**: `defmigration` hashes `(version, schema-key, up-form)` at compile time.
  - `migrate-up!` runs directly on `DiskDb` at boot **before** spawning `MvcRepo` (zero closures cross actors) and fails closed on duplicate versions, out-of-order versions below the highest applied watermark, or checksum drift on an already-applied version.
- **Torn-WAL rollover & recovery**: `DiskDb` persists `ADBM`/`ADBC`/`ADBW` v1 checkpoints and CRC-checked WAL frames with auto-checkpointing (`MVC-DEFAULT-CKPT-THRESH = 4 MiB`), truncating torn trailing frames cleanly on reopen and fencing on I/O errors.
- **Honest durability modes**:
  - `DurableTier2Sync`: `fdatasync` per commit (power-loss durable).
  - `DurableWalBuffered`: WAL writes buffered by OS (survives process crash, not power loss).
  - `DurableMemory`: volatile in-memory only (tests, ephemeral demos, and benchmarks).

---

## 5. Compile-Time Views, Layouts & CSRF Forms

[`mvc.view`](../lib/mvc/view.aln) compiles flat `:keyword` S-expressions into compiled `html-sb-run` builder programs over [`web.html/SafeHtmlBuilder`](../lib/web/html.aln) with zero reader changes and zero raw-HTML escape hatches:

```lisp
(v/deflayout app-layout ((page-title str) (csrf str) (scripts html/ScriptManifest) (nonce str))
  (:doctype)
  (:html :lang "en"
    (:head (:meta :charset "utf-8") (:title page-title))
    (:body
      (:main (:h1 page-title) (:live-root (:yield)))
      (:json-script "aw-csrf" (json/quote-str csrf))
      (:bootstrap mvc-stream scripts nonce))))

(v/defview post-list-view ((posts (list Post)))
  (:section :class "posts"
    (:for (p Post) posts
      (:article :class "post-card" :id (cat "post-" (str (post-id p)))
        (:h2 (:a :href (cat "/posts/" (str (post-id p))) (post-title p)))
        (:p :class "meta" "Post #" (:int (post-id p)))
        (:p (post-body p))))))
```

### Structural Safety Guarantees

- **Portable + Web-only forms**: portable forms (`:<tag>`, `:text`, `:int`, `:if`, `:when`, `:let`, `:let*`, `:for`, `:frag`) are shared with mobile view lowering; web-only forms (`:embed`, `:yield`, `:live-root`, `:json-script`, `:bootstrap`) stay strictly in `mvc.view`.
- **Compile-time & runtime XSS defense**: disallowed tags (`:script`, `:style`, `:iframe`, `:svg`, `:math`, `:object`) and event attributes (`:onclick`, `:onload`, `:style`) are rejected at macro expansion time.
  - Children inside void elements, element children inside RCDATA (`:title`, `:textarea`), and statically visible nested `:form` or nested interactive (`:a`/`:button`) elements are also rejected at macro expansion time.
- **Unconditional `"u-"` DOM-clobbering prefix**: `:id`, `:name` (except `<meta name="viewport">`), and `<label :for>` unconditionally prepend `"u-"`, preventing user input from colliding with reserved `#aw-live-root` or `aw-*` JSON script IDs.
- **Pre-seal `html-sb-embed` & sticky 16 MiB byte cap**:
  - `SafeHtml` computes metadata (`max-depth`, `has-doc-root`, `contains-form`, `contains-interactive`, `script-ids`, `has-dup-script-id`, `has-live-root`) uniformly across all three minting paths.
  - Refusing an unsafe embed is an exact no-op; hitting `HTML-MAX-BUILDER-BYTES` (16 MiB) sets sticky `overflowed = t` while still emitting every pre-reserved closing tag so output remains balanced and `<= 16 MiB`.
- **Opaque `SafeHtmlFragment`**: `html/safehtml-to-fragment` seals closure-free, doc-root-free fragments (`<= 256 KiB`, depth `<= 128`) safe for ACR actor `send` and live stream patches.
- **CSRF-bound forms (`mvc.form`)**: `form-open` restricts form actions to single-slash local paths, injects hidden `u-_csrf` (and hidden `u-_method` for `PATCH`/`PUT`/`DELETE`), and pairs with `form-label`, `form-text-input`, `form-textarea`, `form-checkbox`, `form-field-errors`, `form-submit`, and `form-close`:

```lisp
;; Render a CSRF-bound form with inline Changeset validation errors (safe for 200 and 422 re-renders).
(def- render-post-form ((cs (core/Changeset Post)) (title-val str) (body-val str) (csrf str)) -> html/SafeHtml
  (let* ((b0 (form/form-open (html/html-builder-new) "/posts" "POST" csrf))
         (b1 (form/form-text-input (form/form-label b0 "title" "Title") "title" title-val))
         (b2 (form/form-field-errors b1 cs "title"))
         (b3 (form/form-textarea (form/form-label b2 "body" "Body") "body" body-val))
         (b4 (form/form-field-errors b3 cs "body")))
    (html/html-sb-finish (form/form-close (form/form-submit b4 "Publish")))))
```

---

## 6. Routing, Controllers & Mandatory Security Pipeline

### Declarative Routes (`mvc.router`)

```lisp
(rt/defroutes app-routes ((s app/MvcServices)) (:effects !io !actors)
  (:get "/" (PostsCtrl index) :as root)
  (:resources "/posts" PostsCtrl :only (index show create update destroy)
    (:nested (:resources "/comments" CommentsCtrl :only (create destroy))))
  (:scope "/api/v1" :prefix "api" :format :json :auth :bearer
    (:resources "/posts" ApiPostsCtrl :only (index show create))))
```

`defroutes` compiles routes into [`web.router`](../lib/web/router.aln)'s radix trie (`:id<i64>` 1-18 ASCII digits, `:slug<str>` single-decoded non-empty segment, `HEAD` fallback to `GET`) plus a pure `BearerScopeTable`.

Macro expansion enforces that `:auth :bearer` and `:auth :session` prefixes never overlap, so path-first auth mode is identical to the matched `RoutePolicy.auth-mode` for every route.

### Controllers, `before-action` Hooks & Content Negotiation (`mvc.controller`)

```lisp
;; Halt unauthenticated mutating actions before the action body runs.
(def- require-user ((ctx mvc/MvcCtx)) -> mvc/MvcBeforeOutcome
  (if (null (mvc/ctx-user-id ctx))
    (mvc/mvc-halt (ctl/render-status 401 "Authentication required"))
    (mvc/mvc-continue ctx)))

(ctl/defcontroller PostsCtrl ((s app/MvcServices))
  (:before require-user :except (index))

  (:action index ((ctx mvc/MvcCtx)) -> mvc/MvcResp (!io !actors)
    (let ((repo (app/mvcservices-repo s)))
      (match (post-paginate-after repo 0 50)
        ((res/Err e) (ctl/render-repo-err ctx e))
        ((res/Ok ps)
         (ctl/respond-to ctx
           (:html (ctl/render-page ctx (app-layout "Posts" (mvc/ctx-csrf ctx)
                    (app/mvcservices-scripts s) (web/reqenv-nonce (mvc/mvcctx-env ctx))
                    (post-list-view ps))))
           (:json (ctl/render-json 200 (posts->json ps))))))))

  (:action create ((ctx mvc/MvcCtx)) -> mvc/MvcResp (!io !actors)
    (match (post-permit-create (mvc/mvcctx-body-params ctx))
      ((res/Err e) (ctl/render-status 400 (core/param-err-msg e)))
      ((res/Ok permitted)
       (let* ((uid (or (mvc/ctx-user-id ctx) 0))
              (now (web/reqenv-now-unix (mvc/mvcctx-env ctx)))
              (cs (post-changeset-create permitted uid now)))
         (if (not (chg/cs-valid-p cs))
           (let ((tv (core/permitted-get-or permitted "title" ""))
                 (bv (core/permitted-get-or permitted "body" "")))
             (ctl/respond-to ctx
               (:html (ctl/render-page-status 422 ctx (render-post-form cs tv bv (mvc/ctx-csrf ctx))))
               (:json (ctl/render-json 422 (chg/cs-errors->json cs)))))
           (match (post-create! (app/mvcservices-repo s) cs)
             ((res/Err e) (ctl/render-repo-err ctx e))
             ((res/Ok created)
              (ctl/respond-to ctx
                (:html (ctl/redirect-with-flash (cat "/posts/" (str (post-id created)))
                         (mvc/FlashNotice "Post created.")))
                (:json (ctl/render-json 201 (post->json created))))))))))))
```

`(:before require-user :except (index show))` expands inline at compile time into nested `(match (require-user ctx) ((core/BeforeHalt r) r) ((core/BeforeContinue ctx1) ...))`.

This eliminates runtime hook tables and reflection while matching the short-circuit property proved over the abstract chain model in Lean Model 4 (`BeforeActionFailClosed`).

### Fixed 5-Stage Non-Removable Request Pipeline

Every HTTP request passes through one fixed pipeline in [`mvc.app`](../lib/mvc/app.aln) + [`mvc.controller`](../lib/mvc/controller.aln):

1. **Header & Host Hygiene**: verifies canonical `Host` and rejects duplicate singleton headers (`Host`, `Origin`, `Sec-Fetch-Site`, `Content-Type`, `Content-Length`, `Authorization`, `X-CSRF-Token`) with `400`.
2. **Path-First Auth Mode & Pre-Body Gate**:
   - On `:auth :bearer` prefixes: never touches cookies, never applies `_method`, and defers body parsing until after Bearer JWT verification succeeds.
   - On `:auth :session` routes: mutating requests (`POST`/`PUT`/`PATCH`/`DELETE`) with a body must pass 3-check `Origin`/`Sec-Fetch-Site` AND present a valid session cookie **before** body reading/parsing (blocking unauthenticated upload DoS).
     - Form/query decoding validates UTF-8 first, strips at most one leading `"u-"`, rejects `"u-k"` + `"k"` spelling conflicts and duplicate `_csrf`/`_method` with `400`, and rejects multi-value scalar lookups (`len > 1`) with `400`.
     - Hidden `_method` applies **only** to session `POST` forms and **only** for exact `"PATCH"`, `"PUT"`, or `"DELETE"`.
3. **Route Match**: resolves `(route-id, path-params, RoutePolicy)` without invoking the action; `path`, `query`, and `body` parameters live in three separate namespaces so query/body inputs never shadow `:id` or authenticated `ctx-user-id`.
4. **Mandatory Auth & CSRF Gate**:
   - `:auth :bearer` verifies `Authorization: Bearer` via pinned `web.mw/jwt-profile-verify` (`PinHs256`, `PinHs512`, or `PinEd25519`), then parses the bounded body (`json/parse-unique` with nesting depth `<= 32` for JSON).
   - `:auth :session` opens the ChaCha20-Poly1305 AEAD cookie (`<= 2,000 B`, immutable `abs-exp`), verifies `user.epoch == cookie.ep` and `sid` not in `_mvc_revoked_sids` on a synchronized Reader.
     - On **any** mutating method, it enforces the 3-check Fetch Metadata / Origin rule AND verifies the 64-byte BREACH-masked CSRF token via `web.mw/csrf-verify-token` (rejecting coalesced/conflicting tokens with `400`, missing/invalid tokens with `403`).
5. **Inlined `before-action` Chain -> Controller Action -> Cookie Seal**:
   - `redirect-to` / `redirect-with-flash` enforce `mvc-safe-local-redirect-p` (`1..4096 B`, single leading `/`, zero `\` and zero C0/DEL bytes, falling back fail-closed to `"/"`); external redirects require `redirect-external-allowlisted` with canonical `https://` origin matching.
   - `respond-to` negotiates HTML vs JSON using route `:format` and RFC 9110 `Accept` weights (`q=0` exclusion).
   - **Login rotation & immediate revocation**: on login, call `sess/session-rotate-id` to issue a fresh 16-byte CSPRNG `sid` and matching `ctx-csrf` token (defeating login-CSRF).
     - On logout or role demotion, `mdl/repo-revoke-sid!` and `mdl/repo-bump-user-epoch!` synchronously flush a `RevokeBarrier` to every Reader Actor and `StreamBroker` before returning HTTP `200`/`303`.

### Single-Call Application Boot (`mvc.app`)

`app/mvc-serve` (or the `app/defapp` macro / `app/mvc-serve-with-jobs` when background workers are configured) wires the entire runtime stack from one `MvcAppCfg` record.

It initializes preflight checks, `DiskDb`, forward-only migrations, nonce-epoch allocation, `MvcRepo`, `StaticBundle`, `StreamBroker`, `DrainCoord`, HTTP/1.1 keep-alive connections (capped at 1,000 requests/connection for nonce-slot bounds), and `SO_REUSEPORT` acceptors:

- **`port`, `origin`:** Listening TCP port (`0` for ephemeral loopback) and canonical browser origin (e.g., `"https://board.example.com"`)
- **`db-dir`, `durability`:** Data directory and `DurableTier2Sync` / `DurableWalBuffered` / `DurableMemory`
- **`secret`, `dev-ephemeral-secret`:** `>= 32` raw bytes master secret; keep `dev-ephemeral-secret = nil` in production
- **`key-id`, `provision-key-id`:** Active HKDF key ID (`[A-Za-z0-9_-]{1,64}`); set `provision-key-id = t` once when rotating to a new `key-id`
- **`readers`, `acceptors`:** Delta-replicated Reader Actors (`0..4`, typically `2..4`) and `SO_REUSEPORT` listener actors (`1..W`)
- **`migrations`, `tables`:** Ascending `MigrationDef` list and model `TableMeta` list (enabling writer-owned uniqueness & startup FK checks)
- **`jwt`, `streams`, `rate`, `jobs`:** Optional `JwtProfile`, `MvcStreamCfg`, `RateLimitCfg`, and `MvcJobsCfg`
- **`trusted-proxies`, `assets`, `gzip`:** `web.proxy/TrustedProxyCfg`, in-memory static `MvcAsset` entries, and BREACH-safe non-cookie `mw-gzip` toggle

---

## 7. Typed Live Streams (`mvc.stream`)

[`mvc.stream`](../lib/mvc/stream.aln) delivers real-time server-rendered DOM patches over SSE without client-side SPA frameworks or raw-HTML strings:

- **Typed `StreamBroker` & `SafeHtmlFragment`**: `StreamOp` carries `(channel, seq, action, target-id, frag)` where `action` is `StreamAppend`, `StreamPrepend`, `StreamReplace`, `StreamUpdate`, or `StreamRemove`.
  - Non-remove actions require an opaque materialized `SafeHtmlFragment` (`<= 256 KiB`, zero closures) and a validated `u-`-prefixed `target-id`.
- **Contiguous DB watermarks & 4-case gap-free resync**: domain writes atomically bump `(channel -> seq)` in `_mvc_stream_watermarks` (`OpBumpStreamWatermark`). `StreamBroker` maintains per-channel `(broker-seq, 256-op ring buffer)` and handles all four attach cursor cases cleanly:
  1. `after_seq == broker_seq`: attach live for `broker_seq + 1 ...`.
  2. `after_seq > broker_seq`: attach live and skip already-covered ops until `broker_seq` catches up.
  3. `after_seq < broker_seq` and `[after_seq + 1 .. broker_seq]` is in the 256-op ring: replay missing ops in order.
  4. Range evicted or broker gap detected: emit `event: mvc-resync` with `min_snap_seq`; client fetches `GET /mvc/stream/snapshot?channel=...&min_seq=...` (atomic cursor + fragment from one `DbSnap`) and re-attaches with a fresh single-use `AttachGrant` from CSRF-protected `POST /mvc/stream/grant`.
- **Synchronous revocation & viewer-neutral partials**:
  - `StreamRevoke(uid, min-valid-epoch, revoked-sid)` updates `StreamBroker`'s revocation ledger, disconnects matching active streams, and blocks in-flight attaches using stale epochs or revoked SIDs.
  - Broadcast partials never embed a writer's CSRF token; `/mvc/stream.js` reads each viewer's own token from `<script type="application/json" id="aw-csrf">` and parses incoming patches inside `<template>` on an inert `HTMLDocument` with a strict allowlist clone targeting `#aw-live-root` only.

### Publishing Commit-Atomic Live Patches

```lisp
;; Commit the row and bump the channel watermark in ONE atomic MvcRepo write batch:
(match (mdl/repo-write-batch-sync (app/mvcservices-repo s) nil
         (list (mdl/OpPutRow (post-table-id) (post->dbrow row) (post-table-id))
               (mdl/OpBumpStreamWatermark "board")))
  ((res/Err e) (ctl/render-repo-err ctx e))
  ((res/Ok w)
   (match (mdl/writebatchresult-allocated-ids w)
     ((list id seq)
      (match (html/safehtml-to-fragment (post-item-view (post-with-id row id)))
        ((res/Ok frag)
         (let ((b (app/mvcservices-broker s)))
           (if (not (null b))
             (match (mvc/stream-op-make "board" seq (mvc/StreamAppend) "u-posts" frag)
               ((res/Ok op) (stream/stream-publish b op))
               ((res/Err _) nil))
             nil)))
        ((res/Err _) nil)))
     (_ nil))
   (ctl/redirect-with-flash "/" (mvc/FlashNotice "Post added."))))
```

If a process pauses or drops the in-memory `stream-publish` call after committing to `DiskDb`, `mvc.app`'s 15-second maintenance sweep compares `_mvc_stream_watermarks` against `StreamBroker` and emits `event: mvc-resync`, repairing every connected viewer without ever replaying the database write.

### Opt-In Live-NS Brokers (`mvc.stream_live`, AlienLive Foundations)

A broker started by `stream-broker-start` behaves exactly as above for every channel, including app channels named `lv:*`. AlienLive switches the runtime's broker to **live-ns** once, before any live traffic, with [`mvc.stream_live`](../lib/mvc/stream_live.aln):

- **Enablement:**
  - `stream-broker-enable-live-ns! brk (stream-broker-opts-live-default)` validates `StreamBrokerOpts`: 72-op rings, 4 subscribers/channel, 1,024 records, 72-frame / 512 KiB subscriber credits, and attach/revoke windows of 1,024 and 256.
  - It enforces a lane mailbox estimate at most half of `ALIEN_ACR_MAX_MBOX` (read from `/proc/self/environ` at NUL-delimited boundaries, failing closed if malformed), purges generic `lv:` grants, subscribers (`SubRevoked`), and channels in one message, and refuses a second call (`stream-broker-start-opts` starts and enables in one step).
- **Live lane:**
  - One dedicated actor owns all `lv:` state. Sessions register an active-incarnation record via `stream-live-register` (refused if fenced by the revocation ledger, and retired automatically when the registering actor exits).
  - Grants are minted only through `stream-grant-mint-live` (record, tenant, and binding checked; generic `POST /mvc/stream/grant` can no longer mint `lv:` channels; `stream-grant-mint-live-ex` answers `'minted`, `'refused`, `'timeout`, or `'unsent`).
  - Sessions publish batches of up to 64 ops and 256 KiB framed via `stream-publish-live`, and retire via quiescent `stream-live-tombstone` (`'quiesced` only after every writer acknowledged `SubRevoked` or exited; `'timeout` otherwise).
  - `stream-live-probe` returns the lane's cumulative idempotent answer for a session's last call, every client call sends inside `xa-try` (a dead or full lane refuses rather than crashes), and `stream-live-opts` exposes the active options for `live-registry-start`.
- **Frames:** `lv:` frames on a live-ns broker use `event: live-patch` (`stream-op->sse-bytes-ex`); two-argument `stream-op->sse-bytes` and all other frames keep `event: mvc-op`. The `attrs` action (`StreamSetAttrs`) is valid only on `lv:` channels and is never fanned out by a default broker.

### AlienLive: Server-Driven Reactive Views (`deflive`, `mvc.live`)

AlienLive keeps a view's authoritative state on the server in one session actor per `(uid, sid, mount)`. It sends the browser only minimal keyed patches of server-rendered `SafeHtml` fragments as `event: live-patch` frames on a private, HMAC-tagged `lv:` channel, adding no bundler, client framework, or new long-lived HTTP path.

Run the complete self-testing example [`examples/mvc/alienmvc_live.aln`](../examples/mvc/alienmvc_live.aln):

```bash
build/alien --acr --strict-types -O2 --lib-dir lib --file examples/mvc/alienmvc_live.aln --run main
# ALIENMVC LIVE EXAMPLE PASSED
# 42
```

- **The view (from the example):** `:handle` and `:render` are pure; `:commit` is the single atomic side effect (one repository write batch), run only after the candidate render is validated and diffed.
  - `deflive` generates the closed event ADT (`TodoLiveAdd`, `TodoLiveToggle`, `TodoLiveRemove`), the literal schema, a static decoder, and `TodoLiveCtrl` with `mount`, `event`, `render`, and `grant` actions.

```lisp
(live/deflive TodoLive
  (:deps (d AppDeps))
  (:services appdeps-svc)
  (:registry appdeps-live)
  (:before require-login)
  (:state TodoState)
  (:max-state-bytes 32768 todo-state-bytes)
  (:max-render-bytes 65536)
  (:init todo-init)
  (:events (add ((title (str 200))))
           (toggle ((id (i64 1 9007199254740991))))
           (remove ((id (i64 1 9007199254740991)))))
  (:handle todo-handle)
  (:commit todo-commit)
  (:render todo-render))
```

- **The route clause:** `(:live "/seg" Name [:as helper])` inside `defroutes` (one literal segment) expands under the enclosing `:scope` to four `'session` rows: `GET <scope>/seg` (mount) plus JSON endpoints `POST <scope>/_live/<mount>/event`, `GET <scope>/_live/<mount>/render`, and `POST <scope>/_live/<mount>/grant`.
  - The mount id is the lowercase view name with `-` mapped to `_` (`todolive`). Duplicate mount ids or clauses inside non-`'session` scopes (such as `:auth :bearer`) fail at compile time; `:prefix` renames only the route helpers (`todo-path`, `todo-live-event-path`, etc.).

```lisp
(rt/defroutes app-routes ((deps AppDeps)) (:effects !io !actors !try !fs-ro !fs)
  (:get "/" home :as home)
  (:post "/login" login :as login)
  (:scope "/app"
    (:live "/todo" TodoLive :as todo)))
```

- **Clauses:**
  - `(:deps (d T))` sets the single controller dependency (default `((s app/MvcServices))`); `(:services f)` and `(:registry f)` are static accessors; `(:before f ...)` forwards verbatim to `defcontroller`.
  - `(:guard g a ...)` calls `(g (a d) ... svc ctx)` before every action; a halt **fences the mount first** (sending its response only after quiescent retirement, or `503` with `Retry-After: 1`). `(:tenant f)` returns `(? str)` and `nil` fences the mount and answers `403`.
  - Event fields support `(str N)` (`1 <= N <= 1024`), `(i64 lo hi)` (within `+-(2^53 - 1)`), `bool`, and `(enum "a" ...)`, up to 32 actions and 8 fields each.
  - Each clause appears at most once (except `:before`), unknown clauses fail at expansion, and raises in `:handle`, `:size`, `:render`, or `:commit` return `500` and retire the session (queued calls `404`, record tombstoned, `LrGone`).
- **Closed HTML grammar:**
  - `mvc.live_core/live-snapshot` checks every tree against one closed HTML grammar shared with the browser: body tags, strict parent/child tags (`tr` only under table sections, `li` only under lists, explicit `tbody`, no bare `table`-to-`tr` nesting), and HTML Standard `p`-closing tags refused below an open `p` or heading even through phrasing elements.
  - Disallows nested `a`, `button`, or `form`, restricts `u-` names to form controls, `for` to `label`, `href` to `a`, and `src` to `img`, blocks raw `data-lv-*`, `on*`, `style`, and URL attributes elsewhere, and reserves `u-lv-` ids for regions and slots. Apps write `for "u-..."` explicitly; the builder prefixes `id` and `name`.
- **Events:** the browser sends `_lv_inst`, `_lv_aid`, `_lv_seq`, and `_lv_a` with the fields.
  - The controller validates the schema before any actor runs (`400`, `422`), the registry applies per-session GCRA (`429`), and the session checks incarnation (`404`), a 16-entry action-id replay cache (original `200`), and `_lv_seq = ev + 1` (`409 {"ev":E}`). Retried actions preserve their serialized body so lost replies never double-commit.
- **Boot on the H1 socket host:**
  - Because only `mvc-serve-routes` (and `mvc-serve*`) serves `GET /mvc/stream`, AlienLive apps boot via `live/live-serve-routes cfg routes live-cfg dispatch`. It spawns a 1-slot `BootCell`, starts the host (`503` until `BootReady`), enables live-ns on the broker, starts the registry, and flips to `BootReady`.
  - Set `MvcAppCfg :streams` to `(live/live-stream-cfg key ...)` (deriving the 32-byte key from the app secret under label `aw8/live-mac`) and include `(live/live-assets)` (`/static/alien_live.js`, `/static/alien_live_ev.js`) in `:assets`. Stop with `live/live-app-stop`.
- **Capacity and retirement:**
  - `live-cfg-default` admits 512 sessions (128 anonymous), 8 per principal, and 256 per tenant within 64 MiB (capping anonymous sessions at half of slots and bytes so cookie-less floods cannot starve logged-in tenants).
  - Binding changes, `nil` tenants, guard halts, `live-registry-revoke-sid!` / `-uid!` (wire `live-revoke-hook` into logout), drains, and crashes retire sessions quiescently: broker records tombstone immediately, `LsStop` guarantees no further `:commit`, and `'fenced` returns only after every SSE writer acknowledges. Call `live-cfg-check-view` at boot for every view.
- **Browser assets:**
  - `alien_live.js` (`<= 4,096` bytes) parses fragments inside an inert `<template>` of `document.implementation.createHTMLDocument('')` and clones via an allowlist walk over the shared grammar (zero `eval`, `Function`, `DOMParser`, or live `innerHTML`). Apps enforcing Trusted Types allow policy `alien-live`.
  - `alien_live_ev.js` (`<= 2,048` bytes) wires delegated `click` / `change` / `submit` listeners, field collection (`data-lv-f-*` and `u-` controls, skipping `u-_csrf`), single in-flight events with frozen retry bodies, and the fifth-tab `after=Q` render probe.

---

## 8. Durable Background & Cron Jobs (`mvc.job`)

[`mvc.job`](../lib/mvc/job.aln) provides durable at-least-once background queues and Vixie cron schedules backed by `_mvc_jobs`, `_mvc_job_dlq`, and `_mvc_cron_state`:

- **Transactional outbox**: domain transactions enqueue `JobInsert` records atomically inside the same `MvcRepo` write batch (`OpInsertOutboxJob`), with writer-enforced `idempotency-key` uniqueness and `64 KiB` payload cap.
- **`O(log N)` per-queue claiming & expiry-checked `lease-epoch` fencing**: `_mvc_jobs` maintains ordered composite per-queue indexes (`_mvc_jobs_q_due`, `_mvc_jobs_q_exp`).
  - Claiming a due pending job or reclaiming an expired running job (`now > lease-until-unix-ms`) checks `attempts >= max-attempts` first (routing poison jobs directly to `_mvc_job_dlq` with zero off-by-one), then atomically increments **both** `attempts` and `lease-epoch`.
- **Immediate lease-expiry fencing**: heartbeat renewal (`job-renew-lease!`), completion (`job-complete!`), and retry/DLQ (`job-fail-or-retry!`, exponential backoff capped at `300 s`) all run inside `MvcRepo`.
  - Every operation asserts `(status == running) and (lease-epoch == expected) and (now <= lease-until-unix-ms)`, fencing an expired worker immediately even before another worker reclaims.
- **Actionable-time claim order & bounded leases**:
  - A claim serves whichever candidate became actionable first: a pending job at its `run-at-unix-ms` (a past value, including `0` for "run now", is stored as the enqueue time) or an expired lease at `lease-until-unix-ms + 1`, so a steady stream of new jobs never starves crash recovery or DLQ routing.
  - `lease-ms` must be in `1..2^40` and `now + lease-ms` must fit the Writer clock; `job-pool-start` raises for an empty or `|` queue or an out-of-range lease instead of polling forever.
- **Vixie cron & supervised workers**:
  - `cron-parse` / `cron-next` integrate with `cron-tick-schedule!` to advance `_mvc_cron_state` and enqueue the job in one atomic transaction.
  - `job-pool-start` runs workers under `acr_supervisor/start-supervisor-typed` (`'one-for-one`) with `xa-try` isolation and clean `job-pool-stop` shutdown. Delivery is **at-least-once**; design handlers for irreversible external effects to be idempotent.

### Enqueueing Outbox Jobs, Heartbeats & Cron Schedules

```lisp
;; 1. Atomic domain write + outbox job enqueue (unwrap make-job-insert Result first):
(match (job/make-job-insert "emails" "send-welcome"
         "{\"user_id\":42}" "welcome:user:42" 5 now-ms)
  ((res/Err e) (res/Err e))
  ((res/Ok job-in)
   (mdl/repo-write-batch-sync repo nil
     (list (mdl/OpPutRow (post-table-id) (post->dbrow post) (post-table-id))
           (mdl/OpInsertOutboxJob job-in)))))

;; 2. Long-running worker renews its lease heartbeat using its claimed (id, lease-epoch):
(job/job-renew-lease! repo (job/mvcjob-id j) (job/mvcjob-lease-epoch j) 30000)

;; 3. Vixie cron schedule (6 args) evaluated atomically against _mvc_cron_state (3 args):
(match (job/cron-schedule-make "nightly-digest" "0 2 * * *" "digest" "run-digest" "{}" 3)
  ((res/Ok sched) (job/cron-tick-schedule! repo sched now-unix))
  ((res/Err e) (res/Err (core/RepoErrValidation e))))
```

---

### Verified attachments and transactional mail

- Authenticate the tenant in the controller, then call `mvc.storage/storage-upload-webreq!`
  with the policy and the name of the multipart file field. The default buffered cap is 1 MiB;
  the largest buffered policy is 4 MiB. The controller-side check does not replace transport
  admission limits. The standalone `storage-stream-upload-fd!` accepts a fixed-length cleartext
  H1 handoff, including bytes already read with the head. The caller must authenticate before
  handing off the socket, check bearer credentials or a pre-body CSRF token, reject transfer
  encoding, and keep the connection registered for drain. The handoff is bounded, not
  constant-memory. Its 16 slots and 256 MiB of declared bytes are shared per backend.
  The backend reclaims reservations and blob leases when their owning actor exits.
  The handoff does not install an MVC route or change the server's default limits.
- Use a `DurableTier2Sync` repository so tenant generation counters are durable before the
  physical write. Provision one `LocalFsStore` per trusted root/repository. The application
  must own the root and control its ancestors; untrusted users must not be able to modify the tree.
  Supply a path through real directories, not symlinks.
  Stop/drain one backend instance before replacing it. Keep the repository and blob root in
  the same recovery domain: do not roll back the generation counter against newer blob files.
  Use `storage-download!` (or `storage-download-range!`, below) rather than serving the root statically. Magic bytes are screening,
  not proof against polyglots. Prefer an isolated cookieless origin for active formats.
  Run `storage-local-sweep-orphans!` under the same backend instance as uploads and reads.
  It walks in pages and checks at most 64 keys per Writer request. To bound work per maintenance
  tick, call `storage-local-sweep-page!` with an entry limit (1 to 1024) and pass its returned
  cursor to the next call. A nil cursor starts a new pass or, when returned, marks its end.
- `storage-download-range! repo backend tenant key req` is the additive RFC 9110 `GET`/`HEAD` download
  (`storage-download!` is unchanged). Every reply carries `Accept-Ranges: bytes`, and the blob's strong
  `ETag` (its SHA-256) is what `If-Range` must match:
  - `HEAD` answers `200` with `RespHeadLen <size>`, so the transport sends the exact `Content-Length` with
    zero body bytes; `LocalFsStore` only `fstat`s the file and reads no data.
  - One valid `Range` (`bytes=S-E`, `S-`, `-N`) whose `If-Range`, when present, strongly matches the `ETag`
    gets `206 Partial Content` with `Content-Range: bytes S-E/TOTAL`. `LocalFsStore` positional-reads only
    the slice (at most the backend read cap), `MemoryStore` slices its verified value, and `S3SigV4Store`
    forwards the validated, capped `Range` on the signed `GET` and fails closed unless the origin's `206`,
    `416` or full `200` is consistent with it (the origin's `Content-Range` unit is matched case-insensitively).
  - A start at or past the end, or `bytes=-0`, gets `416` with `Content-Range: bytes */TOTAL` on every
    backend, including when an S3 origin ignores the `Range` and answers a full `200`.
  - A non-zero suffix (`bytes=-N`) of an empty blob gets the verified empty `200` on every backend.
  - A malformed or multi-range `Range`, two or more `Range` field lines, or a weak, mismatched or date
    `If-Range`, gets the full digest-verified `200`.
  - A `206` slice is read from the immutable content-addressed generation without hashing the whole blob;
    use `storage-download!` when every response must be digest-verified end to end.
- Build a validated message and `MailJobPayload` with [`mvc.mail_core`](../lib/mvc/mail_core.aln), using one stable,
  nonempty idempotency key per logical delivery. Include the result of
  `mvc.mail/mail-enqueue-outbox-op` in the same `repo-write-batch` as the domain change.
  Use `mail-start-outbox` for the dedicated mail queue. It returns `Err` for invalid transport
  settings before starting any workers. Use implicit TLS in production; STARTTLS is not available.
  Provider acceptance and job completion cannot be atomic, so delivery is **at least once**.
  HTTP providers receive the idempotency key; SMTP does not promise deduplication.
- `mail-preview-page` is a development-only escaped-source view, not a redaction mechanism or
  endpoint. Mount it only behind the hardened dev inspector gate and use fixture messages,
  not real reset links, credentials, or other sensitive mail. No mailbox route is mounted by default.

## 9. Universal AlienMVC: AlienTouch, Web PWA, Native Desktop & AlienOS

AlienMVC is a **compile-time universal application framework**: define your pure models (`defschema` / `TableSchema`), `Changeset` validators, strong parameters, canonical routes, capability-explicit effects, and authoritative sync deltas **once** (`--caps none --strict-types`).

Those definitions then compile directly to target-native view and runtime backends with zero runtime widget abstraction tax. See the [Alien App Builder Guide](app-builder.md) and [Universal AlienMVC Design Spec](designs/web/alien-mvc-universal-design.md) for the full contract.

### 9.1 Universal Pure Core (`mvc.universal`)

[`lib/mvc/universal.aln`](../lib/mvc/universal.aln) (`--caps none --strict-types`, compiles to Native and `wasm32-web`) provides four shared primitives:

- **Targets & monotonic capability attenuation**:
  - `MvcTarget` (`TargetWeb`, `TargetTouch`, `TargetDesktop`, `TargetAlienOs`), `AppCapSet` (`cap-attenuate` bitwise-AND monotonic), and fail-closed `mvc-gate-effects` (including strict `https://` LDH-host URL validation).
  - Explicit `mvc-caps->touch-mask` translation (`CAP-DB-READ` alone NEVER grants `AM-CAP-STORAGE`; only `CAP-DB-WRITE` does).
- **Canonical cross-platform routes (`RouteSeg`, `UniversalRoute`)**:
  - One `LitSeg`/`ParamStr`/`ParamI64` AST bounded to `[0, 2^52 - 1]` (`4503599627370495`, exact across AlienOS, JS, AlienTouch `I_MOB`, and Web).
  - Lowers to Web `RouteDoc` + non-overlapping `BearerScopeTable` (with single-decode `universal-web-preflight-path` blocking `%` in literal prefixes and `%2f`/`%5c`/`%00`), AlienTouch deep-link patterns (`touch.codec/deep-link-route-valid?`), and AlienOS `app://<expected-app>/...` authority-bound paths.
- **Unified compile-time App View (`defui-view` / `ui-node`)**:
  - Flat `:keyword` S-expression DSL (`:vstack`, `:hstack`, `:text`, `:button`, `:input` with `:field-id`, `:image`, `:scroll-view`, `:lazy-list`, `:toggle`, `:native`, plus layout-neutral `:when` child splicing).
  - Lowers directly at macro time to `touch.ui/VNode` (`AM_PROFILE_UI_V1 = 2`).

### 9.2 Authenticated Multi-Platform Live Sync (`mvc.sync` & `mvc.sync_broker`)

- **[`lib/mvc/sync.aln`](../lib/mvc/sync.aln)** (`--caps none --strict-types`, `wasm32-web` ready):
  - Defines authoritative replay-idempotent `SyncDelta` (`'put | 'delete | 'set-state`; never `'toggle`) and strict `mvc-delta-v1` SSE framing (watermark namespace `"v1/sync/<channel>"` disjoint from HTML `mvc-op`, depth `<= 16` pre-scan + `json/parse-unique` + zero raw/escaped `\u0000`).
  - Provides a 3-state generation-qualified `SyncCursor` (`SyncLive | SyncNeedsResync(target-gen, min-seq) | SyncRevoked`) and a principal-bound, target-budgeted `SyncOutbox` (Desktop/Touch `256` entries / `256 KiB`; AlienOS `16` entries / `8 KiB`) persisting `expected-ver` with universal `client-session-gen` callback fencing.
- **[`lib/mvc/sync_broker.aln`](../lib/mvc/sync_broker.aln)** (`--acr --strict-types`):
  - Additive serialized `!actors` pub/sub broker supporting both session cookie `sid` and Bearer `"jwt:" + jti` `SyncAttachGrant` tickets.
  - Handles generation-qualified Cases A-D attach replay, periodic credential-expiry disconnection, generation-first watermark sweeps (`db-gen < broker-gen` fails closed), and synchronous revocation.

### 9.3 AlienTouch (iOS/Android) & Web PWA Reuse

- **Native, iOS/Android AOT (`--out-obj`) & `wasm32-web`**: import `mvc.{core,changeset,schema,router,universal,sync}` (and shared `db.store` modules) directly to share domain structs, validation, routes, and `SyncCursor` logic verbatim across Web SSR, Wasm clients, and AlienTouch AOT builds.
- **`.ambc` AlienTouch Pure Profile ([`lib/touch/`](../lib/touch/))**: because `.ambc` bytecode disallows `(module ...)`, `(import ...)`, generic structs/ADTs, user `defmacro`, unordered `map` ops, floats, and `!strbuf`, use `build/alien-mvc gen touch-schema` to emit standalone monomorphic `.aln` source:

```bash
./build/alien-mvc gen touch-schema Post title:str body:str views:i64 --table-id 10 > post_touch.aln
```

The emitted file flattens `Post`, `PostChangeset`, `TouchBeforeOutcome`, `FieldErr`, `TouchPath`, required/length/range/inclusion/custom validators, and typed route helpers into self-contained `.ambc`-ready Alien code.

### 9.4 Native Desktop (`mvc.desktop` & `touch.desktop_host`)

- **Pure-Alien Offline-First Desktop Host ([`lib/mvc/desktop.aln`](../lib/mvc/desktop.aln) + [`lib/mvc/display.aln`](../lib/mvc/display.aln))**:
  - Runs over **one authoritative `DiskDb` root** (`disk-db-open-mode` 4-arg + empty-dir-only `disk-db-create` + atomic `disk-db-exec-txn-checked` with reserved sync metadata table `65500`).
  - Lays out `defui-view` trees via `AM_PROFILE_UI_V1`, validates via `browser.paint/compositor-validate-display-list` (`HIT-ACTION` bounds-checked everywhere), caches full-frame RGBA/PNG pixels via built-in SHA-256 `mvc-display-frame-fingerprint` (unconditionally refreshing hit bindings), and closes cleanly with checkpoint + fence + FD checks.
- **Pure-Alien `AMBP v1` Desktop Host ([`lib/touch/desktop_host.aln`](../lib/touch/desktop_host.aln))**:
  - Zero-dependency pure Alien (`--caps none --strict-types`) host driving [`lib/touch/app.aln`](../lib/touch/app.aln) (`AM_PROFILE_UI_V1`) with the full 4-phase commit/recovery protocol (shadow validation, pre-reserved `AMEF` FIFO, pre-swap input quarantine gate, bounded recovery resets).
  - Includes a headless RGBA/PPM rasterizer fixture verified by [`tests/touch/test_desktop_host.aln`](../tests/touch/test_desktop_host.aln).

### 9.5 AlienOS Capability-Isolated Domains (`mvc.os`)

[`lib/mvc/os.aln`](../lib/mvc/os.aln) (`--caps none`) runs Universal AlienMVC apps on unmodified `os` + `os.ref` + `os.ref_life`:

- **Disjoint `os-run` isolation**: launches untrusted `app` (`rights = 3` R|W on `/app`, zero `G`/`K` revoke right, send-only `TxCap` to `compositor`) and `compositor` (recv-only `RxCap`, zero VFS caps) in **separate `os-run` invocations**, blocking `os-switch-role` escalation (`ERR_ARG`).
- **Capability-scoped AlienDB persistence & linear IPC frames**:
  - Persists compact AlienDB snapshots (`<= 65,536 B`) via `FileCap` CAS (`os-mvc-save-state` / `os-mvc-load-state`) and encodes viewport-windowed `CompactDisplayFrame` payloads (`<= 48` cmds, `<= 3,900 B`).
  - Moves frames zero-copy via `os-send-move` (trapping re-read/re-send with `ERR_MOVED`) and executes 2-phase `(frame-seq, hit-idx)` click round-trips via `os-mvc-step`.

### 9.6 Multi-Platform AlienPic Reference App (`examples/alienpic/mvc/`)

[`examples/alienpic/mvc/`](../examples/alienpic/mvc/README.md) demonstrates one shared domain schema ([`alienpic_schema.aln`](../examples/alienpic/mvc/alienpic_schema.aln)) and one shared AlienDB store ([`alienpic_store.aln`](../examples/alienpic/mvc/alienpic_store.aln)) running across all four platforms:

```bash
./build/alien --lib-dir lib --acr --strict-types --call main --file examples/alienpic/mvc/web_app.aln --out-elf /tmp/ap_web && /tmp/ap_web
./build/alien --lib-dir lib --strict-types --call main --file examples/alienpic/mvc/touch_app.aln --out-elf /tmp/ap_touch && /tmp/ap_touch
./build/alien --lib-dir lib --strict-types --call main --file examples/alienpic/mvc/desktop_app.aln --out-elf /tmp/ap_desk && /tmp/ap_desk
./build/alien --lib-dir lib --call main --file examples/alienpic/mvc/alienos_app.aln --out-elf /tmp/ap_os && /tmp/ap_os
./build/alien --lib-dir lib --call main --file examples/alienpic/mvc/test_universal_alienpic.aln --out-elf /tmp/ap_e2e && /tmp/ap_e2e
```

---

### 9.6 Progressive Opt-In: Verified Privacy (L2), AlienDW Analytics (L3), and Alien-ML (L4)

Universal AlienMVC scales progressively without adding dependencies or boilerplate to simpler apps (see [`docs/designs/ml/alien-privacy-wh-ml-design.md`](designs/ml/alien-privacy-wh-ml-design.md) and the **[Alien App Builder Guide](app-builder.md)**):

- **Level 2 (`privacy.{policy,erasure}`, [`mvc.privacy`](../lib/mvc/privacy.aln))**:
  - Declare one `PrivacyPolicy` per table (`VIS-OWNER`, `VIS-PUBLIC`, `PURP-CORE`..`PURP-AI-ASSIST`) to get authoritative owner-derived row projection, parse-filter-reserialize `SyncDelta` guards, and O(N) paginated restart-resumable AlienDB erasure journals (`65510..65511`).
  - Produces **free per-app Lean 4 certificates** proved directly over the `alien-lean`-extracted runtime checker ([Verified Privacy Guide](privacy.md)).
- **Level 3 ([`mvc.dw_proj`](../lib/mvc/dw_proj.aln), [`mvc.warehouse`](../lib/mvc/warehouse.aln))**:
  - Derive a validated `DwProjectionSpec` that physically strips `VIS-OWNER` columns (`private_notes`, `email`) before passing a shadow `DbSnap` to [`dw.db_cdc_actor`](../lib/dw/db_cdc_actor.aln).
  - Runs pre-filtered owner-scoped **AlienQL (AQL)** analytics (`mvc-dw-query-owner-aql`) with optional parameterized SQL export rendering ([`dw.sql_render`](../lib/dw/sql_render.aln)).
- **Level 4 ([`mvc.ml`](../lib/mvc/ml.aln), 100% `--caps none`)**: Export consent- and erasure-filtered `[N, D]` training matrices from AlienDW ([`dw.ml_bridge`](../lib/dw/ml_bridge.aln)), rank feeds with SIMD ANN + [`ml.recsys_serve`](../lib/ml/recsys_serve.aln), and build policy-checked record-field LLM prompts + UTF-8-safe OpenAI SSE streams ([`ml.infer_openai`](../lib/ml/infer_openai.aln)).

---

## 11. Operational Production Checklist

Before deploying an AlienMVC binary to production, verify every item below:

- [ ] **Master secret**: provide `>= 32` raw CSPRNG bytes in `MvcAppCfg.secret` (e.g., via `ALIEN_MVC_SECRET`); keep `dev-ephemeral-secret = nil` in production so short/missing secrets abort startup fail-closed.
- [ ] **HKDF nonce epoch & backup/restore/clone key rotation**:
  - In durable disk modes, `mvc-serve` locks `<db-dir>` via `flock`, atomically increments and `fdatasync`s `.mvc_nonce_epoch.<key-id>`, and records every used `key-id` in `.mvc_key_ids`.
  - **If you ever restore a backup, clone a disk volume, or run multiple hosts against copies of `<db-dir>`, you MUST rotate to a brand-new `key-id` (with `provision-key-id = t` once) or mint a fresh `db-uuid` before sealing any cookie.** Never delete `.mvc_nonce_epoch.<key-id>` under a previously used `key-id` (startup will fail closed).
- [ ] **Same-origin TLS termination for live streams**:
  - Terminate HTTPS/TLS at a **same-origin reverse proxy** (such as nginx, Envoy, or [`web.proxy`](../lib/web/proxy.aln)) forwarding HTTP/1.1 to `mvc-serve` on the same canonical origin (`MvcAppCfg.origin = "https://app.example.com"`).
  - Configure `TrustedProxyCfg` explicitly; when socket `peer-addr` is empty or untrusted, `X-Forwarded-*` headers are ignored fail-closed.
- [ ] **Durability & disk fencing**: use `DurableTier2Sync` for power-loss durability (and `readers = 2..4` to keep read latency isolated from `fdatasync`). Monitor `503` / `RepoErrFenced` alerts, since fenced `DiskDb` instances refuse writes until inspected and reopened.
- [ ] **Clock & cache headers**: ensure system wall clock is valid (`web-wall-clock-offset-s > 0`; startup fails closed otherwise). Session responses automatically emit `Cache-Control: private, no-store`; configure reverse proxies/CDNs never to cache private HTML or `/mvc/stream*` responses.
- [ ] **Graceful drain**: stop instances via `mvc-drain-stop` (`DrainCoord` returns `503` + `Connection: close` to new requests, drains in-flight finite requests, stops SSE streams and job supervisors, checkpoints `DiskDb`, and closes FDs).

---

## 12. Production Wiring & SaaS Showcase

AlienWeb and AlienMVC connect kernel-verified TCP peer addresses (`acr_net/acr-tcp-peer-addr`) and cooperative OS signal handling (`acr_net/acr-signal-arm` / `acr-signal-wait`) across the live stack, with declarative production composition in [`lib/mvc/prod.aln`](../lib/mvc/prod.aln):

- **Real kernel `WebReq.peer-addr` on live TCP & TLS**:
  - [`web.server`](../lib/web/server.aln) (H1) and [`web.tls_split`](../lib/web/tls_split.aln) (TLS 1.3 ALPN H1 and H2) query `acr-tcp-peer-addr` once per accepted socket with zero per-request syscall overhead.
  - Unlocks live `proxy-extract-client` trusted CIDR chains, `MetricsAuthLoopbackOnly` / `MetricsAuthCidrs` on `/metrics`, and kernel-verified loopback checks on `/mvc/_dev` ([`web.h3_server`](../lib/web/h3_server.aln) keeps `peer-addr = ""` fail-closed until `acr_h3` exposes QUIC peer addresses).
- **Cooperative `SIGTERM` / `SIGINT` graceful drain**:
  - [`mvc.app_unified`](../lib/mvc/app_unified.aln) (`mvc-serve-unified-signals`, `mvc-unified-await-stop`) and [`mvc.prod`](../lib/mvc/prod.aln) (`enable-os-signals = t` by default) arm process-wide `SIGINT`/`SIGTERM` handlers alongside `ShutdownFlagFile`.
  - Triggers single-owner two-phase drain on signal delivery and preserves the exact terminal `ShutdownOutcome` (`ShutdownGraceful` vs `ShutdownDeadlineExpired`) for concurrent and late callers.
- **One-config production composition (`mvc.prod`)**:
  - `MvcProdCfg` and `mvc-serve-prod` / `mvc-serve-prod-ext` (plus `mvc-serve-prod-ex` / `mvc-serve-prod-ext-ex` for `MvcExtOpts`, and `mvc-serve-prod-wrapped` for post-boot context) keep minimal `mvc.app` lean.
  - Wires TLS 1.3 (ALPN `h2` + `http/1.1`), OS signal drain, `/metrics`, `/mvc/_dev`, W3C `traceparent` tracing, verified blob storage ([`mvc.storage`](../lib/mvc/storage.aln)), transactional outbox mail ([`mvc.mail`](../lib/mvc/mail.aln)), and signed outbound webhook breaker pools ([`web.webhook`](../lib/web/webhook.aln)).
- **Production project scaffolder (`alien-mvc new <name> --prod`)**: generates a self-contained production project pre-wired with `mvc.prod`, TLS 1.3, loopback `/metrics`, storage, mail preview, webhook breaker pool, OS signal drain, and a built-in `--self-test`.
- **Flagship multi-tenant SaaS showcase**: [`examples/mvc/alienmvc_saas.aln`](../examples/mvc/alienmvc_saas.aln) is AlienMVC's end-to-end production reference app over `Workspace` (`:secret t` webhook key), `Doc` (`:etag-col` + `:pinned-update t`), and `Attachment` (`:secret t` generation ID) on `DurableTier2Sync`.
  - Exercises auto-escaped SSR + live SSE `/mvc/stream`, sessions + CSRF + Bearer JWT, kernel `peer-addr`, verified multipart blob upload/download, transactional outbox email, signed webhooks, loopback `/metrics`, and `SIGTERM` graceful drain.
  - **BREACH-safe compression & bomb-capped request decoding**: public catalog `GET /api/v1/plans` uses `CompressPublic` (`Content-Encoding: gzip`, `Vary: Accept-Encoding`, strong `ETag`, `304 Not Modified`), authenticated HTML `/` and private APIs stay `CompressNever`, and `MvcExtOpts.body-decode` rejects zip bombs with `413`.
  - **Bounded HTTP response cache & durable `cache_repo` persistence**: `GET /api/v1/plans` (`CacheShared`, canonical path/host keying immune to query-string poisoning, persisted to `DiskDb` table 15 via [`mvc.cache_repo`](../lib/mvc/cache_repo.aln) and warm-started across restart) and `GET /api/v1/workspaces/summary` (`CachePerPrincipal`, strictly tenant-isolated).
  - **Bounded fixed-K GCRA rate gate**: [`mvc.ratelimit`](../lib/mvc/ratelimit.aln) wired into `MvcExtOpts.rate-gate` and enforced across pre-MVC hooks via `mvc-rate-gate-check` (covering `/peer`, `GET /api/v1/plans`, and `POST /api/v1/attachments`), returning `429 Too Many Requests` + `Retry-After` under burst and recovering cleanly after replenishment.
  - **Optimistic concurrency (`:etag-col` + required `If-Match`)**: `GET /api/v1/docs/:id` emits a strong `ETag`; `PUT /api/v1/docs/:id` requires `If-Match` (`428` when absent, `412` on stale tag, `200 OK` with bumped `ETag` via `cond-write-plan` + `doc-update-pinned!`, and `404` on cross-tenant access).
  - **Zero-drift OpenAPI 3.1 spec & TypeScript SDK**: pure `--caps none` spec [`alienmvc_saas_spec.aln`](../examples/mvc/alienmvc_saas_spec.aln) and CLI entry [`alienmvc_saas_api.aln`](../examples/mvc/alienmvc_saas_api.aln).
    - Matches checked-in [`alienmvc_saas_openapi.json`](../examples/mvc/alienmvc_saas_openapi.json) and [`alienmvc_saas_client.ts`](../examples/mvc/alienmvc_saas_client.ts), typing required `if-match` on `PUT /api/v1/docs/{id}` with zero `:secret` columns leaked, and serves loopback `GET /openapi.json` (`ApiServeDevLoopback`).

```bash
# Scaffold and run a production project:
./build/alien-mvc new myprod --prod --dir /tmp
./build/alien --acr --strict-types -O2 --lib-dir lib --file /tmp/myprod/app.aln --out-elf /tmp/myprod/app
/tmp/myprod/app -- --self-test

# Compile and run the flagship multi-tenant SaaS showcase self-test:
./build/alien --acr --strict-types -O2 --lib-dir lib \
  --file examples/mvc/alienmvc_saas.aln --out-elf /tmp/alienmvc-saas
/tmp/alienmvc-saas -- --self-test
# alienmvc_saas self-test: PASS

# Verify zero drift on the checked-in OpenAPI 3.1 spec and TypeScript client:
./build/alien-mvc gen openapi --file examples/mvc/alienmvc_saas_api.aln \
  --routes-from examples/mvc/alienmvc_saas.aln --check examples/mvc/alienmvc_saas_openapi.json
./build/alien-mvc gen client --lang ts --file examples/mvc/alienmvc_saas_api.aln \
  --routes-from examples/mvc/alienmvc_saas.aln --check examples/mvc/alienmvc_saas_client.ts
```

---

## 12.5 Extension Seam, Transactional Preconditions & Durable Cache Persistence

AlienMVC integrates production compression, caching, conditional writes, and bounded rate limiting as strictly opt-in extensions while leaving `defapp` apps without `:ext` untouched (see [the extension design](designs/web/alien-web-wave7-design.md)):

- **MVC Extension Seam ([`mvc.ext_core`](../lib/mvc/ext_core.aln), `mvc.app`, `mvc.app_unified`, `mvc.prod`):**
  - `MvcExtOpts` (`rate-gate`, `body-decode`, `resp-filter`, `resp-encode`) attaches via `defapp (:ext <expr>)`, `mvc-serve-routes-ex`, `mvc-runtime-boot-no-listeners-ex`, `mvc-serve-unified-ex`, or `mvc-serve-prod-ex` / `mvc-serve-prod-ext-ex`.
  - Boot checks reject mutually exclusive configurations (`MvcAppCfg.rate` + `rate-gate`, `MvcAppCfg.gzip` + `resp-encode`, `head-certified` + `resp-filter`, and `head-certified` on any `'session` route).
  - `ext-resp-guard` enforces cookie multiset preservation across headers and trailers, `Cache-Control` directive preservation, header-only `'filter` isolation (including ETag and floor-signal protection), `no-transform` preservation, and `SafeHtml` provenance.
  - When `body-decode` is enabled, the H1 connection loop runs at arena depth 0 so string-builder decoding remains writable; direct `mvc-dispatch` callers must likewise avoid wrapping calls in `with-arena`.
  - `mvc-services-bind-info` exposes post-bind `MvcBindInfo` (`effective-origin`, `bind-host`, `trusted-proxies-empty`, `dev`, `jwt-on`) across legacy, unified fixed-port, and unified deferred-port boots.
- **Bounded MVC Rate Gate (`mvc.ratelimit`):**
  - `mvc-rate-gate-start` spawns a fixed-K two-actor slot gate (`shards + 2K + 2` actors, zero per-call spawns/monitors, dual-half slot probes, shared `web.ratelimit/rl-shard-decide`) speaking `app/MvcRateMsg` under a single 500 ms caller backstop.
- **Transactional Write Preconditions & `:etag-col` (`mvc.model`, [`mvc.model_pin`](../lib/mvc/model_pin.aln)):**
  - `defmodel` accepts `(:etag-col <col> :etag-of <fn>)` (on caller-PK models; `<col>` must be an unpermitted, unexposed `str` column) and `(:pinned-update t)` (for sequence-PK models), generating `<Model>-etag-col-idx`, `<Model>-upsert-pinned!`, and `<Model>-update-pinned!`.
  - Pinned writes execute via `repo-write-batch-pinned` outside group commit, mapping failed HTTP pins to typed `RepoErrPrecondFailed` (`412`) while preserving `RepoErrConflict` (`409`) for unique-column collisions with zero re-read ABA window, and advancing `row-ver` monotonically inside the Writer transaction.
  - All MVC sequence allocators fail closed with `DbErrRange` (`RepoErrValidation`) at `DB-I61-MAX` instead of wrapping.
- **Durable Shard-Scoped Cache Persistence (`mvc.cache_repo`):**
  - `cache-repo-table-meta` defines the binary-safe `DbBytes` table (`_cache_ckey` unique hash index, `_cache_stns` ordered shard-scoped namespace index, `table-id >= 10`).
  - `cache-repo-start` acquires an exclusive Writer table lease (`repo-table-lease`), verifies `DurableTier2Sync` and exact schema/indexes via `repo-table-info`, and scans `[DB-I61-MIN, DB-I61-MAX]` in 3-row pages (deleting malformed, oversized, and expired rows in bounded solo batches while streaming live pages into shards).
  - It repairs mismatched canonical `stns`, raises `_mvc_seq` via `repo-table-seq-floor`, runs sequential per-shard writer startup handshakes, flushes in `<= 16 MiB` staged WAL `repo-write-batch-solo` transactions, and drops buffered puts unconditionally on purge.
  - Warm-start reclaims expired rows on disk; use `cache-purge!` or bounded key spaces for long-running persistent caches, and always call `cache-repo-stop` after `cache-stop` to confirm writer exits and release the Writer table lease.
- **RFC 9110 `HEAD` framing:**
  - `private-response` converts `HEAD` bodies via `wt/resp-head-body` into `RespHeadLen` (exact `GET` byte count for bytes and HTML, `0` for empty, `-1` omitting `Content-Length` for deferred table pages), so every transport frames MVC `HEAD` per RFC 9110 §8.6 without bogus `Content-Length: 0`.
  - An uncertified bodyless `HEAD` gets no generated `ETag`, no `Content-Encoding`, and `200` on conditional requests, while a `head-certified` route keeps its handler `ETag` (verified in [`tests/mvc/mvc_w75_range_head_test.aln`](../tests/mvc/mvc_w75_range_head_test.aln) alongside `storage-download-range!`).

## 12.6 Turnkey SaaS Auth Flows (`mvc.auth_*`)

AlienMVC provides passkeys, TOTP MFA with recovery codes, and OIDC social login as strictly opt-in modules (see [the auth and admin design](designs/web/alien-web-wave8-design.md#5-pillar-2-track-d-wave-8b-turnkey-saas-auth-flows-and-admin-console), §5). Apps that do not import them pay zero overhead.

- **Modules:**
  - [`mvc.auth_cbor`](../lib/mvc/auth_cbor.aln) (pure, wasm32): the closed CTAP2 CBOR subset reader (majors 0..5, `false`/`true`/`null`, shortest heads, `+-2^53`, depth `<= 4`, `<= 64` items per container, `<= 256` per document).
  - [`mvc.auth_core`](../lib/mvc/auth_core.aln) (pure, wasm32): key schedule (six HKDF subkeys; all-zero and short keys refused), `AW8E` AES-256-GCM-SIV envelope with a `[current, prev]` key window, challenge slots and binding tags, WebAuthn registration/assertion checks (ES256, EdDSA), and the `auth-transition` assurance table with `pair-ok`.
  - [`mvc.auth_mfa_core`](../lib/mvc/auth_mfa_core.aln) (pure, wasm32): RFC 6238 SHA-256 TOTP with the per-step replay rule, the rolling-origin GCRA lockout, recovery codes, the auth table layouts and the batch planner (exact counter shards, old-sid-pinned rotation, standalone revocation).
  - [`mvc.auth_oidc`](../lib/mvc/auth_oidc.aln) (pure, wasm32): provider validation, the sealed v3 flow blob, PKCE S256 start and callback checks over [`web.oidc`](../lib/web/oidc.aln), client authentication and the linking table.
  - [`mvc.auth_session`](../lib/mvc/auth_session.aln) (`--acr`): Writer-snapshot reads, challenges, the sid fence, rotation and revocation batches, the privilege-change barrier, the begin-admission actor, the maintenance actor and the single-flight JWKS cache.
  - [`mvc.auth_flows`](../lib/mvc/auth_flows.aln) (`--acr`): `AuthCfg`, `auth-keys`, `auth-flows-start` (plain-data `AuthSvc`), `auth-rt`, `defauth-tables`, `defauth`, every `/auth` action and the app helpers; [`lib/web/alien_passkey.js`](../lib/web/alien_passkey.js) is the byte-equal browser helper (`passkey-client-js`, 2,003 bytes).
- **Wiring (a finite host such as `mvc-boot-local` or `mvc-serve-prod-wrapped`):**
  - Declare the tables with `(af/defauth-tables AuthTables :base-table-id 900)`, add `(AuthTables-migration 1)` and `(AuthTables-table-metas)` to `MvcAppCfg`, and generate the controller with `(af/defauth AuthCtrl (:deps (d AppDeps)) (:services appdeps-svc) (:auth appdeps-auth))`.
  - Route the actions in `defroutes` with `(:effects !io !actors !try !fs-ro)`, for example `(:post "/auth/passkey/login/begin" (AuthCtrl passkey-login-begin) :as pk-login-begin :format :json)` and `(:get "/auth/oidc/:provider/callback" (AuthCtrl oidc-callback) :as oidc-callback :format :json)`.
  - Before boot derive `(af/auth-keys acfg)`; after boot call `(af/auth-flows-start acfg keys (app/mvc-app-repo h) (self))`, and in each request dispatch with `(make-appdeps svc (af/auth-rt acfg keys auth-svc))`. Keys live only in `AuthKeys` and the per-request `AuthRt`, never in a message.
  - The test suites below boot exactly this way, on `mvc-boot-local` and on `mvc-serve-prod-wrapped`.
- **Hooks are actors:**
  - Effectful closures in config structs would require `!dyn`, so `on-revoke`, `email-owner`, and `create-account` hooks are actor pids speaking plain-data `AuthRevokeMsg` and `AuthAppMsg` protocols (`af/auth-cfg-add-revoke-hook`, `af/auth-cfg-with-hooks`).
  - Wrap a call-site lambda (such as AlienLive's revocation) with `(af/auth-hook-start (lambda (uid sid ep) (live/live-revoke-hook reg uid sid ep)) (self))`; `login-tenant` remains a pure function wrapped in `AuthTenantHook`.
- **Security properties:**
  - Every challenge is single use per incarnation: the finish recomputes the binding tag with `ct-eq` and deletes exactly the row it read (`st-consume-obs`, no re-read) under a pinned `(row-ver, bind-tag)` precondition, so a replaced incarnation can never consume or delete its successor.
  - Every rotation (login completion, step-up, signup, privilege change) is one batch that pins the old sid's `auth_session` slot non-revoked, revokes it and establishes the new sid; a logout that committed first makes it answer `401`, also for a slotless anonymous sid.
  - A TOTP or recovery attempt commits its GCRA charge before evaluation, so parallel guesses evaluate at most the burst of 5; a code is accepted once per step. A success write that loses its CAS to another guess re-checks the attempt's fence and retries once without any refund.
  - Every privilege change repairs an earlier dirty generation before reading the user row, commits its factor change (including an unsuspend's credential write) inside the pinned Batch A, and returns fresh recovery codes only after Batch A commits.
  - `enroll-only` clears only when `factor-count` becomes positive, and the guard admits exactly the six enrollment, session, and logout routes.
  - OIDC is never a step-up factor; an unverified or non-authoritative email never links; the dedicated client follows no redirect (`max-redirects = 0`, 10 s, 64 KiB).
  - Sensitive batches carry `OpAssertNotExpired` on the step-up marker, so the Writer refuses a batch whose marker expired while it waited.
- **Tests:**
  - Pure (`--caps none --strict-types`, `-O2`, `-O1`, GC64K): [`mvc_w8_cbor_pure_test`](../tests/mvc/mvc_w8_cbor_pure_test.aln), [`mvc_w8_auth_pure_test`](../tests/mvc/mvc_w8_auth_pure_test.aln).
  - Live ACR (`--acr --strict-types`, `-O2`, `-O1`): [`mvc_w8_auth_acr_test`](../tests/mvc/mvc_w8_auth_acr_test.aln), [`mvc_w8_oidc_acr_test`](../tests/mvc/mvc_w8_oidc_acr_test.aln) (loopback IdP needs `ALIEN_WEB_CLIENT_ALLOW_LOOPBACK_TEST=1`); all wired into `make test-mvc`.

---

## 12.7 Auto-Generated Admin Console (`mvc.admin`)

`defadmin` turns `defschema` tables into an operator-only console (design: [Admin Console §5.9](designs/web/alien-web-wave8-design.md#59-part-d2-auto-generated-defmodel-admin-console)).

The pure core [`mvc.admin_core`](../lib/mvc/admin_core.aln) (`--caps none --strict-types`, also `--target wasm32`) owns the registry, projection, field allowlist, fixed texts, write planning, and keyset cursors. The `--acr` shell [`mvc.admin`](../lib/mvc/admin.aln) owns the macro, generated controller, and repository calls.

```lisp
;; From tests/mvc/mvc_w8_admin_acr_test.aln (AppDeps carries the services and the step-up marker table id).
(adm/defadmin AppAdmin
  (:deps (d AppDeps))
  (:services appdeps-svc)
  (:role operator)
  (:before require-login)
  (:guard test-guard appdeps-marker-tid)
  (:scope app-scope)
  (:audit-table-id 90)
  (:step-up test-step-up appdeps-marker-tid)
  (:table Doc (:list title updated-at) (:edit title body) (:tenant-col ws))
  (:table Plan (:list name price code) (:search name) (:edit price code) (:global))
  (:table Invite (:list email created-at) (:tenant-col ws)))

(routes/defroutes app-routes ((d AppDeps))
  (:effects !io !actors)
  (:get "/" home)
  (:post "/login" login)
  (:scope "/admin"
    (:get "/" (AppAdmin index) :as admin-home)
    (:get "/_audit" (AppAdmin audit))
    (:get "/:table" (AppAdmin list))
    (:get "/:table/:id<i64>" (AppAdmin show))
    (:get "/:table/:id<i64>/edit" (AppAdmin edit))
    (:put "/:table/:id<i64>" (AppAdmin update))
    (:post "/:table/:id<i64>" (AppAdmin update) :as admin-post)
    (:delete "/:table/:id<i64>" (AppAdmin destroy))))
```

- **Clauses:**
  - `(:deps (d T))` is the single `defcontroller` dependency (default `((s app/MvcServices))`); any other type needs `(:services accessor)`.
  - `(:before f ...)` filters are forwarded verbatim to `defcontroller`.
  - `(:guard g a ...)` runs `(g (a d) ... svc ctx)` and `(:step-up g a ...)` runs `(g (a d) ... svc ctx)` on mutations, with zero or more static accessors; a `:guard` halt is made `private, no-store`.
  - `(:step-up ...)` is mandatory when any table declares `:edit`; omitting it fails at expansion time. An app using `mvc.auth_flows` passes `af/auth-step-up-pins-a2`; a standalone app passes its own callback or the explicit opt-out `(:step-up :none)`. Read-only consoles may omit it.
  - `(:scope f)` (alias `(:tenant f)`) is a pure `(fn (mvc/MvcCtx) adm/TenantScope)`: `TenantOnly id` (`id >= 1`), `TenantGlobal`, or `TenantNone` (`403`). It is required when any table declares `:tenant-col`.
  - `(:role r)` (default `operator`), `(:audit-table-id N)` (`N >= 10`, required) and `(:base "/admin")`.
  - `(:table N ...)` names a `defschema` table with `(:list ...)`, `(:search ...)`, `(:edit ...)` and exactly one of `(:tenant-col c)` and `(:global)`.
  - Every single-valued clause (`:deps`, `:services`, `:role`, `:scope` or `:tenant`, `:audit-table-id`, `:base`) takes exactly one value, and a repeated `(:table N ...)` or a column repeated inside one table clause fails at expansion time, so an empty `(:scope)` cannot make every operator `TenantGlobal`.
- **Generated names:** the controller `N` (actions `index`, `list`, `show`, `edit`, `update`, `destroy`, `audit`), `N-registry`, `N-boot-check`, `N-audit-table-id`, `N-audit-schema`, `N-audit-meta`, `N-audit-migration`, and `N-compress-routes` (every admin path classified `CompressNever`).
- **Boot:**
  - Install the audit table (`N-audit-migration` plus `N-audit-meta` in `MvcAppCfg.tables`), register every admin table's `TableMeta` (for unique enforcement), and call `N-boot-check` on the booted repository before serving traffic.
  - `N-boot-check` compares each live `repo-table-info` schema, index, and enforced unique index against the static registry and fails closed. Because the admin needs no post-boot value in its action, it runs on `mvc-boot-local`, `mvc-serve-unified-wrapped`, and `mvc-serve-prod-wrapped`.
- **Registry rules (fail closed):**
  - `:list`, `:search` and `:edit` name only schema columns that are API fields, and never a `:secret` column, the primary key, `row-ver` or the `:tenant-col`.
  - `:edit` columns are update-permitted, and never unique on a tenant table, neither in `defschema` nor in a live enforced unique index (`N-boot-check` refuses one).
  - `:edit` (and therefore `PUT`/`DELETE`) is allowed only on `<n>-pk-auto-p` tables; caller-keyed tables are listed and shown read-only and answer `405`.
  - `:search` needs an ordered index on a `:global` table.
- **Requests:**
  - Every route checks, in order: the `:before` filters, the `:guard`, an epoch-checked operator session with the `:role` on a `'session` route, the scope, the step-up (mutations; a refusal is `403` before the pk is parsed or any row is read), and row existence in scope (`404`, before any precondition).
  - `update` and `destroy` answer `405` when reached through a safe method (`GET`, `HEAD`, `OPTIONS`), which the framework CSRF check skips, whatever route an app binds them to.
  - Mutations require one strong `If-Match` (header or `_if_match` form field): `428` when absent, `400` for `*`, multiple/weak/malformed tags, header/form mismatch, or extra fields outside `:edit` (only `_csrf`, `_method`, `_if_match` are exempt), and `412` for stale `"<tid>-<pk>-<row-ver>"` (even on a no-op).
  - Validation runs `<n>-changeset-update-only` over the `:edit` columns only (a required secret never blocks an edit) and answers `422` with fixed texts (JSON: the `mvc.changeset` document `{"errors":{"field":[...]}}`, one member per field). An edit that changes nothing answers `200 unchanged` and writes no audit row.
- **Writes:** one `repo-write-batch-pinned` batch.
  - `pre` holds the operator's epoch and role pins plus the step-up pins; a failure is `403`, never `412`.
  - `pins` holds the target `row-ver` and its `:tenant-col` value; a failure is `412`.
  - `ops` starts with the step-up `OpAssertNotExpired` checks, then the change (`row-ver = observed + 1`, `503` at `DB-I61-MAX`), then one audit row.
  - The status map is exact: a unique violation is `409`, any other conflict (including `"expired pk="`) `403`, timeouts `503`.
- **Audit and reads:**
  - Audit summaries list changed column names only (or `delete`).
  - Lists and searches page with the `(value, pk)` keyset read `SubIndexRangeAfter`. Tenant lists walk the tenant index over `[id, id]`, and `GET /admin/_audit` reads only the caller's tenant entries before applying the limit.
  - Rows are read 4 at a time from the Writer snapshot; list/show cells cap at 256 bytes (the edit form carries full `:edit` values, using `<textarea>` when a value contains line breaks), pages cap at 100 rows or 512 KiB of projected output, and every response carries `Cache-Control: private, no-store`.
- **Tests:** [`tests/mvc/mvc_w8_admin_pure_test.aln`](../tests/mvc/mvc_w8_admin_pure_test.aln) (`-O2`, `-O1`, `--gc-size 65536`) and [`tests/mvc/mvc_w8_admin_acr_test.aln`](../tests/mvc/mvc_w8_admin_acr_test.aln) (`-O2`, `-O1`), both wired into `make test-mvc`.

---

---

## Technical Internals, Verification & Full Benchmarks Appendix

- **[Testing & Formal Verification (143 Public Lean 4 Theorems)](mvc-internals.md#10-testing--formal-verification)**
- **[Complete 6-Arm MVC Benchmark & Performance Profile](mvc-internals.md#13-benchmarks--performance-profile)**
