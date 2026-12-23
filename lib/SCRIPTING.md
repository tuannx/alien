# Alien Scripting Extensions & `alien-run`

[Repository README](README.md) · [CLI & Tooling](../docs/cli-and-tooling.md) · [API Reference](../docs/api-reference.md) · [Opt-In Package Catalog](README.md) · [Standard Macros](macros.aln)

Alien compiles standalone, zero-libc native ELF64 binaries fast enough to use directly for day-to-day scripts, test harnesses, and CLI tooling. The opt-in `lib/` scripting modules and the native `build/alien-run` script runner make that workflow ergonomic without growing the core compiler or runtime.

---

## Design: Zero Core Bloat

- **Opt-in library modules**: Everything under `lib/` is pure Alien source code resolved via `(import <name>)` and `--lib-dir lib` (auto-detected by `build/alien-run` whenever `<repo>/lib` exists). Nothing in `lib/` is embedded in `src/xa_stdlib.aln` or the runtime binary.
- **Zero external dependencies**: Both `build/alien-run` (`tools/xa_run.aln`) and the compiled scripts it runs are standalone zero-libc ELF64 binaries requiring only the Linux kernel (plus standard POSIX utilities when invoking shell/cache helpers).
- **Capability-enforced isolation**: Pure helper modules compile under `--caps none` and are safe in `par-let`/`pmap-vec` (for `--sandbox`/`--safe-jit`, amalgamate the module source into the program: those modes cannot resolve `lib/` imports); OS-facing scripting modules explicitly declare only the capabilities each function uses (`!io`, `!fs-ro`, `!fs`, `!exec`, `!actors`, `!try`, with zero `!dyn` thanks to effect-polymorphic `sh/with-temp-dir`). Importing an OS module into a build restricted with `--caps` requires every capability the module declares, even if you only call its pure helpers.
- **Transitive SHA-256 caching with private source snapshots**: `build/alien-run` parses `(import ...)` forms recursively via builtin `parse-lisp`, hashes the script, every transitively imported `lib/` module, compile flags (`-O2`, `--caps`, `--check-contracts`, `--shake`, `--fast`, `--no-typecheck`, `--strict-types`), and compiler/CLI fingerprints with builtin `sha256`, and caches compiled ELF64 binaries atomically in a mode-`0700` user-owned directory. On a cold build, the compiler reads a private snapshot of the exact hashed script and transitively imported `lib/` module bytes staged inside the cache directory so concurrent edits, retargeted symlinks, or newly created shadowing files never poison a cache key. A warm hit skips compilation and launches the cached binary with the canonical `ALIEN_SCRIPT_PATH` environment variable.

---

## Quickstart with `build/alien-run`

### 1. Minimal Script with Verbatim Argument Forwarding

Write a script defining `(def xa-cli-main () ...)`: its integer return value is the process exit code, and `(cdr (sys-argv))` receives every argument after `<script.aln>` verbatim:

```lisp
;; hello_script.aln
;; Minimal script that prints all forwarded arguments verbatim.
(def xa-cli-main () -> i64 !io
  (let ((args (cdr (sys-argv))))
    (print (cat "args=" (format-sexp args)))
    0))
```

Run it with `build/alien-run`:

```bash
# Cold compile (cached automatically for subsequent runs):
build/alien-run hello_script.aln --help --unknown -j 4
# => args=("--help" "--unknown" "-j" "4")

# Warm cache hit reuses the verified ELF64 binary directly:
build/alien-run hello_script.aln --help --unknown -j 4

# Pass flags before <script.aln> to alien-run; everything after <script.aln> (or --) goes to the script:
build/alien-run -O2 --build-only hello_script.aln
build/alien-run --no-cache hello_script.aln --dry-run
```

### 2. Importing Modules from `lib/`

`build/alien-run` auto-detects `<repo>/lib` as `--lib-dir`, so scripts can import `macros` or `*` modules directly. `--strict-types` checks imported runtime definitions too; use normal mode for gradual modules such as `str` in the shebang example below.

```lisp
;; greet.aln
(import macros)

;; Greet the first forwarded argument, or use a default when none was passed.
(def xa-cli-main () -> i64 !io
  (let ((args (cdr (sys-argv))))
    (if-let (who (if (pairp args) (car args) nil))
      (print (cat "hello, " who))
      (print "hello, alien"))
    0))
```

```bash
build/alien-run greet.aln world
# => hello, world
```

When you edit `greet.aln` or any transitively imported module under `lib/` (including dotted paths like `(import sh :as sh)` -> `lib/sh.aln`), `build/alien-run` automatically computes a new SHA-256 cache key and recompiles cleanly.

### 3. Direct Executable `#!` Shebang Scripts

Alien's reader (across `alien-compiler`, `alien`, `alien-run`, `alien-fmt`, `alien-eval`, `alien-opt`, `alien-render`, `alien-lean`, `alien-verify`, and `alien-link`) skips a leading `#!` line 0, so scripts can be marked executable and invoked directly:

```lisp
#!/usr/bin/env alien-run
(import str :as s)

;; Print a greeting with empty arguments omitted.
(def xa-cli-main () -> i64 !io
  (let ((args (cdr (sys-argv))))
    (print (s/join-nonempty (cons "hi" args) " "))
    0))
```

```bash
chmod +x hello.aln
PATH="$PWD/build:$PATH" ./hello.aln alien shebang
# => hi alien shebang
```

---

## `build/alien-run` CLI Reference

```text
Usage: alien-run [options] [--] <script.aln> [script-args...]
Options:
  --lib-dir <dir>       Module library root (default: auto-detected <repo>/lib from runner/CLI build/ parent)
  --compiler <path>     Path to alien-compiler (default: sibling of alien-run or PATH)
  --cli <path>          Path to alien CLI (default: sibling of alien-run or PATH)
  --cache-dir <dir>     Binary cache directory (default: $ALIEN_SCRIPT_CACHE, else <repo>/.build_cache/scripts, else ${TMPDIR:-/tmp}/alien-script-cache-<uid>)
  --caps <list>         Enforce static capability isolation at compile time (none, all, *, or comma list)
  --check-contracts     Enable runtime requires/ensures contract checks
  --fast                Use warm compile daemon when running (falls back to cold)
  --shake               Enable dead-code elimination for smaller cached binaries
  --build-only          Compile/fetch cached ELF binary and print its path (do not execute)
  --no-cache            Bypass binary cache and compile into a private temp dir (also via ALIEN_SCRIPT_NO_CACHE=1)
  --no-typecheck        Skip offline static type checking for faster script launch
  --strict-types        Require explicit type annotations on all top-level defs and reject implicit any
  -O2, --O2, --o2       Compile script with -O2 optimization
  --gc-size <N>, --gc-thresh <N>  Tune alien-run's own runtime GC heap (and --self-test children); pass after <script.aln> to tune the script's heap
  --self-test           Run the built-in self-test suite
  -h, --help            Print usage and exit 0
```

**Key guarantees & runtime notes**:

- **Entrypoint check**: A compiled script runs only an exported `(def xa-cli-main () ...)`; without one the binary would run its top-level code and exit `0`. Before compiling, `alien-run` therefore exits `1` with a diagnostic when the script defines `main` instead, defines `xa-cli-main` with `def-`/`defun-local` or only inside a `(module ...)`, leaves it out of a top-level `(export ...)`/`(export-c ...)` list, or defines no entrypoint and no top-level expressions. Scripts whose top-level expressions or macro calls do the work still run.
- **Warm cache hit & private snapshot compilation**: A hit verifies the SHA-256 sidecar and reuses the cached ELF64 binary without invoking the compiler. Compiler flags (`-O2`, `--caps`, `--check-contracts`, `--shake`, `--fast`, `--no-typecheck`, `--strict-types`) maintain separate cache entries. During a cold compile, `alien-run` compiles a private staged snapshot of the exact hashed script and transitively imported `lib/` module bytes, and re-hashes the live sources after compiling: if any file changed mid-compile, the binary is discarded rather than cached under a stale key, and the run retries (at most 3 attempts).
- **`ALIEN_SCRIPT_PATH` injection**: Sets the canonical absolute script path in the environment of the executed script. The launcher still runs the binary as a subprocess; a warm lookup may also run helper commands.
- **Option-parsing stop rule**: `alien-run` stops parsing its own flags at the first non-option `<script.aln>` (or after `--`). Any subsequent tokens (including `-h`, `--help`, `-j`, `--check`, or `--`) are forwarded verbatim to the compiled script. *(Runtime note: Alien's ELF `_start` stub still pre-scans `argv[1..]` before `--` for `--gc-size`/`--gc-thresh` and intercepts a leading `argv[1] == "--sandbox-worker"`; pass `--` before user arguments if those flags may appear.)*
- **Exit code & I/O propagation**: Captures child stdout/stderr via `sys-exec`, emits zero bytes for empty streams, preserves newline-terminated output without extra blank lines, and normalizes signal deaths to POSIX `128 + sig`. *(Runtime note: `print`/`print-err` append a trailing `\n` to non-empty output lacking one, and `sys-exec` supplies empty stdin `""`; for raw binary stdout/stderr or piped `stdin` streaming, run the compiled binary path printed by `--build-only` directly.)*
- **Safe binary cache**: Refuses symlinked cache directories (including symlinked parent prefixes or relative paths inside a symlinked CWD) and directories not owned by the current user; enforces mode `0700` (clearing any inherited setgid bit); publishes verified `.sha256` sidecars before binaries via atomic same-filesystem `sys-rename`; rebuilds automatically if an entry's sidecar is missing or corrupt; and removes day-old staging directories and temporaries left by runs killed mid-compile on the next cold compile. Setting `ALIEN_SCRIPT_NO_CACHE=1` bypasses the cache like `--no-cache` (unless `--build-only` is passed).
- **Self-test & flag safety**: `build/alien-run --self-test` covers `--caps`, `--check-contracts`, `--no-typecheck`, `--strict-types`, cache-key separation and invalidation, argument forwarding, `ALIEN_SCRIPT_PATH`, entrypoint diagnostics, mid-compile edits, and cache safety checks. Combining `--strict-types` with `--no-typecheck`, or `--build-only` with `--no-cache`, is rejected with exit status `2`.

---

## Opt-In Scripting Modules (`lib/`)

These scripting-focused modules are part of the broader **390+-module** opt-in `lib/` package tier (see [`lib/README.md`](README.md) for the complete package catalog). Import any module via `(import <name>)` (unqualified) or `(import <name> :as <alias>)` (qualified) with `--lib-dir lib` (or automatically via `build/alien-run`):

- **`str`:**
  - **File:** [`lib/str.aln`](str.aln)
  - **Capabilities (max across exports):** `pure` (`--caps none`)
  - **Actual Exports & Role:** String predicates/search (`starts-with`, `ends-with`, `contains`, `index-of`, `last-index-of`, `blank-p`, `digits-p`), trimming (`trim`, `trim-left`, `trim-right`, `rstrip-nl`), splitting/replacing (`split-lines`, `split-char`, `split-ws`, `split-str`, `replace-all`, `join-nonempty`), formatting (`repeat`, `pad-left`, `pad-right`, `trunc`, `fmt-commas`, `fmt-f64-1`, `fmt-f64-2`, `fmt-ms-from-ns`, `fmt-table`), strict int parsing (`parse-uint`, `parse-pos-int`, `parse-int-strict`), sorting/dedup/stats (`sort-strings`, `sort-ints`, `sort-i64s`, `sort-f64s`, `uniq-sorted`, `median-i64`, `min-i64`, `max-i64`, `median-f64`, `min-f64`, `max-f64`), and hex (`bytes-to-hex`, `hex-to-bytes`)
- **`sjson`:**
  - **File:** [`lib/sjson.aln`](sjson.aln)
  - **Capabilities (max across exports):** `pure` (`--caps none`)
  - **Actual Exports & Role:** Strict RFC 8259 JSON with reserved symbols for the `null`, `true`, and `false` literals, distinct from any decoded string or container (`SJNull`, `SJTrue`, `SJFalse` constructors, `sjsonatom-p`, `sjnull-p`, `sjtrue-p`, `sjfalse-p`, `json-null`, `json-true`, `json-false`, `json-null-p`, `json-true-p`, `json-false-p`, `json-bool-p`, `json-bool`), encoding/decoding (`json-escape`, `encode`, `encode-pretty`, `decode`), and safe typed object accessors (`jget-str`, `jget-int`, `jget-f64`, `jget-bool`, `jget-map`, `jget-vec`)
- **`cli`:**
  - **File:** [`lib/cli.aln`](cli.aln)
  - **Capabilities (max across exports):** `pure` (`--caps none`)
  - **Actual Exports & Role:** Result helpers (`ok`, `err`, `ok-p`, `unwrap-or`), declarative typed option parsing (`parse-args` for `flag`, `str`, `int`, `pos-int`, `f64`, `multi-str`, `--`, `_pos`, built-in `--help`/`-h`), and help formatting (`format-usage`)
- **`sh`:**
  - **File:** [`lib/sh.aln`](sh.aln)
  - **Capabilities (max across exports):** `pure` + `!io !fs-ro !fs !exec !actors !try`
  - **Actual Exports & Role:** Env (`getenv`, `getenv-or`, `getenv-many`), pure paths (`dirname`, `basename`, `path-join`), filesystem/temp (`cwd` `-> (? str)`, `realpath` (allows a missing final component), `realpath-existing` (requires the full path to exist), `abs-path`, `exists-p`, `file-p`, `dir-p`, `exec-p`, `symlink-p`, `file-size`, `files-equal-p`, `read-file-or`, `write-atomic`, `mkdir-p`, `rm-rf`, `cp-file`, `copy-tree`, `chmod`, `hardlink`, `mktemp-dir`, `mktemp-file` `-> (? str)`, effect-polymorphic `with-temp-dir` `(!fs-ro !exec !try !e)`), host/tool discovery & CSPRNG (`sys-which`/`which`/`find-qemu-aarch64`/`find-gnu-time` `-> (? str)`, `nproc`, `find-lean`, `safe-exe-p` `-> bool`, `rand-hex`), and typed tuple process execution / monitored parallel actor pool (`norm-rc`, `exec-cmd`/`exec-env`/`exec-in-dir`/`exec-timeout`/`exec-ulimit-v` `-> (tuple i64 str str)`, `exec-timed` `-> (tuple i64 str str i64)`, `exec-timed-rss` `-> (tuple i64 str str i64 any)`, `run-parallel` `-> (list (tuple any i64 str str i64))`)
- **`bench`:**
  - **File:** [`lib/bench.aln`](bench.aln)
  - **Capabilities (max across exports):** `pure` + `!io !fs !exec`
  - **Actual Exports & Role:** Pure i64/f64 stats (`median-i64`, `min-i64`, `max-i64`, `median-f64`, `min-f64`), exact fixed-decimal formatting & ratio gates (`fmt-f64-1`, `fmt-f64-2`, `ratio-str`, `exceeds-limit-p`), command repetition timing (`time-cmd-reps` `-> (tuple bool f64 f64 str str)`: `!io !exec`), and interleaved A/B compiler benchmarking (`run-ab-bench` `-> (tuple bool (list (tuple str f64 f64 f64 f64 str i64)) str)`: `!io !fs !exec`)
- **`testkit`:**
  - **File:** [`lib/testkit.aln`](testkit.aln)
  - **Capabilities (max across exports):** `pure` + `!io !fs-ro !exec !try`
  - **Actual Exports & Role:** Zero-fork Makefile/assembly freshness check (`check-assembled`: `!fs-ro !try`), backend entrypoint mapping & compilation (`backend-entry` `-> (? str)`: pure, `compile-aln` `-> (tuple i64 str str)`: `!exec`), `[SKIP]` log extraction (`skip-scan`, `skip-tools`: pure), structured assertions (`expect-eq`, `expect-contains`, `expect-rc` `-> (tuple bool str str)`: pure), and fail-closed exits and skips (`fail!`, `finish!`, `skip!`, `skip-suite!`: `!io`; `fail-lines`, `has-skip-suite`, `has-output-line`: pure)
- **`devtools.suite_runner`:**
  - **File:** [`lib/devtools/suite_runner.aln`](devtools/suite_runner.aln)
  - **Capabilities (max across exports):** `pure` + `!io !fs !fs-ro !exec !actors !try` (imports `sh` and `testkit`, so importers need `sh`'s capabilities and cannot use `--strict-types`)
  - **Actual Exports & Role:** Parallel, fail-closed runner for a directory of `*_test.aln` suites (`run-suite-dir`): shebang script suites run with `build/alien-run`, others run `main` with the caller's allowlisted flags (capability-free only under `--caps none`), each in its own temporary directory under a 300 s limit (an explicit skip when no trusted `timeout` exists); allowlisted compiler flags (`suite-flags-ok-p`), result checks (`suite-check-output`, and `wasm-check-output` for `run-wasm-suite-dir`, which reruns the non-shebang suites as `wasm32-wasi` programs under Node), skip lines with repeats (`suite-skip-lines`) and `PASSED-WITH-SKIPS` summaries (`suite-summary-line`), and the shebang dispatch rule (`suite-script-p`, `dispatch-self-check-p`)
- **`san_probe`:**
  - **File:** [`lib/san_probe.aln`](san_probe.aln)
  - **Capabilities (max across exports):** `pure` + `!io !fs-ro !exec` (imports `sh`)
  - **Actual Exports & Role:** Cached sanitizer compiler probe (`probe-sanitizer-cc`, `probe-sanitizer-flags` `-> (pair sym str)`: `!fs-ro !exec`; `san-cc-or-skip!`: `!io !fs-ro !exec`; `sanitizer-flags`: pure)
- **`devtools.prof`:**
  - **File:** [`lib/devtools/prof.aln`](devtools/prof.aln)
  - **Capabilities (max across exports):** `pure` (`--caps none --strict-types`)
  - **Actual Exports & Role:** Profile parsing for Alien `--profile-json`/`--profile`/`--trace` output, `--gc-stats` lines, folded stacks and `perf script` text (`parse-format`, `detect-format`, `parse-profile-json`, `parse-profile-text`, `parse-trace`, `parse-gc-stats`, `parse-folded`, `parse-perf`), static ELF64 `BTBL` symbolization (`elf-symtab`), hotspot and diff reports (`top-table`, `gc-summary`, `summary-json`, `diff-mismatch`, `diff-table`, `diff-json`, `folded-text`), self-contained SVG flamegraphs (`render-svg`, `render-diff-svg`), escaping and a zero-dependency XML well-formedness checker (`xml-escape`, `json-str`, `xml-check`), and the option parser of [`tools/scripts/alien-flamegraph.aln`](../tools/scripts/alien-flamegraph.aln) (`parse-cli`, `usage-text`)

### Capability Tiers

1. **Pure modules (`str`, `sjson`, `cli`, `devtools.prof`)**: require zero capabilities (`--caps none`; `devtools.prof` also passes `--strict-types`) and can be imported into pure logic and parallel `par-let`/`pmap-vec` pipelines. They are not Lean-extractable with `--lean`: for example, `str` uses f64 literals and `sjson` uses unmodelled byte operations. Sandboxed code (`--sandbox`/`--safe-jit`) needs the module source amalgamated into the program.
2. **OS scripting modules (`sh`, `bench`, `testkit`)**: keep pure helpers capability-free at the function level (`dirname`, `basename`, `path-join`, `norm-rc`, `median-*`, `min-*`, `max-*`, `fmt-f64-*`, `ratio-str`, `exceeds-limit-p`, `backend-entry`, `skip-scan`, `skip-tools`, `expect-*`, `fail-lines`, `has-skip-suite`, `has-output-line`, `sanitizer-flags`; importing the module into a `--caps`-restricted build still requires the capabilities the module declares) and annotate each effectful entrypoint with its minimal capability set (`!fs-ro`, `!fs`, `!io`, `!exec`, `!actors`, `!try`, zero `!dyn`):
   - `sh`: `!fs-ro` (`cwd`, `abs-path`, `exists-p`, `file-p`, `dir-p`, `exec-p`, `symlink-p`, `file-size`, `rand-hex`; `cwd`, `abs-path`, and `symlink-p` are zero-fork syscalls), `!fs-ro !try` (`files-equal-p`, `read-file-or`), `!fs` (`mkdir-p`), `!fs !try` (`write-atomic`), `!exec` (`getenv*`, `realpath`, `realpath-existing`, `cp-file`, `copy-tree`, `chmod`, `hardlink`, `mktemp-*`, `exec-cmd`, `exec-env`, `exec-in-dir`, `exec-ulimit-v`), `!fs-ro !exec` (`rm-rf`, `sys-which`, `which`, `nproc`, `find-*`, `safe-exe-p`, `exec-timeout`), `!io !exec` (`exec-timed`), `!io !fs !exec !try` (`exec-timed-rss`), `!fs-ro !exec !try !e` (effect-polymorphic `with-temp-dir`, propagating the thunk's effects without `!dyn`), `!io !fs-ro !exec !actors !try` (`run-parallel`). *(Note: Alien's `xa-try` is nestable outside sandboxes on both compiled targets and in `alien-eval`, so `!try` helpers such as `read-file-or` and `write-atomic` work safely inside `with-temp-dir` thunks; `xa-try` remains disallowed inside `xa-jit-sandbox*`.)*
   - `bench`: `!io !exec` (`time-cmd-reps`), `!io !fs !exec` (`run-ab-bench`).
   - `testkit`: `!fs-ro !try` (`check-assembled`), `!exec` (`compile-aln`), `!io` (`fail!`, `finish!`, `skip!`, `skip-suite!`); it imports only `str`, so a `--caps io,fs-ro,exec,try` build accepts it.
   - `san_probe`: `!fs-ro !exec` (`probe-sanitizer-cc`, `probe-sanitizer-flags`, which do their cache I/O through subprocesses, so they need neither `!fs` nor `!try`), `!io !fs-ro !exec` (`san-cc-or-skip!`); importing it also requires the capabilities `sh` declares.
   - `devtools.suite_runner`: pure (`suite-script-p`, `suite-flags-ok-p`, `suite-check-output`, `wasm-check-output`, `suite-skip-lines`, `suite-summary-line`, `dispatch-self-check-p`) and `!io !fs !fs-ro !exec !actors !try` (`run-suite-dir`, `run-wasm-suite-dir`); it imports `sh` and `testkit`, so importers need `sh`'s capabilities, and `testkit` keeps it out of `--strict-types` builds.

### Safety Notes

- **`sjson` sentinels**: Only the JSON literals `null`, `true`, and `false` decode to the reserved symbols `'__sjson_null`/`'__sjson_true`/`'__sjson_false`; a JSON array such as `[3595241]` stays a vector and can never pass `json-true-p`/`jget-bool`. `encode` accepts Alien `t` and `nil` (true/null), rejects other symbols, non-empty lists (use `vec`), non-string keys and invalid UTF-8 strings, and cannot tell ADT/struct values from plain vectors (both are flat vectors at runtime). Both encoders and the decoder reject exact integers larger than 4300 decimal digits (excluding the sign). `decode` also rejects duplicate object keys; `json-escape` stays total but writes invalid UTF-8 bytes as `\u00XX`.
- **`str` formatting and parsing**: `fmt-f64-1`/`fmt-f64-2` (and `bench`'s versions) never use exponent form: exact integers keep every digit, f64 values round once from their exact binary value with ties away from zero (`1.25` -> `"1.3"`, `2.675` -> `"2.67"` because it is stored as 2.67499...). `parse-uint`/`parse-pos-int`/`parse-int-strict` reject inputs over 4300 digits. `pad-*`/`trunc` never split a UTF-8 code point (a multi-byte fill may leave the result up to 3 bytes short), `fmt-table` lines never end in spaces, `join-nonempty` raises on non-string elements, and `contains`/`index-of`/`split-str`/`replace-all` are O(n*m) in the worst case for adversarial needles. `bytes-to-hex`, `hex-to-bytes` and `replace-all` write into one buffer (sized exactly for hex), so 8 MB of input peaks at 16-48 MB live instead of 0.4-0.8 GB (`tests/core/str_mem_test.aln` in `./tests/run_pkg_test.aln pure`), and results over 64 MiB still fail with the runtime's string-limit error.
- **`cli`**: a value option never takes `--` or a known option as its separate-token value (write `--out=--verbose` for such values). For an empty string, use `--out ""` rather than `--out=` or `-o=`. `-o=VALUE` strips the `=`, `--no-<flag>` turns off a flag unless that name is explicitly defined, and spec defaults are validated against their kinds.
- **`sh` process wrappers**: `exec-cmd` (and `exec-timed`) use the `sys-exec` search for bare `argv[0]`: `/usr/bin`, `/bin`, then `/usr/local/bin`. Wrappers that resolve a bare command before launch, such as `exec-in-dir` and `exec-timeout`, also search absolute entries of the effective `PATH` after those system directories. Empty and relative entries are ignored; use an absolute executable path to avoid a `PATH` lookup. `exec-timeout` (and `run-parallel` timeouts) run `timeout -k 2 -- <secs>` and return rc 127 if no trusted `timeout` exists. The timeout does not guarantee that all descendants stop or that the output pipes close by the deadline.
- **`sh` environment**: `getenv`/`getenv-or`/`getenv-many` read exported values by running `/usr/bin/env -0` directly, without a shell. For example, `PWD` is only available as an exported value, not as a current-directory query. The `env-pairs` of `exec-env`, `exec-in-dir`, `exec-timeout`, and `run-parallel` apply in order: the last pair for a name wins, so `(("K" . "v") ("K" . nil))` runs the command with `K` unset, and the `PATH` used to resolve a bare command follows the same rule.
- **`sh` filesystem errors**: `exists-p`, `file-p`, `dir-p`, `exec-p`, `symlink-p`, `file-size`, `mkdir-p`, and `rm-rf` call `sys-stat`/`sys-lstat` directly, so a symlink loop (`ELOOP`) or an unsearchable directory (`EACCES`) on the path raises. The `!try` helpers `read-file-or`, `files-equal-p`, and `write-atomic` (and the `exec-timed-rss` time-binary probe) catch those errors and return the fallback, `nil`, or no RSS instead; use `fs_safe` for fail-closed path resolution.
- **`sh/rm-rf`**: besides the textual guards, it canonicalizes the entry it would delete (the link itself for a symlink) and refuses `/`, top-level directories, `$HOME`, `$TMPDIR`, `/tmp`, the current directory, and any ancestor of those; an existing path that cannot be canonicalized is refused. The check is advisory against concurrent renames between the check and the `rm`.
- **`sh` tool discovery**: `sys-which`/`which`/`find-lean` reject hits that other users could replace: world-writable files or directories, group-writable entries unless the group is the user's private group, ancestors (of the hit and of its symlink target) that others can write without the sticky bit, and symlinks into such directories. `safe-exe-p` applies the same checks to an explicitly named absolute path (such as a `--lean FILE` flag).
- **`bench/run-ab-bench`**: `cap-argv` wraps the compiles and the untimed parity warmups only; timed samples run the binaries directly (plus `taskset` when pinned) so wrapper startup never skews ratio gates. Cap the whole bench process if the timed runs need a memory bound too.
- **`testkit`**: `expect-contains` fails on an empty needle. `skip-scan` raises on non-string input and ignores an incomplete legacy `elf_vs_gas` summary without consuming later lines.
- **`testkit` fail-closed exits**: under `build/alien --run main` or `<bin> --call main`, only `xa-cli-main` maps its return value to the exit status, so a `(def main () -> i64 ...)` that returns `1` exits `0`. A test entry that is not `xa-cli-main` must end with `(tk/finish! ok marker fail-msg)` (prints the marker and returns `0`, or prints `[FAIL] fail-msg` and raises) or call `(tk/fail! msg)` (prints `[FAIL] msg` on stdout, then raises, so the process exits nonzero). Never call either inside `xa-try`, which would catch the raise. `(tk/skip! check reason)` prints the standard `[SKIP] check: reason` line. A test that intentionally runs nothing calls `(tk/skip-suite! suite reason)`, which adds the `[SKIP-SUITE] suite: reason` sentinel, and prints no pass marker: [`tests/ml/run_ml_tests.aln`](../tests/ml/run_ml_tests.aln) and [`tests/run_pkg_test.aln`](../tests/run_pkg_test.aln) count an exit-0 run without its marker as a skip only when that sentinel is present and `fail-lines` finds no `[FAIL]`, `FAIL:`/`FAIL <name>`, `ERROR`, `LispError` or leading `*_FAILED` line; anything else is a failure. `has-output-line` matches a marker as a whole trimmed stdout line (bare or as a printed string), for short markers such as `t` or `42` that a substring test would find inside unrelated output.
- **`san_probe`**: `(sp/probe-sanitizer-cc kind need-asan-header)` (kind `'asan`, `'ubsan`, `'asan-ubsan`, `'tsan` or `'msan`; it raises on an unknown kind or when it cannot create a temporary directory, while an unusable cache only costs a fresh probe) compiles, links and runs a small C program (`cc -std=c11 <flags> probe.c -o probe`) with that kind's `-fsanitize=` flags (`sanitizer-flags`; with `need-asan-header`, the program also includes `<sanitizer/asan_interface.h>`) and returns `(ok . cc)` for the first compiler that passes or `(skip . reason)` naming each failure; `(sp/probe-sanitizer-flags flags need-asan-header)` does the same for an explicit flag list (`ml.runtime_build`'s `san-cc-for` uses it). Candidates, deduplicated by real path and name: `ALIEN_ML_SAN_CC`, then `ALIEN_ML_SANITIZER_CC` (a bare name is resolved with `sh/which`; a value containing `/` is made absolute and must pass `sh/safe-exe-p`, and a rejected value is named in the skip reason), then `clang`, `gcc` and `cc` as found by `sh/which`; point `ALIEN_ML_SAN_CC` at any other sanitizer-capable toolchain. `ALIEN_ML_SAN_CC_ONLY=1` restricts the probe to the env-named compilers (for example, `ALIEN_ML_SAN_CC=/usr/bin/gcc ALIEN_ML_SAN_CC_ONLY=1` reproduces a host without sanitizer runtimes). Results are cached per process (keyed by pid and process start time) in `${TMPDIR:-/tmp}/alien-san-<euid>/`, which is used only when it is a real directory owned by the effective uid with mode exactly `0700`; a cache entry is read only from a regular, non-symlink file, and a cached compiler must still pass `sh/safe-exe-p`. `(sp/san-cc-or-skip! kind need-asan-header gate)` returns the compiler, or prints `[SKIP] gate: reason` and returns `nil`, so a sanitizer gate skips only when no compiler can sanitize and a real compile error in the gated build still fails.
- **`devtools.prof`**: every parser returns `(r/Err msg)` on malformed input instead of raising. Frame names are cleaned once (C0, DEL and C1 control characters become `?`, invalid UTF-8 becomes U+FFFD, names over 1024 bytes are cut, a leading UTF-8 byte order mark is ignored) and `render-svg`/`render-diff-svg` XML-escape all text, so a symbol name cannot inject markup or terminal escape sequences. Counters are capped at 2^59 with saturating sums, stacks deeper than 256 frames fold into one `[+N frames]` frame, GC lines keep at most 64 distinct counter names, frame rectangles scale both edges so click-to-zoom never hides a child, and `elf-symtab` bounds every table walk and name scan. The JSON decoder (`json-decode`, behind `parse-profile-json`) copies an escaped string into one buffer, so 16 MB of escapes peak at about 16 MB live instead of 152-784 MB ([`tests/core/prof_mem_test.aln`](../tests/core/prof_mem_test.aln), run by `pure`). Diff only profiles with the same unit: `diff-mismatch` returns the reason (cycles, ns and samples never mix), and `tools/scripts/alien-flamegraph.aln --diff` refuses such pairs.
- **Tests**: `PATH="$PWD/build:$PATH" ./tests/run_pkg_test.aln [all|pkg|fs|pure|os|fastpaths|lsp|prop]` (also run by `make test` and `make test-lib`) covers every module across `-O1`, `-O2`, and GC64K, plus Lean 4 extraction of `path`. `fastpaths` includes [cross-library regressions](../tests/core/lib_fastpaths_test.aln), including atomic writes to a 255-byte basename and the `fs_safe` error contract when the current directory has been removed; `fs` also runs the [round-18 `sh`/`testkit` regressions](../tests/core/r18_audit_test.aln) (fail-closed `!try` helpers on symlink loops and unsearchable directories, ordered `env-pairs`), and `pure` also runs the [`prof` suite](../tests/prof_test.aln) under `--strict-types --caps none`; [`opus_r15_flamegraph_cli`](../tests/regress/opus_r5-r15/opus_r15_flamegraph_cli.aln) and [`opus_r24_flamegraph_audit`](../tests/regress/opus_r16-r479/opus_r24_flamegraph_audit.aln) drive `tools/scripts/alien-flamegraph.aln` end to end. `prop` runs the [`prop` suite](../tests/core/prop_test.aln) (also on AArch64 under `qemu-aarch64`) and the [`alien-prop.aln` CLI smoke test](../tests/tooling/prop_cli_test.aln).
