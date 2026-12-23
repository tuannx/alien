# JSON and web library cross-language benchmark

Run from the repository root on Linux after building the toolchain (`make compiler tools`):

```sh
export PATH="$PWD/build:$PATH"
mkdir -p /tmp/json-web
./bench/json_web/run.aln CPU /tmp/json-web [ALIEN_BEFORE|-] [REPS] [WORK,...]
```

`CPU` is the idle CPU every timed process is pinned to with `taskset`, `REPS` (9 to 101, default 9) is the number of interleaved rounds, and `WORK` selects workloads (default: all). `ALIEN_BEFORE` adds a previously built `driver.aln` executable to the same rotation, so a library change can be measured against its parent:

```sh
build/alien --lib-dir OLD_TREE/lib --caps io,fs -O2 --file OLD_TREE/bench/json_web/driver.aln --bin /tmp/json-web-before
./bench/json_web/run.aln 4 /tmp/json-web /tmp/json-web-before 9
```

Each run writes `results.json` (medians, the raw series, `ALLOC_BYTES` from `ALIEN_GC_STATS=1`, tool versions, CPU model and `uptime` before and after) into a fresh child of the scratch directory and prints one summary line per arm.

## What is measured

- **`json`:**
  - **Input and operation:** Parse and re-serialize a 2,090,290-byte nested API payload (3,729 orders: strings with and without escapes and UTF-8, integers, floats, arrays, objects) to canonical compact JSON with sorted keys, through `json`.
  - **Arms:** Alien, C, Rust, Go, Node, Python
- **`sjson`:**
  - **Input and operation:** The same document through `sjson` `decode` and `encode`.
  - **Arms:** Alien, C, Rust, Go, Node, Python
- **`jsonl`:**
  - **Input and operation:** Stream 50,000 log records (13,695,104 bytes), keep `warn`/`error` levels, HTTP status >= 500 or latency >= 950 ms, and emit the 15,756 kept records as JSON Lines (`jsonl` `fold-lines` and `encode-lines`).
  - **Arms:** Alien, C, Rust, Go, Node, Python
- **`jsonrpc`:**
  - **Input and operation:** Parse, validate, dispatch and encode 50,000 JSON-RPC 2.0 lines (requests, notifications, invalid versions, unknown methods and a 3-frame batch every 40th line) with `jsonrpc` `dispatch-frame`.
  - **Arms:** Alien, Go, Node, Python
- **`sse`:**
  - **Input and operation:** Parse a 50,000-chunk OpenAI-style Server-Sent Events stream (content deltas, two tool calls, keep-alive comments, ids, a final stop chunk and `[DONE]`) with `sse` `parse-openai-stream`, then serialize the accumulated choice.
  - **Arms:** Alien, Go, Node, Python
- **`jwt-hs256`:**
  - **Input and operation:** Sign and verify 20,000 HS256 JWTs (`webauth`), checking `exp`/`nbf` at a fixed time.
  - **Arms:** Alien, Go, Node, Python
- **`jwt-eddsa`:**
  - **Input and operation:** Sign and verify 1,000 EdDSA (Ed25519) JWTs.
  - **Arms:** Alien, Go, Node
- **`semver`:**
  - **Input and operation:** Parse 50,000 SemVer 2.0.0 versions, stable-sort them by precedence and format them (`semver`).
  - **Arms:** Alien, Go, Node, Python
- **`glob`:**
  - **Input and operation:** Match 50,000 paths against 12 path-aware glob patterns (`**/`, braces, classes) and emit one bitmap line per pattern (`glob`).
  - **Arms:** Alien, Go, Node, Python

`fixtures.aln` generates every input deterministically; `goldens.json` pins each fixture's length and SHA-256, the full SHA-256 of each workload's canonical output and a timed-call signature (output length and a sampled checksum). Before any timing, every arm writes its complete output to a private verification file that must match the pinned SHA-256; each timed call then prints the signature, which is checked again. Fixture keys are sorted and floats always carry a fraction, so the comparators' canonical output matches byte for byte (Go uses `SetEscapeHTML(false)`).

Measurements include process startup and one input read from a warm page cache, but not compilation or verification-file writes. Every arm runs pinned to one CPU, one process at a time, with the starting arm rotated each round; the `bench/xlang/timer.c` `wait4` adapter records wall time, user plus system CPU time and peak RSS, and each arm also reports its in-process library time. Interpreters are called by absolute path so no wrapper runs inside a timed process.

## Differential check

`difftest.aln` compares the libraries against a reference library tree. This recipe extracts the `lib/` of `origin/main` into a private scratch directory, which is removed on exit, and returns the differential's exit status (any failed step stops it with a non-zero status):

```sh
(
  set -eu
  ref=$(git rev-parse --verify 'origin/main^{commit}')
  scratch=$(mktemp -d)
  trap 'rm -rf -- "$scratch"' EXIT
  git archive --format=tar -o "$scratch/ref.tar" "$ref" lib
  mkdir -- "$scratch/ref"
  tar -xf "$scratch/ref.tar" -C "$scratch/ref"
  ./bench/json_web/difftest.aln "$scratch/ref/lib" "$scratch/out" 600
)
```

It builds `diff_cases.aln` (10 families, `CASES_PER_FAMILY` each, an integer in `4..1000000`, a quarter as many for the slow Ed25519 and EdDSA JWT families) against both trees, each beside its own `diffcompat/{ref,new}/jwdiff_compat.aln` adapter (the reference side expresses the newer `parse-range`, `fold-lines` and `stringify-lines` through the APIs it already has), runs `-O1`, `-O2` and `-O2` with a 64 KiB GC heap, and AArch64 `-O2` with and without the small heap under `qemu-aarch64` (`[SKIP]` without it), and fails on any line that differs from the reference or between modes. Each tree must be a symlink-free readable plain directory path holding exactly one layout of every moved module the cases or adapters import (`glob.aln` or `text/glob.aln`, `semver.aln` or `devtools/semver.aln`, `jsonl.aln` or `jtools/jsonl.aln`, `jsonrpc.aln` or `jtools/jsonrpc.aln`), validated in O(1) directory probes without listing directory entries; a symlink anywhere along the path (including before `.` or `..`), a tree with both or neither, a symlinked, non-directory or unreadable package directory (`text`, `devtools`, `jtools`), a module entry that is not a regular file (a directory, FIFO or symlink, dangling or not), or a scratch directory whose `ref` or `new` subdirectory already exists fails with exit status 1 before creating any directory or starting any build, and a flat tree gets the flat `(import ...)` spelling in both `diff_cases.aln` and `jwdiff_compat.aln`. Both trees must stay unchanged during a run: the layouts are validated once, the case and adapter programs of each side are written into freshly created `ref`/`new` directories from that validated layout, and both are re-validated before the candidate build, so a tree whose layout changed fails with exit status 1 instead of switching imports. Every result is rendered canonically (maps in `map-keys` order, raw bytes escaped, long strings hashed), raised errors included.

## Profiling

Build the driver with `build/alien --lib-dir lib --caps io,fs -O2 --file bench/json_web/driver.aln --bin DRIVER`, generate inputs with `build/alien-run -O2 bench/json_web/fixtures.aln DIR`, and profile one workload directly: `perf stat -e cycles:u -- DRIVER jsonl DIR/logs.jsonl` or `perf record -e cycles:u -- DRIVER glob DIR/glob.txt` (add `-g` to the build for symbols). A third argument writes the full output to a verification file instead of printing the signature.

## Current Results and Open Compiler Optimization Opportunities

Latest CPU-24 9-rep in-process measurements (`results.json`, GCC 15.2.1, Rust 1.99.1, Go 1.27.3, Node v24.19.0, Python 3.12.15, Clang 21.1.0 C ASan+UBSan+LSan clean, all 41 arms `med/min <= 1.151`, max Alien `1.071`, `2.86x` equal-suite geomean vs best native):

- **Alien #1 on 9 of 9 workloads:** `json` **18.31 ms** (**1.34x** Rust `24.56 ms`, **2.05x** Node `37.54 ms`, **2.09x** C `38.34 ms`, **3.34x** Python `61.11 ms`, **5.43x** Go `99.47 ms`), `sjson` **18.71 ms** (**1.27x** Rust `23.85 ms`, **2.03x** Node `37.90 ms`, **2.07x** C `38.72 ms`, **3.30x** Python `61.67 ms`, **5.31x** Go `99.44 ms`), `jsonl` **42.42 ms** (**1.05x** C `44.73 ms`, **1.51x** Rust `64.05 ms`, **2.86x** Node `121.29 ms`, **6.52x** Python `276.75 ms`, **10.18x** Go `431.86 ms`), `jsonrpc` **31.11 ms** (**2.60x** Node `80.88 ms`, **6.45x** Go `200.61 ms`, **7.76x** Python `241.52 ms`), `sse` **10.90 ms** (**8.03x** Node `87.58 ms`, **8.67x** Go `94.55 ms`, **16.55x** Python `180.43 ms`), `jwt-hs256` **61.76 ms** (**4.57x** Go `282.36 ms`, **5.74x** Python `354.81 ms`, **14.28x** Node `881.70 ms`), `jwt-eddsa` **97.31 ms** (**1.21x** Go `118.16 ms`, **2.23x** Node `216.56 ms`), `semver` **43.27 ms** (**1.94x** Node `83.93 ms`, **2.43x** Go `105.36 ms`, **3.75x** Python `162.27 ms`), `glob` **10.98 ms** (**6.09x** Node `66.84 ms`, **9.95x** Python `109.26 ms`, **17.11x** Go `187.80 ms`).

Open compiler optimization opportunities on `jsonl`:

- **Zero-copy borrowed string slices:** Parsing each JSONL object still allocates fresh GC strings for field keys and string values before `jsonl/filter-encode-lines` inspects and re-emits kept records. Borrowed read-only `str` slices backed by the input buffer would cut allocation and GC traffic on discarded lines and close the remaining gap to C.
