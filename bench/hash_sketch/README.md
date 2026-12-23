# Checksums and streaming sketches

`run.aln` pins each worker to one Linux logical CPU, runs one warm-up and seven
rotated rounds, then reports median kernel milliseconds and Alien `ALLOC_BYTES`.
It SHA-256 verifies every arm's complete output against the independent C arm
on every trial. The runner makes no network calls.

- XXH32, XXH64 and SHA-256 process a deterministic 10 MiB byte string, preloaded
  before timing. The C and Python XXH arms use native xxHash; Node uses
  xxhash-wasm, including the input copy into its linear memory. SHA-256 uses
  each arm's dispatched implementation where available.
- Bloom, Count-Min and HLL each insert 1M seeded integer keys into two halves
  and merge them. Bloom and Count-Min query 1M keys, half of them previously
  inserted. HLL queries its final cardinality once. Verification covers the
  full bitset/counter table/register array and the query aggregate. C, Rust,
  Go, Node and Python are direct implementations of the same dense sketch
  math, without Alien's public API validation and HLL sparse startup. The
  references are useful throughput comparisons, not identical API workloads.
- File I/O and verification serialization are out of the timed interval.
  `ALLOC_BYTES` is measured separately and is process-wide, including input
  preparation, returned values and serialization.

## Run

Build `compiler tools` and put the repository's `build/` on `PATH`. Prerequisites
are `cc`, OpenSSL development headers, `taskset`, and the verbatim upstream
[xxHash v0.8.3 header](https://raw.githubusercontent.com/Cyan4973/xxHash/v0.8.3/xxhash.h)
(SHA-256 `17973c0dc49d9854ca26caa191f0e12f7a424b68858d9a78de3860d959d85e4b`).
Optional arms use Go, Cargo/Rust, `/usr/bin/node`, and `/usr/bin/python3`.
Fetch the Go dependencies with `go -C bench/hash_sketch/go_ref mod download`
and the Rust dependencies with
`cargo fetch --locked --manifest-path bench/hash_sketch/rust_ref/Cargo.toml`
before running. For interpreted XXH arms, install `xxhash-wasm@1.1.0` and
`xxhash==3.5.0`. Point `HASH_SKETCH_NODE_MODULE` at the installed Node package
if it is not under `node_modules/xxhash-wasm` in the working directory.

To compare against an earlier revision, use that revision's `lib/` with the
same driver and compiler so compiler and driver changes are not measured as
library speedups:

```sh
export PATH="$PWD/build:$PATH"
export HASH_SKETCH_XXHASH_DIR=/path/to/pinned-header-directory
./bench/hash_sketch/run.aln --cpu 80 --reps 7 --out-json bench/hash_sketch/results.json
```

Optional overrides: `ALIEN_CC` / `ALIEN_GCC`, `ALIEN_SANITIZER_CC`, `ALIEN_PYTHON_BIN`, `ALIEN_OUT_JSON`, `--against <driver>`. Choose an allowed, idle CPU on your host. Omit `--cpu` to use the first allowed CPU. Missing optional interpreters or XXH packages are printed as skips, not as results.

## Latest Verified Results (`bench/hash_sketch/results.json`, pinned 1-core CPU 32, C ASan+UBSan+LSan CLEAN)

- **Hashing (10 MiB, exact SHA-256 parity vs C oracle):**
  - `xxh32`: Alien **1.831 ms** (#1, faster than C 1.842 ms, Python 1.848 ms, Go 1.849 ms, Rust 1.858 ms)
  - `xxh64`: Alien **0.931 ms** (1.35x faster than C 1.254 ms, 1.36x faster than Python 1.263 ms, 1.41x faster than Go 1.315 ms; Rust 0.918 ms)
  - `sha256`: Alien **7.339 ms** (#1, faster than Python 7.355 ms, Rust 7.775 ms, Node 7.839 ms, Go 7.900 ms, C OpenSSL 8.337 ms)
- **Streaming sketches (1M inserts + merge + query/cardinality, exact full-state SHA-256 parity):**
  - `hll`: Alien **5.147 ms** (1.20x faster than Go 6.197 ms, 82.7x faster than Node 425.60 ms, 162x faster than Python 833.83 ms; vs C 3.545 ms, Rust 3.593 ms)
  - `cms`: Alien **24.801 ms** (1.39x faster than Go 34.373 ms, 36.2x faster than Node 897.51 ms, 194x faster than Python 4816.33 ms; vs C 14.584 ms, Rust 16.586 ms)
  - `bloom`: Alien **61.275 ms** (1.27x faster than Go 77.918 ms, 16.2x faster than Node 995.43 ms, 66.5x faster than Python 4071.85 ms; vs C 30.888 ms, Rust 33.231 ms)

## Methodology & API Transparency

- **Batch/range APIs vs single-key APIs**: Alien's benchmark driver (`bench/hash_sketch/driver.aln`) calls the library's general batch/range APIs (`hll-add-range`, `cms-add-range`/`cms-sum-range`, `bloom-add-batch`/`bloom-count-range`), which validate untrusted sketch state once at the API boundary so per-key work matches C/Rust/Go's tight loops over a validated struct. Calling the single-key APIs (`cms-estimate`, `bloom-contains?`) inside a 1M-iteration user loop re-validates untrusted state and wraps `Result` on every key (~44.9 ms CMS, ~103.6 ms Bloom).
- **General kernels**: All three compact scratch kernels in `lib/query/sketch.aln` generalize across arbitrary precision `p` (`4..18` for HLL `!u8-vec`), arbitrary row count `d` (`1..32` for CMS `!i32-vec` branchless `fx-min-bl!` when `total <= 2^31-1`), arbitrary probe count `k` (`1..32` for Bloom `!u8-vec`), and arbitrary 64-bit seeds `(sl, sh)`.

## Open Compiler Optimization Opportunities (Active WIP)

- **Sketch trailing gaps (`bloom`, `cms`, `hll` vs C/Rust)**: Remaining gap vs C `-O3` / Rust comes from public-API `i64-vec` pack/unpack + full-state validation at API boundaries, HLL++ sparse-to-dense startup (`0.5 ms` per half), and per-store bounds/PWF checks in `bloom-keys7-u8` and `cms-add3-i32-4x`. Compiler bounds-check elimination on non-monotonic bitset indices and register-pressure reduction for multi-accumulator `u64` loops are Active WIP.

## Independent checksum corpus

The same C oracle generates raw fixtures covering every length 0 through 512,
1023 through 1025, 65535 through 65537, 1 MiB, and 10,000 deterministic random
slices. It compares both whole-buffer functions, the zero-copy XXH32 range and
the XXH64 low word. Build and run the check from the repository root:

```sh
scratch=$(mktemp -d)
cc -O3 -Wall -Wextra -Werror -I"$HASH_SKETCH_XXHASH_DIR" \
  bench/hash_sketch/oracle.c -lcrypto -o "$scratch/oracle-c"
"$scratch/oracle-c" corpus "$scratch"
alien -O2 --strict-types --caps none --lib-dir lib \
  --file tests/stdlib/codec/xxh_oracle_test.aln --bin "$scratch/check"
"$scratch/check" --call main --file-arg "$scratch/input" --file-arg "$scratch/oracle"
```

The expected result is `10520`. Repeat with `-O1`, with `--gc-size 65536`
on the test binary, and with an `--target aarch64-linux` build run under
`qemu-aarch64`.
