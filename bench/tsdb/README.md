# TSDB Gorilla Time-Series Benchmark (`bench/tsdb/`)

Pinned, rotated, interleaved six-language benchmark comparing Alien (`lib/store/tsdb*.aln`, `-O2`) against C11 (`-O3`, verified clean under ASan + UBSan + LSan), Rust (`-O`), Go, Node.js, and Python across three workloads with full canonical SHA-256 parity:

- **`compress`:** Gorilla delta-of-delta timestamp and XOR float64 compression of 1,000,000 telemetry samples (6.12x ratio, 2.61 B/sample).
- **`decompress`:** Full decompression of 1,000,000 samples plus range aggregate.
- **`query`:** 1,000-series label query, rate calculation, and 1-minute rollup (single-core `alien` and 8-core `pmap-vec` `alien-par`).

## Reproducing

Run from the repository root with `build/` on `PATH`:

```sh
export PATH="$PWD/build:$PATH"
./bench/tsdb/run.aln --rounds 9 --reps 5 --cpu 80 --par-cpus 80-87 --out-json bench/tsdb/results.json
```

Optional overrides: `ALIEN_CC` / `ALIEN_GCC`, `ALIEN_SANITIZER_CC`, `ALIEN_PYTHON_BIN`, `ALIEN_OUT_JSON`.

## Latest Verified Results (`bench/tsdb/results.json`, CPU 43 / 43,44,45,48,55,56,78,92, 9 Rounds x 5 Reps, GCC 15.2.1, Rust 1.99.1, Go 1.27.3, Node v24.19.0, Python 3.12.15, `clang 23.1.3` ASan+UBSan+LSan CLEAN)

All 18 single-core arms have `med/min <= 1.118` (max Alien 1c `1.045`; 8-core `alien-par` `1.274` disclosed), **`1.29x`** (`1.285x`) equal-suite geomean vs best native:

- **`decompress` (`#1` overall):** Alien **`7.44 ms`** (`2,149 MB/s`, 55 MiB RSS; **`1.24x`** faster than C `9.23 ms`, **`1.26x`** Rust `9.37 ms`, **`1.36x`** Go `10.13 ms`, **`5.28x`** Node `39.26 ms`, **`114.81x`** Python `854.16 ms`).
- **`query`:** Alien 8-core (`alien-par`) **`2.23 ms` (`#1` overall, `2.28x` faster than C 1-core `5.09 ms`, `2.86x` Rust `6.38 ms`, `3.81x` Go `8.49 ms`)**; Alien 1-core **`8.27 ms`** (beats Go `8.49 ms` [`1.03x`], Node `28.90 ms`, and Python `761.20 ms`; Active WIP vs C `5.09 ms` and Rust `6.38 ms`).
- **`compress`:** Alien **`7.06 ms`** (`2,265 MB/s`, 42 MiB RSS; beats Rust `8.15 ms` [`1.15x`], Go `10.81 ms` [`1.53x`], Node `46.31 ms`, Python `457.05 ms`; Active WIP vs C `5.30 ms`).

## Open Compiler Optimization Opportunities (Active WIP)

- **Reusable large-object (`>= 1 MiB`) slab cache & `strbuf` writable hoisting (`decompress`, `compress`):** Profiling shows ~4.0 ms of `decompress` (35%) is spent in kernel `mmap`/`clear_page_erms` page faults when `i64-vec-make` and `f64-vec-make` allocate fresh 8 MiB LOS buffers on every rep (actual Gorilla decode + summary is ~7.7 ms vs C 9.3 ms). On `compress`, `strbuf-push-u56!` still performs per-flush capacity/writable checks and tagged fixnum shifts (`shl/sar $3`) because Alien lacks unboxed `u64` function parameters.
- **Zero-copy chunk decoding & multi-return scalar unboxing (`query` 1c):** Eliminating intermediate chunk copy in `concat-parts` and unboxed `f64`/`i64` multi-value returns in `tsdb_query` remain Active WIP.
