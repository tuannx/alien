# Query & Diff Engines Benchmark (`bench/query/`)

Pinned, rotated, interleaved benchmark comparing Alien's pure-stdlib SQL, JSONPath, GraphQL, and Myers Diff engines (`lib/store/sql*.aln`, `lib/jtools/jsonpath*.aln`, `lib/graphql*.aln`, `lib/text/diff*.aln`, `-O2`) against C (`c-sqlite3`, `c-myers` verified clean under ASan + UBSan + LSan, and GNU `diff`), Go, Node.js, and Python across five workloads with full SHA-256 / patch-apply verification.

## Reproducing

Run from the repository root with `build/` on `PATH`:

```sh
export PATH="$PWD/build:$PATH"
./bench/query/run.aln --reps 7 --cpu 80 --out-json bench/query/results.json
```

Optional overrides: `ALIEN_CC` / `ALIEN_GCC`, `ALIEN_SANITIZER_CC`, `ALIEN_PYTHON_BIN`, `ALIEN_OUT_JSON`.

## Latest Verified Results (`bench/query/results.json`, CPU 24, 7 Reps, GCC 15.2.1, Go 1.27.3, Node v24.19.0, Python 3.9.25, Clang 21.1.0 C ASan+UBSan+LSan Clean)

All 19 arms have `med/min <= 1.086` (max Alien `1.060`), and Alien sweeps **5/5 (`100%`) `#1`** (`1.69x` equal-suite geomean vs best native):

- **`sql` (`#1` overall):** Alien **38.48 ms** (**2.28x** faster than C-SQLite3 `87.60 ms`, **2.68x** faster than Python-SQLite3 `103.09 ms`).
- **`jsonpath` (`#1` overall):** Alien **29.02 ms** (**2.44x** faster than Go `70.94 ms`, **3.52x** faster than Node `102.13 ms`, **5.38x** faster than Python `156.04 ms`).
- **`graphql` (`#1` overall):** Alien **8.73 ms** (**1.99x** faster than Go `17.39 ms`, **14.33x** faster than Node `125.04 ms`, **27.10x** faster than Python `236.51 ms`).
- **`diff-5pct` (`#1` overall):** Alien **2.86 ms** (**1.06x** faster than GNU diff `3.04 ms`, **1.35x** faster than C-Myers `3.86 ms`, **160.36x** faster than Python difflib `458.11 ms`).
- **`diff-20pct` (`#1` overall):** Alien **9.40 ms** (**1.13x** faster than GNU diff `10.61 ms`, **1.16x** faster than C-Myers `10.95 ms`, **45.30x** faster than Python difflib `425.92 ms`).
