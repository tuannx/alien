# Persistent Rope & RGA CRDT Benchmark (`bench/rope_crdt/`)

Pinned, rotated, interleaved five-language benchmark comparing Alien (`lib/text/rope.aln` and `lib/store/crdt_rga.aln`, `-O2 --strict-types`) against C11 (`-O3 -march=native`, verified clean under ASan + UBSan + LSan with leak detection enabled), Go, Node.js, and Python across two text-editing workloads with exact final-document SHA-256 parity:

- **`rope`:** 100,000 random edits (45% inserts, 45% deletes, 10% line fetches, persistent snapshot every 10,000 ops) on a ~1 MiB UTF-8 document.
- **`rga`:** 50,000 collaborative edits across 3 RGA replicas exchanging ops one round late in shuffled order, then converging.

## Reproducing

Run from the repository root with `build/` on `PATH`:

```sh
export PATH="$PWD/build:$PATH"
./bench/rope_crdt/run.aln --cpu 80 --reps 5 --out-json bench/rope_crdt/results.json
```

Optional overrides: `ALIEN_CC` / `ALIEN_GCC`, `ALIEN_SANITIZER_CC`, `ALIEN_PYTHON_BIN`, `ALIEN_OUT_JSON`.

## Latest Verified Results (`bench/rope_crdt/results.json`, CPU 60, 7 Rounds, GCC 15.2.1, Go 1.27.3, Node v24.19.0, Python 3.12.15, Clang 21.1.0 C ASan+UBSan+LSan CLEAN, All 10 Arms `med/min <= 1.028`, `1.29x` Suite Geomean, `2/2 #1` Clean Sweep)

- **`rope` (`#1` overall):** Alien **89.07 ms** kernel (`101.16 ms` wall; **1.63x** faster than C -O3 `145.24 ms`, **2.51x** faster than Go `223.76 ms`, **5.18x** faster than Node.js `461.72 ms`, **20.00x** faster than Python `1,781.12 ms`).
- **`rga` (`#1` overall):** Alien **68.86 ms** kernel (`74.21 ms` wall; **1.02x** faster than C -O3 `70.11 ms`, **5.45x** faster than Go `375.33 ms`, **11.04x** faster than Node.js `759.86 ms`, **36.83x** faster than Python `2,535.92 ms`).

## Open Compiler Optimization Opportunities

- **Compact unboxed B-tree node layouts (`rga`):** `-O2` flat-vector `vlin` FBIP (`rt_fbip_vec_set`) flipped persistent `RgaText` to `#1` overall (`68.86 ms` vs C `70.11 ms`), while compact unboxed B-tree node layouts can widen the margin further.
