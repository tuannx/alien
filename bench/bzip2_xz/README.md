# Bzip2 and XZ codec benchmark

Pinned, interleaved 2 MiB file-to-file encode and decode benchmark comparing Alien (`lib/compress/bzip2.aln`, `lib/compress/xz.aln`) against the system `bzip2` and `xz` CLI tools, Python stdlib (`bz2`/`lzma`), and Go stdlib (`compress/bzip2` decode).

## Run

```sh
PATH="$PWD/build:$PATH" ./bench/bzip2_xz/run.aln /tmp/bz2_xz_bench 0 5 --out-json bench/bzip2_xz/results.json
```

All arms run pinned to a single logical CPU in rotated order and verify exact SHA-256 round-trip parity before recording samples. Raw per-round nanosecond samples, medians, output sizes, sanitized tool versions, and load averages are written to [`results.json`](results.json).

## Verified Results (`results.json`, CPU 99, 7 Interleaved Rounds, 2 MiB Input, 4/4 `#1` Clean Sweep)

All 13 arms `med/min <= 1.106`, exact SHA-256 round-trip parity (`bzip2 1.0.8`, `xz 5.2.5`, Go 1.27.4, Python 3.12.16), `1.79x` (`1.794x`) equal-suite geomean vs system CLIs. Input corpus is 2 MiB derived from `src/xa_air_rt_w1_data.aln` (SHA-256 `df7c986c5f3a...`, updated from prior `6d90e0143ec4...` corpus; same-corpus 5-round `perf stat` A/B vs `9c3db737cf^` verified `-3.92%` cycles on Bzip2 encode and `-5.51%` instructions / `-4.00%` cycles on Bzip2 decode):

- **Bzip2 encode (`#1`):** Alien `-O2` **`89.80 ms`** (`22 MiB/s`, `114,493 B`) beats system `bzip2` CLI (`189.25 ms`, **2.11x**, `115,219 B`) and Python (`224.04 ms`, **2.49x**, `115,219 B`).
- **Bzip2 decode (`#1`):** Alien `-O2` **`28.58 ms`** (`69 MiB/s`) beats system `bzip2` CLI (`52.58 ms`, **1.84x**), Go stdlib (`59.34 ms`, **2.08x**), and Python (`79.20 ms`, **2.77x**).
- **XZ encode (`#1`):** Alien `-O2` **`11.54 ms`** (`173 MiB/s`, smaller output `29,548` vs `29,988 B`) beats system `xz` CLI (`23.32 ms`, **2.02x**) and Python (`46.75 ms`, **4.05x**).
- **XZ decode (`#1`):** Alien `-O2` **`12.00 ms`** (`166 MiB/s`) beats system `xz` CLI (`15.85 ms`, **1.32x**) and Python (`37.40 ms`, **3.12x**).
