# HTTP/2 Framing, HPACK, and WebSocket Codec Benchmark

Run from the repository root on Linux after building the compiler and tools (`make compiler tools`):

```sh
PATH="$PWD/build:$PATH" ./bench/h2_ws/run.aln 72 /tmp/h2_ws_scratch 7
```

The runner checks the C comparator under ASan and UBSan on every workload, verifies byte-exact output SHA-256 across all six arms (Alien, C, Rust, Go, Node, Python), pins every timed run to the chosen CPU with rotating arm order, and writes `results.json` inside the scratch directory. Set `ALIEN_CC` to select the C compiler.

## Workloads

- **`hpack`:** Encode and decode HTTP/2 header blocks exercising static/dynamic table indexing and Huffman coding.
- **`h2frames`:** Parse and serialize HTTP/2 binary frame streams (HEADERS, DATA, SETTINGS, WINDOW_UPDATE, PING, RST_STREAM).
- **`ws`:** Mask, frame, unframe, and unmask WebSocket payload streams including large frames.

## Current Results (`results.json`, 2/3 `#1` + 1 Active WIP Near-Tie vs C)

Latest CPU-188 GCC 15.2.1 medians ([`results.json`](results.json), 9 interleaved rounds, max Alien `med/min <= 1.064`; Rust 1.100.0, Go 1.27.4, Node v24.19.0, Python 3.12.16, `clang 23.1.3` C ASan+UBSan clean, exact SHA-256 parity across all 6 languages, `1.18x` [`1.183x`] wall / `2.24x` [`2.243x`] codec suite geomean vs best native):

- **`hpack` (Active WIP near-tie vs C; `#1` vs Rust/Go/Node/Python):** Alien **57.54 ms codec / 58.38 ms wall** sits within `+1.02%` codec (`0.990x`) and `+0.82%` wall (`0.992x`) of C (`56.96 ms` codec / `57.90 ms` wall, up from `0.910x` codec / `0.906x` wall), while beating Rust `72.34 ms` / `73.93 ms` by **1.26x** / **1.27x**, Go `104.72 ms` / `106.63 ms` by **1.82x** / **1.83x**, Node `345.52 ms` / `382.81 ms`, and Python `1,495.26 ms` / `1,537.00 ms`.
- **`h2frames` (`#1` overall, codec and wall):** Alien **2.00 ms codec / 9.73 ms wall** (codec leads C `6.13 ms` by **3.07x**, Rust `6.28 ms` by **3.14x**, Go `7.59 ms` by **3.80x**, Node `50.51 ms` by **25.30x**, and Python `69.50 ms` by **34.81x**; wall leads C `14.60 ms` by **1.50x**, Rust `15.07 ms` by **1.55x**, and Go `16.97 ms` by **1.74x**).
- **`ws` (`#1` overall, codec and wall; wall flipped `#3 -> #1`):** Alien **10.64 ms codec / 67.10 ms wall / 192.0 MiB RSS** (codec leads Rust `39.51 ms` by **3.71x**, C `42.68 ms` by **4.01x**, Go `61.51 ms` by **5.78x**, Node `83.19 ms` by **7.82x**, and Python `359.52 ms` by **33.78x**; wall leads Rust `74.66 ms` by **1.11x**, C `78.29 ms` by **1.17x**, and Go `98.01 ms` by **1.46x**; peak RSS `192.0 MiB` [`196,608 KiB`] ties C `192.0 MiB` [`196,608 KiB`] and beats Rust `193.5 MiB` and Go `193.5 MiB`).

Open optimization opportunity on trailing row:

- **`hpack` Huffman/dynamic-table inner loop (`+1.02%` vs C):** Closing the remaining ~1% codec gap against GCC 15.2.1 `-O3` (`57.54` vs `56.96 ms`) will flip `bench/h2_ws` to a reproducible 3/3 `#1` clean sweep across confirmatory runs.
