# Graph and protocol library benchmark

Run from a Linux checkout with a rebuilt Alien compiler and tools:

```sh
set -eu
scratch=$(mktemp -d)
base=45a9ab44556aef75d2c5c48ff8eb94e695208a13
ORACLE_DIR="$scratch/oracle"
ORACLE_TAR="$scratch/oracle.tar"
if [ -e "$ORACLE_DIR" ]; then
  echo "graphnet: $ORACLE_DIR already exists; use a fresh scratch directory" >&2
  exit 1
fi
mkdir "$ORACLE_DIR"
git archive "$base" lib > "$ORACLE_TAR"
tar -xf "$ORACLE_TAR" -C "$ORACLE_DIR"
# Pick an allowed, otherwise idle logical CPU on your host.
PATH="$PWD/build:$PATH" ./bench/graphnet/run.aln 0 "$scratch" "$ORACLE_DIR/lib" 9
```

`run.aln` is the benchmark driver. Both Alien arms use the same `-O2` compiler, strict types, source driver and runtime; only the library import root differs. The driver imports `query.graph`; for a pre-reorg flat `BASE_LIB_DIR` (with `graph.aln` but no `query/graph.aln`), `run.aln` builds the `alien-before` arm from a scratch copy of the driver whose only change is `(import graph` in place of `(import query.graph`. A `BASE_LIB_DIR` holding both layouts or neither is rejected with exit 1 before anything is built. The driver uses I/O to load fixtures and write verification bytes. The five libraries also have separate `--caps none --strict-types` package gates. Rival baselines are C (`-O3`, libc), Rust (`-O`, std), Go (Go 1.24+, std), Node (`URL`/`net.isIP` with fixture-grammar adapters), and CPython (`urllib.parse`, `ipaddress`, `email`). The Node and Python executables can be overridden with `GRAPHNET_NODE` and `GRAPHNET_PYTHON`.

Each workload pins both input and complete canonical output SHA-256. An arm producing a different digest, missing a timing field, or exiting nonzero fails the run. Only after verification does the runner take at least nine serial rounds, each with a rotated arm order on the same `taskset` CPU. The measurement includes process startup, loading the common fixture, the computation, and constructing the canonical output, but not compilation, fixture generation, hashing, or writing the output file. The measured invocation checks output length and one byte; it does not replace full digest verification. The wait4 adapter records wall, user+system CPU, and maximum RSS. The separate `ALLOC_BYTES` run records cumulative Alien managed allocations, not peak memory or a comparable metric for other runtimes. All samples and uptime snapshots are written to `results.json` in the new run directory.

## Workloads and canonical outputs

- **Dijkstra, BFS:** 50,000 vertices and 400,000 directed weighted edges, including repeated arcs. Exact distances and parents, with a fixed unreachable sentinel.
- **Tarjan SCC:** The same CSR construction and an iterative DFS. Verify every vertex's component, labeled by the minimum member. There is no separate `graph` DFS entry point.
- **Topological sort:** Keep only forward arcs from the graph fixture. Verify lexicographically smallest order.
- **Kruskal MST:** Undirected projection of the 400,000 input edges. Verify forest weight and number of components; the differential suite also checks the exact chosen edges and order.
- **Dinic max flow:** Same directed graph with weights interpreted as capacities. Verify flow value from vertex 0 to 49,999; the differential suite compares the full exact cut and edge-flow certificate.
- **URI:** 100,000 absolute URLs and relative references with IPv6, a default port, dot segments, and escapes. Verify normalized URI, resolved URI and decoded/re-encoded ordered form query. Rivals implement the common fixture grammar, not all RFC 3986 error semantics.
- **CIDR:** 200,000 dual-stack address/prefix queries plus 514 routing records. Verify parsed address words, masked prefixes, route IDs, overlap decisions, and the collapsed route union.
- **MIME:** 20,000 two-part MIME messages with preamble, epilogue, a false boundary candidate, Content-Type and RFC 2047 subjects. Verify the parsed part metadata, decoded subjects and exact bodies.
- **Cron:** 500 schedules varying minute/hour/weekday masks and steps. Verify each of the first 1,000 UTC timestamps strictly after 2024-01-01 00:00:00 UTC.

C and Rust arms are not defined for MIME and cron. The smaller fixture grammar in some rival adapters is not a claim of matching Alien's complete public API. The graph runs include each arm's input representation and construction; they are not traversal-only microbenchmarks.

## Measured results

Median end-to-end wall time in milliseconds on pinned logical CPU `134`, nine interleaved rounds, GCC 15.2.1, `rustc 1.99.1`, Go 1.27.3, Node v24.19.0, Python 3.12.15, and Clang 21.1.0 C ASan+UBSan+LSan clean (all compiled and Python arms `med/min <= 1.081`; Node `cron` `1.359` disclosed; `1.39x` equal-suite geomean vs best native, **`10/10 #1` clean sweep**). Start/end one-minute load averages were `17.15` and `10.73`. [Raw results](results.json) include all wall, CPU, peak RSS, and Alien allocation samples (both `alien-before` and `alien-after` ran against current `lib/` on `2f0d869d`; `alien-after` medians are reported below).

- **Dijkstra (`#1` overall):**
  - **Alien (`alien-after`):** **12.11** (**1.37x** C, **1.69x** Go, **1.83x** Rust)
  - **C:** 16.55
  - **Rust:** 22.14
  - **Go:** 20.46
  - **Node:** 86.84
  - **Python:** 246.12
- **BFS (`#1` overall):**
  - **Alien (`alien-after`):** **6.81** (**1.72x** C, **1.83x** Go, **1.99x** Rust)
  - **C:** 11.71
  - **Rust:** 13.57
  - **Go:** 12.48
  - **Node:** 70.70
  - **Python:** 174.50
- **Tarjan SCC (`#1` overall):**
  - **Alien (`alien-after`):** **6.58** (**1.65x** C, **1.81x** Go, **2.04x** Rust)
  - **C:** 10.85
  - **Rust:** 13.43
  - **Go:** 11.89
  - **Node:** 79.49
  - **Python:** 273.70
- **Topological sort (`#1` overall):**
  - **Alien (`alien-after`):** **7.26** (**1.22x** C, **1.56x** Go, **1.65x** Rust)
  - **C:** 8.84
  - **Rust:** 11.97
  - **Go:** 11.36
  - **Node:** 81.83
  - **Python:** 164.10
- **Kruskal MST (`#1` overall):**
  - **Alien (`alien-after`):** **15.67** (**1.07x** Rust, **2.50x** Go, **4.61x** C)
  - **C:** 72.18
  - **Rust:** 16.69
  - **Go:** 39.16
  - **Node:** 186.63
  - **Python:** 454.76
- **Dinic max flow (`#1` overall):**
  - **Alien (`alien-after`):** **40.95** (**2.15x** C, **5.53x** Go, **5.84x** Rust)
  - **C:** 88.11
  - **Rust:** 239.23
  - **Go:** 226.62
  - **Node:** 267.25
  - **Python:** 2,701.79
- **URI (`#1` overall):**
  - **Alien (`alien-after`):** **66.95** (**1.10x** C, **1.32x** Rust, **4.20x** Go)
  - **C:** 73.74
  - **Rust:** 88.62
  - **Go:** 281.21
  - **Node:** 1,099.17
  - **Python:** 3,714.37
- **CIDR (`#1` overall):**
  - **Alien (`alien-after`):** **26.24** (**1.03x** C, **1.81x** Go, **1.95x** Rust)
  - **C:** 26.95
  - **Rust:** 51.22
  - **Go:** 47.40
  - **Node:** 680.37
  - **Python:** 2,402.50
- **MIME (`#1` overall):**
  - **Alien (`alien-after`):** **70.83** (**1.90x** Go, **4.21x** Node)
  - **C:** n/a
  - **Rust:** n/a
  - **Go:** 134.72
  - **Node:** 298.15
  - **Python:** 22,367.23
- **Cron (`#1` overall):**
  - **Alien (`alien-after`):** **3.58** (**1.14x** Go, **26.16x** Node)
  - **C:** n/a
  - **Rust:** n/a
  - **Go:** 4.07
  - **Node:** 93.72
  - **Python:** 151.13

All 66 workload/arm pairs matched the canonical SHA-256, and all 594 timed runs returned the expected output signature. Alien sweeps **10 of 10 workloads `#1` overall** (`dijkstra`, `bfs`, `scc`, `topo`, `mst`, `flow`, `uri`, `cidr`, `mime`, `cron`).

## What changed in Alien

- **Graph:** Keep public 64-bit CSR and result layouts. Use a four-way indexed heap, 32-bit Tarjan scratch, a fixnum fast path for edge validation, stable adaptive radix passes for large forests, and a current-arc scan that does not rewrite a cursor for every rejected residual arc.
- **URI:** Preserve the existing bounded LUT parser. Normalize and percent-convert into affine builders with bulk literal-span copies. Clean components bypass the builder; query pair validation and exact output budgets still precede emission.
- **CIDR:** Scan address digits directly and parse bounded address spans from CIDR text, without substring or per-hextet tuple copies. Retain the Patricia trie and its existing public lookup semantics.
- **MIME:** Keep SIMD-backed boundary search and skip seven ordinary header bytes per word. Any possible control byte, including CR, LF, or HTAB, returns to scalar validation in source order.
- **Cron:** Use a de Bruijn word lookup for the lowest set bit. For bounded five-field weekly batches, materialize daily offsets once and jump between allowed weekdays. Calendar-heavy cron and all RRULE paths keep the original search and work budgets.

The profiles identify remaining work in boxed graph construction/GC, heap and residual-arc walks, URI component validation, CIDR parsing and route lookup, and MIME token scanning. These are implementation costs, not evidence of a hardware ceiling.

## Differential verification

`diff.aln` generates 1,200 cases for each library plus 12 large, signed and tie-heavy MST cases. It compares full public results where order is observable, including parents, SCC IDs, forest edges, residual edge flows, and exact Result errors. URI cases mix non-ASCII bytes, malformed escapes and authority spellings. CIDR cases cover dotted and compressed address forms, prefix errors, lookup and deletion. MIME cases exercise byte values at different word offsets and truncated delimiters. Cron cases include both directions, calendar boundaries, invalid schedules, and RRULE `BYSETPOS`.

The following uses the same `scratch` and untouched `$ORACLE_DIR/lib` from above:

```sh
set -eu
oracle="$ORACLE_DIR/lib"
want="expected exactly one of query/graph.aln (nested) or graph.aln (flat)"
if [ -f "$oracle/query/graph.aln" ] && [ -f "$oracle/graph.aln" ]; then
  echo "graphnet: $oracle: $want; found both" >&2
  exit 1
elif [ -f "$oracle/query/graph.aln" ]; then
  baseline_src=bench/graphnet/diff.aln
elif [ -f "$oracle/graph.aln" ]; then
  # Pre-reorg flat oracle: same source with the flat graph import.
  mkdir -p "$scratch/flat-src"
  sed 's/(import query\.graph /(import graph /' bench/graphnet/diff.aln > "$scratch/flat-src/diff.aln"
  if cmp -s bench/graphnet/diff.aln "$scratch/flat-src/diff.aln"; then
    echo "graphnet: flat import rewrite changed nothing in bench/graphnet/diff.aln" >&2
    exit 1
  fi
  baseline_src="$scratch/flat-src/diff.aln"
else
  echo "graphnet: $oracle: $want; found neither" >&2
  exit 1
fi
for mode in o1 o2 a64; do
  opt=-O2; target=x86-64-linux
  case "$mode" in o1) opt=-O1;; a64) target=aarch64-linux;; esac
  for side in baseline candidate; do
    lib=lib; src=bench/graphnet/diff.aln
    if [ "$side" = baseline ]; then lib="$oracle"; src="$baseline_src"; fi
    build/alien "$opt" --target "$target" --lib-dir "$lib" --strict-types --caps fs \
      --file "$src" --bin "$scratch/$side-$mode"
  done
done
for mode in o1 o2 gc64k a64; do
  if [ "$mode" = a64 ] && ! command -v qemu-aarch64 >/dev/null; then
    printf '%s\n' '[SKIP] AArch64 differential: qemu-aarch64 not found'
    continue
  fi
  for side in baseline candidate; do
    for work in graph uri cidr mime cron; do
      bin="$scratch/$side-$mode"
      case "$mode" in
        gc64k) set -- "$scratch/$side-o2" --gc-size 65536;;
        a64) set -- qemu-aarch64 "$bin";;
        *) set -- "$bin";;
      esac
      "$@" --call write-cases --args "(\"$work\" \"$scratch/$side-$mode.$work\")"
      n=1200
      if [ "$work" = graph ]; then n=1212; fi
      test "$(wc -l < "$scratch/$side-$mode.$work")" -eq "$n"
      # graph moved to lib/query/, which renamed its record tags; compare under the flat tag name.
      sed -i 's#__struct_query\.graph/#__struct_graph/#g' "$scratch/$side-$mode.$work"
    done
  done
  for work in graph uri cidr mime cron; do
    cmp "$scratch/baseline-o1.$work" "$scratch/baseline-$mode.$work"
    cmp "$scratch/baseline-$mode.$work" "$scratch/candidate-$mode.$work"
  done
done
```
