# AlienOS benchmark

<p align="center">
  <picture><source media="(prefers-color-scheme: dark)" srcset="../../docs/assets/bench/os/os-1-dark.svg"><source media="(prefers-color-scheme: light)" srcset="../../docs/assets/bench/os/os-1-light.svg"><img src="../../docs/assets/bench/os/os-1-light.svg" alt="AlienOS: Scheduled IPC Ping-Pong" width="390"></picture>
  <picture><source media="(prefers-color-scheme: dark)" srcset="../../docs/assets/bench/os/os-2-dark.svg"><source media="(prefers-color-scheme: light)" srcset="../../docs/assets/bench/os/os-2-light.svg"><img src="../../docs/assets/bench/os/os-2-light.svg" alt="AlienOS: 4-Worker Fan-Out / Fan-In" width="390"></picture>
  <picture><source media="(prefers-color-scheme: dark)" srcset="../../docs/assets/bench/os/os-3-dark.svg"><source media="(prefers-color-scheme: light)" srcset="../../docs/assets/bench/os/os-3-light.svg"><img src="../../docs/assets/bench/os/os-3-light.svg" alt="AlienOS: Crash and Replacement" width="390"></picture>
  <picture><source media="(prefers-color-scheme: dark)" srcset="../../docs/assets/bench/os/os-4-dark.svg"><source media="(prefers-color-scheme: light)" srcset="../../docs/assets/bench/os/os-4-light.svg"><img src="../../docs/assets/bench/os/os-4-light.svg" alt="AlienOS: Layer-0 Primitives vs C -O3" width="390"></picture>
</p>

In the [charted run](#current-refreshed-snapshot-resultsjson), **Alien ACR beat Go channels** on IPC round-trip latency and four-worker throughput. Linux pipes, `fork`/`waitpid`, and Node Workers measure different IPC or isolation layers, not interchangeable implementations. The [pinned W9-2 rerun](#w9-2-layer-0-and-sdk-rerun) found that Alien-S retired fewer x86-64 instructions than GCC `-O3` on all three Layer-0 primitives. The [W9-4 rerun](#w9-4-sdk-crash-cleanup-and-capslot-profile) cut SDK recovery time on native and Wasm32; those improvements appear in the later refreshed snapshot.

[Raw timings and tool versions for the chart](results/results.json) | [Bare-Metal `/dev/kvm` Ring-0 Suite](kvm/README.md) | [K4 1,000-Domain Density, RPC & Fault-Storm Suite](density/README.md) | [Capstone 4-vCPU KVM Suite (`CAP-B1..CAP-B4`)](capstone/README.md) | [Pure Typed Alien-S Web Unikernel vs Linux](uk_web/README.md) | [AlienOS design](../../docs/designs/os/alien-os-design.md) | [App SDK](../../docs/os.md)

In the [equal-width ACR/Go matrix](density/README.md#equal-width-pinned-rerun) (CPUs 66 / 66-69 on an AMD EPYC-Genoa host; `/proc/loadavg` read `20.65 26.19 32.03` before and `19.95 25.95 31.92` after), even the smaller Go profile on each row used **1.84x to 3.37x as much READY PSS** as compact ACR (`Go default` `5,080` to `5,408 KiB`, `Go GOGC=off` `5,080` to `5,392 KiB`, vs compact ACR `1,508` to `2,924 KiB`), and compact ACR led the fastest Go profile on READY launch on all 4 workloads (**1.20x to 2.11x**, `0.756` to `1.200 ms` vs `1.442` to `1.628 ms`). ACR beat the fastest Go profile with disjoint Q1..Q3 intervals on 3 of 4 sweep workloads: 1-worker full batch (**0.235 ms** hot ACR Q1..Q3 `[0.233..0.243]` vs **0.350 ms** `[0.341..0.434]` `Go GOGC=off` / **0.367 ms** `Go default`, **1.49x**), 4-worker full batch (**0.201 ms** default ACR Q1..Q3 `[0.190..0.210]` vs **0.235 ms** `[0.219..0.252]` `Go GOGC=off` / **0.249 ms** `Go default`, **1.17x**), and 1-worker matched handoff (**0.321 ms** hot ACR Q1..Q3 `[0.308..0.333]` vs **0.415 ms** `[0.384..0.450]` `Go default` / **0.427 ms** `GOGC=off`, **1.29x**). Go led the 4-worker matched-handoff sweep (**0.209 ms** `Go GOGC=off` / **0.220 ms** `Go default` vs **0.253 ms** hot ACR / **0.311 ms** default ACR, `1.21x`/`1.49x` slower, with wide ACR sample spread `0.129-0.542 ms`). A separate hardware KVM spot-check reached 1,000-domain READY in 25.28 ms vs 142.88 ms for Linux; KVM's measured PSS was higher (24,343 vs 6,776 KiB).

## Reproduce

Run from the repo root on x86-64 Linux with the built Alien tools. Pick an idle CPU and four distinct idle CPUs (prefer different physical cores; avoid sharing SMT siblings). The numbers below are examples, not required CPU IDs. Use a new private work directory for each run.

```sh
export PATH="$PWD/build:$HOME/.local/bin:$PATH"
WORK=$(mktemp -d)
timeout 900 ./bench/alien_os/run_os_bench.aln "$WORK" 2 2,3,4,5 7
```

The driver writes `results.json` and `bench-os.svg` into `WORK`. JSON schema 2 reports the host ISA plus each suite's `isa` and `emulated` flag; SDK is `mixed` because it runs both x86-64 native code and wasm32 on V8. `emulated` means QEMU user-mode CPU emulation. Each arm records its own ISA and execution mode, including skipped arms. A missing optional tool is reported as `[SKIP]`; a tool that is present but fails a build, times out, or produces a wrong checksum aborts the run. For C and Go comparisons, install GCC and Go. Node defaults to `/usr/bin/node`; set `NODE_REAL` to an absolute path to a real Node binary if installed elsewhere. The driver runs the resolved `process.execPath` directly. Install `qemu-aarch64` for the guest rows. For freestanding guest C, use `aarch64-linux-gnu-gcc` or Clang with LLD (`AARCH64_CLANG` can name a different Clang binary). The guest pthread and `fork` arms additionally require a cross GCC with a static Linux libc. No JavaScript packages are installed.

### SDK before/after benchmark

[`sdk.aln`](sdk.aln) interleaves native and Wasm32 samples from two staged library trees and checks that each sample completes the same number of cycles (100 by default). Run `./build/alien-run --lib-dir lib bench/alien_os/sdk.aln --base-rev HEAD --rounds 5 --cpu 28` from the repository root on a host with an idle CPU 28, or substitute another allowed CPU. `--base-lib DIR` overrides the revision; `--base-lib` and `--cand-lib` each take the directory containing the library modules directly. This runner does not change the published JSON.

### VFS and service microbenchmark

[`vfs.aln`](vfs.aln) measures manifest initialization, existing-file CAS and directory listing on a full 256-file reference VFS, plus direct service dispatch and replay. Compile it with `./build/alien -O2 --lib-dir lib --file bench/alien_os/vfs.aln --out-elf "$WORK/vfs"`, then run `taskset -c 2 "$WORK/vfs"` on an idle CPU. It prints five elapsed times in nanoseconds, in that order, followed by five checked digests. For before/after comparisons, alternate fresh processes and report the median for each operation.

### Measurements

- **Sampling.** Seven rounds on an AMD EPYC Genoa Linux VM, after a discarded warm-up. The first arm rotates each round. Each sample is a fresh process and uses its own monotonic clock; its timer excludes harness, compiler, and process startup except where replacement is the operation. On Linux, [`sys-time-ns`](../../src/xa_air_rt_core_str.aln#L479) reads `CLOCK_MONOTONIC` (clock ID 1); ACR also reads the same clock through the vDSO when available (see its [scheduler source](../../src/xa_acr_runtime_sched.aln)). The driver checks each affinity mask at startup, records Linux-visible sibling lists, and reapplies affinity and clears inherited runtime tuning for every sample. The host's physical vCPU placement is not known. Use the [retained samples and tool versions](results/results.json) rather than interpreting small differences as wins; neither host exclusivity nor fixed frequency is assumed.
- **Scheduled ping-pong.** Two independently scheduled endpoints do 100,000 dependent scalar round-trips, one request in flight, starting at zero. The responder increments and echoes each token. The final token must equal the iteration count. C uses blocking `pipe2`, `AF_UNIX` stream `socketpair`, `eventfd`, or an acquire/release futex mailbox over pthreads; `eventfd` offsets tokens by one. Go uses unbuffered channels. Node uses a transferred `MessageChannel` port. ACR sends immediate integers between two actors on one runtime worker. The compare point is latency at these APIs, not equal copying or kernel crossings.
- **Fan-out / fan-in.** Four persistent workers handle 262,144 scalar requests per sample. A wave sends up to 64 individual requests per worker round-robin, then collects one echo per request. No multi-token messages, actor creation, or thread creation in the timer. Count a request once (there are two one-way messages); verify the number drained and the triangular checksum. ACR and Go use one collector mailbox/channel. Node collects from four ports in arrival order. C uses dedicated request/reply pipes and drains replies in request order, so a late worker can hold up the collector. All arms warm one full wave. ACR and Go use four runtime scheduler workers/processors on the same four-CPU mask.
- **Crash and replacement.** After one untimed replacement, each arm runs 100 cycles from a deliberate failure request through reaping or supervision to a ready replacement. ACR times an uncaught actor error and the library's one-for-one policy with restart-intensity accounting. It allows `N + 1` restarts per 60 seconds, covering the warm-up and all timed cycles without tripping the budget. Linux times child `_exit(1)`, `waitpid`, a fresh `fork`, and pipe readiness. Node times an uncaught Worker exception, Worker exit and a fresh isolate's readiness. Each digest counts completed failure-and-readiness pairs; it excludes warm-up. These deliberately measure each mechanism's normal recovery path; separate Linux address spaces, ACR actor heaps, and Node Worker isolates are not equivalent faults or security boundaries.
- **SDK reference simulator.** Native and wasm32-web run the same 100-cycle driver workload after an eight-cycle warm-up on separate state. Each cycle allocates one live frame, invalidates a principal, reclaims its frame, rehydrates the default grant, and verifies the successor and ordered crash/respawn effects. The batch includes one manifest boot, but excludes Node and WebAssembly instantiation. This is a pure kernel state-machine measurement, not a scheduler or process restart.
- **Layer-0 controls.** Two local rings execute four push/pop calls around an incremented token; CapSlot times mint/check/revoke; Frame times bitmap alloc/free. Each performs 2,000,000 operations with checked results. These are real Typed Alien-S leaves from the [S1 fixture](../../tests/alien_s_os_selftest.aln), not scheduled IPC, page mapping, or physical allocation. Same-work C is freestanding and retains the primitive call boundaries (native GCC `noipa`, guest Clang `noinline`). Linux `mmap`/first-byte touch/`munmap` and raw `getpid` are shown as context only, not as equivalent controls for Frame or CapSlot.

### Charted AArch64 run under QEMU user mode

The `qemu-*` workloads in [`results.json`](results/results.json) ran as **AArch64 ELFs under QEMU 11.0.3 on the same x86-64 host**, not on AArch64 hardware. The C guest controls were built statically with Clang 23.1.3 and LLD. Guest `mmap`/`getpid` use the freestanding `page`/`syscall` modes in [`layer0.c`](layer0.c); the native rows use the glibc-linked [`baseline.c`](rivals/baseline.c). The six Linux/C pthread arms across guest ping-pong, fan-out and recovery were skipped because the AArch64 cross GCC with static Linux libc was unavailable. No x86-64 timings were substituted. QEMU translates instructions and forwards guest Linux system calls to the host. The guest/host ratio is not an architecture speedup.

### W9-2 Layer-0 and SDK rerun

Reran `3108207b0` with single-CPU rows on CPU 28 and fan-out on CPUs 28-31. These are seven-round medians. The x86-64 `perf stat` profile used seven alternating runs of 5,000,000 checked operations per arm and counted user-space retired instructions. Instruction wins do not imply wall-time wins.

- **Two-ring IPC:**
  - **x86-64 instructions/op, Alien-S / GCC `-O3`:** **152 / 166**
  - **x86-64 ns/op, Alien-S / GCC `-O3`:** **6.84 / 7.56**
- **CapSlot:**
  - **x86-64 instructions/op, Alien-S / GCC `-O3`:** **120 / 145**
  - **x86-64 ns/op, Alien-S / GCC `-O3`:** 7.34 / **7.23**
- **Frame:**
  - **x86-64 instructions/op, Alien-S / GCC `-O3`:** **46 / 47**
  - **x86-64 ns/op, Alien-S / GCC `-O3`:** 3.07 / 3.05

Under **QEMU 11.0.3 user mode** with the same CPU pin, AArch64 Alien-S beat freestanding Clang 21.1.0 `-O3` on two-ring IPC (**86.12 vs 88.30 ns/op**) and CapSlot (**83.47 vs 87.84**). Frame was within 0.6% (**34.70 vs 34.49**). Guest libc controls were skipped again because the cross GCC was unavailable. These timings are not measurements on AArch64 hardware.

The native SDK took **1.578 ms** in the mixed SDK suite (1.530 ms in a separate 11-round native-only probe), missing the 1.52 ms target. Wasm32 took **26.639 ms**, 12.7% below the previous 30.531 ms. Native CapSlot was 2.4% slower than its charted median. The all-rows no-regression condition did not hold, so the charted [`results.json`](results/results.json) and SVGs were not replaced.

### W11-5 CapSlot profile and publication decision

On CPU 28, we rotated four arms (old and new Alien-S, old and hardened GCC `-O3`) through 24 rounds of 5,000,000 checked CapSlot operations. Each arm had a discarded warm-up. The VM exposed an AMD EPYC Genoa PMU. Counts below are user-space medians per completed mint/check/revoke cycle.

- **Elapsed ns:**
  - **Alien-S before -> after:** 7.179 -> 6.844
  - **GCC before -> after:** 6.855 -> 6.852
- **User cycles:**
  - **Alien-S before -> after:** 21.047 -> 20.047
  - **GCC before -> after:** 20.085 -> 20.033
- **Retired instructions:**
  - **Alien-S before -> after:** 120 -> 118
  - **GCC before -> after:** 145 -> 121
- **Retired branches:**
  - **Alien-S before -> after:** 28 -> 28
  - **GCC before -> after:** 34 -> 24
- **L1 data loads:**
  - **Alien-S before -> after:** 28 -> 27
  - **GCC before -> after:** 41 -> 37

- **What cost cycles.** Disassembly shows that the old Alien-S backedge reloaded the trip count from its stack frame before comparing it to the completed count. The new loop counts down after all three status checks; the decrement produces the branch flags and the original bound is used only at exit. The compiler had already converted the old `sum += allowed` to an increment of one. The new loop saved one load, two instructions, and 4.75% user cycles. The same leaves and operations ran before and after; there is no padding or alignment override.
- **What did not explain the gap.** Alien-S mint stores and check/revoke loads match at 64 bits for object ID/epoch, 32 bits for rights/slot epoch, and 16 bits for flags. GCC coalesces the slot epoch, kind, and flags into an 8-byte store; its subsequent loads fit inside that store. Branch and L1 data misses were rare. A separate 12-round `perf stat` pass found fewer than 100 non-forwardable store/load conflicts per million operations in every arm, despite millions of successful forwards. The old Alien-S op queue was empty for 3.20 cycles/op vs 1.21 for old GCC; the countdown reduced it to 2.10. This supports a front-end contribution, not a store-width stall. The loop also changes instruction placement, so the measurements do not apportion the gain between the removed dependency and placement.
- **C bounds.** Compare indices against the number of complete entries before scaling to byte offsets. Mint checks the slot before the read-only object lookup, so GCC need not save the slot bound across the call. The hardened comparator kept the same `-O3` flags, leaf boundaries and checked workload. It showed no measured CapSlot slowdown in the interleaved run. Bounds probes covered short buffers, unaligned slices, last entries, large wrapped indices, and saturating revoke on native x86-64 and under AArch64 QEMU.
- **Publication.** At 5 million ops, new Alien-S versus hardened GCC was 7.005 vs 7.271 ns/op for ring, 6.844 vs 6.852 for CapSlot, and 3.126 vs 3.118 for Frame. In the canonical seven-round run it was 7.185 vs 7.427, 6.951 vs 6.898, and 3.325 vs 3.205, respectively. CapSlot and Frame exceeded the 0.3% allowance in the canonical run. The charts were regenerated from the unchanged published [`results.json`](results/results.json); these profiles are not a replacement snapshot.

### W9-4 SDK crash cleanup and CapSlot profile

- **Reference SDK.** Crash cleanup now folds over the frame table directly instead of sorting frame IDs and looking each one up again. Reclamation still updates only the crashed domain's held, queued, and staged frames, and eviction still uses numeric frame order (`evq-add-all` inserts into a sorted ascending list; `tests/os/os_ref_index_diff.aln` verified zero diffs across 106,237 lockstep transitions). On CPU 28, 31 interleaved native pairs measured **0.981 ms vs 1.537 ms** (36.2% less time), and 21 interleaved Wasm32 pairs measured **15.811 ms vs 26.712 ms** (40.8% less time). In the seven-round mixed suite, native took **1.011 ms** and Wasm32 **15.176 ms**, versus the charted 1.522 ms and 30.531 ms. The audit log and benchmark checks were unchanged.
- **Layer-0 CapSlot.** In seven alternating 5-million-operation profiles on CPU 28, Alien-S retired **120 vs 145 instructions/op** but used **21.41 vs 20.43 user cycles/op**. Moving only the Alien-S caller five bytes in a scratch binary reduced its median from **21.07 to 20.04 cycles/op**, without changing the leaves, data layout, operation count, or retired instruction count. Packing mint stores and simplifying the live-flag test at fixed caller addresses did not close the gap. This demonstrated sensitivity to caller code placement without changing leaf work. No padding workaround was shipped.
- **Chart gate.** Seven of the eight Alien-S/SDK arms were faster than their charted medians. Native two-ring IPC was **6.826 vs 6.824 ns/round-trip** (+0.035% on unrounded medians, within observed run-to-run variation but above the strict cutoff). The JSON and SVGs were not regenerated for that rerun. Native CapSlot remained just behind GCC in the mixed suite, and AArch64 Frame remained just behind Clang under QEMU (QEMU user-mode timings are not measurements on AArch64 hardware).

### W12-4 Layer-0 leaf tightening (historical snapshot)

Tightened `cap_check` (selecting zero epoch on missing rights so missing rights and non-positive epochs are both rejected before `obj_get_epoch`), `cap_mint` (checking the masked slot bound before the epoch lookup), and `phys_alloc_frame` / `phys_free_frame` (signed whole-word `sar(len, 3)` bounds with zero residual bounds traps). That historical snapshot captured both the W12-4 Layer-0 changes and the cumulative W9-2/W9-4/W11-2 SDK and AArch64 Layer-0 optimizations (35 measured arms and six skipped arms, not 35 wins and six losses). Those seven pinned rounds used CPU 28 for single-CPU workloads, CPUs 28-31 for fan-out, GCC 14.4.1, freestanding AArch64 Clang 21.1.0, and QEMU 11.0.3 (superseded by the current refreshed snapshot below):

- **x86-64 Two-ring IPC:**
  - **Alien-S / SDK:** **6.81 ns/op**
  - **C `-O3` comparator:** 7.08 ns/op (GCC)
  - **Delta / note:** **-3.73%**
- **x86-64 CapSlot:**
  - **Alien-S / SDK:** **6.82 ns/op**
  - **C `-O3` comparator:** 6.90 ns/op (GCC)
  - **Delta / note:** **-1.20%** (parity band; 5M PMU `20.03 vs 20.04` cyc/op)
- **x86-64 Frame:**
  - **Alien-S / SDK:** **3.11 ns/op**
  - **C `-O3` comparator:** 3.13 ns/op (GCC)
  - **Delta / note:** **-0.67%** (parity band; 5M PMU `9.02 vs 9.03` cyc/op)
- **AArch64 QEMU Two-ring IPC:**
  - **Alien-S / SDK:** **80.83 ns/op**
  - **C `-O3` comparator:** 84.37 ns/op (Clang)
  - **Delta / note:** **-4.20%** (QEMU user-mode, not AArch64 hardware)
- **AArch64 QEMU CapSlot:**
  - **Alien-S / SDK:** **82.40 ns/op**
  - **C `-O3` comparator:** 85.65 ns/op (Clang)
  - **Delta / note:** **-3.80%** (QEMU user-mode)
- **AArch64 QEMU Frame:**
  - **Alien-S / SDK:** **32.90 ns/op**
  - **C `-O3` comparator:** 34.24 ns/op (Clang)
  - **Delta / note:** **-3.91%** (QEMU user-mode)
- **Reference SDK native / Wasm32:**
  - **Alien-S / SDK:** **0.816 ms / 12.007 ms**
  - **C `-O3` comparator:** n/a (sim)
  - **Delta / note:** Cumulative vs Wave 9 `1.522 / 30.531 ms`
- **K1 Ring-0 KVM confirmation (CPU 28, 7 VMM procs x 3 rounds x 50k iters):** Alien-S wins **5/5** functional workloads vs fastest C `-O3` (`cap_check` **0.870x**, `frame_alloc_free` **0.959x**, `pte_map` **0.876x**, `ipc_send_recv` **0.979x**, `cap_mint_check_revoke` **0.992x**), with 12/12 traps, 200k differential fuzz, and strict MIR 27/28 x64 & 28/28 A64 passing.
- **Spread caveat (W12-4):** In the four-worker `fanout` row, Node Workers (`651-961 ms`) and C pthreads (`186-259 ms`) exhibited wide run-to-run spread; ranking conclusions should not be drawn from small differences between those two arms.

### Current Refreshed Snapshot (`results.json`)

The committed [`results.json`](results/results.json) and SVGs (`docs/assets/charts/bench-os.svg`, `docs/assets/bench/os/os-{1..4}-{light,dark}.svg`) reflect the fresh 7-round pinned capture on CPU `4` (fan-out CPUs `4,5,7,8`) with GCC 11.5.0, Go 1.27.3, Node v24.19.0, freestanding AArch64 Clang 23.1.3, and QEMU 11.0.3 (35 measured arms, 6 skipped guest-libc arms):

- **Scheduled IPC ping-pong (100k):** Alien ACR **13.54 ms** (`135.4 ns/op`) vs Go channel `37.53 ms` (**2.77x**), C pthread+futex `189.89 ms` (**14.0x**), Linux `eventfd` `198.18 ms`, `pipe2` `207.79 ms`, `AF_UNIX` `354.49 ms`, Node `MessageChannel` `907.82 ms`.
- **4-worker fan-out / fan-in (262,144):** Alien ACR **17.88 ms** (`14.66M req/s`) vs Go channels `36.26 ms` (**2.03x**), C pthreads `173.33 ms` (**9.69x**), Node Workers `713.40 ms`.
- **Crash & supervisor recovery (100):** Alien ACR **0.391 ms** (`3.91 us/op`) vs Linux `fork`+`waitpid` `9.38 ms` (**24.0x**) and Node Worker `2,979.41 ms` (**7,618x**).
- **Reference SDK simulator (100 cycles):** **0.724 ms** native / **7.416 ms** Wasm32 (Node v24.19.0).
- **x86-64 Layer-0 controls (2M ops vs GCC 11.5.0 `-O3`):** `ring` **6.69 vs 7.04 ns/op** (**-5.0%**, `#1`), `cap` **7.27 vs 7.25 ns/op** (`+0.27%`, parity band, `Active WIP (optimization in progress)`), `frame` **3.13 vs 2.84 ns/op** (`Active WIP (optimization in progress)`).
- **AArch64 QEMU Layer-0 controls (2M ops vs Clang 23.1.3 `-O3`, QEMU user-mode):** `ring` **83.67 vs 85.89 ns/op** (**-2.59%**, `#1`), `cap` **85.04 vs 86.51 ns/op** (**-1.70%**, `#1`), `frame` **32.46 vs 34.02 ns/op** (**-4.57%**, `#1`).
- **Spread caveat:** In the refreshed four-worker `fanout` row, Node Workers (`667.6-767.4 ms`) and C pthreads (`168.1-554.4 ms`) still exhibit wide run-to-run spread on the shared host.

## HW-HAL & Universal Device Brokers (`make bench-alienhal`)

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="charts/alienhal_bench_dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="charts/alienhal_bench_light.svg">
    <img src="charts/alienhal_bench_light.svg" alt="AlienOS HW-HAL x86-64 p50 Benchmark" width="390">
  </picture>
</p>

[`alienhal_bench.aln`](alienhal_bench.aln) (`make bench-alienhal`; `--check` schema, XML/SVG, S2 leaf and parity gate in `make test-os-hal`) measures the Section 10 HW-HAL workloads ([`docs/designs/os/alien-os-hw-hal-design.md`](../../docs/designs/os/alien-os-hw-hal-design.md#10-design-targets-and-measured-results)) against the C11 `-O3` (`noipa`) baselines in [`alienhal_c_ref.c`](rivals/alienhal_c_ref.c) and writes [`alienhal_results.json`](alienhal_results.json):

- **Policy roots (native x86-64 `-O2` / Wasm32 `-O2` p50, interleaved with C11 `-O3` `noipa`; note `-O2` folds constant-arg `root5-batch`/`root24-batch` loops while `root14-batch` evaluates its varying timestamp range every iteration):** Root 5 `0.09 ns` / `316.63 ns` (C11 `noipa` `11.20 ns`), Root 14 `2.30 ns` / `54.28 ns` (C11 `noipa` `2.43 ns`), Root 24 `0.09 ns` / `58.33 ns` (C11 `noipa` `2.38 ns`).
- **`TimePage` (`AOSTP1`) 120-byte seqlock read (canonical `time-page-encode` buffer, exact `utc_lo_ms`, symmetrically inlined on both Alien S2 and `static inline` C11 `-O3`):** Typed Alien-S S2 leaf (`atomic-load-acq-u64`, x86-64 TSO path) **1.41 ns** p50 (`1.54 ns` p99) vs. inlined C11 `-O3` `1.70 ns` (**1.21x faster than C11 `-O3`**, `< 25 ns` and `<= 1.0x C` targets met); pure Alien `os.time/time-page-read-once` `101.89 ns` p50.
- **NVMe 4 KiB QD1 synthetic CPU-only data-plane leaf (32-entry SQ/CQ ring, 1/2-PRP, 70/1,000/50,000-step parity + Root 7 negative checks; physical NVMe hardware leg `[SKIP]`):** Typed Alien-S S2 leaf (`nvme_qd1_step_s2` in `bench/alien_os/alienhal_s2_leaves.aln`) **38.58 ns** p50 vs. fair inlined C11 `-O3` identical-validation baseline `46.96 ns` (**1.22x faster than C11 `-O3`**, `<= 1.0x` target met); pure Alien immutable control-plane reference `405.99 ns` p50.
- **64 KiB version-17 FDT validator/walker (65,536 B, 650 nodes, 1,947 props, `< 1%` `FDT_NOP`, exact digest parity + depth-32/33, `END`-only, two-root, rsvmap, prop-chain, SWAR-tail, strings-OOB & 4096/4097-prop checks):** Typed Alien-S S2 leaf (`fdt_walk_64k_s2` in `bench/alien_os/alienhal_s2_leaves.aln`) **11.81 us** p50 vs. fair SWAR C11 `-O3` single-pass scanner `12.79 us` (**1.08x faster than C11 `-O3`**, `<= 1.0x` target met); pure Alien full `FdtTree` materializer `177.37 us` p50.
- **ACPI server table walk (8 tables, exact digest + >1 KiB checksum & 16-RMRR parity):** Typed Alien-S S2 leaf (`acpi_walk_s2` in `bench/alien_os/alienhal_s2_leaves.aln`) **0.30 us** p50 vs. C11 `-O3` single-pass semantic validator `0.39 us` (**1.30x faster than C11 `-O3`**); pure Alien immutable record parser **1.03 us** p50 (target `< 50 us` met).
- **Bare-metal freestanding `T0` ELF64 footprint & Section 10 targets (13/13 `targets_status` met):** `examples/alien_os/hal/t0_freestanding_build.aln` links zero-libc freestanding `T0` leaf images (`x86-64-none` **8,015 B** / `7.83 KiB` `.text`, **504 B** `.rodata+.data+.bss`, **136 B** worst-case static stack, `63` leaves; `aarch64-none` **9,772 B** / `9.54 KiB` `.text`, **512 B** `.rodata+.data+.bss`, **256 B** static stack, `64` leaves; `0` undefined/forbidden/outside-allowlist symbols, 100% MIR verified, all 3 `T0` budgets `<= 24 KiB` / `<= 8 KiB` / `<= 4 KiB` met). Hosted ELF64 module closure probes from `examples/alien_os/hal/build_hal.aln` are preserved separately (`T0` hosted probe `912,576 B` `.text` / `181,776 B` data; `0 B` forbidden PCI/ACPI/IOMMU/USB/NVMe/crypto/UI confirmed; `T3-Wasm` unshaken stripped closure `248,707 B` gzip, `772,272 B` raw).

## AlienFS & Proven Access (`make bench-alienfs`)

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="alienfs_bench_dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="alienfs_bench_light.svg">
    <img src="alienfs_bench_light.svg" alt="AlienFS Native, Wasm32 and S2 vs C11 p50 Benchmark" width="390">
  </picture>
</p>

[`alienfs_bench.aln`](alienfs_bench.aln) (`make bench-alienfs`; `--check` gate in `make verify-alienfs`) measures Section 6.2 AlienFS & Proven Access ops ([design targets](../../docs/designs/os/alien-fs-proven-access-design.md#62-design-targets-performance-footprint--wear-validated-once-measured-in-afs-5)) in Native `x86-64 -O2` and Wasm32 Node v24 ([`alienfs_bench_wasm.aln`](alienfs_bench_wasm.aln), [`alienfs_bench_wasm.mjs`](alienfs_bench_wasm.mjs)), plus five Typed Alien-S S2 data-plane leaves against identical-validation C11 `-O3` baselines.

The charted run shared a loaded 192-CPU x86-64 host, so treat small differences as noise. Each op runs `100` samples (`per_op` p99 for slower ops; `batch_mean` p99 for sub-microsecond ops) into [`alienfs_results.json`](alienfs_results.json):

- **Proven Access:**
  - `os-acc-fs-allowed-core`: **7.41 ns** p50 / `8.16 ns` p99 Native (`x86-64 -O2`), **8.47 ns** p50 / `16.77 ns` p99 Wasm32 (Node v24).
  - Full typed wrapper + depth-8 `chain-alive`: **148.07 ns** (`0.15 us`) p50 / `0.18 us` p99 Native, **0.22 us** p50 / `0.37 us` p99 Wasm32 (both meet Section 6.2 targets).
- **Hot Verified Storage & Fast Append-Only Logs:**
  - Cached 4 KiB `BlobRef` read: **47.20 ns** (`0.05 us`) p50 / `0.05 us` p99 Native (**0.14 us** / `0.40 us` Wasm32).
  - 128 B hot no-seal `os-fs-log-append`: **0.25 us** (`251.0 ns`) p50 / `0.32 us` p99 Native (**1.40 us** / `2.58 us` Wasm32; both meet Section 6.2 targets).
  - Exact 4,096 B hot `os-fs-log-read-range`: **0.23 us** (`229.4 ns`) p50 / `0.28 us` p99 Native (**1.25 us** / `2.22 us` Wasm32).
- **Cold SHA-256 Read, Inline Put, O(1) Snapshot Scaling & Replay (`per_op` p99):**
  - Cold 4 KiB `BlobRef` + SHA-256: **3.19 us** p50 / `3.30 us` p99 Native (**70.38 us** / `81.48 us` Wasm32; both meet Section 6.2 targets).
  - Inline 1 KiB `put` + 3x SHA-256 + CRC-32C + dual-mirror `AOSB`: **2.78 us** / `9.53 us` Native (**34.61 us** / `47.16 us` Wasm32; both meet Section 6.2 targets).
  - O(1) `os-fs-snapshot-create`: **1.31 us** (`1.41 us` p99) at 10 objects and **1.41 us** (`2.24 us` p99) at 100 objects Native (`1.08x` O(1) scaling; both meet `< 5 us` / `< 15 us` targets) and **7.86 us** / **7.69 us** Wasm32 (both meet `< 30 us` p50 and `< 80 us` p99 targets).
  - Cold `AOSLOG1` replay (100 x 1 KiB): **0.84 ms** / `0.87 ms` Native (**12.01 ms** / `16.74 ms` Wasm32; both meet `< 5 ms` / `< 25 ms` p50 targets).
- **End-to-End Rival Comparison vs SQLite3 3.34.1 (`-O3`, [`alienfs_rivals_c.c`](alienfs_rivals_c.c), `rivals_vs_sqlite3`, 100 samples each, 4/6 `speedup_vs_sqlite3` wins):**
  - Backend contracts: AlienFS runs on a 4 KiB sparse RAM backend with no-op flush while computing SHA-256 + Radix-16 Merkle + CRC-32C + dual-mirror `AOSB` + Proven Access; SQLite3 `:memory:` runs in RAM without cryptographic hashing; SQLite3 WAL (`synchronous=NORMAL`, no per-commit `fsync`) runs on `tmpfs`.
  - Hot 4 KiB read: AlienFS **47.20 ns** (with Lean-4 Proven Access) vs SQLite3 `:memory:` prepared `SELECT` `491.86 ns` (**10.42x faster than SQLite3**).
  - Indexed tag query over 100 objects (20 hits): AlienFS `os-fs-query-by-tag` **1.20 us** (`59.77 ns/hit`, pre-sorted postings + fused Root-13 visibility + PolicyFloor overlay + Root-9 HWM taint merge) vs SQLite3 `:memory:` B-tree `1.39 us` (**1.17x faster than SQLite3**).
  - O(1) snapshot (100 objects): AlienFS opaque volatile metadata `ReadView` pin (`os-fs-query-pin-read-view`, **189.84 ns**, rows queried under Root-13/PolicyFloor/Root-9 via `os-fs-query-exec-on-view`) is **6.15x faster** than SQLite3 WAL volatile read-mark `1.17 us`; dual-mirror `AOSB`-encoded `os-fs-snapshot-create` on sparse RAM (**1.41 us**, no-op flush) trails volatile WAL read-mark at `0.83x` (`Active WIP (optimization in progress)`) and is **24.93x faster** than SQLite3 `:memory:` 100-row table copy (`35.20 us`, `different_semantics_comparisons`).
  - Inline 1 KiB put: AlienFS **2.78 us** (3x SHA-256 + Radix-16 Merkle + CRC-32C + dual-mirror `AOSB` + Proven Access on sparse RAM) beats SQLite3 tmpfs WAL `synchronous=NORMAL` `4.55 us` by **1.63x**, while unhashed SQLite3 `:memory:` runs `1.73 us` (`0.62x`, cross-semantics comparison where AlienFS performs 3x SHA-256 + CRC-32C + 3x 4 KiB CoW page splices + dual-mirror `AOSB` readback verification).
  - Cold 100 x 1 KiB replay/integrity (`different_semantics_comparisons`): AlienFS **0.84 ms** (verifying 100 SHA-256 CIDs + Radix-16 Merkle roots + CRC-32C) vs SQLite3 post-close checkpointed reopen + `PRAGMA integrity_check` `0.14 ms` (B-tree check without cryptographic hashing).
- **Typed Alien-S S2 vs C11 `-O3` data-plane leaves (`s2_vs_c11_o3`, x86-64 ns/op p50, 3/5 `>= 1.00x` `C11 / S2`, i.e., 3/5 `S2 / C11 <= 1.00x`):**
  - Sources: [`alienfs_s2_leaves.aln`](alienfs_s2_leaves.aln) (safe Typed Alien-S, checked loads/stores only; single source directly extracted into Lean 4.36.0 `ExtractedAlienFsS2.lean` + **40** machine-checked theorems in `AlienFsS2Proofs.lean` under `make verify-alien-s-extract`) vs [`alienfs_c_ref.c`](alienfs_c_ref.c) (GCC `-O3 -fno-ipa-cp -fno-ipa-sra`, `noipa` leaves, identical checks and return codes).
  - Scalar Proven Access check over 43 packed u64 fields: S2 **9.43 ns** vs C11 `9.09 ns` (`0.96x`, `Active WIP (optimization in progress)`).
  - `AOSLOG1` 32 B framing + CRC-32C (slicing-by-8) + payload bounds, 160 B record: S2 **78.27 ns** vs C11 `85.21 ns` (**1.09x** faster than C11 `-O3`).
  - 128 B hot log append (u32-le framing, segment-full and Space quota checks, generic `>= 128` bulk copy): S2 **7.47 ns** vs C11 `7.50 ns` (**1.00x** vs C11 `-O3`).
  - 4,096 B hot log range read + FNV-1a-64 digest: S2 **667.13 ns** vs C11 `672.89 ns` (**1.01x**, parity at the 2,048-cycle FNV-1a latency floor).
  - O(1) CoW snapshot root pin (generation + slot quota): S2 **4.18 ns** vs C11 `4.00 ns` (`0.96x`, `Active WIP (optimization in progress)`).
  - Method: one 8,192 B fixture built with the production `os-fs-encode-record` and `os-fs-frame-log-entry` encoders; every sample times one batch after an untimed warm-up batch; 10 rounds interleave 4 fresh S2 ELF runs with 4 C11 samples per leaf (`40` samples each).
  - Parity: `60` probes match across pure Alien (`os-acc-fs-allowed-core`, `os-fs-decode-record`, `os-fs-crc32c`), C11 and S2, including `39` negative probes (high-bit `fl = 0x8000`, `elen = INT64_MIN`) and multi-block `elen = 260` (`> 128`) append verification.
  - Tamper gate: the S2 access, frame, read and snapshot ELFs all exit non-zero on a corrupted fixture.
  - MIR gate: `alien-ir-verify --strict-unpriv` passes all `7/7` S2 routines on x86-64 and on AArch64.
- **Simulated NOR Flash Durability & Wear:**
  - Dirty 1 KiB `os-fs-log-flush`: `1,600 B` physical programmed (`1.56x` write amp including log framing, padding, and dual `AOSB` superblock writes); clean flush `0 B / noop`.
  - Exact 100-commit NOR wear: `64,000 B` programmed and `4` erase cycles (`per_100_commits`).
- **Deployable Footprint Deltas & Profiles (`alienfs_results.json`, hosted Wasm32 `-O1 --wasm-compact` / native ELF `-O2`, 3/3 Wasm32 gz tiers green):**
  - `T0`: `91,712 B` ELF delta (`83,287 B` `.text` delta, 3 transitive modules), **`+11.5 KiB` Wasm gz** (`11,730 B <= 12,288 B` / `12 KiB` target met with full `OsDriver` error-ABI conformance), `0` crypto.
  - `T1`: **`+118.6 KiB` Wasm gz** (`121,421 B <= 131,072 B` / `128 KiB` target met; `298,902 B` raw delta; `0` crypto).
  - `T1-Enc`: **`+148.4 KiB` Wasm gz** (`151,968 B` gz delta / `386,631 B` raw delta, meets `<= 384 KiB` / `393,216 B` Wasm gz target with `235.6 KiB` margin).
  - `T3-Wasm` (`examples/alien_os/fs_wasm.aln`): **`542,204 B` raw / `218,065 B` (`213.0 KiB`) Wasm gz** (`0` Wasm imports, `--wasm-compact --wasm-strip --wasm-no-eh`); Cortex-M33 hardware checks reported as `skipped` on hosted x86-64.
- **Freestanding footprint audit fixtures (separate gate, not in `alienfs_results.json`):** `make test-alienfs-footprint` links and audits startup-only, probe, and Layer-1 `T0` 4-root leaf ELFs (`x86_64-none` `256 B` / `aarch64-none` `244 B` `.text`, `0 B` `.rodata`/`.bss`, verified zero-libc); `footprint.{x86_64_none,aarch64_none}` remain `"skipped"` in `alienfs_results.json` pending Layer-2 full 4-profile bare-metal TCG system execution (`--require-baremetal-qemu`).
- **Backend & compiler attribution:** RAM-log latency ops (`op7`, `op8`, `op9`) run on the 4 KiB page-mapped `make-sparse-ram-backend` (5-slot vector direct-indexing reserved blocks `0..3` + sparse map for blocks `>= 4`, reusing `lib/os/fs_sim.aln`), alongside pointer-eq AOSB/wire-len caches, single-pass `os-fs-encode-superblock-padded` and `os-fs-plan-{single-rec,snap-create}-bytes`, single-encode `os-fs-create` + `os-fs-encode-commit-single-inline`, zero-alloc `2:COMMIT` inline-CID scanning, integer-key `id-radix16-hash`, and fused pre-sorted `os.fs_query` execution; `durability_wear` continues to run on full NOR `SimMedia` (`os-fs-make-nor-backend`).
- **Section 6.2 targets summary:**
  - **Met:** **10/10 Native p50 & p99 targets** (`op1`..`op9`), **10/10 Wasm32 p50 & p99 targets** (`op1`..`op9`), **3/3 hosted Wasm32 gz9 footprint targets** (`T0 +11.5 KiB <= 12 KiB`, `T1 +118.6 KiB <= 128 KiB`, `T1-Enc +148.4 KiB <= 384 KiB`), **3/5 S2 leaves `>= 1.00x` `C11 / S2`** (`os_acc_fs_allowed` `0.96x`, `cow_snapshot_pin` `0.96x`, `Active WIP (optimization in progress)`, with **40** Lean 4.36.0 proofs in `AlienFsS2Proofs.lean`), and **4/6 `speedup_vs_sqlite3` wins** (hot 4 KiB read **10.42x**, volatile metadata `ReadView` **6.15x**, inline 1 KiB sparse-RAM put vs tmpfs WAL **1.63x**, authorized tag query **1.17x**; SQLite3 leads unhashed `:memory:` insert `0.62x` and volatile WAL read-mark vs sparse-RAM dual-mirror `AOSB` snapshot `0.83x`, `Active WIP (optimization in progress)`).
  - **Hardware / Layer-2 pending:** physical SPI-NOR/NAND silicon bench qualification (`--require-silicon-qual`) and full 4-profile bare-metal QEMU TCG / Cortex-M33 execution (`--require-baremetal-qemu`).

## AlienKey Credential Vault & Blind Agent Auth (`alienvault_bench.aln`)

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="charts/alienvault_bench_dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="charts/alienvault_bench_light.svg">
    <img src="charts/alienvault_bench_light.svg" alt="AlienKey Credential Vault and Blind Agent Auth Benchmarks (p50)" width="390">
  </picture>
</p>

Pure-Alien zero-Python true interleaved ABBA x86-64 medians ([`alienvault_results.json`](alienvault_results.json), exact checksum parity enforced on the 4 checksum-parity rows `roots18`/`siv`/`blind`/`argon2` and post-loop RFC 8032 signature verification outside timing on Passkey; honest `n`/`min`/`p50`/`max`) comparing compiled Alien `-O2` against C11 `-O3 -march=native` + OpenSSL 3.5.9 baselines ([`alienvault_c_ref.c`](rivals/alienvault_c_ref.c)) and split zero-import `-O1` Wasm32 modules (`vaultd.wasm`, `vaultd_v2.wasm`, `vaultd_pq.wasm` on Node v24.19.0; **4/4 checksum-parity matched workloads #1 plus 5/5 paired OpenSSL crypto/ceremony comparisons faster**):

- **256 B Entry Seal/Open + Immediate `SecretSlot` Wipe (RFC 8452 KAT-Verified `AES-256-GCM-SIV` + `HKDF-Expand-Only`, checksum-parity matched):** Alien `-O2` (`GcmSiv256SlotKey`) **1.42 us** p50 (`min 1.37 us`, `n=12`) vs OpenSSL 3.5.9 `AES-256-GCM-SIV` with reused `EVP_KDF_CTX` (`EXPAND_ONLY`, static params set once) + checked decrypt + `OPENSSL_cleanse` `4.56 us` p50 (**3.22x faster**; also faster than OpenSSL non-SIV `AES-256-GCM` reference `1.63 us`).
- **Argon2id Master Unlock (`19,456 KiB` = `19.0 MiB`, `t=2, p=1`, checksum-parity matched):** Alien `-O2` **10.14 ms** p50 (`min 9.83 ms`, `n=6`) vs OpenSSL 3.5.9 `ARGON2ID` `28.88 ms` p50 (`n=6`, **2.85x faster**); Wasm32 Node v24 (`vaultd.wasm`, `0` imports, verified `ok===true && entry_count===6`): **65.04 ms**; Wasm32 256 B GCM-SIV: **74.89 us**; Wasm32 `vaultd_v2.wasm` full WebAuthn `create()`+`get()` + Blind SSH ceremony: **29.43 ms**; Wasm32 `vaultd_pq.wasm` full 3-device `ML-KEM-768 + ML-DSA-65 + PQ SSH` ceremony: **181.73 ms**.
- **Blind SSH Agent (`os.vault_ssh`: Ed25519 + Root 15 Linear Receipt Burn + Host Pin + Entry Open + Self-Verify, paired comparison):** Alien `-O2` **74.47 us** p50 (`n=8`) vs lighter OpenSSL 3.5.9 preloaded-key SHA-256 transcript + Ed25519 sign & verify `123.18 us` p50 (**1.65x faster**).
- **Passkey `sign_count + 1` In-Memory A/B CAS Model + Ed25519 COSE `-8` Sign (paired cross-contract warm-session comparison; final RFC 8032 signature verified outside timing):** Alien `-O2` **24.53 us** p50 (`min 24.40 us`, `n=8`, warm-session entry open + `sign_count+1` re-seal + in-memory A/B `AOSVLT1` image & digest-bound anchor CAS + public-only `Ed25519BoundPub` committed over `(salt32, seed32, pub32)` + fused `comb+enc` Ed25519 sign) vs OpenSSL 3.5.9 lighter in-memory `EVP_PKEY_ED25519` + `AES-256-GCM-SIV` re-seal/sign without A/B CAS `36.19 us` p50 (**1.48x faster** despite Alien executing the full A/B image + anchor CAS model on every assertion).
- **AlienKey v2 `AOSVLTSYNC1` Frame Seal + Verify + Join-Semilattice Merge (paired comparison):** Alien `-O2` **88.72 us** p50 (`n=8`, end-to-end Ed25519 + per-sender AES-256-GCM-SIV + outbox ack + Root `V2-8`/`V2-9` merge) vs lighter OpenSSL 3.5.9 synthetic 256 B Ed25519 sign/verify + HKDF + `AES-256-GCM-SIV` seal/open without merge `128.84 us` p50 (**1.45x faster**).
- **AlienKey v2.1 FIPS 203 Hybrid PQ Epoch Wrap/Unwrap (`ML-KEM-768 + X25519 + HKDF-SHA256 + AES-256-GCM-SIV + Key Commit`, paired comparison):** Alien `-O2` **140.62 us** p50 (`n=8`, cached `ek-sha256` + single 76 B RNG draw + 32 B HKDF `key_commit`) vs OpenSSL 3.5.9 `EVP_PKEY_ML_KEM_768` + per-wrap ephemeral `X25519` + sender/receiver HKDF + `SHA-256(kct)` + `AES-256-GCM-SIV` `197.94 us` p50 (**1.41x faster**).
- **AlienKey v2.1 FIPS 204 Dual Control-Plane Signature (`ML-DSA-65 + Ed25519` Sign + Verify, paired comparison):** Alien `-O2` **973.61 us** p50 (`n=8`) vs OpenSSL 3.5.9 `EVP_PKEY_ML_DSA_65` + `EVP_PKEY_ED25519` `1,135.31 us` p50 (**1.17x faster**).
- **Two-Phase Blind Auth Cut (`Phase 1 Root 12 + Custody SHA-256 + Phase 3 Root 17 + Hash-Chained Audit`, checksum-parity matched):** Alien `-O2` **0.208 us** p50 (`n=12`) vs C11 `-O3` + OpenSSL 3.5.9 prefetched `EVP_MD` `SHA256` `0.213 us` p50 (**1.02x faster**).
- **All 18 Extracted Decision Roots (`lib/os/vault_access.aln`, runtime-varying inputs, checksum-parity matched):** Alien `-O2` **0.270 ns/root** p50 (`n=12`, well under `<= 40 ns` target) vs `noinline` C11 `-O3` `1.915 ns/root` (**7.09x faster**).
- **Deployable Split Lazy `-O1` Wasm32 Footprints (`0` imports; zero transitive vault-module imports in headless/Stage-1/cold-Browser profiles verified by `tests/os/run_os_vault_modularity_test.aln`):** Stateful `vaultd.wasm` **245,629 B raw / 118,329 B gz9** (`115.6 KiB <= 170 KiB`, `+1,869 B` gz9 for slot-liveness + bounded LRU cache + legacy fallback; 14 exports incl. CRUD/Edit/Gen/Health/Rotate/AuditHead), lazy `vaultd_v2.wasm` **405,140 B raw / 181,824 B gz9** (`177.6 KiB <= 220 KiB`, `+1,412 B` gz9; 7 exports incl. RK1/Backup/File-Import/HW-UV1/Sync-Relay/WebAuthn-create+get/Blind-SSH), lazy `vaultd_pq.wasm` **264,485 B raw / 129,589 B gz9** (`126.6 KiB <= 160 KiB`, `-68 B` gz9; FIPS 203/204 `ML-KEM-768 + ML-DSA-65 + PQ SSH`), and `alien_key.wasm` **13,118 B raw / 6,281 B gz9** (`6.1 KiB <= 32 KiB`, `0 B` delta), with zero transitive `os.vault_*` imports in headless/Stage-1 profiles (`T0`, `T1`, `T1-Enc`, `T1-TLS`, `T1-UDP`, `Stage 1`) and cold standalone `AlienBrowser`.
- **Reproduce & Check:** `./build/alien-run --lib-dir lib bench/alien_os/alienvault_bench.aln` (or `--check` for byte-exact JSON-to-SVG parity and mobile `effective_px >= 12.0` enforcement; see [`docs/designs/os/alien-os-vault-design.md`](../../docs/designs/os/alien-os-vault-design.md)).
