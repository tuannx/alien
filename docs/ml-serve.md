# AlienServe: Single-Binary Pure-Alien + Direct CUDA LLM Serving Engine

AlienServe is an end-to-end, single-binary, zero-Python continuous-batching LLM inference server written in compiled Pure Alien ([`ext/ml/serve/alien_serve.aln`](../ext/ml/serve/alien_serve.aln)) and linked directly in-process with the Pure-Alien CUDA engine `libalien_serve_cuda` (Pure-Alien PTX emitters `ext/ml/serve/as_ptx_*.aln`, Pure-Alien host engine [`ext/ml/serve/as_host_engine.aln`](../ext/ml/serve/as_host_engine.aln), Typed Alien-S leaves, and the shared [`h100_cu_driver.c`](../ext/ml/hopper/h100_cu_driver.c) CUDA Driver API shim) behind the stable C11 ABI [`alien_serve_cuda.h`](../ext/ml/serve/alien_serve_cuda.h). The legacy CUDA C++ engine (`alien_serve_cuda.cu` plus 9 `.cuh` headers and the C++ `as_fsm.h`, `16,414` LOC) was retired in the Wave C4 Phase 2 cutover: zero `nvcc`, zero `libcudart` / `libcublasLt`, zero `.cu` / `.cuh` under `ext/ml/serve/`.

## Architecture

- Single ELF server binary (`make -C ext/ml/serve server`) that links the static `libalien_serve_cuda.a` (one relocatable object whose only global symbols are the 48 `as_*` exports) and needs only `libcuda.so.1`, `libm`, and `libc` at run time (zero Python, zero PyTorch, zero Triton, zero IPC, zero CUDA runtime or cuBLASLt). The `3.5 MiB` figure and the scorecard below were measured on the retired legacy engine; live A100 / H100 re-certification of the Pure-Alien engine is pending.
- Compiled Pure-Alien control plane (`ext/ml/serve/alien_serve.aln`): ACR M:N epoll OpenAI-compatible HTTP/1.1 and SSE server (`/v1/completions`, `/v1/chat/completions`, `/v1/models`, `/health`, `/metrics`) with `:max-body-bytes 655360` (640 KiB per-connection ingress cap), Unix wall-clock `created` timestamps, supervised 2-phase tokenizer admission broker (`256` max concurrent jobs, `64 MiB` max queued body bytes, exact top-level `response_format` lane isolation on workers `0..1` and plain traffic on workers `2..7`, monotonic collision-free integer tags, per-request nonce matching, hang-free FIFO abort cleanup, and built-in `--selftest-broker` verification), strict fixnum/f64 HTTP `400` and CLI validation (`--tp` other than `1` is a startup usage error: the Pure-Alien engine supports `--tp 1`), structured outputs (`response_format` `json_object` and `json_schema`) through an engine-side schema cache (`O(1)` hits, refcounted idle LRU, at most one compile per engine-loop tick, paced while decoding so compiles take at most about half of the engine loop, leased schema references reclaimed on expiry or tokenizer-worker exit), a lock-free `/health` answered from an engine status cell (heartbeat + scheduler counters, so neither a compile nor a step stalls it), 56-bit keyed Radix prefix cache with `O(log K)` indexed binary min-heap LRU eviction, non-head-of-line-blocking cross-iteration cold shared-prefix coalescing, exact post-scheduling cascade selection, linear `O(B)` batch completion compaction, UTF-8 character-boundary cross-token stop withholding, fail-closed CUDA error handling, and `O(1)` incremental suffix n-gram speculative drafting (`--spec-ngram-k`).
- Pure-Alien CUDA engine `libalien_serve_cuda` (Wave C4): 76 kernels emitted by Pure-Alien GIR emitters (`as_ptx_*.aln`, `--caps none`) for `sm_80` and `sm_90a` (including Hopper RS-mode WGMMA + TMA AWQ GEMM), statically verified by `ptx_emit_cabi_verify`, `ml.ptx_verify_o2`, `gpu_verify_sm90a`, `ml.ptx_verify_isa`, and `ml.ptx_parse`, and assembled with `0` stack / `0` spills under `ptxas` 12.9 and 13.5; a Pure-Alien host engine with the exact 48 C11 ABI exports (real `config.json` + safetensors loading, memory-budgeted paged KV, transactional step launches with exact KV delta rollback, process-level quarantine of failed frees, checked caller-context restore); and the tokenizer-aware Pure-Alien AlienFSM compiler (`as_fsm_*.aln`). Creation with `enable_graphs != 0` or `tp_size != 1` fails closed until live CUDA-graph capture and multi-rank TP certification, so the server always creates the engine with graphs off.
- The library's exports run on the library's own Alien runtime, which attaches only on native OS-thread stacks. The server therefore keeps every runtime-backed engine call on its native main thread (the engine loop): HTTP actors read a server-owned engine status cell (poison flag, TP fields, GPU bytes) and tokenizer actors reach the FSM compiler through compile / release RPCs to the engine loop.

## Build and Run

Build from the repository root (requires a built `build/alien` compiler; no `nvcc` and no CUDA toolkit headers):

- Libraries: `make -C ext/ml/serve` (C11 header check, `build/libalien_serve_cuda.so` with SONAME `libalien_serve_cuda.so` + `DF_1_NODELETE`, and `build/libalien_serve_cuda.a`); add `CUDA_LIBS=` to leave the CUDA Driver symbols unresolved for a runtime-supplied driver or a mock.
- Server: `make -C ext/ml/serve server` (links `-lcuda`; set `CUDA_STUBS` or `CUDA_HOME` to where a linkable `libcuda.so` lives).
- GPU-free tests: `make test-ml-serve` (public-ABI host suite natively and under Valgrind Memcheck, then the HTTP / SSE E2E suite) and `make -C ext/ml/serve test-pure` (M40: all 76 kernels + the strict mock-libcuda C11 suite).
- Run broker boundary self-test: `./ext/ml/serve/build/alien-serve-stripped --selftest-broker`
- Run OpenAI-compatible server: `./ext/ml/serve/build/alien-serve-stripped --model /path/to/model --port 8000 --gpu-mem-util-milli 900 --max-num-seqs 256 --max-num-batched-tokens 4096 --max-model-len 8192 [--spec-ngram-k 5]`

## Headline Benchmark Scorecard (41 Workloads on 1x NVIDIA A100-SXM4-80GB)

All 41 benchmark workloads were measured on a single idle `NVIDIA A100-SXM4-80GB` (driver 590.x, Ubuntu/Linux) comparing AlienServe (certified AWQ W4A16 wave built with CUDA 12.8.1, `3.5 MiB` stripped single binary with `sm_80` + `sm_90a` fatbin; pre-wave BF16/AlienFSM/Radix/speculative rows measured on the `2.8 MB` baseline build with CUDA 13.0) against tuned `vLLM 0.35.0` and `SGLang 1.0.0` on identical prompts and model checkpoints:

- **Core serving and AWQ W4A16 (4 models x 6 workloads = 24 workloads):** `18/24` clear wins (`+1.1%` to `+22.4%` vs fastest baseline), `6/24` within the `+/-1.0%` reporting band (parity, including both AWQ W4 Poisson 12.0 QPS workloads improved from `-1.1%` to `-0.29%` / `-0.31%` arrival-rate-capped parity with `-5.0%` faster paired TTFT p99 on Llama-3.1-8B-AWQ), and `0/24` below the parity band.
- **Structured JSON decoding (AlienFSM vs vLLM 0.35.0 xgrammar and SGLang 1.0.0 xgrammar, 2 models x 5 batch sizes = 10 workloads):** Qwen3-8B wins `5/5` (`+4.9%` to `+21.0%`, `100%` valid `262/262`, peak `4,140.7 tok/s` at `B=64`); Llama-3.1-8B-Instruct reaches `93.1` to `3,178.1 tok/s` (`261/262` valid with `1` invalid response at `B=64` under `max_tokens=96`; `2` wins, `2` within `1%` band, `1` Active WIP at `B=16`).
- **Long-prefix (2K/4K/8K) and 4-turn multi-turn Radix KV caching (Llama-3.1-8B-Instruct BF16, 4 workloads):** `+19.8%` at `P2K` (`2,043.0 tok/s`, `97.5%` cache hit), `+33.8%` at `P4K` (`1,783.8 tok/s`, `98.0%` cache hit), `+12.8%` at `P8K` (`825.6 tok/s`, `96.6%` cache hit), and parity throughput at `MultiTurn 4-turn c=16` (`1,064.4 tok/s` vs vLLM `1,065.8`, `-0.1%`, within the `1%` reporting band; MultiTurn TTFT p50 `196.5 ms` vs vLLM `138.2 ms` is Active WIP).
- **In-graph speculative decoding (Llama-3.1-8B-Instruct BF16, `--spec-ngram-k 5`, 3 workloads):** `2.35x` to `4.65x` speedup over target decoding (`440.8 tok/s` on `rag_extract` `+6.7%` vs vLLM, `224.4 tok/s` on `summary` `+56.9%` vs SGLang, `224.7 tok/s` on `code_edit` `-4.6%` vs SGLang Active WIP).
- **Cold-start and footprint:** AWQ W4A16 cold ready `8.81` to `8.90 s` on the certified final binary (`9.3x` to `15.9x` faster than vLLM `82.01` to `141.43 s`; pre-wave BF16 baseline cold ready `8.02` to `9.88 s` vs `70.01` to `96.67 s`); host peak RSS `812` to `974 MB`; stripped binary `3.5 MiB` (`3,661,392` B, `sm_80` + `compute_80` + `sm_90a` fatbin).
- **Methodology disclosures:** Llama-3.1-8B-Instruct AWQ was measured in a paired interleaved True A-B-B-A sequence (`A1, B1, B2, A2`) against `vLLM 0.35.0` on the certified final binary on the same idle A100; Qwen3-8B-AWQ was measured on the same certified final binary against the `vLLM 0.35.0` baseline recorded on the same A100; BF16, AlienFSM, Radix, and speculative rows are pre-AWQ-wave baseline release measurements on the same A100. Differences within `+/-1.0%` are labeled "within the 1% reporting band". `SGLang 1.0.0` stalls during float16 CUDA graph capture for AWQ W4A16 on A100/CUDA 13, so AWQ comparisons are reported strictly against `vLLM 0.35.0`.

## Pillar 1: Core Serving and AWQ W4A16 Results (`bench/ml/serve/bench_harness.py`)

Llama-3.1-8B-Instruct BF16 (pre-AWQ-wave baseline release; cold ready `9.88 s` vs vLLM `85.55 s`, SGLang `80.43 s`; RSS `914` to `974 MB`):

- `W1 (c=1)`: AlienServe `92.1 tok/s` (TTFT p50 `43.2 ms`, TPOT p50 `10.51 ms`) vs vLLM `85.9`, SGLang `87.1` (`+5.7%`)
- `W2 (c=16)`: AlienServe `946.6 tok/s` (TTFT p50 `402.9 ms`, TPOT p50 `13.63 ms`) vs vLLM `952.3`, SGLang `939.3` (`-0.6%`, within the 1% reporting band)
- `W2 (c=64)`: AlienServe `1,900.1 tok/s` (TTFT p50 `837.0 ms`, TPOT p50 `26.49 ms`) vs vLLM `1,798.9`, SGLang `1,781.5` (`+5.6%`)
- `W2 (c=128)`: AlienServe `2,119.1 tok/s` (TTFT p50 `1,345.4 ms`, TPOT p50 `46.01 ms`) vs vLLM `2,042.6`, SGLang `2,030.2` (`+3.7%`)
- `W3 (prefix c=64)`: AlienServe `2,751.0 tok/s` (TTFT p50 `607.8 ms`, TPOT p50 `18.42 ms`) vs vLLM `2,144.9`, SGLang `2,339.8` (`+17.6%`)
- `W4 (Poisson 12.0 QPS, 100% goodput)`: AlienServe `1,322.4 tok/s` (TTFT p99 `381.8 ms`, TPOT p99 `28.75 ms`) vs vLLM `1,321.2`, SGLang `1,319.6` (`+0.1%`, within the 1% reporting band)

Qwen3-8B BF16 (pre-AWQ-wave baseline release; cold ready `8.02 s` vs vLLM `96.67 s`, SGLang `70.01 s`; RSS `812` to `859 MB`):

- `W1 (c=1)`: AlienServe `89.5 tok/s` (TTFT p50 `43.9 ms`, TPOT p50 `10.85 ms`) vs vLLM `83.8`, SGLang `85.9` (`+4.2%`)
- `W2 (c=16)`: AlienServe `939.0 tok/s` (TTFT p50 `446.3 ms`, TPOT p50 `13.40 ms`) vs vLLM `928.9`, SGLang `918.0` (`+1.1%`)
- `W2 (c=64)`: AlienServe `1,874.2 tok/s` (TTFT p50 `850.5 ms`, TPOT p50 `26.75 ms`) vs vLLM `1,871.9`, SGLang `1,858.4` (`+0.1%`, within the 1% reporting band)
- `W2 (c=128)`: AlienServe `2,117.7 tok/s` (TTFT p50 `1,430.0 ms`, TPOT p50 `45.18 ms`) vs vLLM `2,076.3`, SGLang `2,090.0` (`+1.3%`)
- `W3 (prefix c=64)`: AlienServe `2,679.0 tok/s` (TTFT p50 `660.9 ms`, TPOT p50 `18.79 ms`) vs vLLM `2,211.2`, SGLang `2,505.9` (`+6.9%`)
- `W4 (Poisson 12.0 QPS, 100% goodput)`: AlienServe `1,324.9 tok/s` (TTFT p99 `416.0 ms`, TPOT p99 `28.54 ms`) vs vLLM `1,324.3`, SGLang `1,320.9` (`+0.0%`, within the 1% reporting band)

Llama-3.1-8B-Instruct AWQ W4A16 (paired interleaved True A-B-B-A on idle A100-SXM4-80GB, exact certified binary; cold ready `8.81 s` (`8.76, 8.86`) vs vLLM `82.01 s` (`82.21, 81.81`); RSS `839` to `888 MB` vs vLLM `4,429` to `4,452 MB`; `622/622` exact-length completions):

- `W1 (c=1)`: AlienServe `192.1 tok/s` (`192.6, 191.7`; TTFT p50 `54.7 ms`, TPOT p50 `4.78 ms`) vs vLLM `179.2` (`179.3, 179.1`) (`+7.2%`)
- `W2 (c=16)`: AlienServe `1,402.4 tok/s` (`1,419.1, 1,385.7`; TTFT p50 `424.2 ms`, TPOT p50 `7.91 ms`) vs vLLM `1,306.7` (`1,308.8, 1,304.6`) (`+7.3%`)
- `W2 (c=64)`: AlienServe `1,963.5 tok/s` (`1,974.2, 1,952.8`; TTFT p50 `885.5 ms`, TPOT p50 `25.28 ms`) vs vLLM `1,769.8` (`1,770.8, 1,768.7`) (`+10.9%`)
- `W2 (c=128)`: AlienServe `2,100.6 tok/s` (`2,110.1, 2,091.2`; TTFT p50 `1,272.6 ms`, TPOT p50 `47.61 ms`) vs vLLM `1,844.3` (`1,845.4, 1,843.3`) (`+13.9%`)
- `W3 (prefix c=64)`: AlienServe `2,867.4 tok/s` (`2,866.5, 2,868.4`; TTFT p50 `589.3 ms`, TPOT p50 `17.56 ms`) vs vLLM `2,415.1` (`2,406.7, 2,423.5`) (`+18.7%`)
- `W4 (Poisson 12.0 QPS, 100% goodput, 120/120 exact-length)`: AlienServe `1,417.7 tok/s` (`1,418.4, 1,416.9`; TTFT p99 `419.2 ms` (`412.5, 425.8`) vs vLLM `441.3 ms` (`460.4, 422.3`) `-5.0%`, TPOT p99 `26.70 ms`) vs vLLM `1,421.8` (`1,421.9, 1,421.7`) (`-0.29%`, within the 1% reporting band / arrival-rate-capped parity)

Qwen3-8B-AWQ W4A16 (exact certified binary; cold ready `8.90 s` vs vLLM `141.43 s`; RSS `871` to `915 MB`; `622/622` exact-length completions):

- `W1 (c=1)`: AlienServe `180.8 tok/s` (TTFT p50 `56.8 ms`, TPOT p50 `5.08 ms`) vs vLLM `165.8` (`+9.0%`)
- `W2 (c=16)`: AlienServe `1,366.3 tok/s` (TTFT p50 `447.3 ms`, TPOT p50 `8.13 ms`) vs vLLM `1,260.8` (`+8.4%`)
- `W2 (c=64)`: AlienServe `1,930.6 tok/s` (TTFT p50 `877.5 ms`, TPOT p50 `25.71 ms`) vs vLLM `1,730.9` (`+11.5%`)
- `W2 (c=128)`: AlienServe `2,073.3 tok/s` (TTFT p50 `1,414.2 ms`, TPOT p50 `47.74 ms`) vs vLLM `1,819.7` (`+13.9%`)
- `W3 (prefix c=64)`: AlienServe `2,772.3 tok/s` (TTFT p50 `619.1 ms`, TPOT p50 `18.09 ms`) vs vLLM `2,264.5` (`+22.4%`)
- `W4 (Poisson 12.0 QPS, 100% goodput, 120/120 exact-length)`: AlienServe `1,406.6 tok/s` (TTFT p99 `444.7 ms`, TPOT p99 `27.74 ms`) vs vLLM `1,411.0` (`-0.31%`, within the 1% reporting band / arrival-rate-capped parity)

Hopper H100 SXM5 80GB (`sm_90a`, 132 SMs, 228 KB SMEM) Native WGMMA + Outer-128 32-Layer AWQ W4A16 Roofline (Llama-3.1-8B-AWQ shapes vs pre-Wave-2 `k_awq_gemv_m1_lop3`/`k_awq_marlin_v4` baseline on the same H100; all 7 numerical verification gates `cos >= 0.999995`):

- `M=1`: `2.06 ms / 32L` (`1.02x` vs baseline `2.11 ms`, `1.68 TB/s` sustained HBM3, FP32-accumulated)
- `M=8..16`: `2.76` to `2.90 ms / 32L` (`1.01x`, `1.20` to `1.26 TB/s`)
- `M=24..32`: `3.88` to `3.90 ms / 32L` (`1.04x` to `1.06x`, `outer128` + `outer128_bn64` + `wgmma_bn64<32>`)
- `M=48..64`: `4.69` to `4.92 ms / 32L` (`1.01x` to `1.14x`, `181.5 TFLOPS` at `M=64`, `wgmma_bn64<64>`)
- `M=128`: `6.68 ms / 32L` (`1.48x` vs baseline `9.86 ms`, `267.3 TFLOPS`, `wgmma_bn128<128>`)
- `M=256`: `13.06 ms / 32L` (`1.33x` vs baseline `17.42 ms`, `273.6 TFLOPS`, `wgmma_bn128<128>`)
- `M=384..1024`: `17.44` to `29.93 ms / 32L` (`1.50x` to `2.35x` vs baseline, peaking at `477.5 TFLOPS` effective W4A16 including dequant at `M=1024`)
- Hopper decode attention (`k_gqa_flash_decode_fused4w`, `kv=640`): `1.09x` to `1.30x` faster than split-K across `B=12..32`; zero-atomic fused epilogues `1.66x` to `1.81x` (`silu`) and `1.43x` to `1.51x` (`add_rmsnorm`) faster.

## Pillar 2: GPU-Resident AlienFSM Structured JSON (`bench/ml/serve/bench_fsm_structured.py`)

Completion-length disclosure: Because AlienFSM emits compact canonical JSON without pretty-printing whitespace, mean constrained completion lengths are shorter than vLLM/SGLang (Llama-3.1: AlienServe `54.1` tokens vs vLLM `86.7` and SGLang `86.8`; Qwen3-8B: AlienServe `70.3` tokens vs vLLM `82.5` and SGLang `82.5`). All throughput metrics are reported in generated output tokens per second on identical prompts and JSON schemas.

Llama-3.1-8B-Instruct BF16 Structured JSON (cold compile overhead `265.4 ms` vs vLLM `1,176.4 ms`, SGLang `132.5 ms`; `261/262` valid under `max_tokens=96`):

- `B=1`: AlienServe `93.1 tok/s` (`6/6` valid, ITL p50 `10.51 ms`, `+1.7%` overhead vs unconstrained) vs vLLM `87.0`, SGLang `83.9` (`+7.0%`)
- `B=4`: AlienServe `335.6 tok/s` (`16/16` valid, ITL p50 `11.42 ms`, `+1.6%` overhead) vs vLLM `334.1`, SGLang `294.7` (`+0.4%`, within the 1% reporting band)
- `B=16`: AlienServe `1,177.1 tok/s` (`48/48` valid, ITL p50 `11.45 ms`, `+12.8%` overhead) vs vLLM `1,218.2`, SGLang `1,112.5` (`-3.4%`, Active WIP)
- `B=32`: AlienServe `2,101.0 tok/s` (`64/64` valid, ITL p50 `12.51 ms`, `+15.5%` overhead) vs vLLM `2,027.8`, SGLang `1,946.9` (`+3.6%`)
- `B=64`: AlienServe `3,178.1 tok/s` (`127/128` valid, ITL p50 `13.06 ms`, `+31.6%` overhead) vs vLLM `3,175.2`, SGLang `3,063.1` (`+0.1%`, within the 1% reporting band)

Qwen3-8B BF16 Structured JSON (cold compile overhead `281.8 ms` vs vLLM `1,168.6 ms`, SGLang `34.8 ms`; `262/262` valid = `100%`, `5/5` wins):

- `B=1`: AlienServe `90.7 tok/s` (`6/6` valid, ITL p50 `10.85 ms`, `+1.0%` overhead vs unconstrained) vs vLLM `81.4`, SGLang `82.2` (`+10.3%`)
- `B=4`: AlienServe `324.0 tok/s` (`16/16` valid, ITL p50 `11.73 ms`, `+2.8%` overhead) vs vLLM `309.0`, SGLang `301.8` (`+4.9%`)
- `B=16`: AlienServe `1,272.0 tok/s` (`48/48` valid, ITL p50 `11.60 ms`, `+5.7%` overhead) vs vLLM `1,089.2`, SGLang `1,039.1` (`+16.8%`)
- `B=32`: AlienServe `2,362.5 tok/s` (`64/64` valid, ITL p50 `12.46 ms`, `+4.6%` overhead) vs vLLM `2,026.3`, SGLang `1,859.3` (`+16.6%`)
- `B=64`: AlienServe `4,140.7 tok/s` (`128/128` valid, ITL p50 `12.92 ms`, `+12.5%` overhead) vs vLLM `3,422.4`, SGLang `3,181.9` (`+21.0%`)

## Pillar 3: Long-Prefix (2K/4K/8K) and Multi-Turn Radix KV (`bench/ml/serve/bench_radix_multiturn.py`)

Llama-3.1-8B-Instruct BF16:

- `P2K_c32`: AlienServe `2,043.0 tok/s` (`97.5%` KV cache hit, TTFT p50 `159.8 ms`, p99 `289.7 ms`) vs vLLM `1,705.6` (TTFT p50 `187.6 ms`), SGLang `1,445.6` (TTFT p50 `670.4 ms`) (`+19.8%`)
- `P4K_c32`: AlienServe `1,783.8 tok/s` (`98.0%` KV cache hit, TTFT p50 `260.4 ms`, p99 `476.0 ms`) vs vLLM `1,333.1` (TTFT p50 `299.3 ms`), SGLang `1,329.6` (TTFT p50 `637.9 ms`) (`+33.8%`)
- `P8K_c16`: AlienServe `825.6 tok/s` (`96.6%` KV cache hit, TTFT p50 `475.8 ms`, p99 `912.7 ms`) vs vLLM `732.2` (TTFT p50 `497.5 ms`), SGLang `662.4` (TTFT p50 `869.7 ms`) (`+12.8%`)
- `MultiTurn_4t_c16`: AlienServe `1,064.4 tok/s` (`94.1%` KV cache hit, TTFT p50 `196.5 ms`, turn2+ p50 `195.0 ms`) vs vLLM `1,065.8` (TTFT p50 `138.2 ms`), SGLang `958.1` (TTFT p50 `238.8 ms`) (`-0.1%` throughput within the 1% reporting band; MultiTurn TTFT p50 vs vLLM `138.2 ms` is Active WIP)

## Pillar 4: In-Graph Lossless Speculative Decoding (`bench/ml/serve/bench_spec_decode.py`)

Llama-3.1-8B-Instruct BF16 (`--spec-ngram-k 5`):

- `code_edit`: AlienServe target `93.8 tok/s` -> spec `K=5` `224.7 tok/s` (`2.40x` speedup, `2/3` exact cold case matches) vs vLLM `151.9`, SGLang `235.6` (`-4.6%` vs SGLang, Active WIP)
- `rag_extract`: AlienServe target `94.7 tok/s` -> spec `K=5` `440.8 tok/s` (`4.65x` speedup, `3/3` exact cold case matches) vs vLLM `413.0`, SGLang `339.0` (`+6.7%`)
- `summary`: AlienServe target `95.5 tok/s` -> spec `K=5` `224.4 tok/s` (`2.35x` speedup, `1/3` exact cold case matches) vs vLLM `132.0`, SGLang `143.0` (`+56.9%`)

Empirical replay proof of cold-greedy BF16 tie-breaks ([`bench/ml/serve/probe_spec_tiebreak.py`](../bench/ml/serve/probe_spec_tiebreak.py)): Across all 9 unique cold greedy benchmark cases, faithful step-by-step replay through production `libalien_serve_cuda.so` reproduces `9/9` live target runs and `9/9` live speculative runs bit-for-bit, verifies `0/1,078` non-argmax verify rows, and confirms every single divergence on the 3 diverging cases (`code_edit[2]`, `summary[1]`, `summary[2]`) is a 1-ULP (`0.125`) BF16 rounding flip between `M=1` GEMV and `M=1+K` cuBLASLt / KV history.

## Verification Suite

- **Gate A ([`bench/ml/serve/gate_a.py`](../bench/ml/serve/gate_a.py), `18/18 PASS`):** Tokenizer broker selftest (`--selftest-broker`, including RF lane isolation, classifier `4/4`, and ownership/timeout/nores cleanup), Llama-3.1 and Qwen3-8B BF16 logit parity vs PyTorch (cosine `>= 0.999831`, tf8 min `>= 0.999798`, `32/32` greedy exact), AWQ exact dequant (`0.000000` max abs error) and cross-path consistency (`M=1..64, 128, 256/257, 384/385, 512/513`), raw `AsStepDesc` C-ABI validation and non-poisoning checks, adversarial FSM DoS (`244 B` nested-array rejected in `0.9 ms`) and `17/17` live valid JSON checks, `64/64` exact greedy speculative match + live non-degenerate stochastic speculative verification (`N=400`, `1,335` verify steps, `1.50x`, `TVD=0.0150`), and Radix KV 5-state conservation under 40-way 2K bursts, 68-way non-HOL cold coalescing, and forced deep-chain eviction.
- **Executable Invariants ([`bench/ml/serve/verify_invariants.py`](../bench/ml/serve/verify_invariants.py), `2/2 PASS`):** 50,000-op randomized Radix KV 5-state conservation (`0` violations) and the point-mass Leviathan/Chen acceptance identity (analytic L1 + Monte Carlo). Its former direct C++ checks of the retired `as_fsm.h` / `as_kernels.cuh` are replaced by the Pure-Alien suites below.
- **GPU-free Pure-Alien suites (`make test-ml-serve`, `make -C ext/ml/serve test-pure`):** M40 ([`tests/ml/llm/m40_serve_cuda_pure_aln_test.aln`](../tests/ml/llm/m40_serve_cuda_pure_aln_test.aln)) verifies all 76 kernels, the nullable-pointer CFG gate over a strict line whitelist, and the full C11 ABI through the real driver shim and the strict mock `libcuda.so.1` ([`tests/ml/llm/alien_serve_mock_libcuda.aln`](../tests/ml/llm/alien_serve_mock_libcuda.aln)); the public-ABI host suite ([`tests/ml/llm/alien_serve_host_test.aln`](../tests/ml/llm/alien_serve_host_test.aln)) runs against `libalien_serve_cuda.so` natively and under Valgrind Memcheck; and the E2E suite ([`tests/ml/llm/alien_serve_e2e_test.aln`](../tests/ml/llm/alien_serve_e2e_test.aln)) builds `make server`, smoke-tests the production binary, then drives the real HTTP / SSE server end to end over the mock driver.

## Deployment Scope and Security Boundaries

- AlienServe is intended for single-GPU trusted-network or reverse-proxy-fronted inference deployments.
- HTTP ingress enforces per-connection body caps (`:max-body-bytes 655360`) and read timeouts (`15 s`), plus a bounded 2-phase tokenizer admission broker (`<= 256` concurrent jobs, `<= 64 MiB` queued bytes, exact top-level `response_format` lane isolation on workers `0..1`, hang-free FIFO abort cleanup). Pre-read aggregate TCP connection limits and TLS termination belong at an edge reverse proxy / load balancer.
- Structured JSON schemas exceeding the bounded DFA/cost envelope (`<= 512` DFA states, `maxLength <= 32`, `<= 128` properties, supported subset of JSON Schema keywords) fail closed with HTTP `400`.
