# Alien ML Mobile Bounded-FTZ Metal Profile Addendum (Design)

- **Status**: approved (v6) on 2026-12-09.
  This addendum extends Section 8.4 and Section 14 of the approved [ML mobile runtime design](alien-ml-mobile-design.md) (approved v38) with an explicit, qualified bounded-FTZ profile (`metal-ftz-v1`).
  The profile targets physical Apple Silicon GPUs whose hardware binary32 ALU flushes subnormal results (and optionally subnormal inputs) to zero even under `MTLMathModeSafe` and `MTLMathFloatingPointFunctionsPrecise`.
- **Exact v38 Section 8.4 overrides (scoped exclusively to `metal-ftz-v1`; `metal-strict-v1` keeps ALL v38 clauses unchanged):**
  1. *"The exact set must match the CPU bit for bit"* -> replaced for `metal-ftz-v1` by the Class 1 (universal 0-ULP) and Class 2 (exact trace-normal 0-ULP + `fl_ftz` subnormal) partition of Sections 5.1 and 5.2.
  2. *"Each `+`, `-` and `*`, which the language rounds correctly, then rounds once"* -> replaced for `metal-ftz-v1` by Section 3's parameterized `fl_ftz` model (correctly rounded once on zero/normal traces; subnormal flushing governed by the pinned hardware 5-tuple).
  3. Offline suite bullet 1 (*"every Metal op with subnormal inputs, intermediates and results ... bit-identical to the CPU's"*) -> replaced for `metal-ftz-v1` by Section 6.1 items 1 to 3 (Class 1 universal subnormal bit-identity + Class 2 exact trace-normal bit-identity + directional `fl_ftz` conformance).
  4. Compact probe wording (*"one randomized case per exact kernel against the CPU"*) -> replaced for `metal-ftz-v1` by Section 6.2's fixed exact trace-normal Class 2 vectors + Class 1 subnormal checks + Class 3 matrix checks (`metal-strict-v1` retains v38's randomized probe).
  5. Final qualification sentence (*"A family that fails the suite, or flushes subnormals, is never qualified, so no Metal bound below has to account for flushing or fusion"*) -> replaced for `metal-ftz-v1` by Section 6.1 physical qualification (contraction control stays mandatory; FTZ/DAZ is parameterized and pinned).
  6. Matrix pre-bias additive term (`+ K * 2^-126`) -> replaced for `metal-ftz-v1` by `+ 3 * K * 2^-126` (Section 5.3, full `(g(K + 4) + g(nb + 4)) * T + 3 * K * 2^-126`).
  7. Biased matrix extra allowance (`+ 2^-149`) -> replaced for `metal-ftz-v1` by `+ 3 * 2^-126` on finite pre- and post-bias outputs (Section 5.3).
  8. *"Where the conformance checks pass they are therefore bit-identical to the CPU on identical inputs, as are the elementwise ops"* -> replaced for `metal-ftz-v1` by Class 1 universal bit-identity and Class 2 trace-normal bit-identity (Sections 5.1 and 5.2).
- **Scope**: defines `metal-ftz-v1`, its complete 5-parameter hardware arithmetic model, required MSL kernel updates, exact three-class kernel contract, public C/Swift profile policy & query API, physical qualification suite, open-time probe, Linux CI parameterized `fl_ftz` oracle, and reporting rules.
- **Not in scope**: changing the CPU bit-exact contract (v38 Section 5), relaxing scalar contraction control, adding half-precision (`f16`) matrix accumulation, or publishing benchmark verdicts (governed by [`alien-ml-mobile-bench-design.md`](alien-ml-mobile-bench-design.md)).

## 1. Ground Truth & Motivation

Wave 4 live qualification on a virtualized Apple Silicon macOS worker (`VirtualMac2,1`, `Apple Paravirtual device`, macOS 27.0 `26A428`, Apple clang 21.0.0, `MTL_DEBUG_LAYER=1`) established the following empirical behavior under Metal 3.x with `MTLMathModeSafe`, `MTLMathFloatingPointFunctionsPrecise`, and `#pragma STDC FP_CONTRACT OFF`:

- **Contraction control works**: `(1 + 2^-13) * (1 - 2^-13) - 1` evaluates to exact `0x00000000` (separate binary32 roundings, zero hidden FMA fusion).
- **Integer-normalized `ampk_f32_div` and `ampk_f32_sqrt` are 0-ULP bit-exact**: `ampk_f32_sqrt` matched IEEE-754 CPU bit for bit across all `4,294,967,296` (`2^32`) binary32 inputs (`54.88 s`), and `ampk_f32_div` matched bit for bit across `200,000` randomized and subnormal-boundary pairs (`0x00000001 / 0x3f2aaaab == 0x00000001`).
- **Normal binary32 scalar arithmetic rounds to nearest-even**: every `+`, `-`, `*` on zero or normal operands producing a normal result matches IEEE-754 CPU bit for bit.
- **Output FTZ observed; input DAZ unmeasured**: `MUL(2^-63, 2^-64)` returns `+0.0f` instead of `2^-127`, and normal inputs whose exact difference is subnormal flush to `+0.0f`. Input-DAZ behavior (`MUL(eta/2, 2^127)`) was not separately measured in the Wave 4 VM run.

**Provenance boundary:** these measurements come from a paravirtualized VM GPU (`VirtualMac2,1`), NOT bare-metal physical Apple Silicon. They motivate this addendum; production `g_builtin_qual_table` entries require passing Section 6.1 on bare-metal physical Apple Silicon (Section 7).

## 2. Two Profiles, Public API, & ABI Transition

All symbols below are implemented and verified across the runtime, FFI, Wasm, and mobile layers.

- **Public active-profile enum ([`ext/ml_mobile/ampk.h`](../../../ext/ml_mobile/ampk.h), exported via [`ext/ml_mobile/module.modulemap`](../../../ext/ml_mobile/module.modulemap) and [`ext/ml_mobile/ampk_android.map`](../../../ext/ml_mobile/ampk_android.map)):**
  - `AMPK_MTL_PROF_NONE = 0`: Metal inactive (CPU or WebAssembly execution, or after CPU fallback).
  - `AMPK_MTL_PROF_STRICT = 1` (`"metal-strict-v1"`): unchanged v38 Section 8.4 contract.
  - `AMPK_MTL_PROF_FTZ_V1 = 2` (`"metal-ftz-v1"`): bounded-FTZ profile defined in Sections 3 to 7.
  - Public query `uint32_t ampk_metal_active_profile(const ampk_model *m)` is defined and exported on ALL targets (Apple, Linux, Android via `ampk_android.map`, and freestanding WebAssembly; returns `AMPK_MTL_PROF_NONE` when `m == NULL`, off Apple, or after CPU fallback). Internal `ampk_metal_open_stats.profile` ([`ext/ml_mobile/ampk_metal.h`](../../../ext/ml_mobile/ampk_metal.h)) mirrors the same value.
- **Public profile policy & ABI transition (`ext/ml_mobile/ampk.h`):**
  - Append `uint32_t metal_profile_policy` at the end of `ampk_open_opts` with distinct enum prefix `AMPK_METAL_POLICY_*`:
    - `AMPK_METAL_POLICY_ANY = 0` (**default** for zero-initialized `ampk_open_opts` and `opts == NULL`): permits either `metal-strict-v1` (preferred when both qualify) or a qualified `metal-ftz-v1` entry when Metal is selected. Callers requiring v38 strict subnormal preservation opt into `AMPK_METAL_POLICY_STRICT_ONLY = 1`.
    - `AMPK_METAL_POLICY_STRICT_ONLY = 1`: accepts ONLY `metal-strict-v1` (falls back to CPU under `PREFERRED`, fails with `AMPK_ERR_UNSUPPORTED` under `REQUIRED` when only `metal-ftz-v1` is qualified).
    - Any value `> AMPK_METAL_POLICY_STRICT_ONLY` MUST fail closed with **`AMPK_ERR_ARG`** across `ampk_open_path`, `ampk_open_fd`, `ampk_open_reader`, `ampk_budget`, and `ampk_wasm_*` on ALL targets.
  - **Explicit ABI revision:** `ext/ml_mobile/ampk.h` is a pre-1.0 ABI. Extending `ampk_open_opts` requires recompiling C/Swift callers AND updating hand-marshaled struct writers, verified by a compile-time `sizeof` / offset check:
    - [`ext/ml_mobile/ampk_wasm_loader.js`](../../../ext/ml_mobile/ampk_wasm_loader.js) `_writeOpts` zero-fill expanded from `48` bytes to `sizeof(ampk_open_opts)`.
    - [`tests/ml_mobile/test_wasm.aln`](../../../tests/ml_mobile/test_wasm.aln), [`tests/ml_mobile/wasm_protocol_test.aln`](../../../tests/ml_mobile/wasm_protocol_test.aln), [`tests/ml_mobile/wasm_protocol_shim.mjs`](../../../tests/ml_mobile/wasm_protocol_shim.mjs), and [`ext/ml_mobile/ampk_ffi.c`](../../../ext/ml_mobile/ampk_ffi.c).
  - **Uniform enforcement:** `ampk_budget()`, Step 4 admission, and test `override_entry` (`ampk_metal_test_set_env_hook`) ALL enforce `metal_profile_policy` identically and reject `entry.profile == AMPK_MTL_PROF_NONE` (`0`) or unknown profile ids fail-closed.
- **Qualification table lookup & exact device binding ([`ext/ml_mobile/ampk_metal_meta.c`](../../../ext/ml_mobile/ampk_metal_meta.c)):**
  - Entries in `g_builtin_qual_table` key on **`(device_model_prefix, os_build, msl_hash, compile_opts_tag)`** (Step 4 reads `sysctl` `hw.model`/`hw.machine` and `kern.osversion` with zero Metal calls) and record `profile`, the 5-tuple hardware `fl_ftz` flags (Section 3), the exact qualified `highest_apple_gpu_family` enum (`MTLGPUFamilyApple*`), and the exact qualified `mtl_device_name` string (e.g., `"Apple M4 Pro"`, or exact qualified model list).
  - **No intersecting prefixes (within OR across profiles):** entries match `hw.model` / `hw.machine` either by exact model string (`strcmp`, e.g., `"Mac16,1"` distinct from `"Mac16,10"`) or by delimiter-terminated family prefix (ending in `','`, e.g., `"Mac16,"` only when all sub-models share the identical GPU and allowance).
    For any fixed `(os_build, msl_hash, compile_opts_tag)`, two entries may match the same host ONLY if they have the **exact same `device_model_prefix`, `highest_apple_gpu_family`, and `mtl_device_name`** (one `STRICT` and one `FTZ_V1`, in which case `STRICT` wins under `AMPK_METAL_POLICY_ANY`).
    No entry's matcher may otherwise overlap another across ANY profile (enforced mechanically by a unit test in `rt_metal_host.aln`, ensuring a broad `STRICT` entry can never shadow a narrower `FTZ_V1` entry for different live hardware).
    A negative test fixture verifies this cross-profile rejection.
  - **Step 9 exact live device binding:** after `MTLCreateSystemDefaultDevice()`, Step 9 verifies BOTH that the live `MTLDevice`'s **highest** supported `MTLGPUFamilyApple*` (probed descending since `supportsFamily:` is cumulative) equals the entry's `highest_apple_gpu_family` AND that `[device.name UTF8String]` matches the entry's qualified `mtl_device_name` (failing closed on any mismatch so different hardware can never inherit an allowance measured on another GPU).
  - Test overrides use the existing `ampk_metal_test_set_env_hook` (`custom_table` / `override_entry`).

## 3. Parameterized 5-Tuple Hardware Arithmetic Model (`fl_ftz`)

Let `eta = 2^-126` (`0x00800000`, smallest positive normal binary32 value) and `u = 2^-24` (binary32 unit roundoff). Under `metal-ftz-v1`, each physical GPU family's scalar binary32 arithmetic is parameterized by a **5-tuple** `(input_daz, tininess_rule, compare_daz, daz_sign, ftz_sign)` pinned on bare metal (Section 6.1):

- **Input DAZ helper `DAZ(x)`:**
  - When `input_daz == false`: `DAZ(x) = x` (`daz_sign = n/a`).
  - When `input_daz == true`: if `0 < |x| < eta`, return `copysign(0.0f, x)` when `daz_sign == signed`, or `+0.0f` when `daz_sign == plus_zero`; otherwise return `x`.
- **Output FTZ helper `FTZ(exact, fl_val)`:**
  - `tininess_rule == before_rounding`: flush when `0 < |exact| < eta`.
  - `tininess_rule == after_rounding_ieee` (IEEE-754 Section 7.5 unbounded-exponent rounding; matches x86-64 SSE `MXCSR.FTZ=1`): flush when `0 < |RN_unbounded_24bit(exact)| < eta`.
  - `tininess_rule == after_rounding_in_format`: flush when `0 < |fl_ieee32(exact)| < eta`.
  - When flushing triggers, return `copysign(0.0f, exact)` if `ftz_sign == signed`, or `+0.0f` if `ftz_sign == plus_zero`.
- **Binary scalar `+`, `-`, `*`:** apply `DAZ` to both operands, compute exact real result `exact = a_tilde op b_tilde` and IEEE-754 RNE result `fl_val = fl(a_tilde op b_tilde)` with zero contraction (`#pragma STDC FP_CONTRACT OFF`, `MTLMathModeSafe`, `MTLMathFloatingPointFunctionsPrecise`). If `exact == 0`, return IEEE-754 RNE zero sign (`+0.0f`, except `-0 + -0`, `-0 - +0`, or opposite-sign product -> `-0.0f`); otherwise apply `FTZ(exact, fl_val)`.
- **Scalar `fma(a, b, c)`:** permitted ONLY inside `ampk_f32_div` and `ampk_f32_sqrt`. Apply `DAZ` to all three operands, compute exact real sum `exact = a_tilde * b_tilde + c_tilde` and single-rounded `fl_val = fl(exact)`; if `exact == 0`, return IEEE-754 RNE zero sign; otherwise apply `FTZ(exact, fl_val)`.
- **Float comparisons & `fmx`:** every float predicate (`<, >, <=, >=, ==, !=`) compares `(DAZ_cmp(a), DAZ_cmp(b))` where `DAZ_cmp` flushes subnormals to zero iff `compare_daz == true` (independently of arithmetic `input_daz`). `fmx(a, b)` evaluates `a > b ? a : (b > a ? b : (a == 0.0f ? 0.0f : a))` under that predicate rule and returns the original selected operand bits (or `+0.0f` when the zero branch fires). Every Class 1 kernel and `ampk_f32_div`/`sqrt` is independent of `compare_daz`.
- **Integer and bitwise ops (`as_type<uint>`, shifts, masks, `uint`/`int` loads and stores):** NEVER flush subnormal bit patterns. `fin(x)`, `f16()`, and `t16()` are pure integer bit operations.
- **Conversions:** `rne(v) = (v + 12582912.0f) - 12582912.0f` maps every `|v| < 0.5f` (including all subnormals) to `0.0f` identically under IEEE-754 and `fl_ftz`. `float(int)` rounds via IEEE-754 RNE identically on CPU and GPU (exact for `|n| <= 2^24`, RNE for larger `Q4_K`/`Q6_K` block dots up to `1.33e8`, unaffected by FTZ).
- **Memory transport invariant:**
  - *Class 1 paths* (`EMBED F32`, `ARGMAX`, unfused `KV_WRITE F16`) transport raw `uint` lanes (`ld32`/`st32`, `threadgroup uint`), completely immune to float load/store behavior.
  - *Class 2 paths* (`ELEM`, `NORM`, `ROPE`, fused `KV_WRITE`, `ATTN`) read/stage through float pointers/threadgroup memory; **bit-preserving float load, store, and threadgroup transport** (no flushing or sign loss on memory/register moves before arithmetic) is a **mandatory qualification invariant** verified in Section 6.1 (any GPU whose float load/store destroys subnormal bits or signs fails qualification).
- **Class 3 intrinsics (`simd_sum`, `simdgroup_multiply_accumulate`):** used strictly in `MATMUL` and `LOGITS`; premises are stated in Section 5.3 and validated on bare metal per physical GPU family (hardware matrix tile FMA does not violate scalar no-contraction).

## 4. Required MSL Kernel Changes (`ext/ml_mobile/ampk_metal_kernels.metal`)

Before any device qualifies for `metal-ftz-v1`, five targeted changes land in [`ext/ml_mobile/ampk_metal_kernels.metal`](../../../ext/ml_mobile/ampk_metal_kernels.metal) (updating `AMPK_METAL_MSL_XXH64`, strictly preserving Section 7.11's `<= 20,000 B` stripped MSL cap):

1. **`ampk_k_argmax` (integer `ord32` + raw `uint` transport):** read logits via `ld32` (`device const I *`), compare using `ord32(I u) = ((u & A3) == 0) ? 0 : ((u & SN) ? -int(u & A3) : int(u))` at **both** the per-lane scan and the cross-lane threadgroup merge, stage winning raw bits in `TG I sv[256]`, and store raw `uint` bits to `argmax_val`.
2. **`q32` (`A8_32` and unfused `Q8_0` `KV_WRITE`):** compute `amax` via unsigned-integer bit max `um = max(um, U(x[j]) & A3)` (matching `qrow`).
3. **`ampk_k_embed` (`F32` raw transport):** copy `F32` rows via `ld32`/`st32` (`uint` lanes).
4. **`ampk_k_kv_write` (`F16` raw transport in BOTH unfused AND fused-ROPE modes):** stage and read unfused K and V AND fused-ROPE V through raw `uint` lanes (`ld32` / `TG I`) directly into pure-integer `t16_u32(I u)`, so V never passes through a float load before narrowing even in fused-ROPE mode (`0x80000001 -> 0x8000` guaranteed across both modes).
5. **`ampk_k_probe_math` (buffer-loaded hardware parameter & raw float-transport probe mode):** add a comparison/parameter mode loading ALL probe operands from the device input buffer (NEVER compile-time literals that the MSL compiler could fold).
   It pins `input_daz`, `W1`, `W2`, `compare_daz`, `daz_sign`, `ftz_sign` (for both `MUL` and `SUB`) and `eta` normal preservation, and adds a **pure no-arithmetic float round-trip** (`device const float * -> threadgroup float -> device float *`, read back via `uint`) verifying bit-preserving float load/store/threadgroup transport.

## 5. Three-Class Kernel Contract Under `metal-ftz-v1`

### 5.1 Class 1: Universal 0-ULP Bit-Identical to CPU on ALL Finite Inputs (Subnormals Included)

Independent of the 5-tuple `(input_daz, tininess_rule, compare_daz, daz_sign, ftz_sign)` and float transport:

- **`ampk_f32_div` and `ampk_f32_sqrt` (complete range, lattice, and rounding proof):**
  - `nrm()` unpacks any normal or subnormal input via pure integer bit shifts into `ma in [1, 4)`, `mb in [1, 2)` (for `div`) and `m in [1, 4)` (for `sqrt`).
  - *Division (`ampk_f32_div`):* seed `y_0 = F(0x7EF127EAu - U(mb))` spans exact bit patterns `[0x3EF127EB, 0x3F7127EA]` (strictly inside `[0.471007, 0.942016]`, `max|1 - mb * y_0| < 0.058`).
    - Every Newton residual `1.0f - mb * y_k` lies on the `>= 2^-48` lattice (`0` or `>= 2^-48 >> eta`), and all 3 iterates stay in `[0.4983, 1.0000]`. Pre-clamp `q` stays in `[0.99, 2.01]` with residuals on the `>= 2^-47` lattice.
    - After clamping `q in [1, 2)`, every exact remainder `r = fma(-q, mb, ma)` and `rn = fma(-qn, mb, ma)` lies on the `2^-46` lattice (`0` or `>= 2^-46 >> eta`), so the **signs** of `r` and `rn` during the `while` refinement loops are strictly exact (`0` or `>= 2^-46`, completely immune to DAZ/FTZ/`compare_daz`).
    - Once the loops terminate at the floor quotient, `0 <= r < mb * 2^-23 < 2^-22`, so `r` has at most 24 significant bits and is therefore **strictly exact in binary32**.
      Since `hr = mb * 2^-24 in [2^-24, 2^-23) >> eta`, the midpoint (`r > hr`, `r == hr`) and subnormal sticky-bit (`r != 0.0f`) decisions are strictly exact.
    - Final normal RNE rounding with exponent carry (`m == 2^24 -> eq += 1`), overflow to Inf (`eq > 127`), and subnormal quotient rounding (`eq < -126`, `sh = -126 - eq in [1..24]`, exact sticky bit `r != 0.0f`, RNE carry into `eq = -126`) run purely in integer arithmetic.
    - Signed zeros, Infs, and canonical qNaN (`0x7FC00000`) match CPU bit for bit.
  - *Square root (`ampk_f32_sqrt`):* `m in [1, 4)`, `mh = 0.5f * m in [0.5, 2.0)`, and seed `y_0 = F(0x5F375A86u - (um >> 1))` spans exact bit patterns `[0x3EF75A87, 0x3F775A86]` (strictly inside `[0.483112, 0.966226]`).
    - Rounded `y_0^2` produces first-iteration exact FMA residuals on the `2^-49` lattice (`0` or `>= 2^-49 >> eta`).
    - Both Newton iterates stay strictly inside `[0.4991, 1.0001]` (with worst-case iterate `0x3EFF9120 = 0.49915409`) with residuals `>= 2^-49 >> eta`, and pre-clamp `s` stays in `[0.99, 2.01]`.
    - After clamping `s in [1, 2)`, every neighbor test `fma(-s, F(us +- 1), m)` lies on the `2^-46` lattice (`0` or `>= 2^-46 >> eta`) whose sign strictly determines exact RNE rounding (no binary32 `m` equals `(s + 0.5 ulp)^2`).
    - Canonical qNaN (`0x7FC00000`), `-0.0f`, `+0.0f`, and `+Inf` match `ampk_math.h` bit for bit.
- **`EMBED`:** `F32` uses raw `uint` copy (Section 4 item 3); `F16`/`Q4_0`/`Q8_0`/`Q4_K`/`Q6_K` have `f16` scales (`>= 2^-24 >> eta`) and integer quants -> zero subnormals possible.
- **`QUANT_A8` (`A8_32` and `A8_256`):** unsigned-int `amax` (Section 4 item 2) and exact v38 Section 5.4 divisor `id = D(127.0f, amax)` (`|x * id| < 2^-101` for `A8_32`, `< 2^-39` for `A8_256`; `A8_256` traps strictly on `amax > 2^64`). Even if float loads flushed subnormals, `amax` could change only on an all-subnormal block, which emits the identical all-zero block (`h == 0` for `A8_32`, `amax < 2^-80` for `A8_256`) on both CPU and GPU.
- **Unfused `KV_WRITE` (`F16` and `Q8_0`):** unfused `F16` uses raw `uint` transport into pure-integer `t16_u32` (Section 4 item 4); unfused `Q8_0` uses `A8_32` with integer `amax` (same all-subnormal zero-block invariance).
- **Greedy `ARGMAX`:** raw `uint` loads + `ord32` in both lane scan and merge (Section 4 item 1).

### 5.2 Class 2: Exact Trace-Normal Bit-Identity & Deterministic `fl_ftz` Ops

Applies to: `ADD`, `MUL`, `POS_EMBED`, `ROPE`, `KV_WRITE` with `AMPK_OPF_FUSED_ROPE`, `SILU`, `SWIGLU` (plain & fused `A8`), `GELU` (variants 0, 1, 2), `RMSNORM` / `LAYERNORM` / `HEAD_RMSNORM` (plain & fused `A8`), and causal `ATTN` (`F16` and `Q8_0`).

- **Exact Pre-Rounding Trace-Normal Definition:** an execution of a Class 2 op on finite inputs is **trace-normal** iff:
  1. every input operand is exact zero or normal (`x == 0.0f` or `|x| >= eta`), AND
  2. every scalar arithmetic operation along the CPU reference execution trace has an **exact pre-rounding mathematical real result** satisfying **either `exact == 0` (mathematically exact zero) OR `|exact| >= eta`**.
- **Trace-Normal Bit-Identity Theorem:** on EVERY trace-normal execution, neither `DAZ` nor `FTZ` (under ANY of the 5-tuple settings) can fire at any step. Because `metal-ftz-v1` executes the exact CPU operation order, it produces **100% BIT-IDENTICAL (0 ULP)** results to CPU (including fused `ROPE + KV_WRITE`, fused `NORM -> A8`, and fused `SWIGLU -> A8`).
- **Subnormal-Entering Traces (Honest Scope):** when any input or exact pre-rounding intermediate enters `0 < |exact| < eta`, `metal-ftz-v1` executes `fl_ftz(params)` deterministically under bit-preserving float transport (Section 3).
  **No universal per-element `c * eta` bound** against gradual-underflow CPU is claimed on subnormal-entering traces.
  End-to-end model fidelity is evidenced by directional `fl_ftz(params)` conformance (Section 6.1) AND the fixed-suite model quality gate (`>= 99%` top-1 agreement vs CPU + [`alien-ml-mobile-bench-design.md`](alien-ml-mobile-bench-design.md)).

### 5.3 Class 3: Bounded Matrix Kernels (`MATMUL` and `LOGITS`)

Stated strictly on **identical serialized `A8_32` / `A8_256` activation blocks**, validated `K <= 2^20`, and **finite pre-bias and post-bias outputs** (any pre- or post-bias overflow routes through Section 5.4):

- **Premises validated on bare metal per GPU family:** `simd_sum` (tree depth `<= 5`) rounds each binary32 addition once with at most `eta` flush per addition; `simdgroup_multiply_accumulate` rounds each `f32` multiply-add at most twice, keeps normal results, and incurs at most `eta` flush per multiply and per accumulate (`<= 2 * K` local flushes).
- **Pre-bias bound (decode and prefill):**
  - Decode (`Q4_0`, `Q8_0`, `Q4_K`, `Q6_K`): `|y_gpu - y_cpu| <= (g(K + 4) + g(nb + 4)) * T + 2 * nb * (1 + g(nb + 4)) * eta`.
  - Prefill (`simdgroup_float8x8`): `|y_gpu - y_cpu| <= (g(K + 4) + g(nb + 4)) * T + 2 * K * (1 + g(K + 4)) * eta`.
  - **Unified pre-bias bound:** **`|y_gpu - y_cpu| <= (g(K + 4) + g(nb + 4)) * T + 3 * K * eta`** (for `K <= 2^20`).
- **Biased bound (finite pre- and post-bias `y_gpu`, `y_cpu`):** adding `bias` adds at most **`u * (|y_gpu| + |y_cpu|) + 3 * eta`** to the pre-bias bound (where `y_gpu` and `y_cpu` denote the finite post-bias values).

### 5.4 Error-Code, Non-Finite, and Mixed-Fault Semantics

- **Identical-input checkpoint parity:** given identical bit patterns arriving at any `fin()`, `A8_32` scale overflow (`t16(D(amax, 127.0f)) == 0x7C00`), `A8_256` range check (`amax > 2^64`), or `F16` KV overflow (`>= 65520`), `metal-ftz-v1` returns the identical `AMPK_ERR_NONFINITE` / `AMPK_ERR_RANGE` code.
- **Multi-op threshold honesty:** on multi-op chains or inputs near a trap threshold (`2^64`, `65520`, `FLT_MAX`), CPU and `metal-ftz-v1` may disagree on `AMPK_OK` vs `AMPK_ERR_RANGE` / `AMPK_ERR_NONFINITE` (matching Class 3 bounded `MATMUL` behavior in `metal-strict-v1`).
- **Mixed-fault precedence:** concurrent faults within one command buffer race on Region 0's atomic weak-CAS (`fail()`); the first winning CAS publishes a valid non-zero error code and all subsequent dispatches abort cleanly without mutating downstream buffers or KV cache.

## 6. Qualification Suite, Open-Time Probe, and Linux CI Emulation

### 6.1 Bare-Metal Physical Qualification Suite (`metal-ftz-v1`)

Before ANY physical `(device_model_prefix, os_build, msl_hash, compile_opts_tag)` entry is added to `g_builtin_qual_table` with `profile = AMPK_MTL_PROF_FTZ_V1`, ALL of the following MUST pass on bare-metal physical Apple Silicon hardware under `MTL_DEBUG_LAYER=1` (`0` Metal API Validation errors), with ALL probe operands loaded from device memory (never compile-time literals):

1. **Complete 5-parameter hardware pin (`ampk_k_probe_math`) & fail-closed acceptance:**
   - Contraction detector: `(1 + 2^-13) * (1 - 2^-13) - 1 == 0x00000000`.
   - Normal-boundary `eta = 2^-126` preservation: `MUL(2^-63, 2^-63) == 0x00800000`, `ADD(eta, 0.0f) == 0x00800000`, `SUB(2*eta, eta) == 0x00800000`.
   - **Output-FTZ confirmation & `ftz_sign` pin (both `MUL` and `SUB` must agree):** `MUL(-2^-63, 2^-64)` and `SUB(0x00800000, 0x00800001)` (`exact = -2^-149`) MUST BOTH equal `0x80000000` (`signed`) or BOTH equal `0x00000000` (`plus_zero`); any other outcome (non-FTZ or `MUL`/`SUB` mismatch) fails `FTZ_V1` qualification.
   - **Two-witness `tininess_rule` pin:** `W1 = MUL(0x3F7FFFFF, 0x00800000)` and `W2 = MUL(0x20000001, 0x1FFFFFFE)` -> `(0, 0)` = `before_rounding`, `(0, eta)` = `after_rounding_ieee`, `(eta, eta)` = `after_rounding_in_format`; `(eta, 0)` or any other outcome fails closed.
   - **Arithmetic `input_daz` pin (both `MUL` and `ADD` must agree):** `MUL(0x00400000, 0x7F000000)` and `ADD(0x00800000, 0x00000001)` -> `(0x00000000, 0x00800000)` pins `input_daz = true`, `(0x3F800000, 0x00800001)` pins `input_daz = false`; mixed or other outcomes fail closed.
   - **`daz_sign` pin (ONLY when `input_daz == true`; `n/a` when `input_daz == false`):** `ADD(-2^-149, -0.0f)` -> `0x80000000` = `signed`, `0x00000000` = `plus_zero`; any other outcome fails closed.
   - **`compare_daz` pin:** buffer-loaded `(1e-40f < 2e-40f)` and `(-1e-40f < 0.0f)` -> `(0, 0)` = `true`, `(1, 1)` = `false`; mixed or other outcomes fail closed.
   - **Mandatory bit-preserving float transport verification:**
     - Run the Section 4 item 5 pure no-arithmetic `device const float * -> threadgroup float -> device float *` round-trip probe on `[0x00000001, 0x80000001, 0x00400000, 0x807FFFFF, 0x80000000, 0x00000000]` read back as `uint` and require exact bit-for-bit equality (catches any load/store/threadgroup flush BEFORE arithmetic).
     - Run production `ELEM` `MUL(0x80000001, 0x7E800000)` (`-2^-149 * 2^126 = -2^-23`, normal) and require exact bit-for-bit match against `fl_ftz(params)` (`0xB4000000` when `input_daz == false`, `0x80000000` when `input_daz == true && daz_sign == signed`, `0x00000000` when `input_daz == true && daz_sign == plus_zero`).
     - Run production `HEAD_RMSNORM` with subnormal input `x = [0x00400000, 0, ...]` (`2^-127`, `eps = 2^-40`, `w = 1`, where `D(x[j], rm)` passes the loaded float directly into integer-normalized `ampk_f32_div`) and require exact match with `fl_ftz(params)` (`0x0A000000`, catching any hidden float-load flush on production kernels).
     - Run production **fused-ROPE `F16` `KV_WRITE`** with negative-subnormal V (`0x80000001`) and normal trace-normal K and verify V stores `0x8000` verbatim.
     - Probe `simd_sum` / `simdgroup_multiply_accumulate` flush behavior.
2. **Class 1 universal 0-ULP bit-exactness (subnormals included):**
   - `ampk_f32_div` hard cases (`0x00000001 / 0x3f2aaaab == 0x00000001` + `>= 200,000` pairs) and exhaustive `2^32` `ampk_f32_sqrt`.
   - `EMBED` (`F32` raw positive/negative subnormals and `+-0.0f`, plus `F16`/`Q4_0`/`Q8_0`/`Q4_K`/`Q6_K`) and `QUANT_A8` (`A8_32` & `A8_256`).
   - Unfused `KV_WRITE` (`F16` midpoint, signed zero, AND negative subnormal K & V; `Q8_0`).
   - `ARGMAX` (same-lane & cross-lane subnormals `[1e-40, 2e-40]`, `[-1e-40, +0.0f]`, `[-0.0f, +0.0f]`).
3. **Class 2 exact trace-normal 0-ULP + directional `fl_ftz` conformance:**
   - Randomized inputs verified trace-normal by the **exact pre-rounding binary64 oracle** (Section 5.2) MUST match CPU 0 ULP across ALL Class 2 ops (including fused `ROPE + KV_WRITE`, fused `NORM -> A8`, fused `SWIGLU -> A8`, and multi-tile `F16`/`Q8_0` `ATTN`).
   - Directional witnesses MUST match `fl_ftz(params)` bit for bit: `W1`, `W2`, `MUL(-2^-70, 2^-90)`, `MUL(2^-63, 2^-64)`, `ELEM` `MUL(2^-140, 2^100)` & `MUL(0x80000001, 0x7E800000)`, `HEAD_RMSNORM` subnormal input `2^-127`, `SWIGLU(-90, 2^100)`, `GELU2(-52)`, `RMSNORM`/`LAYERNORM` tie-chains, and `ATTN` normal `p * v` underflow.
4. **Class 3 full matrix bounds:** decode and `simdgroup_float8x8` prefill across `Q4_0`, `Q8_0`, `Q4_K`, `Q6_K` (Layouts `0..3`), including v38's cancellation case (`2^24, 1, -2^24, 1`), `Q4_K` scale-min subnormal difference, biased midpoint, and subnormal-bias cases on identical serialized `A8` blocks, satisfying Section 5.3's full bound.
5. **Fault injection, memory contract, & model parity:** multi-SIMD-group fault injection leaving dependent consumers untouched, real `mmap` read-only no-copy spans, `maxBufferLength` rejection, Section 7.4 Apple cold charged-memory gate (first-submission footprint included), and `>= 99%` teacher-forced top-1 agreement vs CPU on pinned text models (plus [`alien-ml-mobile-bench-design.md`](alien-ml-mobile-bench-design.md) before publishing comparisons).

### 6.2 Open-Time Compact Probe (`ext/ml_mobile/ampk_metal.m`)

Every Metal open runs the profile-specific compact probe across all 12 compiled pipelines (zero caching, all operands buffer-loaded):

- **`ampk_k_probe_math` (1 pipeline):** contraction detector (`== 0x00000000`), `ampk_f32_div`/`sqrt` hard cases, `eta = 2^-126` preservation, pure no-arithmetic `float -> threadgroup float -> float` subnormal round-trip, and full directional profile verification:
  - `STRICT` requires `MUL(2^-63, 2^-64) == 2^-127` and `MUL(eta/2, 2^127) == 1.0f` and retains v38's randomized exact-kernel probe.
  - `FTZ_V1` verifies `input_daz`, `W1`, `W2`, `compare_daz`, `daz_sign` [when `input_daz == true`], and `ftz_sign` [on both `MUL` and `SUB`] all match the qualification entry's recorded 5-tuple flags.
- **Class 1 paths (4 pipelines: `EMBED`, `QUANT_A8`, unfused `KV_WRITE`, `ARGMAX`):** 0-ULP checks including subnormals (`EMBED F32` subnormals, unfused `KV_WRITE F16` negative subnormal K & V, `ARGMAX` same-lane & cross-lane subnormal ordering).
- **Class 2 paths (5 pipelines + fused `ROPE + KV_WRITE` mode: `NORM`, `HEAD_RMSNORM`, `ELEM`, `ROPE`, `ATTN` `F16`/`Q8_0` multi-tile, fused `KV_WRITE`):** 0-ULP checks on fixed vectors verified trace-normal by the exact pre-rounding oracle + production `ELEM` `MUL(0x80000001, 0x7E800000)` and `HEAD_RMSNORM` `2^-127` checks matching `fl_ftz(params)` bit for bit + fused `F16` `KV_WRITE` negative-subnormal V readback (`0x80000001 -> 0x8000`).
- **Class 3 paths (2 pipelines: `MATMUL_DECODE`, `MATMUL_PREFILL`):** compact decode (`Q4_0`) and `simdgroup_float8x8` prefill check against Section 5.3's full bound.

Any failure closes Metal state and falls back to CPU (`PREFERRED`) or returns `AMPK_ERR_UNSUPPORTED` (`REQUIRED`), preserving v38 Section 7.3 step 9 ledger rules.

### 6.3 Linux CI Parameterized `fl_ftz` Emulation (`tests/ml_mobile/msl_ftz_emu.cpp`, `tests/ml_mobile/msl_mxcsr_smoke.cpp`)

1. **Primary CI oracle:** explicit software `fl_ftz(input_daz, tininess_rule, compare_daz, daz_sign, ftz_sign)` covering BOTH `input_daz` values, ALL three `tininess_rule` values, both `compare_daz`, and both `daz_sign`/`ftz_sign`.
   It exports raw `uint32_t` bits to a strict IEEE-754 (`MXCSR = 0x1F80`) host oracle with exact binary64 pre-rounding trace-normal checking (including `ELEM` `MUL(2^-140, 2^100)`, `MUL(0x80000001, 0x7E800000)`, `HEAD_RMSNORM` `2^-127`, and no-arithmetic float round-trip).
2. **Secondary hardware-MXCSR smoke test:** runs worker threads and `div`/`sqrt` sweeps inside a dedicated `-frounding-math` / `-fno-lto` TU wrapper testing BOTH modes below, using `-mfma` when supported and exporting raw `uint32_t` bits back to the strict verifier.
   Bare-metal Apple Silicon qualification remains mandatory for `g_builtin_qual_table`.
   - `MXCSR = 0x9FC0` (`input_daz = true`, `after_rounding_ieee`, `compare_daz = true`, `signed`, `signed`).
   - `MXCSR = 0x9F80` (`input_daz = false`, `after_rounding_ieee`, `compare_daz = false`, `n/a`, `signed`).

## 7. Reporting & Transparency

- Every Metal benchmark row in `bench/ml_mobile/results_*.json` records `"metal_profile": "metal-strict-v1" | "metal-ftz-v1"` (`null` for CPU/WebAssembly; schema in [`alien-ml-mobile-bench-design.md`](alien-ml-mobile-bench-design.md) Section 4).
- Every Metal performance headline explicitly states `Metal (metal-ftz-v1)` or `Metal (metal-strict-v1)` and pairs with [`alien-ml-mobile-bench-design.md`](alien-ml-mobile-bench-design.md).
- Production `g_builtin_qual_table` entries are strictly reserved for bare-metal physical Apple Silicon devices verified via Section 6.1; virtualized VM GPUs (`Apple Paravirtual device`) remain test-hook-only (`ampk_metal_test_set_env_hook`).
