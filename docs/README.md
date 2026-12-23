<p><img src="assets/alien-logo.svg" alt="Alien logo" width="44"></p>

# Alien Documentation

Start with the [README](../README.md) for highlights, runnable examples, quickstart commands, and headline benchmarks. Every file at the top level of `docs/` is a **canonical, current-state** guide in lowercase kebab-case (`README.md`, `CHANGELOG.md`, and subfolder index `README.md` files stay uppercase by convention; generated examples under `docs/rendered/` preserve source filenames). Historical design specs, versioned (`v2`/`v3`/`v4`) amendments, wave/phase plans, and addenda live under [`docs/designs/`](designs/README.md).

## Getting Started & Language

- **[Language Intro](language-intro.md)**: Highlights, execution and checking continuum, AIR compiler pipeline across 12 canonical targets, runnable walkthroughs, and quickstart.
- **[Beginner Tutorial](tutorial.md)**: Hands-on 7-lesson Expense Ledger walkthrough in [`examples/tutorial/`](../examples/tutorial/) with live rendered Python, TypeScript, Rust, Go, JS, Erlang, C++, Swift, and Kotlin views.
- **[Language Guide](language-guide.md)**: Syntax, reader rules, gradual and strict static typing (`--strict-types`), ADTs/structs/exhaustive `match`, 3-layer error handling, affine uniqueness (`!T`), scoped arenas, modules, hygienic macros, and coding best practices.
- **[API & Builtins Reference](api-reference.md)**: Builtins, embedded stdlib helpers, persistent collections (`HAMT`, `pvec`, `slice`), packed SIMD vectors, byte scanners, SHA-256/HMAC, fixnums, concurrency primitives, standard macros, `Option`/`Result` libraries, and the opt-in [`lib/`](../lib/README.md) tier.
- **[CLI & Tooling Reference](cli-and-tooling.md)**: Execution and checking continuum, `alien` CLI flags, warm compile daemon (`--fast`), incremental `.xao` builds (`alien-link`), code-review rendering (`--render`, [rendered samples](rendered/README.md): [`alien-h`](rendered/alien-h/), [`py`](rendered/py/), [`js`](rendered/js/), [`ts`](rendered/ts/), [`rust`](rendered/rust/), [`go`](rendered/go/), [`erlang`](rendered/erlang/), [`cpp`](rendered/cpp/), [`swift`](rendered/swift/), [`kotlin`](rendered/kotlin/)), formatting (`alien-fmt`), scripting (`alien-run`, [`lib/SCRIPTING.md`](../lib/SCRIPTING.md)), LSP/flamegraph/property-testing tools, and all standalone native tools.
- **[Concurrency Guide](concurrency-guide.md)**: Pure deterministic fork-join (`par-let`, `pmap`, `pmap-vec`, `pfold`, `future`), OS-thread actors, and opt-in ACR M:N preemptive green actors.
- **[App Builder Guide](app-builder.md)**: Practical starting point for building real multi-platform apps across Web, AlienTouch (iOS/Android/Web PWA), Native Desktop, and AlienOS with Universal AlienMVC and AlienDB.

## Compiler, Backends & Performance

- **[Why Alien Is Fast](why-alien-is-fast.md)**: Architecture, zero-dependency AIR/MIR compiler and direct backends, ACR green actors, zero-GC stdlib and SIMD crypto, all 9 vertical pillars, and honest ceilings.
- **[Benchmarks & Performance](benchmarks.md)**: Reproducible benchmark suites across Core 7-language, AWFY, ACR concurrency, stdlib, ML/GPU, AlienDB, AlienWeb, AlienMVC, AlienDW, AlienOS, AlienBrowser, AlienTouch, Audio DSP, and Cryptography.
- **[Compiler & Runtime Internals](internals.md)**: 261-module compiler layout, Stage-0 -> Stage-2 == Stage-3 deterministic self-hosting, typechecker, AIR pipeline, native ELF64/Mach-O/COFF/Wasm32 emitters, `-O1`/`-O2` optimization passes, adaptive 2-generation GC, and nestable `xa-try`.
- **[AIR Reference](air.md)**: The Alien Intermediate Representation (AIR-H and AIR-L), SSA invariants, optimization passes, and lowering contracts.
- **[ACR Runtime Reference](acr.md)**: M:N green-actor runtime internals, zero-syscall context switching (`FSGSBASE` / `x28`), work-stealing, `epoll`/`kqueue` reactors, AIR-L preemption, and `ALIEN_ACR_*` knobs.
- **[Typed Alien-S](alien-s.md)**: No-GC typed systems subset (`i64`, borrowed `(slice u8)`, checked `at`/`put!`) for freestanding runtime, OS, and hardware leaves.
- **[Multi-Target & C-ABI Embedding](multi-target.md)**: Fifteen canonical targets (12 hosted including `x86-64-alienos` and `aarch64-alienos`, plus 3 freestanding), FFI v2, C headers, Apple XCFramework, and Android AAR builds.
- **[Debug Info (`alien -g`)](debug-info.md)**: DWARF 4 line tables, `.debug_frame` CFI unwind tables, `.debug_loc` parameters, and `.symtab` symbols across Linux, macOS, and Windows.
- **[Rational Non-Pareto Tradeoff Framework](tradeoff-framework.md)**: Budget governance, Pareto scoring, compiler code-size re-baselining policy, and Debt-Bank rules.

## Verification, Cryptography & Security

- **[Verification & Security](verification-and-security.md)**: Contracts and refinements, mechanized Lean 4.36.0 extraction (`--lean`/`--verify`), certifying verifier (`--verify-native`), proof-carrying E-graph optimizer, capability/effect soundness, W^X and `seccomp-bpf` sandboxes, and complete Lean 4 theorem inventory.
- **[Translation Validation (`--verify-compile`)](translation-validation.md)**: Per-compile Lean 4.36.0 translation validation (`build/alien-tv`), CLI flags, certificate bundles, and guarantee boundaries.
- **[Dual-Body Verified Hardware Leaves](verified-hardware-leaves.md)**: Unified dual-body convention pairing pure reference bodies with fast SIMD/hardware leaves under `DualBodyLeafContract.lean` and `make verify-hw-leaves`.
- **[Cryptography](cryptography.md)**: Pure zero-dependency cryptography stack (`crypto`, `crypto_safe`, `crypto_stream`, `crypto_field25519`, `noise`, `noise_pq`, `asn1`, `webauth`, `acr_tls`, `acr_quic`), constant-time checks, and explicit security disclaimers.
- **[Security & Cryptography Showcase](security-showcase.md)**: Reproducible overview of linear `!AeadStream` nonce safety, `--ct-check` / `--ct-leaf`, zero-drift Lean extraction, hostile-input fuzzing, and post-quantum defaults.
- **[Verified Privacy (`privacy`)](privacy.md)**: Compile-time privacy policy enforcement, data-flow confinement, and `mvc.privacy` integration.

## Web, Services, Browser & Games

- **[AlienWeb (`web`)](web.md)** ([Internals](web-internals.md)): Native HTTP/1.1, TLS 1.3 + HTTP/2, `ALNR` v1 binary RPC, `SafeHtml`, WebSockets/SSE, `wasm32-web` browser RPC, live CDC, and Lean 4 safety models.
- **[AlienMVC (`mvc`)](mvc.md)** ([Internals](mvc-internals.md)): Universal compile-time MVC across Web, AlienTouch, Native Desktop, and AlienOS (`defschema`, `defmodel`, `defview`, `deflive`, `defcontroller`, `defroutes`, `defapp`, `defadmin`, `defauth`).
- **[OpenTelemetry (`--otel` & `lib/otel/`)](otel.md)**: Zero-cost compile-time tracing (`!trace`, `0 B` disabled), pure W3C Trace Context/Baggage, OTLP v1.3.2 HTTP/gRPC/Unix exporters, and pillar adapters.
- **[AlienBrowser](browser.md)**: Pure-Alien HTML5/CSS/layout/paint browser engine spanning AlienOS, native desktop, AlienTouch, and `wasm32-web`.
- **[AlienGames](games.md)**: Deterministic game engine, physics, audio, and cross-platform native + Wasm32 demos.

## Databases & Data Warehousing

- **[AlienDB (`db`)](db.md)** ([Internals](db-internals.md)): Pure AlienQL embedded and distributed database with MVCC, WAL, 4 KiB pager, `jsonb_gin`, vector/FTS/graph, `ALNR` RPC, CDC, Zero-ETL HTAP into AlienDW, and 5-target `--lib` embedding.
- **[AlienDB Mobile (`db_mobile`)](db-mobile.md)**: On-device crash-safe storage, zero-copy `mmap` row and HNSW vector segments, opt-in `ADME v1` encryption, and iOS/Android/Wasm32 SDKs.
- **[AlienDW (`dw`)](dw.md)** ([Internals](dw-internals.md)): Columnar lakehouse and vectorized AQL analytics engine with `ALNDW1` compression, direct Parquet/Iceberg pushdown, GPU OLAP kernels, and 4-oracle DuckDB differential fuzzing.

## Machine Learning & GPU

- **[Alien-ML (`ml`)](ml.md)** ([Internals](ml-internals.md)): Tensors, reverse-mode autodiff, kernel fusion, `.safetensors` checkpoints, direct `.aln -> PTX` GPU kernels, quantized CPU/mobile inference, and distributed DDP/ZeRO/FSDP/TP training.
- **[AlienServe (`ext/ml/serve`)](ml-serve.md)**: Single-binary continuous-batching LLM inference server with ACR HTTP/SSE, Radix prefix caching, Paged FlashAttention, and dual-arch A100/H100 kernels.
- **[AlienVLM (`ext/ml/vlm`)](ml-vlm.md)**: Pure-Alien + direct GPU Vision-Language multimodal inference engine (`Qwen2.5-VL`, `SigLIP`).
- **[AlienDiffusion (`ext/ml/diffusion`)](ml-diffusion.md)**: Native Diffusion Transformer (`FLUX.1-lite-8B`, `DiT-XL-2`) engine with Pure-Alien tokenizers and whole-trajectory CUDA Graphs.
- **[AlienEmbed (`ext/ml/embed`)](ml-embed.md)**: Zero-KV embedding and multimodal server (`Qwen3-Embedding`, `SigLIP2`, `Qwen3-VL`).
- **[AlienAudio-GPU (`ext/ml/audio_gpu`)](ml-audio-gpu.md)**: 100% Pure-Alien (`.aln -> PTX`) dual-arch Ampere and Hopper Whisper-large-v3 ASR engine.
- **[Recommendation Systems (`ml` RecSys)](ml-recsys.md)**: DLRM-V2, DCN-V2, MMoE/PLE, Flash-HSTU, GPU GBDT, and decomposed ACR serving.
- **[AlienFSM](ml-fsm.md)**: Zero-stall verified constrained decoding and speculative draft-tree verification.

## AlienOS & Systems

- **[AlienOS App API & SDK (`os`)](os.md)** ([Internals](os-internals.md)): Three-layer capability OS SDK spanning microkernels, mobile, and desktop with zero ambient authority.
- **[AlienOS Networking (`os.net_*`)](os-networking.md)**: Capability-enforced `AOSN1` v6-v7 networking, loopback provenance, pure IPv4/IPv6/TCP/TLS 1.3/QUIC/HTTP/2-3/DoH/DoT, HW-HAL link backend, browser `T3-Wasm` bridge, and `/dev/kvm` VirtIO-Net guests.
- **[AlienKey Credential Vault (`os.vault_*`)](os-vault.md)**: Capability-isolated credential vault, blind agent authorization, hardware `UV = 1` unlock, `AOSVLT2` containers, and post-quantum hybrid `AOSVLTSYNC2` multi-device sync.
- **[AlienOS Desktop Shell](os-desktop.md)**: Zero-import Wasm32 desktop kernel, compiled app Workers, TCB Launcher/Consent/SAK overlays, and live demo.
- **[AlienOS Wireless Networking](os-wireless.md)**: Capability-isolated Wi-Fi, BLE, and cellular control plane and driver contracts.
- **[AlienOS KVM Boot Guide](os-boot.md)**: Bare-metal x86-64 `/dev/kvm` boot, W^X paging, and minimal guest setup.
- **[AlienOS Formal Verification](os-formal.md)**: Init-only Lean 4.36.0 microkernel proofs in [`bench/verify/os/`](../bench/verify/os/) (215 public / 389 total theorems covering 38/38 headline invariants, `0 sorry`, 100% `#print axioms` audited).

## Mobile, UI & Media

- **[AlienTouch (`touch`)](touch.md)** ([Internals](touch-internals.md)): Cross-platform native mobile UI framework for iOS, Android, and Web PWA.
- **[AlienTouch Kit (`touch_kit`)](touch-kit.md)**: Opt-in native navigation, sheets, forms, charts, theming, and device service kit.
- **[AlienTouch Quickstart](touch-quickstart.md)** & **[AlienTouch FAQ](touch-faq.md)**: Fast path to building and shipping iOS/Android/Web apps.
- **[Mobile Media (`media`)](media.md)**: Pure-Alien PNG, WebP, 48 MP JPEG, GIF, BMP, EXIF, and 1080p camera pipeline codecs.
- **[Audio DSP (`audio_rt`)](audio-dsp.md)**: Hard-real-time zero-allocation audio DSP engine, NEON/AVX-512 kernels, and Lean 4 proofs.

## Process, Style & Agent Playbooks

- **[How Alien Is Built](how-alien-is-built.md)**: AI-native multi-agent engineering workflow, verification gates, and recurring automations.
- **[Agent Role Playbooks (`docs/agents/`)](agents/README.md)**: Focused playbooks split out from [`AGENTS.md`](../AGENTS.md) for [Performance](agents/perf.md), [Optimizer & TV](agents/tv-for-optimizers.md), [Compiler](agents/compiler.md), [Verification](agents/verification.md), [Review & PR Triage](agents/review.md), [ML & GPU](agents/ml-gpu.md), [Mobile & Wasm32](agents/mobile-embedded.md), [OS & Systems](agents/os-systems.md), [Docs & Visuals](agents/docs.md), and [Operations](agents/ops.md).
- **[Agent Skills Playbook (`skills/alien/SKILL.md`)](../skills/alien/SKILL.md)**: Open-standard playbook for external AI coding agents writing `.aln` code.
- **[Writing Style Guide](writing-style-guide.md)**: Canonical doc layout (`docs/` root vs `docs/designs/<domain>/`), lowercase kebab-case naming, one-data-point-per-bullet rule, timelessness, visual chart rules, and anti-bloat policy.
- **[Design Review Guide](design-review.md)**: 3-way cross-family adversarial design review protocol.
- **[Daily Changelog](CHANGELOG.md)**: Day-by-day engineering history and community contributor credits under [`docs/changelog/`](changelog/).

## Historical Design Specs, Wave Plans & Addenda

- **[Design Archive Index (`docs/designs/`)](designs/README.md)**: Complete catalog of all point-in-time design specifications, versioned (`v2`/`v3`/`v4`) amendments, wave/phase plans, addenda, and audit snapshots organized by domain:
  - [`designs/os/`](designs/README.md#alienos-networking-storage-vault--wireless-docsdesignsos-30-docs), [`designs/ml/`](designs/README.md#alien-ml--gpu-docsdesignsml-22-docs), [`designs/compiler/`](designs/README.md#compiler-backends-verification--tooling-docsdesignscompiler-27-docs), [`designs/media/`](designs/README.md#mobile-media--codecs-docsdesignsmedia-12-docs), [`designs/web/`](designs/README.md#alienweb-alienmvc-browser--opentelemetry-docsdesignsweb-8-docs), [`designs/touch/`](designs/README.md#alientouch--ui-docsdesignstouch-8-docs), [`designs/db/`](designs/README.md#databases--data-warehousing-docsdesignsdb-4-docs), [`designs/audio/`](designs/README.md#audio-dsp-docsdesignsaudio-3-docs), [`designs/crypto/`](designs/README.md#cryptography--audit-scopes-docsdesignscrypto-2-docs), [`designs/games/`](designs/README.md#aliengames-docsdesignsgames-1-docs)
- **[Large Cold `-O2` & Self-Compile Speed, Phase 2 (approved)](designs/compiler/alien-large-compile-speed-p2-design.md)**: Six-lane design (leaf-pass gates and batched window-guard hoists, revision-tagged function contexts and fixnum dom-prop keys, an `-O1` x86-64 backend tier, flat AIR records and interned opcodes, IPA traversal and post-RO gates, a single typecheck record, self-contained lazy template headers feeding header-derived link order, aliases, and availability to one shared selector, and a supervised `alien --batch` with driver-owned publication against the pre-batch tree) with per-sub-lane floors and closed aggregate gates for `compile_awfy_all14` and `stage2_self`; follows the [Phase 1 design](designs/compiler/alien-large-compile-speed-design.md).
