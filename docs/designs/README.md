# Historical Design Specifications, Wave Plans & Addenda

This directory holds point-in-time architectural design specifications, versioned (`v2`/`v3`/`v4`) amendments, wave and phase plans, addenda, and audit snapshots.

For current-state user guides, API references, and live documentation, start at the [Documentation Index](../README.md). Every new design specification, wave or phase plan, addendum, or point-in-time audit lands under `docs/designs/<domain>/` using lowercase kebab-case filenames.

## Audio DSP (`docs/designs/audio/`, 3 docs)

Canonical live doc: [`../audio-dsp.md`](../audio-dsp.md)

- [`alien-audio-dsp-design.md`](audio/alien-audio-dsp-design.md) (formerly `docs/ALIEN-AUDIO-DSP-DESIGN.md`)
- [`alien-audio-dsp-phase2-design.md`](audio/alien-audio-dsp-phase2-design.md) (formerly `docs/ALIEN-AUDIO-DSP-PHASE2-DESIGN.md`)
- [`alien-audio-dsp-phase3-design.md`](audio/alien-audio-dsp-phase3-design.md) (formerly `docs/ALIEN-AUDIO-DSP-PHASE3-DESIGN.md`)

## Compiler, Backends, Verification & Tooling (`docs/designs/compiler/`, 27 docs)

Canonical live doc: [`../internals.md`](../internals.md)

- [`air-pareto-w13-design.md`](compiler/air-pareto-w13-design.md) (formerly `docs/AIR-PARETO-W13-DESIGN.md`)
- [`alien-dev-studio-design.md`](compiler/alien-dev-studio-design.md) (`alien-dev` Pure-Alien interactive hot-reload dev studio across Touch UI, AlienGame 2D, and AlienBrowser)
- [`alien-disjoint-slice-par-write-design.md`](compiler/alien-disjoint-slice-par-write-design.md) (Zero-alloc disjoint-slice parallel writes over unique linear typed vectors and coordinated LOS/slab placement)
- [`alien-ext-bytes-r2-design.md`](compiler/alien-ext-bytes-r2-design.md) (formerly `docs/ALIEN-EXT-BYTES-R2-DESIGN.md`)
- [`alien-ext-bytes-r2-p2-addendum.md`](compiler/alien-ext-bytes-r2-p2-addendum.md) (formerly `docs/ALIEN-EXT-BYTES-R2-P2-ADDENDUM.md`)
- [`alien-large-compile-speed-design.md`](compiler/alien-large-compile-speed-design.md) (formerly `docs/ALIEN-LARGE-COMPILE-SPEED-DESIGN.md`)
- [`alien-large-compile-speed-p2-design.md`](compiler/alien-large-compile-speed-p2-design.md) (Phase 2, approved)
- [`alien-leaf-cabi-design.md`](compiler/alien-leaf-cabi-design.md) (formerly `docs/ALIEN-LEAF-CABI-DESIGN.md`)
- [`alien-lean-typed-design.md`](compiler/alien-lean-typed-design.md) (Typed `alien-lean` extraction, well-founded loops, and `AlienPrelude` / `alien_simp`)
- [`alien-opt-notes-design.md`](compiler/alien-opt-notes-design.md) (formerly `docs/ALIEN-OPT-NOTES-DESIGN.md`)
- [`alien-perf-guard-v3-design.md`](compiler/alien-perf-guard-v3-design.md) (formerly `docs/ALIEN-PERF-GUARD-V3-DESIGN.md`)
- [`alien-pgo-design.md`](compiler/alien-pgo-design.md) (formerly `docs/ALIEN-PGO-DESIGN.md`)
- [`alien-s-freestanding-lean-design.md`](compiler/alien-s-freestanding-lean-design.md) (formerly `docs/ALIEN-S-FREESTANDING-LEAN-DESIGN.md`)
- [`alien-surface-syntax-design.md`](compiler/alien-surface-syntax-design.md) (Alien-H for humans: standalone Pure-Alien `.al` <-> `.aln` surface syntax, `ALMAP1` source-mapped diagnostics, Wasm32 playground API, and CLI hook)
- [`alien-trust-oracle-design.md`](compiler/alien-trust-oracle-design.md) (formerly `docs/ALIEN-TRUST-ORACLE-DESIGN.md`)
- [`alien-tv-design.md`](compiler/alien-tv-design.md) (formerly `docs/ALIEN-TV-DESIGN.md`)
- [`alien-tv-x86-validators-design.md`](compiler/alien-tv-x86-validators-design.md) (formerly `docs/ALIEN-TV-X86-VALIDATORS-DESIGN.md`)
- [`alien-u64-design.md`](compiler/alien-u64-design.md) (formerly `docs/ALIEN-U64-DESIGN.md`)
- [`alien-vec-tails-alias-design.md`](compiler/alien-vec-tails-alias-design.md) (formerly `docs/ALIEN-VEC-TAILS-ALIAS-DESIGN.md`)
- [`lean-provenance-audit.md`](compiler/lean-provenance-audit.md) (formerly `docs/LEAN-PROVENANCE-AUDIT.md`)
- [`multi-target-design.md`](compiler/multi-target-design.md) (formerly `docs/MULTI-TARGET-DESIGN.md`)
- [`multi-target-phase2b-3-design.md`](compiler/multi-target-phase2b-3-design.md) (formerly `docs/MULTI-TARGET-PHASE2B-3-DESIGN.md`)
- [`refactoring-plan.md`](compiler/refactoring-plan.md) (formerly `docs/REFACTORING-PLAN.md`)
- [`tradeoff-framework-spec.md`](compiler/tradeoff-framework-spec.md) (full formal normative specification for [`docs/tradeoff-framework.md`](../tradeoff-framework.md))
- [`wave-t15-design.md`](compiler/wave-t15-design.md) (formerly `docs/WAVE-T15-DESIGN.md`)
- [`wave-t18-design.md`](compiler/wave-t18-design.md) (formerly `docs/WAVE-T18-DESIGN.md`)
- [`wave-t21-design.md`](compiler/wave-t21-design.md) (formerly `docs/WAVE-T21-DESIGN.md`)

## Cryptography & Audit Scopes (`docs/designs/crypto/`, 2 docs)

Canonical live doc: [`../cryptography.md`](../cryptography.md)

- [`alien-slhdsa-design.md`](crypto/alien-slhdsa-design.md) (formerly `docs/ALIEN-SLHDSA-DESIGN.md`)
- [`crypto-audit-scope.md`](crypto/crypto-audit-scope.md) (formerly `docs/CRYPTO-AUDIT-SCOPE.md`)

## Databases & Data Warehousing (`docs/designs/db/`, 4 docs)

Canonical live doc: [`../db.md`](../db.md)

- [`alien-db-design.md`](db/alien-db-design.md) (formerly `docs/ALIEN-DB-DESIGN.md`)
- [`alien-db-mobile-design.md`](db/alien-db-mobile-design.md) (formerly `docs/ALIEN-DB-MOBILE-DESIGN.md`)
- [`alien-db-mobile-storage-design.md`](db/alien-db-mobile-storage-design.md) (formerly `docs/ALIEN-DB-MOBILE-STORAGE-DESIGN.md`)
- [`alien-dw-design.md`](db/alien-dw-design.md) (formerly `docs/ALIEN-DW-DESIGN.md`)

## AlienGames (`docs/designs/games/`, 1 docs)

Canonical live doc: [`../games.md`](../games.md)

- [`alien-games-design.md`](games/alien-games-design.md) (formerly `docs/ALIEN-GAMES-DESIGN.md`)

## Mobile Media & Codecs (`docs/designs/media/`, 12 docs)

Canonical live doc: [`../media.md`](../media.md)

- [`alien-mobile-media-design.md`](media/alien-mobile-media-design.md) (formerly `docs/ALIEN-MOBILE-MEDIA-DESIGN.md`)
- [`alien-mobile-media-jpeg-addendum.md`](media/alien-mobile-media-jpeg-addendum.md) (formerly `docs/ALIEN-MOBILE-MEDIA-JPEG-ADDENDUM.md`)
- [`alien-mobile-media-w11-addendum.md`](media/alien-mobile-media-w11-addendum.md) (formerly `docs/ALIEN-MOBILE-MEDIA-W11-ADDENDUM.md`)
- [`alien-mobile-media-w12-addendum.md`](media/alien-mobile-media-w12-addendum.md) (formerly `docs/ALIEN-MOBILE-MEDIA-W12-ADDENDUM.md`)
- [`alien-mobile-media-w13-addendum.md`](media/alien-mobile-media-w13-addendum.md) (formerly `docs/ALIEN-MOBILE-MEDIA-W13-ADDENDUM.md`)
- [`alien-mobile-media-w4-addendum.md`](media/alien-mobile-media-w4-addendum.md) (formerly `docs/ALIEN-MOBILE-MEDIA-W4-ADDENDUM.md`)
- [`alien-mobile-media-w4b-addendum.md`](media/alien-mobile-media-w4b-addendum.md) (formerly `docs/ALIEN-MOBILE-MEDIA-W4B-ADDENDUM.md`)
- [`alien-mobile-media-w5-addendum.md`](media/alien-mobile-media-w5-addendum.md) (formerly `docs/ALIEN-MOBILE-MEDIA-W5-ADDENDUM.md`)
- [`alien-mobile-media-w6-addendum.md`](media/alien-mobile-media-w6-addendum.md) (formerly `docs/ALIEN-MOBILE-MEDIA-W6-ADDENDUM.md`)
- [`alien-mobile-media-w7-addendum.md`](media/alien-mobile-media-w7-addendum.md) (formerly `docs/ALIEN-MOBILE-MEDIA-W7-ADDENDUM.md`)
- [`alien-mobile-media-w8-addendum.md`](media/alien-mobile-media-w8-addendum.md) (formerly `docs/ALIEN-MOBILE-MEDIA-W8-ADDENDUM.md`)
- [`alien-mobile-media-w9-addendum.md`](media/alien-mobile-media-w9-addendum.md) (formerly `docs/ALIEN-MOBILE-MEDIA-W9-ADDENDUM.md`)

## Alien-ML & GPU (`docs/designs/ml/`, 22 docs)

Canonical live doc: [`../ml.md`](../ml.md)

- [`alien-audio-gpu-design.md`](ml/alien-audio-gpu-design.md) (formerly `docs/ALIEN-AUDIO-GPU-DESIGN.md`)
- [`alien-audio-pure-aln-sm90a-upgrade.md`](ml/alien-audio-pure-aln-sm90a-upgrade.md) (Deep Hopper `sm_90a` Pure-Alien upgrade & dual-arch re-certification)
- [`alien-diffusion-design.md`](ml/alien-diffusion-design.md) (formerly `docs/ALIEN-DIFFUSION-DESIGN.md`)
- [`alien-dw-gpu-design.md`](ml/alien-dw-gpu-design.md) (formerly `docs/ALIEN-DW-GPU-DESIGN.md`)
- [`alien-dw-pure-aln-gpu-design.md`](ml/alien-dw-pure-aln-gpu-design.md) (formerly `docs/ALIEN-DW-PURE-ALN-GPU-DESIGN.md`)
- [`alien-fast-gpu-infer-design.md`](ml/alien-fast-gpu-infer-design.md) (formerly `docs/ALIEN-FAST-GPU-INFER-DESIGN.md`)
- [`alien-h100-w4a16-oss-frameworks-pure-aln.md`](ml/alien-h100-w4a16-oss-frameworks-pure-aln.md) (Wave A W4A16 Llama-3-8B and Wave B OSS Frameworks Hopper sm_90a Pure-Alien PTX closure)
- [`alien-h100-wip-sweeper-pure-aln-design.md`](ml/alien-h100-wip-sweeper-pure-aln-design.md)
- [`alien-ln-warp-row-and-optim-design.md`](ml/alien-ln-warp-row-and-optim-design.md) (Warp-per-row LayerNorm / SwishLayerNorm, `LT_GEMM bgrada`, Multi-Tensor Muon, and scatter-add EmbeddingBag backward)
- [`alien-ml-mobile-bench-design.md`](ml/alien-ml-mobile-bench-design.md) (formerly `docs/ALIEN-ML-MOBILE-BENCH-DESIGN.md`)
- [`alien-ml-mobile-design.md`](ml/alien-ml-mobile-design.md) (formerly `docs/ALIEN-ML-MOBILE-DESIGN.md`)
- [`alien-ml-mobile-metal-ftz-addendum.md`](ml/alien-ml-mobile-metal-ftz-addendum.md) (formerly `docs/ALIEN-ML-MOBILE-METAL-FTZ-ADDENDUM.md`)
- [`alien-moe-design.md`](ml/alien-moe-design.md) (formerly `docs/ALIEN-MOE-DESIGN.md`)
- [`alien-p1b-b2a-pure-aln-design.md`](ml/alien-p1b-b2a-pure-aln-design.md) (formerly `docs/ALIEN-P1B-B2A-PURE-ALN-DESIGN.md`)
- [`alien-p1b-b2b-pure-aln-design.md`](ml/alien-p1b-b2b-pure-aln-design.md) (formerly `docs/ALIEN-P1B-B2B-PURE-ALN-DESIGN.md`)
- [`alien-p1b-pure-aln-design.md`](ml/alien-p1b-pure-aln-design.md) (formerly `docs/ALIEN-P1B-PURE-ALN-DESIGN.md`)
- [`alien-privacy-wh-ml-design.md`](ml/alien-privacy-wh-ml-design.md) (formerly `docs/ALIEN-PRIVACY-WH-ML-DESIGN.md`)
- [`alien-pure-aln-gpu-design.md`](ml/alien-pure-aln-gpu-design.md) (formerly `docs/ALIEN-PURE-ALN-GPU-DESIGN.md`)
- [`alien-rocm-hip-design.md`](ml/alien-rocm-hip-design.md) (formerly `docs/ALIEN-ROCM-HIP-DESIGN.md`)
- [`alien-serve-scale-design.md`](ml/alien-serve-scale-design.md) (formerly `docs/ALIEN-SERVE-SCALE-DESIGN.md`)
- [`alien-train-gpu-design.md`](ml/alien-train-gpu-design.md) (formerly `docs/ALIEN-TRAIN-GPU-DESIGN.md`)
- [`alien-vlm-design.md`](ml/alien-vlm-design.md) (formerly `docs/ALIEN-VLM-DESIGN.md`)
- [`alien-vlm-pure-aln-design.md`](ml/alien-vlm-pure-aln-design.md)
- [`ml-ann.md`](ml/ml-ann.md) (formerly `docs/ML-ANN.md`)
- [`ml-architecture-design.md`](ml/ml-architecture-design.md) (formerly `docs/ML.md`)
- [`ml-infer.md`](ml/ml-infer.md) (formerly `docs/ML-INFER.md`)

## AlienOS, Networking, Storage, Vault & Wireless (`docs/designs/os/`, 30 docs)

Canonical live doc: [`../os.md`](../os.md)

- [`alien-fs-hw-storage-design.md`](os/alien-fs-hw-storage-design.md) (formerly `docs/ALIEN-FS-HW-STORAGE-DESIGN.md`)
- [`alien-fs-proven-access-design.md`](os/alien-fs-proven-access-design.md) (formerly `docs/ALIEN-FS-PROVEN-ACCESS-DESIGN.md`)
- [`alien-os-boot-pkg-keystore-design.md`](os/alien-os-boot-pkg-keystore-design.md) (formerly `docs/ALIEN-OS-BOOT-PKG-KEYSTORE-DESIGN.md`)
- [`alien-os-boot-pkg-postv1-design.md`](os/alien-os-boot-pkg-postv1-design.md) (formerly `docs/ALIEN-OS-BOOT-PKG-POSTV1-DESIGN.md`)
- [`alien-os-capstone-design.md`](os/alien-os-capstone-design.md) (formerly `docs/ALIEN-OS-CAPSTONE-DESIGN.md`)
- [`alien-os-capstone-v21-design.md`](os/alien-os-capstone-v21-design.md) (formerly `docs/ALIEN-OS-CAPSTONE-V21-DESIGN.md`)
- [`alien-os-design.md`](os/alien-os-design.md) (formerly `docs/ALIEN-OS-DESIGN.md`)
- [`alien-os-desktop-fs-sync-design.md`](os/alien-os-desktop-fs-sync-design.md) (formerly `docs/ALIEN-OS-DESKTOP-FS-SYNC-DESIGN.md`)
- [`alien-os-desktop-fs-sync-v2-design.md`](os/alien-os-desktop-fs-sync-v2-design.md) (formerly `docs/ALIEN-OS-DESKTOP-FS-SYNC-V2-DESIGN.md`)
- [`alien-os-desktop-shell-design.md`](os/alien-os-desktop-shell-design.md) (formerly `docs/ALIEN-OS-DESKTOP-SHELL-DESIGN.md`)
- [`alien-os-desktop-v2-design.md`](os/alien-os-desktop-v2-design.md) (formerly `docs/ALIEN-OS-DESKTOP-V2-DESIGN.md`)
- [`alien-os-formal-extract.md`](os/alien-os-formal-extract.md) (formerly `docs/ALIEN-OS-FORMAL-EXTRACT.md`)
- [`alien-os-hw-hal-design.md`](os/alien-os-hw-hal-design.md) (formerly `docs/ALIEN-OS-HW-HAL-DESIGN.md`)
- [`alien-os-hw-hal-flash-journal-design.md`](os/alien-os-hw-hal-flash-journal-design.md) (formerly `docs/ALIEN-OS-HW-HAL-FLASH-JOURNAL-DESIGN.md`)
- [`alien-os-networking-design.md`](os/alien-os-networking-design.md) (formerly `docs/ALIEN-OS-NETWORKING-DESIGN.md`)
- [`alien-os-networking-v2-design.md`](os/alien-os-networking-v2-design.md) (formerly `docs/ALIEN-OS-NETWORKING-V2-DESIGN.md`)
- [`alien-os-networking-v3-design.md`](os/alien-os-networking-v3-design.md) (formerly `docs/ALIEN-OS-NETWORKING-V3-DESIGN.md`)
- [`alien-os-playground-design.md`](os/alien-os-playground-design.md) (formerly `docs/ALIEN-OS-PLAYGROUND-DESIGN.md`)
- [`alien-os-proven-access-composed-design.md`](os/alien-os-proven-access-composed-design.md) (formerly `docs/ALIEN-OS-PROVEN-ACCESS-COMPOSED-DESIGN.md`)
- [`alien-os-smp-net.md`](os/alien-os-smp-net.md) (formerly `docs/ALIEN-OS-SMP-NET.md`)
- [`alien-os-target.md`](os/alien-os-target.md) (Hosted `x86-64-alienos` & `aarch64-alienos` targets, 13-function PAL, and AlienWeb-on-AlienOS Wave 3)
- [`alien-os-unified-a64-design.md`](os/alien-os-unified-a64-design.md) (formerly `docs/ALIEN-OS-UNIFIED-A64-DESIGN.md`)
- [`alien-os-vault-design.md`](os/alien-os-vault-design.md) (formerly `docs/ALIEN-OS-VAULT-DESIGN.md`)
- [`alien-os-vault-v2-design.md`](os/alien-os-vault-v2-design.md) (formerly `docs/ALIEN-OS-VAULT-V2-DESIGN.md`)
- [`alien-os-vault-v2-pq-design.md`](os/alien-os-vault-v2-pq-design.md) (formerly `docs/ALIEN-OS-VAULT-V2-PQ-DESIGN.md`)
- [`alien-os-whole-access-v2-design.md`](os/alien-os-whole-access-v2-design.md) (formerly `docs/ALIEN-OS-WHOLE-ACCESS-V2-DESIGN.md`)
- [`alien-os-whole-access-v3-design.md`](os/alien-os-whole-access-v3-design.md) (formerly `docs/ALIEN-OS-WHOLE-ACCESS-V3-DESIGN.md`)
- [`alien-os-whole-access-v4-design.md`](os/alien-os-whole-access-v4-design.md) (formerly `docs/ALIEN-OS-WHOLE-ACCESS-V4-DESIGN.md`)
- [`alien-os-wireless-design.md`](os/alien-os-wireless-design.md) (formerly `docs/ALIEN-OS-WIRELESS-DESIGN.md`)
- [`alien-os-wireless-v4-design.md`](os/alien-os-wireless-v4-design.md) (formerly `docs/ALIEN-OS-WIRELESS-V4-DESIGN.md`)

## AlienTouch & UI (`docs/designs/touch/`, 8 docs)

Canonical live doc: [`../touch.md`](../touch.md)

- [`alien-touch-kit-design.md`](touch/alien-touch-kit-design.md) (formerly `docs/ALIEN-TOUCH-KIT-DESIGN.md`)
- [`alien-touch-native-codegen-design.md`](touch/alien-touch-native-codegen-design.md) (formerly `docs/ALIEN-TOUCH-NATIVE-CODEGEN-DESIGN.md`)
- [`alien-ui-design.md`](touch/alien-ui-design.md) (formerly `docs/ALIEN-UI-DESIGN.md`)
- [`alienpic-playground-design.md`](touch/alienpic-playground-design.md) (formerly `docs/ALIENPIC-PLAYGROUND-DESIGN.md`)
- [`touch-native-codegen.md`](touch/touch-native-codegen.md) (formerly `docs/TOUCH-NATIVE-CODEGEN.md`)
- [`touch-protocol-v2-design.md`](touch/touch-protocol-v2-design.md) (formerly `docs/TOUCH-PROTOCOL-V2-DESIGN.md`)
- [`touch-varlist-prim-design.md`](touch/touch-varlist-prim-design.md) (formerly `docs/TOUCH-VARLIST-PRIM-DESIGN.md`)
- [`touch-wave3.md`](touch/touch-wave3.md) (formerly `docs/TOUCH-WAVE3.md`)

## AlienWeb, AlienMVC, Browser & OpenTelemetry (`docs/designs/web/`, 8 docs)

Canonical live doc: [`../web.md`](../web.md)

- [`alien-browser-design.md`](web/alien-browser-design.md) (formerly `docs/ALIEN-BROWSER-DESIGN.md`)
- [`alien-mvc-design.md`](web/alien-mvc-design.md) (formerly `docs/ALIEN-MVC-DESIGN.md`)
- [`alien-mvc-universal-design.md`](web/alien-mvc-universal-design.md) (formerly `docs/ALIEN-MVC-UNIVERSAL-DESIGN.md`)
- [`alien-otel-design.md`](web/alien-otel-design.md) (formerly `docs/ALIEN-OTEL-DESIGN.md`)
- [`alien-web-design.md`](web/alien-web-design.md) (formerly `docs/ALIEN-WEB-DESIGN.md`)
- [`alien-web-wave6-design.md`](web/alien-web-wave6-design.md) (formerly `docs/ALIEN-WEB-WAVE6-DESIGN.md`)
- [`alien-web-wave7-design.md`](web/alien-web-wave7-design.md) (formerly `docs/ALIEN-WEB-WAVE7-DESIGN.md`)
- [`alien-web-wave8-design.md`](web/alien-web-wave8-design.md) (formerly `docs/ALIEN-WEB-WAVE8-DESIGN.md`)
