# Contributing to Alien

Thank you for your interest in contributing to Alien.

## Licensing & Contribution Terms

Alien is dual-licensed under either of:

- **MIT License** ([`LICENSE-MIT`](LICENSE-MIT))
- **Apache License, Version 2.0** ([`LICENSE-APACHE`](LICENSE-APACHE))

at your option (`MIT OR Apache-2.0`).

Unless you explicitly state otherwise, any contribution intentionally submitted
for inclusion in Alien by you, as defined in the Apache-2.0 license, shall be
dual licensed as above, without any additional terms or conditions.

### Prior Contributor Notices (MIT License)

Contributions submitted prior to the adoption of dual `MIT OR Apache-2.0`
licensing remain licensed under the MIT License ([`LICENSE-MIT`](LICENSE-MIT))
pending explicit contributor confirmation to also license them under
Apache-2.0:

- Reuben Dunn (`@Reubend`): PR `#1` (commit `54ee4d09de`; files: `docs/designs/ml/ml-architecture-design.md`,
  `ext/ml/{alien_ml_rt.c,alien_ml_rt_lib.c,rt_ann_ops.h,rt_common.h,rt_cublaslt.h,rt_cuda_async_ckpt.h,rt_cuda_deepseek_mla.h,rt_cuda_graph.h,rt_cuda_plan_ops.h,rt_cuda_streams.h,rt_hybrid_tbe.h,rt_path_guard.h,rt_plan.h,rt_qdecode.h,rt_safetensors.h,rt_tbe_ops.h}`,
  `lib/num/fft.aln`, `lib/ml/{cuda_cublaslt.aln,exec_wire.aln,ops.aln}`,
  `tests/stdlib/math/fft_test.aln`, `tests/ml/ffi/{m15_bmm_ex_ffi_test.aln,m19_lt_acc_and_ffi_safetensors_test.aln}`, `tests/ml/core/m2b_tensor_ops_test.aln`, `tests/ml/run_ml_tests.aln`)
- Mouhamadou Tidiane El Bachir Diop (`@diopisemou`):
  - PR `#6` (commit `5c087c4193`; file: `tests/run_alienfs_extensions_test.aln`)
  - PR `#8` (commit `31d0b79545`; files: `docs/designs/media/alien-mobile-media-w6-addendum.md`,
    `src/{xa_be_a64_prog_b.aln,xa_be_x64_api_b.aln,xa_comp_mod_b.aln}`,
    `tools/self_test/xa_st_phases18plus.aln`)
  - PR `#9` (commit `f61364a0af`; files: `lib/data/csv.aln`, `tests/stdlib/formats/csv_test.aln`)

### Third-Party Notices

Files adapted from or incorporating third-party tables or algorithms retain
their original permissive licenses and attribution notices, including:

- [`lib/GEODESY-LICENSE.txt`](https://github.com/alienlang/alien-sci/blob/main/lib/GEODESY-LICENSE.txt) (GeographicLib, MIT)
- [`lib/ASTRO-NOTICES.md`](https://github.com/alienlang/alien-sci/blob/main/lib/ASTRO-NOTICES.md) (ERFA BSD-3-Clause, Meeus MIT)
- [`lib/color_spectral.NOTICE`](https://github.com/alienlang/alien-sci/blob/main/lib/color_spectral.NOTICE) (Colour, BSD-3-Clause)
- [`lib/audio_rt/THIRD_PARTY_NOTICES.md`](lib/audio_rt/THIRD_PARTY_NOTICES.md) (WebRTC, RNNoise, PFFFT/FFTPACK, Opus)
- [`lib/query/sketch_bias.aln`](lib/query/sketch_bias.aln) (Google ZetaSketch, Apache-2.0)
- [`lib/brotli_dict.aln`](lib/brotli_dict.aln) and [`lib/brotli_xform.aln`](lib/brotli_xform.aln) (RFC 7932 / Brotli, MIT)
- [`lib/pdf_afm.aln`](lib/pdf_afm.aln) (Adobe Core 14 AFM glyph metrics, Adobe Systems, Inc. permissive AFM ReadMe notice)
- [`lib/FDLIBM-NOTICE.txt`](lib/FDLIBM-NOTICE.txt) (FDLIBM argument reductions and minimax coefficients across 73 `lib/` math/science modules plus `lib/math_tabs.aln` importers, Sun Microsystems, Inc. 1993 permissive notice)
- [`tests/data/unicode/LICENSE`](tests/data/unicode/LICENSE) (Unicode License v3)
- [`tests/data/image/LICENSE`](tests/data/image/LICENSE) (PngSuite)

### Clean-Room Architectural Acknowledgements

Modules written from scratch in Alien with zero verbatim third-party code,
inspired by published open-source designs:

- [`lib/codec_emit.aln`](lib/codec_emit.aln), [`lib/f32_math.aln`](lib/f32_math.aln), [`lib/swiss_map.aln`](lib/swiss_map.aln), `lib/*_checked.aln`, [`src/xa_air_opt_vec_alias.aln`](src/xa_air_opt_vec_alias.aln), [`src/xa_opt_notes.aln`](src/xa_opt_notes.aln), [`tools/alien_cli/xa_cli_opt_notes.aln`](tools/alien_cli/xa_cli_opt_notes.aln), [`tools/ir_verify/xa_irv_validators.aln`](tools/ir_verify/xa_irv_validators.aln), [`tools/scripts/verify_hw_leaves.aln`](tools/scripts/verify_hw_leaves.aln), and their companion proofs/tests under `bench/verify/` and `tests/` (clean-room designs inspired by `anthropics/rattle`)

## Open-Source Scope

All contributions must be general-purpose open-source improvements (compiler,
runtime, standard library, tooling, tests, benchmarks, or docs) with zero
proprietary, confidential, or employer-internal code, paths, or identifiers.

## Pull Requests & Verification

- **Keep PRs small and focused:** Open an issue first to discuss large
  compiler, language, or standard library additions before writing a big patch.
  Major subsystems start with a design document (see
  [`docs/design-review.md`](docs/design-review.md)).
- **Pure Alien by default:** Prefer `.aln` for compiler, library, test, and
  tooling changes, keeping zero external runtime dependencies.
- **Format & verify locally:**
  - Format edited `.aln` files with `build/alien-fmt`.
  - Run `make test-quick` (or the relevant subsystem test suite) and `make check`
    for broader changes.
  - When modifying compiler modules under `src/xa_*.aln`, keep Stage-0
    compliance, regenerate `build/xa_compiler_all.aln` (`make assemble`), and
    verify the Stage-2 == Stage-3 fixed point.
  - Run `make check-pre-push` to verify formatting, link hygiene, and repo
    guardrails.
- **Engineering standards:** See [`AGENTS.md`](AGENTS.md) for full repository
  invariants and [`docs/how-alien-is-built.md`](docs/how-alien-is-built.md) for
  an overview of the review and verification workflow.
