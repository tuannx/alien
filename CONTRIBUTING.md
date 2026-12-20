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

### Third-Party Notices

Files adapted from or incorporating third-party tables or algorithms retain
their original permissive licenses and attribution notices, including:

- [`lib/GEODESY-LICENSE.txt`](lib/GEODESY-LICENSE.txt) (GeographicLib, MIT)
- [`lib/ASTRO-NOTICES.md`](lib/ASTRO-NOTICES.md) (ERFA BSD-3-Clause, Meeus MIT)
- [`lib/color_spectral.NOTICE`](lib/color_spectral.NOTICE) (Colour, BSD-3-Clause)
- [`lib/audio_rt/THIRD_PARTY_NOTICES.md`](lib/audio_rt/THIRD_PARTY_NOTICES.md) (WebRTC, RNNoise, PFFFT/FFTPACK, Opus)
- [`lib/sketch_bias.aln`](lib/sketch_bias.aln) (Google ZetaSketch, Apache-2.0)
- [`lib/brotli_dict.aln`](lib/brotli_dict.aln) and [`lib/brotli_xform.aln`](lib/brotli_xform.aln) (RFC 7932 / Brotli, MIT)
- [`tests/data/unicode/LICENSE`](tests/data/unicode/LICENSE) (Unicode License v3)
- [`tests/data/image/LICENSE`](tests/data/image/LICENSE) (PngSuite)

## Open-Source Scope

All contributions must be general-purpose open-source improvements (compiler,
runtime, standard library, tooling, tests, benchmarks, or docs) with zero
proprietary, confidential, or employer-internal code, paths, or identifiers.

## Pull Requests & Verification

- **Keep PRs small and focused:** Open an issue first to discuss large
  compiler, language, or standard library additions before writing a big patch.
  Major subsystems start with a design document (see
  [`docs/DESIGN-REVIEW.md`](docs/DESIGN-REVIEW.md)).
- **Pure Alien by default:** Prefer `.aln` for compiler, library, test, and
  tooling changes, keeping zero external runtime dependencies.
- **Format & verify locally:**
  - Format edited `.aln` files with `build/alien-fmt`.
  - Run `make test-quick` (or the relevant subsystem test suite) and `make check`
    for broader changes.
  - When modifying compiler modules under `src/xa_*.aln`, keep Stage-0
    compliance, regenerate `src/xa_compiler_all.aln` (`make assemble`), and
    verify the Stage-2 == Stage-3 fixed point.
  - Run `make check-pre-push` to verify formatting, link hygiene, and repo
    guardrails.
- **Engineering standards:** See [`AGENTS.md`](AGENTS.md) for full repository
  invariants and [`docs/HOW-ALIEN-IS-BUILT.md`](docs/HOW-ALIEN-IS-BUILT.md) for
  an overview of the review and verification workflow.
