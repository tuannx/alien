# Formal Verification, Provenance & Verified Wire Codecs Playbook

Read [`AGENTS.md`](../../AGENTS.md) for universal invariants, then follow this playbook for all Lean 4 proofs, `alien-lean` / `alien-verify` / `alien-tv` work, security-critical wire codecs, and hardware-leaf verification.

## 1. Zero-Unwired Init-Only Lean 4 Standard

- **Init-Only, Zero Escape Hatches:** Every `.lean` proof across `bench/verify/**/*.lean` and `lib/**/*.lean` MUST compile against its domain's pinned Lean 4 `Init` library only (zero Mathlib, zero external deps; Lean `4.36.0` for checked codecs, Translation Validation, and core proof suites, while OpenTelemetry proofs under `bench/verify/otel/` target Lean `4.37.1` with `verify-otel` resolving `lean` from `PATH`), with `0 sorry`, `0 admit`, `0 sorryAx`, `0` custom axioms, and zero warnings under `lean -DwarningAsError=true`.
- **100% `#print axioms` & Wiring Gate:** Every proof file MUST pass [`bench/verify/run_verify.aln`](../../bench/verify/run_verify.aln) `--verify-acr-file` (auditing `#print axioms` on every public theorem) and be wired into both a dedicated `Makefile` `verify-*` target and top-level `make verify`. Never double-list overlapping proof targets in `verify:` (for example, `verify-crypto` already executes all crypto Lean proofs).
- **Accurate Public vs Total Counts:** Always state whether a theorem count is **public (non-private)** or **total (incl. private helpers)** and explain `0 sorry` accurately as *zero skipped proof steps inside Lean* (never implying hand-written models verify emitted machine code). Sync [`docs/verification-and-security.md`](../verification-and-security.md) and run `./tools/scripts/sync-doc-links.aln --check` (`[LEAN-INVENTORY]`, `[VERIFY-TARGET-DOC]`).

## 2. Three-Tier Lean Proof Provenance & Extraction Ratchet

Every Lean proof file must fit one of three provenance tiers (preferring Tier 1 whenever pure `.aln` or Typed Alien-S extraction applies; see [`docs/verification-and-security.md`](../verification-and-security.md)):

- **Tier 1 (`extracted`, `@alien-proof: extracted`):** Mechanically extracted straight from the live `.aln` or Typed Alien-S source via `build/alien-lean` / `alien --lean`, guarded by `make check-lean-extraction` ([`bench/verify/check-lean-extraction.aln`](../../bench/verify/check-lean-extraction.aln)) and `make verify-provenance` alongside per-suite freshness checks (`check-*-extraction.aln`, `make verify-alien-s-extract`, `make verify-os-extract`, `make verify-os-unified-extract`, `make verify-codec`, `make verify-*-checked`) so any drift between production `.aln` code and checked `.lean` fails CI immediately.
- **Tier 2 (`pinned-model`):** Hand-written Lean 4 model paired with a whole-prefix SHA-256 `.pins` manifest (for example [`bench/verify/web/AlienWebWave7Safety.pins`](../../bench/verify/web/AlienWebWave7Safety.pins), [`bench/verify/web/AlienWebWave8Safety.pins`](../../bench/verify/web/AlienWebWave8Safety.pins), or static GPU VRAM arena pins) PLUS executable differential vectors and negative/mutant tests proving lockstep parity with the runtime implementation.
- **Tier 3 (`design-spec`):** Abstract protocol, concurrency, or state-machine model explicitly labeled as proving design-level safety invariants rather than directly extracted executable code.

## 3. Reusable Checked Wire Codecs & Checked-Emitter Proof-Split Pattern

- **Reuse All 43 Verified Checked Wire, Network Packet, Web, Auth, PKI, SSHv2, ELF64, PE32/PE32+, Mach-O, PCAP/PCAPNG, Media, Archive, Compression, Audio, Font & Database Codecs First:** Before authoring any network, wire, web, binary, auth, PKI, SSHv2, ELF64, PE32/PE32+, Mach-O, PCAP/PCAPNG, media, archive, compression, audio, font, or database parser/validator, reuse Alien's Lean-4.36.0-extracted checked codecs (and any newly landed `lib/*_checked.aln`), preferring allocation-free APIs such as `-into` where provided at untrusted boundaries:
  - `lib/wasm_checked.aln` & `lib/hpack_checked.aln` (`make verify-wire-checked`, [`bench/verify/wire_checked/`](../../bench/verify/wire_checked/))
  - `lib/dns_checked.aln` (`make verify-dns-checked`, [`bench/verify/dns_checked/`](../../bench/verify/dns_checked/))
  - `lib/ws_checked.aln` (`make verify-ws-checked`, [`bench/verify/ws_checked/`](../../bench/verify/ws_checked/))
  - `lib/asn1_checked.aln` (`make verify-asn1-checked`, [`bench/verify/asn1_checked/`](../../bench/verify/asn1_checked/))
  - `lib/quic_checked.aln` (`make verify-quic-checked`, [`bench/verify/quic_checked/`](../../bench/verify/quic_checked/))
  - `lib/tls13_checked.aln` (`make verify-tls13-checked`, [`bench/verify/tls13_checked/`](../../bench/verify/tls13_checked/))
  - `lib/http2_checked.aln` (`make verify-http2-checked`, [`bench/verify/http2_checked/`](../../bench/verify/http2_checked/))
  - `lib/cbor_checked.aln` (`make verify-cbor-checked`, [`bench/verify/cbor_checked/`](../../bench/verify/cbor_checked/))
  - `lib/proto_checked.aln` (`make verify-proto-checked`, [`bench/verify/proto_checked/`](../../bench/verify/proto_checked/))
  - `lib/msgpack_checked.aln` (`make verify-msgpack-checked`, [`bench/verify/msgpack_checked/`](../../bench/verify/msgpack_checked/))
  - `lib/jwt_checked.aln` (`make verify-jwt-checked`, [`bench/verify/jwt_checked/`](../../bench/verify/jwt_checked/))
  - `lib/http1_checked.aln` (`make verify-http1-checked`, [`bench/verify/http1_checked/`](../../bench/verify/http1_checked/))
  - `lib/uri_checked.aln` (`make verify-uri-checked`, [`bench/verify/uri_checked/`](../../bench/verify/uri_checked/))
  - `lib/pem_checked.aln` (`make verify-pem-checked`, [`bench/verify/pem_checked/`](../../bench/verify/pem_checked/))
  - `lib/x509_checked.aln` (`make verify-x509-checked`, [`bench/verify/x509_checked/`](../../bench/verify/x509_checked/))
  - `lib/cose_checked.aln` (`make verify-cose-checked`, [`bench/verify/cose_checked/`](../../bench/verify/cose_checked/))
  - `lib/multipart_checked.aln` (`make verify-multipart-checked`, [`bench/verify/multipart_checked/`](../../bench/verify/multipart_checked/))
  - `lib/ssh_checked.aln` (`make verify-ssh-checked`, [`bench/verify/ssh_checked/`](../../bench/verify/ssh_checked/))
  - `lib/elf_checked.aln` (`make verify-elf-checked`, [`bench/verify/elf_checked/`](../../bench/verify/elf_checked/))
  - `lib/png_checked.aln` (`make verify-png-checked`, [`bench/verify/png_checked/`](../../bench/verify/png_checked/))
  - `lib/tar_checked.aln` (`make verify-tar-checked`, [`bench/verify/tar_checked/`](../../bench/verify/tar_checked/))
  - `lib/zip_checked.aln` (`make verify-zip-checked`, [`bench/verify/zip_checked/`](../../bench/verify/zip_checked/))
  - `lib/gzip_checked.aln` (`make verify-gzip-checked`, [`bench/verify/gzip_checked/`](../../bench/verify/gzip_checked/))
  - `lib/gif_checked.aln` (`make verify-gif-checked`, [`bench/verify/gif_checked/`](../../bench/verify/gif_checked/))
  - `lib/wav_checked.aln` (`make verify-wav-checked`, [`bench/verify/wav_checked/`](../../bench/verify/wav_checked/))
  - `lib/bmp_checked.aln` (`make verify-bmp-checked`, [`bench/verify/bmp_checked/`](../../bench/verify/bmp_checked/))
  - `lib/webp_checked.aln` (`make verify-webp-checked`, [`bench/verify/webp_checked/`](../../bench/verify/webp_checked/))
  - `lib/zstd_checked.aln` (`make verify-zstd-checked`, [`bench/verify/zstd_checked/`](../../bench/verify/zstd_checked/))
  - `lib/lz4_checked.aln` (`make verify-lz4-checked`, [`bench/verify/lz4_checked/`](../../bench/verify/lz4_checked/))
  - `lib/flac_checked.aln` (`make verify-flac-checked`, [`bench/verify/flac_checked/`](../../bench/verify/flac_checked/))
  - `lib/jpeg_checked.aln` (`make verify-jpeg-checked`, [`bench/verify/jpeg_checked/`](../../bench/verify/jpeg_checked/))
  - `lib/bzip2_checked.aln` (`make verify-bzip2-checked`, [`bench/verify/bzip2_checked/`](../../bench/verify/bzip2_checked/))
  - `lib/xz_checked.aln` (`make verify-xz-checked`, [`bench/verify/xz_checked/`](../../bench/verify/xz_checked/))
  - `lib/ttf_checked.aln` (`make verify-ttf-checked`, [`bench/verify/ttf_checked/`](../../bench/verify/ttf_checked/))
  - `lib/pe_checked.aln` (`make verify-pe-checked`, [`bench/verify/pe_checked/`](../../bench/verify/pe_checked/))
  - `lib/snappy_checked.aln` (`make verify-snappy-checked`, [`bench/verify/snappy_checked/`](../../bench/verify/snappy_checked/))
  - `lib/macho_checked.aln` (`make verify-macho-checked`, [`bench/verify/macho_checked/`](../../bench/verify/macho_checked/))
  - `lib/sqlite_checked.aln` (`make verify-sqlite-checked`, [`bench/verify/sqlite_checked/`](../../bench/verify/sqlite_checked/))
  - `lib/ogg_checked.aln` (`make verify-ogg-checked`, [`bench/verify/ogg_checked/`](../../bench/verify/ogg_checked/))
  - `lib/mp4_checked.aln` (`make verify-mp4-checked`, [`bench/verify/mp4_checked/`](../../bench/verify/mp4_checked/))
  - `lib/pcap_checked.aln` (`make verify-pcap-checked`, [`bench/verify/pcap_checked/`](../../bench/verify/pcap_checked/))
  - `lib/net_pkt_checked.aln` (`make verify-net-pkt-checked`, [`bench/verify/net_pkt_checked/`](../../bench/verify/net_pkt_checked/))
- **Checked Codec Emitter & Proof-Split Pattern ([`lib/codec_emit.aln`](../../lib/codec_emit.aln), [`bench/verify/codec/`](../../bench/verify/codec/), `make verify-codec`):** Follow [`docs/designs/compiler/alien-vec-tails-alias-design.md`](../designs/compiler/alien-vec-tails-alias-design.md) when designing new verified wire or compression encoders. `bench/verify/codec/` proves the full LZ4 block round-trip and Zstd repeat-offset invariants over extracted `lib/codec_emit.aln`, while checked wire modules (`dns_checked`, `tls13_checked`, `ws_checked`) reuse its checked span helper (`codec_emit/check-lit-span`). Pair every new security-critical wire validator with mechanical `alien-lean` extraction (`@alien-proof: extracted`), exact error-code / round-trip theorems, and a real-production planted-fault mutant suite (`test-*-mutants.aln`).

## 4. Hardware Leaves, Translation Validation, Crypto CT & Trust Oracles

- **Dual-Body Verified Hardware Leaves ([`docs/verified-hardware-leaves.md`](../verified-hardware-leaves.md)):** Pair every fast SIMD/hardware leaf across Crypto, Audio RT, Mobile Media, ML/ML Mobile, and Typed Alien-S with an extractable pure reference body under [`bench/verify/alien_s/DualBodyLeafContract.lean`](../../bench/verify/alien_s/DualBodyLeafContract.lean) and run `make verify-hw-leaves` ([`tools/scripts/verify_hw_leaves.aln`](../../tools/scripts/verify_hw_leaves.aln)).
- **Per-Compile Translation Validation (`--verify-compile`, [`docs/translation-validation.md`](../translation-validation.md)):** Backed by `build/alien-tv`, `make verify-tv`, `make test-tv`, `make verify-tv-x86`, `make test-tv-x86`, and `make verify-tv-validators` (Lean 4.36.0 x86-64 ELF64 Stage-3 binder + proved Rideau-Leroy `check_alloc` and origin-map `check_reshape` validators; see [`tv-for-optimizers.md`](tv-for-optimizers.md) for the optimizing-agent workflow and [`docs/designs/compiler/alien-tv-x86-validators-design.md`](../designs/compiler/alien-tv-x86-validators-design.md) for design details).
- **Constant-Time Crypto & Security Gates:** Validate constant-time invariants via `build/alien-ir-verify --ct-check` / `--ct-leaf` and `make verify-crypto` (31 crypto proof files under `bench/verify/crypto/` plus shared `AlienPrelude.lean` = 32 files, OpenSSL/Wycheproof-style differential checks, CT-taint audits, leaf audits), preserve external-audit honesty disclaimers ([`docs/designs/crypto/crypto-audit-scope.md`](../designs/crypto/crypto-audit-scope.md)), and coordinate edits to `docs/cryptography.md` with the crypto owner.
- **Trust Hardening & Fast Parallel Runs:** Follow [`docs/designs/compiler/alien-trust-oracle-design.md`](../designs/compiler/alien-trust-oracle-design.md) for incremental cache soundness, verdict sidecars, and planted-fault mutation gates across `tools/{verify,lean,ir_verify}/`. Run full proofs in parallel with `make verify VERIFY_JOBS=16` and confirm zero unwired proofs with `make check-test-hygiene`.
