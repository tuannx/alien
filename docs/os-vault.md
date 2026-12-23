<a id="alienkey-credential-vault-os_vault_"></a>
# AlienKey Credential Vault (`os.vault_*`)

> **Related docs:** [AlienOS Guide](os.md) · [AlienOS Desktop](os-desktop.md) · [Cryptography](cryptography.md) · [Verification & Security](verification-and-security.md) · [Historical Design Specs](designs/os/alien-os-vault-v2-pq-design.md)

AlienKey (`vaultd` domain `18`, `alien-key` domain `19`, TCB consent overlays domain `14`) is AlienOS's capability-isolated credential vault and blind agent authorization service. It isolates raw secrets from application domains, enforces explicit user consent for autofill and agent grants, supports hardware `UV = 1` unlock (qualified in desktop synthetic/harness mode), and implements post-quantum hybrid multi-device sync (`AOSVLTSYNC2`, qualified in lab/harness suites).

## Core Architecture

- **Strict Isolation & Device-Local Boundary:**
  - `vaultd` (`dom = 18`) has zero ambient network authority (`SINK-LOCAL`) and consumes cryptographic primitives read-only through [`lib/crypto.aln`](../lib/crypto.aln), [`lib/crypto_safe.aln`](../lib/crypto_safe.aln), [`lib/crypto_p256.aln`](../lib/crypto_p256.aln), [`lib/crypto_mlkem.aln`](../lib/crypto_mlkem.aln), [`lib/crypto_mldsa.aln`](../lib/crypto_mldsa.aln), [`lib/argon2.aln`](../lib/argon2.aln), and [`lib/webauth.aln`](../lib/webauth.aln) (`CRYPTO_HITS = 0`).
  - OS secrets (`CAT-OS`), SSH private keys, and device-bound `BE = 0` passkeys remain strictly device-local and are never exported or synced. Portable kinds (app logins and tokens, site passwords, TOTP seeds, API keys) are eligible only for AEAD-encrypted backup (`AOSVLTBK1`) and sync (`AOSVLTSYNC1`/`AOSVLTSYNC2`).
  - TOTP seeds are never revealed in plaintext via `VLT-OP-REVEAL` (returning only the current-step code).
- **Container Formats (`AOSVLT1` / `AOSVLT2`) & Desktop Footprint:**
  - `AOSVLT2` separates pre-unlock hardware factor metadata (`v2_hdr_unwrapped`), core encrypted records, and post-unlock sync state (`v2_ext_ct`), authenticated atomically with a trailing `header_tag` and digest-bound A/B CAS persistence.
  - Supports COSE-verified hardware `UV = 1` unlock (`lib/os/vault_hw_uv.aln`, tested via synthetic CTAP fixtures on desktop), emergency recovery kits (`AOSVLT-RK1`), and compact Wasm32 desktop bundles (`vaultd.wasm` `115.6 KiB` gz9, PQ variant `126.6 KiB` gz9, `alien_key.wasm` `6.1 KiB` gz9 per [`bench/alien_os/alienvault_results.json`](../bench/alien_os/alienvault_results.json)).
- **Post-Quantum Hybrid Multi-Device Sync (`AOSVLTSYNC2`):**
  - Combines ephemeral `X25519` and FIPS 203 `ML-KEM-768` via dual-PRF HKDF + `AES-256-GCM-SIV` epoch wrapping, plus dual-signed `Ed25519 + ML-DSA-65` membership quorum finality.
  - Fresh v2.1 vaults start at `MIG-2` (`pq_enforced = 1`) from genesis; transitioning v2.0 vaults use a single-epoch classical-signed Step A bridge (`MIG-0 -> MIG-1`) before latching `pq_enforced = 1` (`MIG-2`) irreversibly.
  - Under non-equivocating honest majority members (`f = 0`), strict-majority quorum certificates provide unique finality; under `f >= 1` Byzantine equivocators, observing two conflicting valid certificates within the retained checkpoint window rejects the fork (`ERR_FORK`) and persists fail-closed `sync_halted = 1` until explicit user-authorized fresh-vault rotation (`PQ-6`).

## Verification & Quickstart

```sh
export PATH="$PWD/build:$PATH"
make test-os-vault       # Vault core, blind agent auth, hardware UV & sync suites
make verify-alienvault   # Init-only Lean 4.36.0 access & PQ sync proofs (0 sorry)
```

## Architecture & Historical Design Docs

- [AlienKey v2.1 Post-Quantum Hybrid Amendment (`AOSVLTSYNC2`)](designs/os/alien-os-vault-v2-pq-design.md): Mandatory `X25519 + ML-KEM-768` epoch wrapping, `Ed25519 + ML-DSA-65` quorum finality, and anti-downgrade ratchet.
- [AlienKey v2 Design Amendment (`AOSVLT2`)](designs/os/alien-os-vault-v2-design.md): Zero-leakage import/export, emergency recovery (`AOSVLT-RK1`), COSE hardware `UV = 1` unlock, and E2E multi-device delta sync.
- [AlienKey v1 Core Vault Design (`AOSVLT1`)](designs/os/alien-os-vault-design.md): Original domain isolation, blind agent authorization, and v1 container specification.
