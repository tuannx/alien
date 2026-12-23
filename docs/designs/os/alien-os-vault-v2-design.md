# AlienKey v2 Design Amendment: Zero-Leakage Portability, Hardware UV=1 Unlock & E2E Encrypted Sync

- **Status:** approved (v6.1, workstream-lead decision per [`docs/design-review.md`](../../design-review.md) Section 2).
- **Amends:** [`docs/designs/os/alien-os-vault-design.md`](alien-os-vault-design.md) (v6.1, Waves `av-0..av-4` landed; explicitly amends v1 Section 3.1 so `CRED-KIND-SITE-TOTP (10)` seeds remain non-revealable via `VLT-OP-REVEAL` while being eligible for AEAD-encrypted `AOSVLTBK1` backup and `AOSVLTSYNC1` sync)

---

## 1. Architecture, Scope, Container Format & Non-Regression Contract

- **Scope:** Adds three strictly opt-in, zero-cold-delta v2 capabilities to AlienKey (`dom = 1` kernel authority / `dom = 18 vaultd` / `dom = 19 alien-key` / `dom = 14` TCB overlays) while preserving full v1 `AOSVLT1` readability:
  1. **Zero-Leakage Confined Import/Export & Emergency Recovery Kit (`lib/os/vault_import.aln`)**
  2. **COSE-Verified Hardware Unlock & Single-Use `UV = 1` Passkeys (`lib/os/vault_hw_uv.aln`)**
  3. **Zero-Knowledge Authenticated E2E Multi-Device Delta Sync (`lib/os/vault_sync.aln`)**
- **Strict Non-Regression & Isolation Guarantees:**
  - **Zero edits** to protected sets (`src/`, `.github/workflows/`, `lib/crypto*`, `lib/argon2.aln`, `lib/webauth.aln`, `lib/os/access*`, `lib/os/fs_*`, `lib/os/net_access.aln`, `lib/os/ui_access.aln`, `lib/os/dev_access.aln`, `lib/os/boot_access.aln`, `lib/os/sys.aln`, `lib/os/vault_access.aln`, `bench/verify/os/`).
  - **`CRYPTO_HITS = 0`:** strictly read-only imports of `crypto`, `crypto_safe`, `crypto_p256`, `argon2`, `webauth`; all entropy originates strictly from injected `VaultRngPort`.
  - **`0 B` cold delta** on all headless/Stage-1 profiles (`T0`, `T1`, `T1-Enc`, `T1-TLS`, `T1-UDP`, `Stage 1`), cold standalone `AlienBrowser`, and the v1 `vaultd.wasm` (`<= 170 KiB` gz9) desktop bundle.
- **Device-Local Non-Exportable Boundary & Explicit v1 Section 3.1 TOTP Amendment:**
  - `CAT-OS` (`kinds 1..5`), SSH private keys (`kind = 4`), and v1 `BE = 0` Passkeys (`kind = 9`) are **strictly device-local**: NEVER exported in `AOSVLTBK1`, NEVER replicated in `AOSVLTSYNC1`, NEVER imported from external formats, and NEVER assigned a `sync_uid`.
  - Eligible portable/replicated kinds are strictly `{6 App Login, 7 App Token, 8 Site Password, 10 Site TOTP, 11 Site API Key}`.
  - **Explicit v1 Section 3.1 Amendment for `CRED-KIND-SITE-TOTP (10)`:** TOTP seeds remain strictly non-revealable via `VLT-OP-REVEAL` (returning only the single current-step OTP code), and are permitted inside AEAD-encrypted `AOSVLTBK1` backups and `AOSVLTSYNC1` sync frames (never plaintext).
- **`AOSVLT2` Wire Container & Pre-Unlock Separation:**
  - Distinct magic `"AOSVLT2\0"` (8 B) || `version: u32 = 2` so unmodified v1 `AOSVLT1` decoders fail closed cleanly (zero silent downgrade).
  - Three sections committed atomically under `VaultStoreLock` + digest-bound A/B CAS:
    1. **Core `AOSVLT1`-equivalent header + `dir_ct` + encrypted entry records** (when `hw_required == 1`, core `wrapped_vmk` is zeroed/retired and passphrase-only unlock is denied by Root `V2-5`).
    2. **Pre-unlock header extension (`v2_hdr_unwrapped`, `<= 32 KiB`, readable while LOCKED):** carries `hw_required: u8 (0|1)`, `rk1_gen: u32`, `hw_factors[]` (`factor_id, rp_id, cred_id, hw_alg, hw_pub_key, counter_policy, last_hw_sc, kdf_mem, kdf_passes, kdf_lanes, kdf_salt, prf_salt, wrap_nonce, wrapped_vmk, active`), and optional `rk1_wrap(wrap_nonce, wrapped_vmk)`.
       Revoking a hardware factor immediately clears its `wrapped_vmk` (`""`) in `v2_hdr_unwrapped`.
       Mutable fields (`last_hw_sc`, `active`) are NOT placed in per-factor wrap AAD; instead, full `v2_hdr_unwrapped` is authenticated by outer `header_tag` immediately after VMK unwrap and strictly BEFORE `v1-Root 18` installs VMK.
       Disclosed offline residuals: (a) without `PREREQ-KS` hardware counters, offline storage rollback can rewind `last_hw_sc` alongside the whole image; (b) an offline attacker holding a *pre-revocation* disk snapshot plus a revoked hardware factor and passphrase can still unwrap the old `VMK` until `vlt-store-rotate-passphrase!` rotates to fresh `VMK'`.
    3. **Post-unlock encrypted extension (`v2_ext_ct`, `<= 256 KiB`, sealed under `ext_slot = gcm-siv256-slot-key-derive(vmk_slot, "AOSVLT2-EXT-V1")` with AAD `"AOSVLT2-EXT-AAD\0" || vault_uuid || u64_le(vault_gen)`):**
       carries `VaultSyncState` (`sync_enrolled, sync_reconcile_pending, epoch_finalized, epoch_ack_sent, primary_dev_id, own_device_id, own_ed_sk, own_x_sk, own_seq, own_last_frame_sha256, min_sync_epoch, epoch_key_id, epoch_sync_key, active_ctrl_digest, parent_ctrl_digest, sync_group, epoch_acks, peer_watermarks, peer_frontiers, entry_clocks, tombstones <= 256, tombstone_floor_hlc, sync_outbox <= 32`).
       Worst-case max fill (`~208 KiB`) fits strictly within `256 KiB`.
  - Trailing 16-byte `header_tag` derived via `"AOSVLT2-HDR-AUTH"` (distinct from v1 `"AOSVLT1-HDR-AUTH"`) over `canonical_hdr || v2_hdr_unwrapped || sha256(dir_ct) || sha256(records) || sha256(v2_ext_ct)` authenticates the complete `AOSVLT2` image atomically.
- **Declassification Path 5 & TCB Secret Custody (`PREREQ-REG-V2`, `PREREQ-SHELL-V2`, `PREREQ-CTAP`, `PREREQ-NET-SYNC`):**
  - `dom = 18` retains `has_net_grant_vaultd = 0` (`G12`) and `SINK-LOCAL (1)`.
  - **Path 5 (Authenticated Ciphertext Egress):** Kernel-gated `svc-vault-cipher-egress` releases ONLY AEAD-encrypted `AOSVLTBK1` directly to a kernel-staged user-picked `FileCap` (`dom = 3` files broker; never through confined `dom = 19`) or signed+AEAD `AOSVLTSYNC1` frames to an opt-in untrusted sync transport broker (`PREREQ-NET-SYNC`).
  - **Import/Restore Staging & TCB-Only Secret Entry (`dom = 14`):** Import/restore bytes enter `dom = 18` via kernel-staged read-only buffer `svc-vault-import-stage` (`<= 4 MiB`), bound by `sha256(input_bytes)` into the burned receipt. Backup passphrases and `AOSVLT-RK1` recovery kits are entered/displayed strictly inside `dom = 14` TCB overlays (`dom = 19` never receives them).
  - **CTAP Transport Boundary (`PREREQ-CTAP`):** On native `T3-HW`, hardware assertions and `prf_out_32` arrive strictly from the audited kernel/HAL HID-CTAP broker (never from `dom = 19`). All named prerequisites fail closed `ERR_NOSYS` on unconfigured native targets until co-signed (exercised live in `T2-Testbed` in v2).

---

## 2. Cryptographic Domain-Separation Registry (v1 + v2, Strictly Prefix-Free)

- **v1 labels (unchanged, verified against `lib/os/vault_store.aln`):** `"alien.vault.v1.kek"` / `"AOSVLT1-KEK\0"`, `"AOSVLT1-VMK-WRAP\0"`, `"AOSVLT1-HDR-AUTH"`, `"AOSVLT1-DIR"`, `"AOSVLT1-ENTRY\0"`, `"entry:..."`.
- **v2 header authentication & receipt transcript:**
  - `AOSVLT2` outer `header_tag` slot: `gcm-siv256-slot-key-derive(vmk_slot, "AOSVLT2-HDR-AUTH")`.
  - v2 action receipt digest: `"AOSVLT2-ACT\0" || u64(boot) || u64(lock_ep) || u64(caller_dom) || u64(caller_gen) || u32(v2_op) || payload_digest[32] || aux_digest[32]`.
- **v2 backup & recovery labels:**
  - Passphrase backup KEK: `HKDF-SHA256("alien.vault.v2.bk.pass", raw_kdf_32, "AOSVLTBK1-PASS\0" || canonical_bk_hdr, 32)`.
  - Recovery-key backup KEK: `HKDF-SHA256("alien.vault.v2.bk.rk1", rk1_32, "AOSVLTBK1-RK1\0" || canonical_bk_hdr, 32)`.
  - Recovery-key live-VMK wrap: `HKDF-SHA256("alien.vault.v2.vmk.rk1", rk1_32, "AOSVLT2-RK1-VMK\0" || vault_uuid || u32(rk1_gen), 32)`, static AAD `"AOSVLT2-RK1-WRAP\0" || vault_uuid || u32(rk1_gen)`.
  - `AOSVLT-RK1` checksum: `SHA-256("AOSVLT-RK1-CHK\0" || rk1_32)`.
- **v2 hardware unlock labels:**
  - Hardware KEK: `HKDF-SHA256("alien.vault.v2.hwkek", raw_kdf_32 || prf_out_32, "AOSVLT2-HW-KEK\0" || vault_uuid || u32(factor_id) || kdf_salt || prf_salt, 32)`.
  - Hardware VMK wrap static AAD: `"AOSVLT2-HW-WRAP\0" || vault_uuid || u32(factor_id) || sha256(cred_id) || sha256(hw_pub_key) || u32(kdf_mem) || u32(kdf_passes) || u32(kdf_lanes) || kdf_salt || prf_salt`.
- **v2 authenticated sync & extension labels:**
  - Extension block slot: `gcm-siv256-slot-key-derive(vmk_slot, "AOSVLT2-EXT-V1")`, AAD `"AOSVLT2-EXT-AAD\0" || vault_uuid || u64(vault_gen)`.
  - Per-sender epoch subkey (AES-256-GCM-SIV): `HKDF-SHA256("alien.vault.v2.sync.sub", epoch_sync_key_32, "AOSVLT2-SYNC-SUB\0" || vault_uuid || u64(sync_epoch) || sender_dev_id, 32)` (temporary `GcmSiv256SlotKey` wiped immediately; max `1,048,576` frames per sender per epoch; fresh 12-byte `VaultRngPort` nonce per frame).
  - Epoch key wrap per surviving member (ephemeral X25519 + AES-256-GCM-SIV, rejecting RFC 7748 all-zero shared secret): `wrap_key = HKDF-SHA256("alien.vault.v2.sync.wrap", x25519(ephem_sk, member_x_pk), "AOSVLT2-SYNC-WRAP\0" || vault_uuid || u64(new_epoch) || ephem_pub || member_dev_id, 32)`, AAD `"AOSVLT2-SYNC-WRAP-AAD\0" || vault_uuid || u64(new_epoch) || member_dev_id`.
  - Sync frame AAD: `"AOSVLTSYNC1\0" || u32(1) || vault_uuid[16] || device_id[16] || u64(device_seq) || u64(sync_epoch) || epoch_key_id[32] || prev_frame_sha256[32] || sync_uid[16] || nonce[12]`.
  - Sync frame Ed25519 signature transcript: `"AOSVLTSYNC1-SIG\0" || frame_aad || aead_ct`.
  - Sync group control Ed25519 signature transcript: `"AOSVLTSYNC1-CTRL\0" || ctrl_body`.
  - Epoch ACK Ed25519 signature transcript: `"AOSVLTSYNC1-ACK\0" || vault_uuid || u64(epoch) || ctrl_digest`.

---

<a id="3-pure-v2-decision-kernel--lean-4-proof-plan-libos_vault_v2_accessaln"></a>
## 3. Pure v2 Decision Kernel & Lean 4 Proof Plan (`lib/os/vault_v2_access.aln`)

Zero imports, pure `fx*` scalar arithmetic (`--caps none --strict-types`), **11 extracted roots (`V2-1..V2-11`)** extracted byte-for-byte into `bench/verify/vault/OsVaultV2Extracted.lean` and universally proved by **17 theorems (`V2_1..V2_17`)** in `bench/verify/vault/OsVaultV2Safety.lean`.
Proofs use standard Lean axioms only (`propext`, `Quot.sound`, `Classical.choice`; `0 sorry`, `0 sorryAx`, `0 custom axioms`, `0 native_decide`, `-DwarningAsError=true`) and are wired into `VAULT_LEAN_FILES` and `make verify-alienvault`:

- **Op Codes:** `VLT-OP-IMPORT = 128`, `VLT-OP-EXPORT = 256`, `VLT-OP-RK1-UNLOCK = 512`, `VLT-OP-RESTORE = 1024`, `VLT-OP-PASSKEY-UV1 = 2048`, `VLT-OP-SYNC-GROUP = 4096`.
- **Shared Private Receipt Helper (`os-vlt-v2-action-receipt-ok`):** Enforces all 14 receipt invariants (`rcpt_valid == 1`, `rcpt_unused == 1`, `rcpt_consumer_dom == 18`, `rcpt_target_kind == 7`, `rcpt_op == expected_op`, `rcpt_action_match == 1`, `rcpt_digest_match == 1`, `rcpt_boot_eq == 1`, `rcpt_lock_ep_eq == 1`, `rcpt_disp_ep_eq == 1`, `rcpt_decision == 1`, `valid_id(now_ms)`, `valid_id(rcpt_exp_ms)`, `now_ms <= rcpt_exp_ms`).
- **Root `V2-1` (`os-vlt-v2-import-ok` -> `V2_1`):** `caller_dom == 19`, `caller_untrusted == 0`, `unlocked == 1`, `in_bytes in [1..4194304]`, `repl_count in [0..192]`, `local_count in [0..64]`, `own_reserved in [0..192]`, `own_quota in [0..192]`, `add_count in [1..192]`, checked-subtraction `add_count <= 192 - repl_count`, `(sync_enrolled == 0 || (own_reserved <= own_quota && add_count <= own_quota - own_reserved))`, `all_kinds_eligible == 1`,
  `all_delegable_zero == 1`, and `os-vlt-v2-action-receipt-ok(..., expected_op = 128)`.
- **Root `V2-2` (`os-vlt-v2-export-ok` -> `V2_2`):** `caller_dom == 19`, `caller_untrusted == 0`, `unlocked == 1`, `encrypted_only == 1`, `kdf_or_rk1_ok == 1`, `nonexp_excluded == 1`, `key_tcb_entered == 1`, `key_commit_eq == 1`, and `os-vlt-v2-action-receipt-ok(..., expected_op = 256)`.
- **Root `V2-3` (`os-vlt-v2-restore-ok` -> `V2_3`):** `caller_dom == 19`, `caller_untrusted == 0`, `restore_mode in {1 MERGE_UNLOCKED, 2 GENESIS_ABSENT}`, `(restore_mode == 1 && vault_state == 1) || (restore_mode == 2 && vault_state == 0 && store_absent == 1 && new_pass_len in [1..128])`, `in_bytes in [1..4194304]`, `aead_ok == 1`, `kdf_or_rk1_ok == 1`, `key_tcb_entered == 1`, `repl_count in [0..192]`, `local_count in [0..64]`, `own_reserved in [0..192]`,
  `own_quota in [0..192]`, `add_count in [0..192]`, checked-subtraction `add_count <= 192 - repl_count`, `(sync_enrolled == 0 || (own_reserved <= own_quota && add_count <= own_quota - own_reserved))`, `all_kinds_eligible == 1`, `all_delegable_zero == 1`, and `os-vlt-v2-action-receipt-ok(..., expected_op = 1024)`.
  Mandatory post-commit wrapper effects: mint fresh `own_device_id`, set `sync_enrolled = 0`, and latch `sync_reconcile_pending = 1`.
- **Root `V2-4` (`os-vlt-v2-hw-unlock-ok` -> `V2_4`):** Full `v1-Root 6` + `v1-Root 18` invariants PLUS hardware checks:
  - v1 invariants: `valid_ts(now_ms)`, `now_ms < VLT-MAX-ID`, `valid_ts(backoff_until)`, `now_ms >= backoff_until`, `fail_streak in [0..1000]`, `pass_len in [1..128]`, `kdf_ok == 1`, `valid_id(attempt_id)`, `attempt_id == live_attempt_id`, `attempt_state == 1`, `attempt_unused == 1`, `boot_eq == 1`, `lock_ep_eq == 1`, `disp_ep_eq == 1`, `iev_eq == 1`, `broker_gen_eq == 1`, `vault_gen_eq == 1`, `img_dig_eq == 1`, `desktop_state == 1`, `vault_state in {0, 2}`,
    `qstate == 0`, `framed_ro == 0`.
  - Hardware checks: `factor_active == 1`, `sig_verified == 1`, `up_verified == 1`, `uv_verified == 1`, `chal_eq == 1`, `rp_hash_eq == 1`, `prf_len == 32`, `flag_p(counter_strict)`, `hw_sc_prev in [0..U32_MAX]`, `hw_sc_new in [0..U32_MAX]`, `(counter_strict == 0 && hw_sc_new >= hw_sc_prev) || (counter_strict == 1 && hw_sc_new > hw_sc_prev)`.
- **Root `V2-5` (`os-vlt-v2-pass-only-allowed-p` -> `V2_5`):** Passphrase-only unlock is permitted strictly when `hw_required == 0`.
- **Root `V2-6` (`os-vlt-v2-passkey-uv1-admit-ok` -> `V2_6`, Pre-CAS Admit & Burn Cut):** Strictly user-initiated (`caller_dom == 19`, `caller_untrusted == 0`, `is_agent == 0`), `unlocked == 1`, `cred_kind == 9`, `chrome_cdj_built == 1`, `rp_id_match == 1`, `uv_valid == 1`, `uv_unused == 1`, `uv_boot_eq == 1`, `uv_caller_dom == 19`, `uv_lock_ep == live_lock_ep`, `uv_rp_eq == 1`, `valid_id(uv_mono_ms)`, `valid_id(now_mono_ms)`, `uv_mono_ms <= now_mono_ms`,
  `now_mono_ms - uv_mono_ms <= 300000`, `scope_tier == 1`, `max_uses == 1`, `sign_count in [0..U32_MAX - 1]`, and `os-vlt-v2-action-receipt-ok(..., expected_op = 2048)`.
  Atomically burns BOTH receipt AND `VaultUvEvidence` (`uv_unused: 1 -> 0`) before decrypt & CAS.
- **Root `V2-7` (`os-vlt-v2-passkey-uv1-sign-ok` -> `V2_7`, Post-CAS Signing Cut):** Runs AFTER durable `sign_count + 1` CAS commit: `unlocked == 1`, `uv_lock_ep == live_lock_ep`, `valid_id(uv_mono_ms)`, `valid_id(now_mono_ms)`, `uv_mono_ms <= now_mono_ms`, `now_mono_ms - uv_mono_ms <= 300000`, `cas_committed == 1`, `cas_cred_eq == 1`, `sign_count in [0..U32_MAX - 1]`, `cas_new_sc == sign_count + 1`.
- **Root `V2-8` (`os-vlt-v2-sync-wire-admit-ok` -> `V2_8`, Authenticated Contiguous Frame Wire Cut):** `unlocked == 1`, `sig_verified == 1`, `sender_in_group == 1`, `sender_is_self == 0`, `aead_ok == 1`, `uuid_eq == 1`, `epoch_key_eq == 1`, `prev_hash_eq == 1`, `delta_bytes in [1..8192]`, `sync_epoch in [min_sync_epoch..VLT-MAX-ID]`, `sender_epoch_frames in [0..1048575]`, `peer_last_seq in [0..VLT-MAX-ID - 1]`, `dev_seq == peer_last_seq + 1`, `sync_op in {1, 2}`,
  `hlc_ms in [1..VLT-MAX-ID]`, `local_wall_ms in [1..VLT-MAX-ID]`, `hlc_ms <= local_wall_ms + 600000`, `hlc_cnt in [0..65535]`, `hlc_gt_sender_prev == 1`, `applied_delegable == 0`, `(sync_op == 2 || creator_quota_ok == 1)`.
- **Root `V2-9` (`os-vlt-v2-sync-merge-pick` -> `V2_12..V2_16`, Extracted Total-Order Join Comparator):** Pure scalar comparison over `(a_ms, a_cnt, a_op, a_dhi, a_dlo, a_dig)` vs `(b_ms, b_cnt, b_op, b_dhi, b_dlo, b_dig)` (returning `1` iff `a >=_lex b`), universally proved **reflexive (`V2_12`), antisymmetric (`V2_13`), transitive (`V2_14`), total (`V2_15`), and tombstone-dominant at equal `(ms, cnt)` across all devices (`V2_16`)**.
- **Root `V2-10` (`os-vlt-v2-group-op-ok` -> `V2_9`, Initiator Membership Cut):** `caller_dom == 19`, `caller_untrusted == 0`, `unlocked == 1`, `parent_epoch_finalized == 1`, `oob_fp_verified == 1`, `prev_epoch in [0..VLT-MAX-ID - 1]`, `new_epoch == prev_epoch + 1`, `member_count in [1..16]`, `sum_quotas_ok == 1` (`sum_m max(reserved_m, new_quota_m) <= 192`), `x25519_nonzero == 1`, `(parent_members > 2 || is_primary_owner == 1)`, and `os-vlt-v2-action-receipt-ok(..., expected_op = 4096)`.
- **Root `V2-11` (`os-vlt-v2-group-ctrl-recv-ok` -> `V2_10`, `V2_11`, `V2_17`, Receiver Epoch-Control, Binding-ACK Replacement & Certified Winner Adoption):** `unlocked == 1`, `ctrl_sig_verified == 1`, `sender_active_in_parent == 1`, `sender_revoked_by_winner == 0`, `parent_ctrl_digest_eq == 1`, `member_count in [1..16]`, `x25519_nonzero == 1`, `snapshot_digest_ok == 1`, `cur_epoch in [0..VLT-MAX-ID - 1]`, `parent_epoch in [0..VLT-MAX-ID - 1]`,
  `new_epoch in [1..VLT-MAX-ID]`, `(parent_members > 2 || sender_is_parent_primary == 1)`, and ONE of three branches:
  1. `(cur_epoch_finalized == 1 && new_epoch == cur_epoch + 1 && parent_epoch == cur_epoch)` (normal advance strictly from finalized parent).
  2. `(cur_epoch >= 1 && cur_epoch_finalized == 0 && ack_sent == 0 && new_epoch == cur_epoch && parent_epoch + 1 == cur_epoch && sibling_beats_current == 1)` (binding-ACK sibling replacement before sending ACK).
  3. `(cur_epoch >= 1 && cur_epoch_finalized == 0 && new_epoch == cur_epoch && parent_epoch + 1 == cur_epoch && winner_has_finality_cert == 1)` (adoption of a parent-quorum-certified winning sibling even if this replica previously ACKed a losing sibling, re-sealing its outbox cleanly).
  - Theorem `V2_17` proves the arithmetic pigeonhole quorum-intersection lemma (`a1 * 2 > n /\ a2 * 2 > n -> a1 + a2 > n`): under non-equivocating parent members persisting `epoch_ack_sent = 1` via A/B CAS strictly before sending `EPOCH-ACK`, any two strict-majority certificates intersect in at least one signer, preventing conflicting sibling finalization.
    Disclosed residual: a compromised parent member signing two conflicting `EPOCH-ACK`s can break finality uniqueness.

---

## 4. Detailed Subsystem Contracts

<a id="41-zero-leakage-confined-importexport--recovery-kit-libos_vault_importaln"></a>
### 4.1 Zero-Leakage Confined Import/Export & Recovery Kit (`lib/os/vault_import.aln`)

- **Hostile-Input Budgets:** Input `<= 4 MiB`, max JSON nesting `<= 16`, replicated pool `<= 192` + local-only `<= 64` (total `<= 256`), every entry validated through `os.vault_abi/vlt-encode-entry-tlv`, only eligible kinds `{6, 7, 8, 10, 11}`, `delegable = 0` forced unconditionally.
- **Importers (zero ZIP/inflate inside `dom = 18`):** `otpauth://totp/` (strictly `16..64 B` decoded seeds via `abi/vlt-base32-normalize`), RFC 4180 CSV (exact labels preserved), Bitwarden JSON (`items[]`), extracted 1Password `.1pux` `export.data` JSON (ZIP unpack outside `dom = 18`), and KeePassXC XML / KDBX4 header metadata validator (full KDBX4 ChaCha20/Salsa20 inner-stream decryption fails closed `ERR_NOSYS` pending `PREREQ-CRYPTO-KDBX4`).
- **Encrypted Backup (`AOSVLTBK1`) & Canonical Recovery Kit (`AOSVLT-RK1`):**
  - `AOSVLTBK1`: `"AOSVLTBK1\0"` (10 B) || `ver: u32 (1)` || `flags: u32` (`bit 1 = rk1_key_mode`; bits `0, 2..31 == 0`) || `vault_uuid[16]` || `kdf_mem: u32` || `kdf_passes: u32` || `kdf_lanes: u32` || `salt[16]` || `nonce[12]` || `ct_len: u32` || `aead_ct` (full header prefix as AAD; pre-allocation `CS-V1` KDF ceilings; strictly excludes `CAT-OS`, SSH `4`, and Passkeys `9`).
  - `AOSVLT-RK1`: 32 random bytes -> `52` unpadded RFC 4648 Base32 chars (4 trailing pad bits strictly `== 0`) + `4` check chars (`20` MSB of `SHA-256("AOSVLT-RK1-CHK\0" || rk1_32)`) = exact `56 = 8 x 7` uppercase `[A-Z2-7]` chars (`AOSVLT-RK1-XXXXXXX-...`); explicitly disclosed as a break-glass single-factor recovery path entered/displayed strictly in `dom = 14` TCB overlay and routed through `v1-Root 6` + `v1-Root 18`.

<a id="42-cose-verified-hardware-unlock--single-use-uv--1-passkeys-libos_vault_hw_uvaln"></a>
### 4.2 COSE-Verified Hardware Unlock & Single-Use `UV = 1` Passkeys (`lib/os/vault_hw_uv.aln`)

- **Enrollment, Revocation & `hw_required` Mode:** Stores COSE `Ed25519` or `P-256` public key, `rp_id`, `cred_id`, `counter_policy` (`0` counterless / `1` strict monotonic), `last_hw_sc`, KDF params, `prf_salt`, `wrap_nonce`, `wrapped_vmk` in `v2_hdr_unwrapped`.
  Revoking a factor immediately clears its `wrapped_vmk` to `""`.
  When `hw_required == 1`, core v1 passphrase-only `wrapped_vmk` is retired and passphrase-only unlock is refused by Root `V2-5`.
  Passphrase/VMK rotation atomically re-wraps or revokes every enrolled factor and `rk1_wrap` (`rk1_gen += 1`).
- **Unlock Flow (`vlt-hw-begin-unlock` -> `vlt-hw-complete-unlock`):** `dom = 1` opens single-flight `VaultUnlockAttempt` (`v1-Root 6`) + mints fresh 32-byte `hw_challenge`.
  `dom = 18` verifies `authData` `rpIdHash`/`UP`/`UV`/`sign_count`, `clientDataJSON` challenge, and cryptographic Ed25519/P-256 signature against `hw_pub_key`; evaluates Root `V2-4`; derives `KEK_hw` and unwraps `VMK` (wiping `KEK_hw` immediately);
  verifies `AOSVLT2` `header_tag` over `v2_hdr_unwrapped`; passes `v1-Root 18` install fence FIRST; and THEN durably persists `last_hw_sc` in `v2_hdr_unwrapped`.
- **Per-RP Hardware UV Ceremony & Split-Cut `UV = 1` Passkey Assertion:** Post-unlock `vlt-hw-verify-rp-uv` verifies a fresh hardware UV assertion for target `rp_id` and mints single-use kernel `VaultUvEvidence(boot_id, lock_ep, caller_dom=19, rp_id_sha256, mono_ts_ms, unused=1)` (disclosed `<= 300,000 ms` CTAP `pinUvAuthToken`-style window).
  Pre-CAS Cut (Root `V2-6`) validates & atomically burns BOTH the `VLT-OP-PASSKEY-UV1 (2048)` receipt AND `VaultUvEvidence` before decrypt, then commits durable `sign_count + 1` CAS.
  Post-CAS Cut (Root `V2-7`) verifies CAS + live `lock_ep` + UV freshness right before signing `authenticator_data(flags=0x05, UP=1|UV=1) || client_data_hash` (`dom = 5` chrome-built `clientDataJSON`).

<a id="43-zero-knowledge-authenticated-multi-device-sync-libos_vault_syncaln"></a>
### 4.3 Zero-Knowledge Authenticated Multi-Device Sync (`lib/os/vault_sync.aln`)

- **Group Membership, Parent-Quorum Finality & Binding-ACK Replacement:**
  - `VaultSyncGroup` stores authenticated members `(device_id[16], ed25519_pub[32], x25519_pub[32], active, entry_quota, reserved_slots)` + `primary_dev_id` + `sync_epoch` + `epoch_finalized` + `epoch_ack_sent` + `epoch_key_id` + `epoch_sync_key` + `active_ctrl_digest` + `parent_ctrl_digest` + `epoch_acks`.
  - Adding/revoking requires Root `V2-10` (`VLT-OP-SYNC-GROUP = 4096` receipt + OOB fingerprint verification + **`parent_epoch_finalized == 1`**); receivers verify Root `V2-11` (`os-vlt-v2-group-ctrl-recv-ok`, checking exact `parent_ctrl_digest_eq == 1`).
  - **Parent-Quorum Finality & Explicit 0/1/2-Member Semantics (`V2_17`):** Genesis epoch `0` and `parent_members == 1` finalize immediately (`epoch_finalized = 1`).
    For `parent_members == 2`, epoch transitions are linearized strictly by `primary_dev_id`'s signed control (finalizing upon installation; if the primary is permanently lost, `AOSVLT-RK1` local re-bootstrap creates a fresh single-member genesis group at `epoch = 0` with a new `vault_uuid` and rotated `VMK'`, revoking the lost primary cleanly).
    For `parent_members >= 3`, an epoch `e` finalizes strictly upon collecting signed `EPOCH-ACK(e, ctrl_digest)` from a strict majority (`> floor(parent_members / 2)`) of `parent.members`.
    Every replica MUST durably commit `epoch_ack_sent = 1` via A/B CAS BEFORE transmitting `EPOCH-ACK` on the wire.
    A replica that ACKed a losing sibling rejoins cleanly via `V2-11` Branch 3 upon receiving the winning sibling's parent-quorum finality certificate, re-sealing its outbox under the winner.
  - **Unfinalized Outbox Preservation & Cap:** While `epoch_finalized == 0`, outgoing data frames created during that epoch are NEVER pruned from `sync_outbox` and never advance `tombstone_floor_hlc`; if `len(sync_outbox) >= 32` while unfinalized, new local replicated writes fail closed with `ERR_LIMIT` until epoch finalization completes.
    On sibling replacement or certified-winner adoption, every frame in `sync_outbox` is re-sealed & re-signed under the winning epoch key (`seq = 1..k`) with fresh `VaultRngPort` nonces.
- **Restore Re-Enrollment, Causal-Frontier Compaction & Causally-Safe 192-Entry Quotas:**
  - Restored vaults start detached (`sync_enrolled = 0`, `sync_reconcile_pending = 1`, outbound sync blocked) until explicit OOB pairing adds the fresh `own_device_id`, transfers the retired old `device_id`'s retained slot attribution to the new `own_device_id`, revokes the old `device_id`, and reconciles the group's snapshot + `tombstone_floor_hlc`.
  - **Causally-Safe Slot Reclamation (`reserved_slots = live_created + uncompacted_tombstones_created <= entry_quota`):** Every active member holds a creation quota (`sum_m max(reserved_m, entry_quota_m) <= 192`, checked on epoch rebalance; over-quota debt blocks new creates until compacted; revoking a member transfers its retained `sync_uid`s' slot attribution to the epoch initiator).
    A deleted `sync_uid`'s quota slot stays reserved until causal-frontier compaction past `tombstone_floor_hlc` (when every active member has contiguously acknowledged every active sender past the tombstone's `(hlc_ms, hlc_cnt)`), making delete-reuse-resurrection overflow mathematically impossible.
    Incoming `UPSERT`s are evaluated against the creator's quota for the frame's `sync_epoch`; if a frame temporarily exceeds the receiver's local `reserved_slots` only due to lagging compaction acks, it enters the bounded `<= 16` deferred hold queue until causal frontier acks catch up (never stalling the contiguous sender chain).
    Genuinely over-quota frames fail closed in Root `V2-8`.
    If `tombstones` reaches `256` before compaction can advance, new deletes fail closed (`ERR_LIMIT`).
  - Disclosed residuals: revoked devices retain previously decrypted secrets; a compromised parent member signing conflicting `EPOCH-ACK`s can break finality uniqueness; relay observes `vault_uuid`/`device_id`/frame counts/timing; fork detection holds upon eventual authenticated peer digest exchange (indefinite 100% relay suppression is undetectable until a peer digest crosses).

---

## 5. Wave Plan, Non-Core Deferrals & Verification Gates

- **Deferred Non-Core Integration Invariants (per `docs/design-review.md` Section 2):** `V2-NC1` (`PREREQ-CRYPTO-KDBX4` & host `.1pux` ZIP unpack), `V2-NC2` (`PREREQ-REG-V2`, `PREREQ-SHELL-V2`, `PREREQ-CTAP`, `PREREQ-NET-SYNC`, fail-closed `ERR_NOSYS`), `V2-NC3` (Python/OpenSSL preflight `[SKIP]`), `V2-NC4` (revoking last hardware factor when `hw_required == 1` retains break-glass RK1 path; settled by `av2-2` test).
- **Wave `av2-0` (Pure v2 Decision Kernel & Lean 4.36.0 Proofs):** `lib/os/vault_v2_access.aln` (11 roots `V2-1..V2-11`) -> `bench/verify/vault/OsVaultV2Extracted.lean` + `bench/verify/vault/OsVaultV2Safety.lean` (17 universal theorems `V2_1..V2_17` incl. pigeonhole quorum finality `V2_17`, wired into `Makefile` `VAULT_LEAN_FILES` + `verify-alienvault`).
- **Wave `av2-1..av2-3` (`lib/os/vault_{import,hw_uv,sync}.aln` + `tests/os/run_os_vault_v2_test.aln`):** Wired into `Makefile` `test-os-vault` and `verify-alienvault`, covering `test-rk1-survives-hw-unlock-and-enroll`, `test-restore-rotates-dev-id-and-blocks-outbound-sync`, `test-parent-quorum-binding-ack-prevents-dual-finality`, `test-unfinalized-outbox-cap-and-reseal`, `test-reserved-slot-blocks-resurrection-overflow`, `test-tombstone-cap-fails-closed`,
  `test-causal-frontier-no-premature-noop`, `test-revoked-factor-zeroizes-wrapped-vmk`, `flags=0x05` independent OpenSSL verification, and `0 B` cold modularity.
