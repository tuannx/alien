# AlienOS Boot, Packages & Keystore: Post-v1 Amendments (User-Factor Keystore, Dynamic Store-Signed Install & Operational Hardening)

- **Status**: approved v1.2 (Round-2 design review resolutions integrated per `docs/design-review.md`; extends approved v1.20 [`docs/designs/os/alien-os-boot-pkg-keystore-design.md`](alien-os-boot-pkg-keystore-design.md) without weakening any v1 invariant, wire format, or tier closure).
- **Hard Boundaries**:
  - **Zero crypto-owned edits (`CRYPTO_HITS = 0`)**: reuses read-only [`lib/crypto.aln`](../../../lib/crypto.aln) (`c/ct-eq`, `sha256`), [`lib/crypto_safe.aln`](../../../lib/crypto_safe.aln) (`cs/derive-subkey`, `cs/aes256-gcm-siv-seal/open`, opaque `GcmSiv256Key`), [`lib/crypto_mldsa.aln`](../../../lib/crypto_mldsa.aln), and [`lib/argon2.aln`](../../../lib/argon2.aln) (`argon2id`, `Argon2Limits`).
  - **Zero `T0` / `T1` / v1 `Stage 1` / `T2-noTPM` bloat**: all post-v1 modules are strictly opt-in for their target profiles (`T2-TPM`, `T3-HW`, or standalone `T3-Wasm` OPFS). v1 `Stage 1`, `T0`, `T1-offline`, `T1-udp`, `T2-noTPM`, and the v1 signed `examples/alien_os/bpk_wasm.aln` demo gain **0 B** of code or crypto.
  - **100% reuse of Lean-proven `lib/os/boot_access.aln` roots**: M5a consumes Lean-proven Roots 20 (`os-ba-backoff-ms`), 21 (`os-ba-ks-use-ok`), 22 (`os-ba-unlock-gate`), and 23 (`os-ba-fresh-accept`); M5b consumes Lean-proven Roots 11 (`os-ba-fs-grant-ok`), 12 (`os-ba-net-grant-ok`), 13 (`os-ba-install-admit-core`), 14 (`os-ba-launch-ok`), and 15 (`os-ba-dom-alloc-ok`); M5c consumes Roots 3, 4, and 10.
  - **Vault & Desktop Shell alignment**: assumes SPINE-2 reserves `dom=18` (`vaultd`, TCB service) and `dom=19` (`alien-vault`, UI app) from `18..31` (pending SPINE-2 ratification). Under Lean-proven Root 21, `vaultd` (`dom=18`) holds a `KeystoreCapRecord` minted by the kernel keystore with `cap_owner = key_owner = 18`, `cap_classes` subset of `{1, 2, 4}`, and `cap_ops` subset of `{1, 2, 4}` (never `key_owner = 0` or `KS-OP-COUNTER/ADMIN-*`); `dom=19` never holds keystore capabilities directly and talks to `vaultd` over typed IPC.

---

## 0. Shared Hardware Freshness Aggregator (`AOSHF-AGG1`) Over Sole v1 `TPM-H-FRESH`

The approved v1.20 TPM 2.0 NV inventory (`lib/os/keystore_tpm_wire.aln`) defines exactly **one** 72-byte freshness NV index (`TPM-H-FRESH = 0x01A1B013`, `store_id = 1`) sealed under the write-locked `AOSPV1` marker.

- **Single-NV Super-Root Aggregator (`AggFreshCoord`)**:
  - Maintains a 3-slot authenticated aggregate `(agg_base, gen_aosk, c_aosk[32], gen_pkg, c_pkg[32], gen_unlock, c_unlock[32])` with aggregate generation `agg_gen = agg_base + gen_aosk + gen_pkg + gen_unlock` (`<= BA-MAX-ID`).
  - **Phase-2 Genesis & Activation Rule**:
    - Pure v1 boots (`agg_enabled = false`) continue using direct `AOSHF1` kind-2 commitments in `TPM-H-FRESH` unchanged.
    - Activating `AOSHF-AGG1` is permitted **ONLY** at Phase-2 factory-reset genesis (setting `agg_base = g0`, initializing `(gen_aosk=1, gen_pkg=0, gen_unlock=0)` so `agg_gen = g0 + 1` matches v1.20 Sections 8.6-8.7!) OR on a confirmed non-trial boot (`slot_state == GOOD`, NEVER during an unconfirmed trial boot so rollback to a v1 predecessor always mounts cleanly!).
  - **Commitment Formula**:
    `agg_commit = sha256("AOSHF-AGG1\x00" || store_uuid[16] || u64_le(agg_base) || u64_le(gen_aosk) || c_aosk[32] || u64_le(gen_pkg) || c_pkg[32] || u64_le(gen_unlock) || c_unlock[32])`.
  - **Cross-Object Reservation Outside B6**:
    - B6 (`HwLockState` / `HwCounterLock`) is held strictly across one single bounded hardware TPM call (never across media I/O!).
    - `AggFreshCoord` holds an explicit cross-object `pending_owner in {0 NONE, 1 PKG, 2 AOSK, 3 UNLOCK}` + `pending_agg_commit` reservation OUTSIDE B6: while `pending_owner != 0`, no other subsystem may `prepare` or displace a durable on-media successor!
    - Transaction order: (1) Acquire `pending_owner`, (2) acquire B6 -> TPM `prepare(agg_commit')` -> release B6, (3) write updated dual-slot (A/B) media copy (`AOSK` mirror authenticated by `KEK_tbl`, OR `PkgRegistry` / `UnlockMeta` authenticated by `AOSHF1` MAC under `FK = cs/derive-subkey(DSK, "AOSHK1\x00freshness")`), (4) acquire B6 -> TPM `commit(agg_gen + 1, agg_commit')` -> release B6, (5) clear `pending_owner = 0`.
  - **Dual-Slot A/B Media & Crash/Indeterminate Reconciliation**:
    - Both `UnlockMeta` and `PkgRegistry` use dual-slot (A/B) atomic persistence so a mid-write power cut NEVER destroys the previous valid copy.
    - If `prepare` or `commit` returns `BE-ST-INDET`, `HwLockState` latches sticky `frozen = true` for the boot and refuses all further anchored mutations (`ERR_STATE`); on media-write failure proven not-issued, `pending_owner` clears after abort + mandatory re-reconciliation; on uncertain media durability, `pending_owner` stays latched (`BOOT-ERR-INDET`) until next-boot Root 23 reconciliation (`ba/os-ba-fresh-accept`) selects the highest `FK`-valid slot matching `hw.cur` or `hw.pend` and rolls forward atomically.
    - `AggFreshCoord` also exposes an `AoskAnchor`-compatible adapter so AlienFS `os.keystore_fs_bridge` seamlessly anchors `AOSK` updates under `AOSHF-AGG1`.

---

<a id="1-amendment-m5a-user-factor-keystore-kc-afu-kc-unlocked--lock-fence-libos_keystore_useraln"></a>
## 1. Amendment M5a: User-Factor Keystore (`KC-AFU`, `KC-UNLOCKED`) & Lock Fence (`lib/os/keystore_user.aln`)

### 1.1 Exact v1.20 `lock_state` Enum (`0..4`) & Separate `unlock_status`
- Preserves v1.20 Section 3.1 / Lean-proven Root 21 `lock_state` (`0..4`) **verbatim**:
  - `0 = NEVER-UNLOCKED` (BFU: neither `KC-AFU` nor `KC-UNLOCKED` live)
  - `1 = UNLOCKED` (ONLY state in which `KC-UNLOCKED = 4` passes Root 21)
  - `2 = LOCKED` (`afu = 1`, `KEK_afu` retained, `KEK_unlocked` wiped)
  - `3 = LOCKING` (barrier state: immediately bumps monotonic `lock_epoch`, drops `KEK_unlocked`, refuses `KC-UNLOCKED` with `ERR_LOCKED`, transitions to `2 LOCKED` once Desktop Shell neutral-lock frame acks)
  - `4 = UNLOCKING-DISPLAY` (Desktop Shell neutral-frame handoff state before `1 UNLOCKED`)
- Separate `unlock_status` tracks exhaustion: `0 = ACTIVE`, `1 = LOCKED_OUT`, `2 = WIPE_REQUIRED`.
- **Stage-1-Only Reset/Recovery Boundary**: Runtime kernel NEVER writes Stage-1-only `ResetIntent` or executes wipes. When `unlock_status` reaches `1 (LOCKED_OUT)` or `2 (WIPE_REQUIRED)`, runtime latches terminal local unlock refusal (`ERR_LOCKED` / `ERR_WIPE_REQUIRED`); exiting `LOCKED_OUT` (when `wipe_on_exhaust = 0`) or executing `WIPE_REQUIRED` occurs exclusively via Stage-1 `W-CEREMONY` physical console recovery/reset.

### 1.2 Opaque Split-Key Derivation (`CRYPTO_HITS = 0`) & Class Separation
- **Zero raw `DSK` exposure**: `KsBroker.dsk` stays an opaque `cs/GcmSiv256Key`, accessed only via `ks-broker-dsk-derive`.
- Given passphrase `pw` and `UnlockMeta` KDF params `(mem_kib, passes, lanes, user_salt[32], user_epoch)`:
  1. Enforce `Argon2Limits` at BOTH enrollment AND decode time:
     - Production floor: `mem_kib >= 16384`, `passes >= 2`, `lanes == 1`, `len(user_salt) == 32`, `tag_len == 32`.
     - Upper DoS ceiling (matching `lib/argon2.aln`): `mem_kib * passes <= 1048576` (`1 GiB-pass`).
     - Test profiles may opt into smaller `mem_kib` ONLY via an explicit non-production `allow_test_kdf = true` flag refused on production profiles.
  2. Compute `pw_tag32 = argon2/argon2id(pw, user_salt, mem_kib, passes, lanes, 32)`.
  3. Derive opaque split-key root: `U_mix = ks-broker-dsk-derive(br, "AOS-UF-SPLIT-V1\x00" || device_id[32] || u32_le(wipe_epoch) || u64_le(user_epoch) || pw_tag32)`.
  4. Derive three opaque `cs/GcmSiv256Key` handles via `cs/derive-subkey`: `K_verify`, `KEK_afu`, `KEK_unlocked`.
  5. Compute `V_tag[16]` as the `AES-256-GCM-SIV` tag of `cs/aes256-gcm-siv-seal(K_verify, nonce = 12 x 0x00, aad = "AOS-UF-VTAG-V1\x00" || u64_le(user_epoch), pt = "")` and compare via `crypto/ct-eq(got_tag, meta.v_tag)`.
- **Explicit class-separation & GC residual disclosure**: `KEK_afu` and `KEK_unlocked` derive from the same `(DSK, pw)` split, so separation rests on RAM lifetime (`KEK_unlocked` dropped on `LOCKING`). Immutable-`str` GC residuals for `pw`/`pw_tag32` are disclosed alongside v1 CS-4; temporary `!i64-vec` buffers use `os.boot_kdf/bpk-kdf-zero-words!`.

### 1.3 `UnlockMeta` Exact Wire Format (160 B), Enrollment Authority & Fail-Before-Verify Unlock
- **Canonical exact 160-byte wire (`"AOSUF1\x00"`, 132 B authenticated body + 12 B random nonce + 16 B `FK` MAC)**:
  - `[0..7)` `"AOSUF1\x00"` (7 B) + `[7]` `u8(ver = 1)` (1 B) + `[8..24)` `store_uuid[16]` (16 B) + `[24..32)` `u64_le(gen_unlock)` (8 B) + `[32..40)` `u64_le(user_epoch)` (8 B) + `[40..48)` `u64_le(fails)` (8 B) + `[48..52)` `u32_le(max_fails [1..1024])` (4 B) + `[52..60)` `u64_le(last_fail_ms)` (8 B) + `[60..64)` `u32_le(backoff_base_ms)` (4 B) + `[64..68)` `u32_le(backoff_cap_ms)` (4 B) + `[68]` `u8(wipe_on_exhaust in 0..1)` + `[69]` `u8(enrolled in 0..1)` + `[70..72)` `u16_le(0)` + `[72..76)` `u32_le(mem_kib)` (4 B) + `[76..80)` `u32_le(passes)` (4 B) + `[80..84)` `u32_le(lanes)` (4 B) + `[84..116)` `user_salt[32]` (32 B) + `[116..132)` `v_tag[16]` (16 B) = **132 B body**; followed by `[132..144)` `nonce[12]` (12 B) + `[144..160)` `fk_mac[16]` (`AES-256-GCM-SIV` tag under `FK` over AAD = body[0..132)).
- **First-enrollment authority**: Transitioning `enrolled = 0 -> 1` requires a one-shot P8 trusted-input enrollment confirmation bound to `(device_id, wipe_epoch, enrolled == 0)` (ordinary IPC is refused `ERR_RIGHTS`), anchored into `AOSHF-AGG1`.
- **Reboot-safe clock & NV headroom pre-reservation**:
  - On every boot with `fails > 0`, `last_fail_ms` is rebased to `boot_now_ms` so `last_fail_ms <= now_ms` always holds for Root 22.
  - Before charging an attempt (Step 3), verify NV pacing headroom `>= 4` writes (covering BOTH fail-charge AND success-reset transactions so a correct final-attempt passphrase never gets locked out by hourly `ERR_LIMIT`!).
- **Strict Unlock Evaluation Order**:
  1. Refuse if `hws.frozen` (`ERR_STATE`) or `UnlockMeta` fails `FK` MAC / `AOSHF-AGG1` Root 23 (`ERR_CORRUPT`).
  2. Evaluate Lean-proven **Root 22 `ba/os-ba-unlock-gate(fails, max_fails, now_ms, last_fail_ms, base_ms, cap_ms, wipe)`** BEFORE touching `fails` or running `Argon2id`: `1` -> `ERR_RETRY` (wait `backoff_ms - (now_ms - last_fail_ms)`), `2` -> `unlock_status = 1 (LOCKED_OUT)`, `3` -> `unlock_status = 2 (WIPE_REQUIRED)`, `-1` -> `ERR_ARG`.
  3. **Fail-before-verify commit**: Increment `fails' = fails + 1, last_fail_ms' = now_ms`, commit via `AOSHF-AGG1` BEFORE verifying `V_tag` (on `BE-ST-INDET`, freeze & refuse; on clean error, refuse with no keys installed).
  4. Verify `V_tag` via `c/ct-eq`:
     - Mismatch -> keep committed `fails'`, return `ERR_AUTH`.
     - Match -> reset `fails = 0, last_fail_ms = 0`, commit via `AOSHF-AGG1`: on `BE-ST-INDET` freeze & install NO keys; on clean transient error retry up to 3x else fail-closed without installing keys; on `BOOT-OK` install opaque `KEK_afu`/`KEK_unlocked`, set `afu = 1`, transition `4 -> 1 (UNLOCKED)`, bump `lock_epoch`.
  - **Disclosed fail-closed residual**: a power cut between Step 3 (`fails' == max_fails`) and Step 4 (`fails -> 0`) leaves `fails == max_fails` on reboot (fail-closed so power cuts never grant free guesses).

### 1.4 Shared `KsBroker` Cap Table, Persistent AAD & `lock_epoch` Barrier (`Root 21`)
- `lib/os/keystore.aln` exports 5 minimal additive hooks sharing the single `KsBroker` cap table and ancestry-revocation tree:
  - `ks-cap-mint-user` (`key_owner == owner_dom`, `classes` subset `{1, 2, 4}`, `ops` subset `{1, 2, 4}`, callable only by kernel/`os.init` during domain bootstrap),
  - `ks-cap-attenuate-user` (attenuates parent scope/classes/ops without widening on the shared ancestry tree),
  - `ks-cap-mint-admin-pkg` (restricted strictly to `owner_dom = 2, key_owner = 0, classes = KC-DEVICE, ops = KS-OP-ADMIN-PKG`),
  - `ks-gate-use-and-burn` (evaluates Lean-proven **Root 21 `ba/os-ba-ks-use-ok`** using live `lock_state, afu, auth_ok`, internal `ancestry-alive-p` and `live-slot-ep`, burning `CAP-FLAG-ONESHOT` BEFORE side effect!),
  - `ks-broker-dsk-derive` (opaque `cs/derive-subkey` off `KsBroker.dsk`).
- `lock_epoch` gates every `KC-UNLOCKED` call as a session barrier (`req_lock_epoch == live_lock_epoch`, else `ERR_LOCKED`).
- Persistent AEAD AAD binds `"AOS-KS-AAD1\x00" || u64_le(caller_dom) || u8(key_class) || u32_le(wipe_epoch) || u64_le(user_epoch) || u32_le(prov_taint) || u32_le(len(label)) || label || u32_le(len(caller_aad)) || caller_aad` (surviving lock/unlock cycles; cross-domain/cross-provenance unsealing fails authentication!). Ephemeral `uf-ks-seal-session` appends `u64_le(boot_id) || u64_le(lock_epoch)` so reboot invalidates retained session ciphertexts even at matching `lock_epoch`, and `run-user-aead` enforces `UserKeystore.boot_id == KsBroker.boot_id` on every call. Nonces are 12-byte random values from `RngCap`.

---

<a id="2-amendment-m5b-dynamic-store-signed-aosa-app-install-publisher-rotation--consent-libos_pkg_installaln"></a>
## 2. Amendment M5b: Dynamic Store-Signed `.aosa` App Install, Publisher Rotation & Consent (`lib/os/pkg_install.aln`)

### 2.1 P2 Bounded Framing, Canonical `AOSPR1` (Superseding Reserved `AOSAPR1`) & Entry + Resource `BlobRef`
- **Strict P2 Auth-Before-Parse**:
  1. Bounded framing reads ONLY outer byte lengths (`aosa1 <= 64 KiB`, `sig <= 54,481 B`, `rot <= 64 KiB`).
  2. Verifies `store_sig_wire` (`kind = 4 APP-STORE`) over `bpk-stmt(4, sha256(aosa1_raw))` against `AOST1` `STORE` anchors (`>= thr_store`) BEFORE decoding `aosa1_raw`.
  3. Decodes `aosa1_raw`, verifies `pub_sig_wire` (`kind = 5 APP-PUBLISHER`) against `pub_keys` (`>= thr_pub`), and verifies **BOTH** every entry payload **AND** every resource payload against their signed `AOSA1` extents & `BlobRef` CIDs before any publication or delivery.
- **Canonical `AOSPR1` Publisher Rotation (`kind = 10`, explicitly superseding v1.20 Appendix B.4 reserved `AOSAPR1`)**:
  - Canonical wire: `"AOSPR1\x00"` (7 B) + `u8(ver = 1)` + `u32_le(len(app_id)) || app_id` + `u64_le(rot_seq)` (`== row.rot_seq + 1`) + `u32_le(device_class)` + `lineage_id[32]` + `old_pub_set_digest[32]` + `new_pub_set_digest[32]` (where `pub_set_digest = sha256("AOSPUB1\x00" || u16_le(thr) || sorted_key_ids)`).
  - Signed via `bpk-stmt(10, sha256(aospr1_wire))` and MUST carry valid `SIG-HYBRID-1` signatures meeting thresholds for ALL THREE: old pinned publisher (`>= thr_old`), new publisher (`>= thr_new`), AND `STORE` (`>= thr_store`), AND `pub_sig_wire` on the new `AOSA1` MUST verify under the exact `new_pub_set_digest`! On commit, `(pub_pin_digest, rot_seq, app_svn_floor, row_class, aosa1_digest)` update atomically against the same live predecessor row.
  - Kinds `4`/`5`/`10` use `os.pkg_install/pkg-sig-verify-stmt-keys` (keeping v1 `lib/os/boot_sig.aln` `0 B` untouched and Stage 1's `bpk-sig-count-doc` closed to kinds `1..3`).

### 2.2 Exact v1.20 Registry Enum (`0/2/4/5`), Durable Reservation & Lean Roots 11/12/13/15
- **Committed registry states matching v1.20 Section 3.1 & Root 13 verbatim**: `0 = REG-NONE`, `2 = REG-INSTALLED`, `4 = REG-REMOVING`, `5 = REG-RETIRED`.
- **Durable `dom_hwm` Consumption Before Consent (`T-RESERVE`, Root 15)**:
  - For fresh installs (`has_row == 0`) AND reinstalls from `REG-RETIRED (5)`, `dom_hwm` advances durably (`dom_id = dom_hwm + 1` via Lean-proven **Root 15 `ba/os-ba-dom-alloc-ok`**) BEFORE exposing `reserved_dom_id` to Desktop Shell P8 consent (guaranteeing `dom_id` is never reused even if consent is cancelled or power cuts!). In-place updates (`row_state == 2`) keep existing `dom_id`.
- **Full Capability-Ceiling Admission & UI-Free `InstallConsentPort`**:
  - `lib/os/pkg_install.aln` has **ZERO imports of `os.ui_*` or `os.init_ui_bridge`** (keeping `T2-TPM` free of UI code). Consent is injected via a pure `InstallConsentPort` callback wired to Desktop Shell P8 strictly on `T3-HW` (headless profiles without an approved consent port fail closed `ERR_RIGHTS`).
  - Consent receipt binds `(op_id, reserved_dom_id, app_id, aosa1_digest, granted_grant_digest, trust_class, consumer_dom=2, boot_id)` BEFORE evaluating:
    1. **Root 11 `ba/os-ba-fs-grant-ok`** on every `FsRequest` against `AOSI1` install FS ceilings,
    2. **Root 12 `ba/os-ba-net-grant-ok`** on every `NetRequest` against `AOSI1` install Net ceilings,
    3. `AOSI1` install ceilings for `n_ks`, `n_ipc`, and `n_ui` requests (rejecting any unpermitted request!),
    4. **Root 13 `ba/os-ba-install-admit-core`** over the verified inputs and existing row (`0`, `2`, or `5`).
  - Registry commits (`2 REG-INSTALLED`, gated by `KS-OP-ADMIN-PKG` held by `dom=2`) atomically under `AOSHF-AGG1` (`KS-FRESH-KIND-PKG = 1`) with `AOSHF1` dual-slot A/B persistence. Every launch/respawn re-evaluates **Root 14 `ba/os-ba-launch-ok`** against the live `REG-INSTALLED (2)` row!
- **Two-Phase Uninstall (`2 -> 4 REG-REMOVING -> 5 REG-RETIRED`)**:
  - Phase 1 commits `4 (REG-REMOVING)` in `AOSHF-AGG1`, immediately blocking all new launches (Root 14 requires `reg_state == 2`) and new capability mints, revoking active caps of `dom_id`, and purging its Spaces; on reboot mid-uninstall, `4 (REG-REMOVING)` resumes cleanup before Phase 2 commits `5 (REG-RETIRED)` preserving `(row_class, app_svn_floor, pub_pin_digest, rot_seq)` permanently.

---

<a id="3-amendment-m5c-operational-hardening-libos_boot_ops_v2aln--libos_wasm_opfs_envaln"></a>
## 3. Amendment M5c: Operational Hardening (`lib/os/boot_ops_v2.aln` & `lib/os/wasm_opfs_env.aln`)

1. **Recovery `SERVICE` Partition Re-Imaging (`lib/os/boot_ops_v2.aln`)**:
   - Requires Stage-1-verified `MODE-RECOVERY` handoff (`boot_choice in {2, 3}` AND `handoff.mode == MODE-RECOVERY`).
   - **Pre-write survivability contract**: BEFORE any destructive erase, pins & verifies the surviving recovery slot is distinct and erase-block-isolated from the target system slot, verifies full target slot (`SIG-HYBRID-1` + Root 3 + V3 `aosh1` + `BlobRef`), and reserves `AOSC` ledger headroom (`N + L + 2 <= BA-MAX-ID` for tooling publication + next-boot `BCB-RESET`).
   - After flash write + flush + byte-exact readback verification, publishes `AOSC` with **`flags` bit 2 (`reset_requested = 4`)** on writable-`AOSC` profiles so Stage 1 arms `PENDING` with trial rollback (never pre-confirming `GOOD`; direct `GOOD` is strictly limited to non-trial `T0`/`T1`/RO media).
2. **Crash-Safe Writer-Credential Rollover (`AOSPV2` Separate Stage-1 Profile)**:
   - v1-provisioned TPM 2.0 indices (`AOSPV1`) are write-locked with empty `authPolicy` and discarded owner auth; v1 TPMs fail closed (`ERR_NOSYS: requires AOSPV2 policy`).
   - **`AOSPV2` Stage-1 Ceremony Rollover** (separate qualified Stage-1 profile; v1 Stage 1 stays `0 B` unchanged): defines change-auth policy branch `PolicySecret(A_ceremony) AND PolicyCommandCode(TPM_CC_NV_ChangeAuth)` **WITHOUT `PolicyAuthValue`** (making `TPM2_NV_ChangeAuth` idempotent across mid-rollover power cuts!) across all 19 rolled indices (`A_vendor`, `B_idx`, and all 17 `S_rec`-bearing indices, verifying `TPM-H-WIPE-SALT` via `POLICYREAD` and the remaining 18 via `AUTHREAD`), coordinated by a ceremony-only `cred_gen` NV index + per-index rollover bitmap in Stage 1 before ordinary boot checks or handoff.
3. **Live AlienNet `AOSUPD1` OTA Fetch Pipeline (`lib/os/boot_ops_v2.aln`)**:
   - Gates fetch on certified AlienNet endpoint/TLS prerequisites and F1 contiguous range cap (`<= 64 MiB` per response).
   - Validates **`AOSUPD1`** containers (`system slot + optional recovery slot`) via bounded framing -> `SIG-HYBRID-1` (`AOSU1` + optional `TrustPackage`/`AOSTR1`/Root 10) -> Root 4 (`ba/os-ba-update-admit-core`) **AND v1.20 V1 strict schema equality (`rel_schema == run_schema`, refusing schema changes until trial snapshots exist)** -> V2/V3 streaming `BlobRef` + `aosh1` board-map + retained-recovery checks -> produces immutable `OtaStagedUpdate` for `BootCommitSvc` W1/W0/W2/W3.
4. **Writable `T3-Wasm` OPFS + WebCrypto Envelope (`lib/os/wasm_opfs_env.aln`, standalone leaf)**:
   - Standalone `T3-Wasm` leaf importing ONLY `result`, `os.sys`, `crypto_safe` (separate from v1 `examples/alien_os/bpk_wasm.aln`).
   - **Key & persistence boundary**: Non-extractable WebCrypto `AES-GCM` `CryptoKey` persisted in IndexedDB wraps a 32-byte per-origin seed into OPFS; on unlock, host unwraps the seed into Wasm where `lib/os/wasm_opfs_env.aln` derives an opaque `cs/GcmSiv256Key` via `cs/derive-subkey` and seals/opens `AOSKW1` envelopes using fresh `crypto.getRandomValues(12)` nonces.
   - **Canonical `AOSKW1` framing & AAD**: `"AOSKW1\x00"` (7 B) + `u8(ver = 1)` + `u64_le(gen)` + `nonce[12]` + `ct_tag`, with length-prefixed AAD `"AOSKW1-AAD\x00" || u32_le(ver) || u32_le(len(origin)) || origin || u32_le(len(store_id)) || store_id || u64_le(gen) || u32_le(len(trust_model)) || trust_model` (`trust_model == "T3_WASM_SOFTWARE_NON_HARDWARE"`).
   - **Full-transaction locking & rollback disclosure**: `lib/os/wasm_opfs_env.aln` implements the pure `AOSKW1` envelope codec, 52-bit wire generation validation, and compare-and-commit contract; the browser host wraps the ENTIRE `read -> validate -> increment gen -> atomic temp-swap` cycle inside `navigator.locks` with IndexedDB-stored non-extractable WebCrypto `CryptoKey`s (failing closed if OPFS, IndexedDB, or Web Locks is unavailable). **Disclosed residual**: OPFS rollback/deletion is undetectable without an external witness; `AOSKW1` MUST NEVER back hardware unlock counters or anti-rollback floors.
5. **Board Qualification Report Evaluator (`lib/os/boot_ops_v2.aln`)**:
   - Pure evaluator (`board-qual-eval`) checking all v1.20 Section 11.1 / SPINE-9 gates bound to `(board_id, firmware_ver, s1_ver, tpm_profile)`: full rotating/C3 worst-case boot time (`> 0`, `wdt_budget_ms >= 2 * worst_case_boot_ms`, `wdt_budget_ms <= hw_wdt_max_ms`, `progress_to_confirm_ok`), `stage1_peak_mem_bytes <= 458752` AND `peak + payload <= board_mem_bound`, `tpm_atomic_nv_write_ok`, lifetime NV endurance (`nv_writes_per_boot * max_boots + unlock_install_nv_budget <= tpm_nv_endurance`), `all_resets_via_stage1`, `secondary_cpu_reset_ok`, `dma_reset_qualified`, `tcg_mor_locked`, `s3_ph_disabled`, `crb_retire_ok`, `nor_readback_ok`, `vb_enforced`. Separated from certificate signing so fixture evidence (`qual_mode = 1 FIXTURE`) can NEVER mint a production physical-board certificate (`qual_mode = 2 PHYSICAL_BOARD`).

---

## 4. Module Layout, Modularity Guarantees & Verification Plan

- **New opt-in modules (zero pipe tables, zero bloat in `T0`/`T1`/v1 `Stage 1`/`T2-noTPM`/`bpk_wasm.aln`)**:
  - `lib/os/keystore_user.aln` (`T2-TPM`, `T3-HW`, cap `650` LOC): imports `result`, `os.sys`, `os.boot_access`, `os.boot_codec`, `os.boot_kdf`, `os.keystore_be`, `os.keystore`, `crypto`, `crypto_safe`, `argon2`.
  - `lib/os/pkg_install.aln` (`T2-TPM`, `T3-HW`, cap `650` LOC, **ZERO `os.ui_*` or `os.init_ui_bridge` imports**): imports `result`, `os.sys`, `os.boot_access`, `os.boot_codec`, `os.boot_blob`, `os.keystore_be`, `os.keystore`, `os.keystore_user`, `crypto`, `crypto_mldsa`, `crypto_safe` (houses post-v1 `pkg-sig-prepare-list` and `pkg-sig-verify-stmt-keys` so v1 `lib/os/boot_sig.aln` stays `0 B` untouched!).
  - `lib/os/boot_ops_v2.aln` (`T2-TPM`, `T3-HW`, cap `650` LOC): imports `result`, `os.sys`, `os.boot_access`, `os.boot_codec`, `os.boot_blob`, `os.boot_sig`, `os.boot_ctl`, `crypto`.
  - `lib/os/wasm_opfs_env.aln` (standalone `T3-Wasm` OPFS envelope leaf, cap `250` LOC): imports ONLY `result`, `os.sys`, `crypto_safe`.
- **Small additive v1 helper exports (`lib/os/boot_sig.aln` stays 0 B untouched!)**:
  - `lib/os/keystore.aln`: `ks-cap-mint-user`, `ks-cap-attenuate-user`, `ks-cap-mint-admin-pkg`, `ks-cap-revoke-dom`, `ks-dom-has-live-cap-p`, `ks-gate-use-and-burn`, `ks-broker-dsk-derive`.
- **Verification suite**: `tests/os/run_os_bpk_m5_test.aln` (wired into `make verify-alienboot`) plus updated M1/M2 modularity allowlists & closure bans in `tests/os/run_os_bpk_modularity_test.aln` proving `0 B` crypto/code added to `Stage 1`, `T0`, `T1`, `T2-noTPM`, and `bpk_wasm.aln` and `CRYPTO_HITS = 0`.
