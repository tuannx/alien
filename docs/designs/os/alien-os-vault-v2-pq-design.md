# AlienKey v2.1 Post-Quantum Hybrid Amendment (`AOSVLTSYNC2` / `C-PQ1` Parity)

- **Status:** Approved v9.1 (disposition recorded per `docs/design-review.md`)
- **Parent specs:** [`alien-os-vault-design.md`](alien-os-vault-design.md) (v1), [`alien-os-vault-v2-design.md`](alien-os-vault-v2-design.md) (v2 Approved v6.1)
- **Crypto ownership invariant:** Strictly read-only composition over crypto-owned `lib/crypto_mlkem.aln` (FIPS 203 `ML-KEM-768`), `lib/crypto_mldsa.aln` (FIPS 204 `ML-DSA-65`), `lib/crypto.aln`, and `lib/crypto_safe.aln` (`CRYPTO_HITS = 0`, zero edits to `lib/crypto*`, zero edits to frozen `lib/os/vault_access.aln` or `lib/os/vault_v2_access.aln`).
- **Purity & RNG freshness discipline:** Pure protocol modules compile under `--caps none --strict-types` and accept an explicit `VaultRngPort` callback `(fn (i64 str) (res/Result str str))`.
  Host production callers bind `VaultRngPort` to live OS/Web CSPRNG (`csprng-bytes` / `crypto.getRandomValues`) producing independent fresh entropy on every call.
  Every protocol draw additionally passes a strictly unique domain-separated purpose label incorporating `(vault_uuid, epoch, dev_id, durable_counter_or_role)` (including durable `sender_msg_count` for data frames/reseals) so deterministic test harnesses also never repeat nonces or ephemeral keys across draws or retries.
  Any failed or short RNG draw immediately aborts fail-closed (`ERR_RNG`) with zero partial wrap or state update.

## 1. Threat Model, Security Goals & Honest Boundaries

AlienKey v2.0 (`AOSVLTSYNC1`) encrypts vault deltas with per-sender `AES-256-GCM-SIV` (256-bit keys, 128-bit Grover security), **but** leaves two asymmetric surfaces classical-only:

- **Harvest-Now, Decrypt-Later (HNDL) on Dumb Relay (`dom = 22`):** An adversary recording `AOSVLTSYNC1` `X25519` epoch wraps today could break `X25519` with a future CRQC, recover `epoch_sync_key`, and decrypt archived data frames.
- **Control-Plane Membership / Revocation Forgery & Downgrade:** Classical-only `Ed25519` quorum signatures cannot prevent a future CRQC from forging membership changes or forcing a vault back to classical-only mode.

AlienKey v2.1 (`AOSVLTSYNC2`) establishes five explicit goals:

- **Goal PQ-G1 (Mandatory Hybrid Epoch Key Wrapping):** Every `AOSVLTSYNC2` epoch wrap unconditionally combines ephemeral `X25519` (`32 B`) and `ML-KEM-768` (`FIPS 203`, `ek = 1,184 B`, `ct = 1,088 B`, `ss = 32 B`) via the standard **dual-PRF `HKDF-Extract(salt = ss_mlkem, ikm = ss_x25519)` + transcript-bound `HKDF-Expand`** combiner + `AES-256-GCM-SIV` DEM + 32-byte `epoch_key_commit`. Classical-only wraps are never admitted in `AOSVLTSYNC2`.
  - **Precise Confidentiality Scope & ROM Argument:** For honestly generated, PoP-authenticated recipient keys whose private custody remains uncompromised (excluding corrupted recipients), the combiner computes `PRK = HMAC-SHA256(key = ss_mlkem, msg = ss_x25519)` followed by transcript-bound `HKDF-Expand(PRK, info)` (`info` as defined in Section 2.2), paired with `AES-256-GCM-SIV` as the DEM.
    Modeling `HMAC-SHA256`/`HKDF-SHA256` as random oracles (ROM), distinguishing `wrap_key_32` from uniform requires querying the RO on the exact `(ss_mlkem, ss_x25519, info)` tuple.
    In the first branch (X25519 compromised, ML-KEM-768 intact) this reduces to ML-KEM-768 IND-CCA2 with implicit rejection; in the second branch (ML-KEM-768 compromised, X25519 intact) it reduces to X25519 Gap-DH with low-order point rejection and transcript binding preventing related-ciphertext reuse.
    Both branches compose with `AES-256-GCM-SIV` as an IND-CCA2 DEM under uncompromised CSPRNG draws.
    This is a construction-specific ROM security argument, not a formal proof in Lean and not an unmodified off-the-shelf X-Wing theorem transfer.
    Syntactic FIPS 203 Section 7.2 key validation (`mlkem768-check-ek`) prevents malformed encodings and is distinct from honest key-generation custody.
    External unwrap errors on authenticated wrap bytes are uniformly `"ERR_AUTH: hybrid wrap unwrap failed"`.
    Timing note: `mlkem768-decaps` uses constant-time implicit rejection while low-order X25519 check runs prior to HKDF/DEM; identical error strings are not claimed to imply uniform wall-clock timing across length-check vs AEAD failures.
- **Goal PQ-G2 (Receiver Detect-and-Halt Common-Key Consistency):** Every finalized `VaultPqEpochCtrl` commits to a 32-byte `epoch_key_commit` derived from `epoch_sync_key`.
  At least one continuing active parent voter MUST confirm `epoch_key_commit` before finality (`continuing_voters_count >= 1`, a voter-local honest precondition), and every receiver verifies `epoch_key_commit` immediately after unwrapping its own wrap.
  Against a malicious proposer choosing two candidate keys (and likewise for signed 256-bit `ctrl_digest` collisions), collision-binding strength is governed by 256-bit SHA-256/HMAC-SHA256 (~128-bit classical birthday bound; ~85-bit generic quantum BHT collision bound; 256-bit classical / 128-bit Grover second-preimage resistance).
  **Relay-tamper isolation:** Every unsigned attachment (`kem_ct`, public keys, PoPs, tombstones) MUST pass SHA-256 hash verification against the quorum-certified `pq_ctrl_body` BEFORE any KEM decapsulation.
  Any attachment hash mismatch returns transient, non-latching `"ERR_FRAME: attachment hash mismatch"` (refetch; NEVER latches `sync_halted`).
  Only when a quorum-certified `ctrl_digest` AND hash-verified `kem_ct` still fail unwrap or `epoch_key_commit` does the receiver return uniform `"ERR_AUTH: hybrid wrap unwrap failed"`, persist `sync_halted = 1`, refuse to install the epoch, and alert `dom = 19` for `PQ-6` fresh-vault rotation.
- **Goal PQ-G3 (Hybrid Quorum Finality & Authenticated PQ Key Provenance):** Every member's PQ keys require dual-signed Proof of Possession (`Ed25519 + ML-DSA-65`), pairwise unique public keys across active members and tombstones, irreversible revocation (backed by authenticated on-wire `min_sync_epoch`, monotonic `enrollment_frozen` latch, and `overflow_tomb_chain`), and immutability of existing keys (with a strict 1-epoch typed `v1 -> v2` migration path).
  Proposer and finality vote signatures use distinct domains and resolve keys strictly from the finalized `parent_epoch` active table.
- **Goal PQ-G4 (Irreversible Local Anti-Downgrade Ratchet & Fail-Closed Halt):** `pq_enforced` in `{0, 1}` is strictly monotonic (`prev_pq <= next_pq`).
  Once `has_pq_keys == 1` (`MIG-1` onward), ALL `AOSVLTSYNC1` control and data frames are rejected fail-closed (`ERR_DOWNGRADE`) across normal reception, restart, checkpoint bootstrap, and catch-up (legacy `AOSVLTSYNC1` can never advance state or replace the Step A bridge).
  Once `pq_enforced == 1` (`MIG-2`), any `next_pq == 0` or classical-only `AOSVLTSYNC2` proposal/certificate fails closed (`ERR_DOWNGRADE`).
  Observing two conflicting valid certificates within the retained checkpoint window atomically persists `sync_halted = 1` (`ERR_FORK`) until explicit user-authorized fresh-vault `MIG-2` rotation (`PQ-6`).
- **Goal PQ-G5 (Device-Local Boundary Preserved):** `CAT-OS` (`1..5`), SSH (`4`), and `BE = 0` v1 Passkeys (`9`) never enter `AOSVLTSYNC2`.

**Honest Fault Model & Security Boundaries:**
- **Crash-fault unique finality vs Byzantine fork detection:** Under `f = 0` Byzantine equivocators (honest personal devices obeying the durable `(vault_uuid, last_ep, last_dig)` monotonic vote rule), any two strict-majority certificates (`|S1| * 2 > N`, `|S2| * 2 > N`) over the same parent roster intersect in at least one honest non-equivocating member (proved in Lean `PQ10`/`PQ11`), giving unique finality per `(vault_uuid, epoch)`.
  Under `f >= 1` Byzantine devices, simple majority `q = floor(N/2) + 1` provides **fork detection (`ERR_FORK`)** for any conflicting sibling within the active 64-epoch retained checkpoint window once both certificates are observed (a partitioned relay can delay observation, and siblings predating a compacted checkpoint are rejected as `ERR_STALE_EPOCH`).
  Byzantine unique finality requires a supermajority `2*q - N > f`, outside simple majority mode.
- **Targeted wrap exclusion (liveness boundary):** A malicious proposer holding a consenting majority could still deliver an undecryptable wrap to a non-voting honest minority member `C`. `C` detects this fail-closed (`ERR_AUTH`, never installing a mismatched key), latches `sync_halted = 1`, and recovers via explicit user `PQ-6` rotation.
- **Pre-latch classical exposure window:** A transitioning v2.0 vault executes Step A (`MIG-0 -> MIG-1`) under classical Ed25519 parent signatures. Fresh v2.1 vaults MUST start at `MIG-2` (`pq_enforced = 1`) from genesis (zero classical window).
  Transitioning vaults MUST latch Step B (`MIG-1 -> MIG-2`) on the very next accepted epoch (`PQ-3` forbids repeated `MIG-1 -> MIG-1`), and transitioning vaults bootstrapping new devices prior to the first post-Step-B checkpoint MUST pin the Step A digest out-of-band.
- **Post-latch data-frame sender authenticity:** Symmetric per-sender GCM-SIV subkeys provide post-quantum group confidentiality (256-bit keys), while per-frame `Ed25519` sender signatures (inherited from `AOSVLTSYNC1`) remain classical and represent an insider-only post-latch surface.

## 2. Cryptographic, Wire & Durability Specification

### 2.1 Active Roster, Revoked Tombstones, PoP & Strict 3-State Migration Machine

- **Exact Bounds:** `MAX-EP = 4503599627370495` (52-bit safe), `MAX-ACTIVE-MEMBERS = 16`, `MAX-REVOKED-TOMBSTONES = 64`, `MAX-QUOTA = 192`, `MAX-MSG-PER-SUBKEY = 2147483648` (`2^31`, RFC 8452 GCM-SIV random-nonce budget), `MAX-CATCHUP-BATCH = 32`, `CHECKPOINT-INTERVAL = 64` (also `FORK-WINDOW = 64`), `MAX-CTRL-BODY = 65536` (`64 KiB`), `MAX-CTRL-ENVELOPE = 262144` (`256 KiB`; accommodates worst-case 16-member full-quorum envelope `~196 KiB`; pinned by a max-roster framing test vector).
- **Active Member Record (`VaultPqMember`, fixed 148 B in body):** `dev_id (16 B) || ed25519_pk (32 B) || x25519_pk (32 B) || sha256(mldsa65_pk) (32 B) || sha256(mlkem768_ek) (32 B) || u32_le(slot_quota) (4 B, 0..192)`. Active roster contains EXCLUSIVELY active, non-revoked members (`1 <= active_count <= 16`).
- **Revoked Tombstone Record (`VaultPqTombstone`, fixed 144 B each, `0 <= tomb_count <= 64`):** `dev_id (16 B) || ed25519_pk (32 B) || x25519_pk (32 B) || sha256(mldsa65_pk) (32 B) || sha256(mlkem768_ek) (32 B)`.
  - Sorted ascending by `dev_id`, carried in the control envelope (`<= 9,216 B`) and committed into `pq_ctrl_body` via `revoked_tombstones_root = sha256("AOSVLTSYNC2-TOMBS\0" || u16_le(tomb_count) || concat(tombstones) || overflow_tomb_chain)`.
  - **Irreversible revocation, canonical multi-member overflow & irreversible `enrollment_frozen` latch:** Every revoked `dev_id` moves from active roster into `revoked_tombstones` and can NEVER be reactivated or re-enrolled. Tombstones are NEVER evicted.
    `enrollment_frozen` in `{0, 1}` is an irreversible monotonic latch (`prev_frozen <= next_frozen`, enforced in `PQ-3` and proved in `PQ9`).
    When one or more members are revoked in a single transition, their 144-byte tombstone records are processed deterministically in **strict ascending `dev_id` order**:
    - Each record appends to `revoked_tombstones` while `len(revoked_tombstones) < 64` (keeping `revoked_tombstones` sorted by `dev_id`).
    - Once `len(revoked_tombstones) == 64`, EVERY remaining revoked record in ascending `dev_id` order is folded sequentially into `overflow_tomb_chain := sha256("AOSVLTSYNC2-TOMB-OVF\0" || overflow_tomb_chain || revoked_144b_record)` while irreversibly latching `enrollment_frozen := 1`, advancing `min_sync_epoch := next_ep`, and forbidding ALL future enrollments (`new_enroll_count == 0` forever under this `vault_uuid`).
  - Across active members AND `revoked_tombstones`, all five identifiers/digests MUST be pairwise distinct.
- **Deterministic On-Wire `min_sync_epoch` Equation (Authenticated in `pq_ctrl_body`):**
  - Genesis (`epoch = 0`): `min_sync_epoch = 0`.
  - Every normal `PQ-3` transition carries `u64_le(min_sync_epoch)` in the signed header and MUST satisfy the exact deterministic equation: if `revocation_occurred == 1` (any parent active `dev_id` absent from child active roster), `next_min_sync_epoch == next_ep`; if `revocation_occurred == 0`, `next_min_sync_epoch == prev_min_sync_epoch` (with `0 <= prev_min_sync_epoch <= prev_ep`).
  - Every data-frame receiver rejects frames where `frame.epoch < local.min_sync_epoch` OR where `frame.sender_dev_id` is absent from the authenticated epoch roster (including during catch-up and checkpoint bootstrap).
- **Dual Proof of Possession (`VaultPqMemberPop`):** Every admitted or PQ-initialized member presents `(pop_ed (64 B), pop_mldsa (3,309 B))` over `pop_msg = sha256("AOSVLTSYNC2-POP\0" || vault_uuid || dev_id || ed25519_pk || x25519_pk || sha256(mldsa65_pk) || sha256(mlkem768_ek))`: `Ed25519("AOSVLTSYNC2-POP-ED\0" || pop_msg)` and `ML-DSA-65(pop_msg, ctx="AOSVLTSYNC2-POP-V1")`.
- **Genesis (`epoch = 0`, Root `PQ-0`) & Strict 3-State Migration Machine:**
  - `MIG-0` (`parent_had_pq = 0, pq_enforced = 0`): legacy `AOSVLTSYNC1` parent state.
  - `MIG-1` (`has_pq_keys = 1, pq_enforced = 0`): Step A intermediate state (PoP-verified PQ keys installed, mandatory hybrid wraps active, classical keys preserved from `MIG-0`, bridged via `parent_ctrl_digest = sha256("AOSVLTSYNC1-TO-2-BRIDGE\0" || v1_ctrl_digest)`; `AOSVLTSYNC1` data frames already rejected from `MIG-1` onward).
  - `MIG-2` (`has_pq_keys = 1, pq_enforced = 1`): latched hybrid PQ state.
  - **Allowed transitions (`PQ-0` / `PQ-3`):** Fresh Genesis (`PQ-0`, `epoch = 0`) enters `MIG-2` directly (`checkpoint_epoch := 0`, `checkpoint_digest := genesis_ctrl_digest`); Step A allows ONLY `MIG-0 -> MIG-1`.
    Step B allows ONLY `MIG-1 -> MIG-2` and acts as an **unconditional checkpoint & compaction anchor** (`checkpoint_epoch := step_b_ep`, `checkpoint_digest := step_b_ctrl_digest`, purging all pre-Step-B classical `MIG-0`/`MIG-1` parent rosters so a future CRQC can NEVER forge classical fork evidence to trigger a post-latch DoS halt).
    Steady state allows ONLY `MIG-2 -> MIG-2`.
- **FIPS 203 Key Checks:** `mlkem768_ek` MUST pass `mlkem/mlkem768-check-ek` (FIPS 203 Section 7.2); local `dk` load MUST verify FIPS 203 Section 7.3 `H(ek)` consistency.

### 2.2 Mandatory Dual-PRF Hybrid Epoch Key Wrap (`VaultPqEpochWrap`) & Key Commitment

For every active member `m` in epoch `ep` (`0 <= ep < MAX-EP`), wrapping a CSPRNG 32-byte `epoch_sync_key`:

- **32-Byte Key Commitment:** `epoch_key_commit = hkdf-sha256(salt = sha256("AOSVLTSYNC2-KC-SALT\0" || vault_uuid || u64_le(ep)), ikm = epoch_sync_key, info = "AOSVLTSYNC2-KEYCOMMIT\0" || vault_uuid || u64_le(ep), len = 32)`.
- **Sender Wrap (BBFFS Dual-PRF Combiner + GCM-SIV DEM):**
  - Validate `len(m.x25519_pk) == 32`, `len(m.mlkem768_ek) == 1184`, `mlkem768-check-ek(m.mlkem768_ek)`.
  - Draw `eph_sk (32 B)`, `kem_m (32 B)`, `nonce12 (12 B)` via `VaultRngPort` (abort `ERR_RNG` on short/failed draw).
  - Compute `eph_pk = x25519-base(eph_sk)`, `ss_x25519 = x25519(eph_sk, m.x25519_pk)` (reject all-zero low-order output), `(kem_ct (1088 B), ss_mlkem (32 B)) = mlkem768-encaps-internal(m.mlkem768_ek, kem_m)`.
  - **Dual-PRF Extract + Transcript-Bound Expand:**
    - `info = "AOSVLTSYNC2-HYBRID-WRAP\0" || vault_uuid || u64_le(ep) || m.dev_id || eph_pk (32 B) || m.x25519_pk (32 B) || sha256(kem_ct) (32 B) || sha256(m.mlkem768_ek) (32 B)`
    - `wrap_key_32 = hkdf-sha256(salt = ss_mlkem, ikm = ss_x25519, info = info, len = 32)` (i.e. `PRK = HMAC-SHA256(key = ss_mlkem, msg = ss_x25519)` in the dual-PRF key-and-message positions, then `HKDF-Expand(PRK, info, 32)`).
  - Seal `epoch_sync_key` inside `GcmSiv256SlotKey` (`wrap_key_32`) with `aad = "AOSVLTSYNC2-EWRAP-AAD\0" || vault_uuid || u64_le(ep) || m.dev_id || epoch_key_commit || sha256(kem_ct) || eph_pk`, then immediately call `gcm-siv256-slot-key-wipe!`.
- **Receiver Unwrap (Pre-Crypto Attachment Auth + Uniform External Error):**
  - First verify `cr/ct-eq(sha256(kem_ct), wrap.kem_ct_hash)` against the quorum-certified `pq_ctrl_body`: on mismatch, return transient non-latching `"ERR_FRAME: attachment hash mismatch"` immediately (zero decapsulation, zero `sync_halted` latch).
  - Next verify `len(eph_pk) == 32`, `len(kem_ct) == 1088`, `len(nonce12) == 12`, `len(wrapped_ek) == 48` before calling `x25519` or `mlkem768-decaps`. Compute `ss_x25519` (reject all-zero) and `ss_mlkem = mlkem768-decaps(my_dk, kem_ct)` (constant-time implicit rejection).
  - Derive `wrap_key_32 = hkdf-sha256(salt = ss_mlkem, ikm = ss_x25519, info = info, len = 32)`, open inside `GcmSiv256SlotKey`, wipe slot key on BOTH success and error paths, verify `len(ek) == 32` and `cr/ct-eq(compute_key_commit(ek, vault_uuid, ep), ctrl.epoch_key_commit)`, returning uniform `"ERR_AUTH: hybrid wrap unwrap failed"` on any failure (and latching `sync_halted = 1` ONLY when the certified wrap bytes fail unwrap/commitment).

### 2.3 Bounded Wire Envelope (`<= 256 KiB`), Domain-Separated Signatures & Checkpoint Bootstrap

Every `AOSVLTSYNC2` control envelope is bounded to **`<= 262,144 B` (`256 KiB`) total** and validated for exact counts, ascending `dev_id` sort order, zero duplicates, and zero extraneous attachments BEFORE running any ML-KEM or ML-DSA verification:

- **Canonical `pq_ctrl_body` (`<= 65,536 B`):**
  - Fixed header (**126 B**): `"AOSVLTSYNC2-CTRL\0"` (`17 B`) || `vault_uuid` (`16 B`) || `u64_le(epoch)` (`8 B`, `< MAX-EP`) || `u64_le(parent_epoch)` (`8 B`) || **`u64_le(min_sync_epoch)` (`8 B`)** || `parent_ctrl_digest` (`32 B`) || `u8(pq_enforced)` (`0` or `1`) || `epoch_key_commit` (`32 B`) || `u16_le(active_count)` (`1..16`) || `u16_le(wrap_count)` (`1..16`).
  - Proposer ID (`16 B`): `proposer_dev_id` (total fixed prefix = **142 B**; pinned by canonical test vector).
  - Active members (`active_count * 148 B`, strictly sorted ascending by `dev_id`).
  - Tombstone commitment (`67 B`): `u8(enrollment_frozen)` (`0` or `1`) || `u16_le(tomb_count)` (`0..64`) || `overflow_tomb_chain (32 B)` || `revoked_tombstones_root (32 B)`.
  - Wraps (`wrap_count * 140 B`, strictly sorted ascending by `dev_id`, exact 1-to-1 bijection with active members; `wrap_count == active_count`; zero wraps for revoked members): each fixed 140 B record is **`dev_id (16 B) || eph_pk (32 B) || sha256(kem_ct) (32 B) || nonce12 (12 B) || wrapped_ek (48 B)`** (pinned by canonical test vector).
  - `ctrl_digest = sha256(pq_ctrl_body)`.
- **Bounded Attachments (exact 1-to-1 bijection verified before crypto):**
  - `active_count` member key/PoP attachments (`<= 104,144 B`), `tomb_count` tombstone records (`<= 9,216 B`) hashing with `overflow_tomb_chain` to `revoked_tombstones_root`, `wrap_count` `kem_ct (1088 B)` attachments (`<= 17,408 B`), `1` proposer signature (`<= 3,373 B`), and finality cert (`1 <= sig_count <= parent_active <= 16`, `<= 54,224 B`). Worst-case 16-member total = `4,817 + 188,365 = 193,182 B` + framing `<= 196 KiB < 256 KiB`.
- **Distinct Proposer vs Vote Signature Domains & Step A Exception:**
  - **Step A (`MIG-0 -> MIG-1`, `next_pq == 0`) exception:** Because a classical `AOSVLTSYNC1` parent has no authenticated parent `ML-DSA-65` key table, Step A carries **classical-only** proposer and finality-vote signatures (`sig_ed25519 (64 B)`, `sig_mldsa65 = "" (0 B)`), resolved strictly from the finalized v1 parent roster, while child PQ keys are authenticated via full dual `VaultPqMemberPop` attachments (`Ed25519 + ML-DSA-65`).
  - **Step B & Steady State (`next_pq == 1`, `MIG-1 -> MIG-2` and `MIG-2 -> MIG-2`):** Dual signatures are **mandatory** on both proposer and every finality vote, resolved strictly from the finalized `parent_epoch` PQ roster:
    - **Proposer:** `Ed25519("AOSVLTSYNC2-PROPOSE-ED\0" || ctrl_digest)` + hedged `ML-DSA-65(ctrl_digest, ctx="AOSVLTSYNC2-PROPOSE-V1", rnd32)`. Does NOT count as a finality vote by itself.
    - **Finality vote:** `Ed25519("AOSVLTSYNC2-VOTE-ED\0" || ctrl_digest)` + hedged `ML-DSA-65(ctrl_digest, ctx="AOSVLTSYNC2-VOTE-V1", rnd32)`. Every voter MUST pass through the persisted `(vault_uuid, last_voted_epoch, last_voted_digest)` linearization point.
  - **Continuing-voter key confirmation:** Every certificate MUST include **`continuing_voters_count >= 1`** (at least one voter that remains active in `next_ep`, preventing a departing-only quorum from finalizing an unconfirmed key).
    As a voter-local honest-device precondition, every continuing voter MUST unwrap its own wrap and verify `epoch_key_commit` before committing its vote, while a departing (self-revoking) voter receives NO wrap of the new key and verifies structural wrap/tombstone validity (`revoked_wrap_count == 0`).
- **Complete Checkpoint Bootstrap Package, Retention Window (`FORK-WINDOW = 64`) & Streamed Alternate-Branch Verification:**
  - Joining/recovering devices verify the **complete checkpoint bootstrap package**: `checkpoint_ctrl_body` hashing to out-of-band pinned `(checkpoint_epoch, checkpoint_digest)` + its `active_count` `(mldsa65_pk, mlkem768_ek)` attachments + tombstone records + `overflow_tomb_chain` + **the checkpoint's `wrap_count` hash-authenticated `kem_ct` attachments**.
    An already-active recovering device thus unwraps its checkpoint epoch key and installs the checkpoint directly even with **zero subsequent envelopes**, while a brand-new joining device uses the checkpoint roster to verify subsequent epochs and requires an explicit enrollment transition before receiving its first wrap.
    Any hash mismatch on a checkpoint attachment fails closed with non-latching `ERR_FRAME`. Subsequent catch-up applies contiguous non-skipping batches of `<= 32` full authenticated envelopes.
  - Every `CHECKPOINT-INTERVAL = 64` finalized epochs (`next_ep % 64 == 0` under `MIG-2`), AND unconditionally upon Step B (`MIG-1 -> MIG-2`), `(checkpoint_epoch, checkpoint_digest)` advances deterministically to `(next_ep, next_ctrl_digest)`, and prior rosters older than `checkpoint_epoch` are compacted.
  - **Durable fork-evidence retention & bounded streamed verification:** Within the active checkpoint window (`checkpoint_epoch .. current_ep`, `<= 64` epochs), every device durably retains `(epoch, ctrl_digest, parent_ctrl_digest, roster_keys)` for every installed epoch since `checkpoint_epoch`.
    Once local `pq_enforced == 1`, fork evidence is accepted ONLY when anchored at a retained common ancestor with **`ancestor_epoch >= checkpoint_epoch`** AND EVERY certificate on the divergent chain carries valid **dual (`Ed25519 + ML-DSA-65`)** signatures (blocking post-latch quantum forgery of classical pre-Step-B forks).
    Divergent multi-epoch proofs (up to `64` envelopes) are validated **strictly streaming 1 envelope at a time** (never buffering all 64 envelopes in memory; peak scratch state `<= 512 KiB`, isolated temporary verifier state that NEVER installs keys, releases data, touches `sender_msg_count`, or advances `(checkpoint_epoch, checkpoint_digest)`, discarded on failure/crash).
    Verification triggers `sync_halted = 1` at the very first verified divergent certified child.
    Unanchored certificates with unknown parent rosters return `ERR_UNKNOWN_PARENT`, and claims with `epoch <= checkpoint_epoch` return `ERR_STALE_EPOCH`.

### 2.4 Data-Frame Binding, Idempotent Durable Accounting, Atomic `AOSVLT2` Linearization & Fresh-Vault Rotation (`PQ-6`)

- **Data-Frame Subkey, AAD & Charge-Before-Release `sender_msg_count`:**
  - `sender_subkey = hkdf-sha256(salt = sha256("AOSVLTSYNC2-DATA-SALT\0" || vault_uuid || u64_le(ep) || ctrl_digest), ikm = epoch_sync_key, info = "AOSVLTSYNC2-SENDER\0" || sender_dev_id || epoch_key_commit || u8(pq_enforced), len = 32)`, loaded into `GcmSiv256SlotKey` and wiped after each op.
  - `aad = "AOSVLTSYNC2-DATA-AAD\0" || vault_uuid || u64_le(ep) || ctrl_digest || epoch_key_commit || u8(pq_enforced) || sender_dev_id || u64_le(dev_seq) || u64_le(hlc_ms) || u8(op_kind) || entry_uid`.
  - Fresh 12-byte `nonce12` drawn via `VaultRngPort` on every frame and every outbox re-seal.
  - Every seal attempt (including outbox reseals and crashed/retried sends) atomically increments and persists `sender_msg_count` in `AOSVLT2` BEFORE releasing ciphertext (`< 2^31`, else `"ERR_LIMIT: epoch msg cap reached"`). Reinstalling an identical `(vault_uuid, epoch, ctrl_digest)` is strictly idempotent and **NEVER resets `sender_msg_count`**; `sender_msg_count` resets to `0` ONLY on advancing to a new `(epoch, ctrl_digest)` subkey.
- **Atomic `AOSVLT2` Linearization Points:**
  - **Halt commit (`ERR_FORK` or `ERR_AUTH` on finalized epoch):** Atomically persist `(sync_halted := 1, halt_reason, halt_dig_a, halt_dig_b)` into `AOSVLT2` BEFORE any further vote, send, or open (surviving crash/restart).
  - **Vote commit (namespaced by `vault_uuid` with explicit `has_voted` state):** Genesis (`epoch = 0`, single-device user `VaultActionRcptV2`, no parent quorum vote) initializes `(vault_uuid, has_voted := false, last_voted_epoch := 0, last_voted_digest := "")`.
    For any subsequent vote (`ep >= 1`), reject when `sync_halted == 1`, `cert.vault_uuid != local.vault_uuid`, or `(has_voted == true && (ep < last_voted_epoch || (ep == last_voted_epoch && ctrl_digest != last_voted_digest)))`.
    Atomically persist `(vault_uuid, has_voted := true, last_voted_epoch := ep, last_voted_digest := ctrl_digest)` BEFORE releasing vote signature bytes.
  - **Epoch installation:** BEFORE decrypting or sending any frame under `next_ep`, atomically persist (via `AOSVLT2` A/B swap + monotonic anchor):
    `(vault_uuid, epoch, min_sync_epoch, has_pq_keys, pq_enforced, enrollment_frozen, overflow_tomb_chain, sync_halted, halt_dig_a, halt_dig_b, checkpoint_epoch, checkpoint_digest, retained_window_headers, ctrl_digest, epoch_key_commit, wrapped_epoch_key, active_members, revoked_tombstones, sender_msg_count, resealed_outbox, has_voted, last_voted_epoch, last_voted_digest)`.
- **Fail-Closed Halt Recovery = Fresh-Vault `MIG-2` Rotation (`Root PQ-6`):**
  - On `sync_halted == 1` (either `ERR_FORK` or unwrappable certified epoch `ERR_AUTH`), the halted `vault_uuid` lineage is NEVER patched in place.
    Explicit user recovery (`dom = 19` + `VaultActionRcptV2`) mints a **brand-new `new_vault_uuid != old_vault_uuid`** directly at **`epoch = 0, min_sync_epoch = 0, checkpoint_epoch = 0, checkpoint_digest = new_genesis_ctrl_digest, has_pq_keys = 1, pq_enforced = 1` (`MIG-2` unconditionally), `sync_halted = 0`, `enrollment_frozen = 0`, `tomb_count = 0`, `sender_msg_count = 0`, `has_voted = false`, `last_voted_epoch = 0`, `last_voted_digest = ""`**.
    Recovery uses a fresh CSPRNG `epoch_sync_key` and a single user-trusted recovering device with fresh PoP + mandatory hybrid wrap + `epoch_key_commit`, copies ONLY eligible portable entries (`{6, 7, 8, 10, 11}`, `delegable = 0`), and requires every surviving honest peer to re-pair out-of-band to `(new_vault_uuid, 0, new_genesis_ctrl_digest)`.

## 3. Formal Verification Plan (Bounded Extracted Kernel & Lean 4 Proofs)

Create zero-import pure decision kernel **`lib/os/vault_pq_access.aln`** with uniform 52-bit/protocol bounds (`MAX-EP = 4503599627370495`, `MAX-ACTIVE = 16`, `MAX-QUOTA = 192`):

- **Root `PQ-0` (`os-vlt-pq-genesis-ok`):** Fresh `MIG-2` genesis gate: `epoch == 0`, `min_sync_epoch == 0`, `has_pq_keys == 1`, `pq_enforced == 1`, `active_count == 1`, `tomb_count == 0`, `enrollment_frozen == 0`, `sync_halted == 0`, `genesis_pop_ok == 1`, `genesis_wrap_hybrid_ok == 1`, `genesis_key_commit_ok == 1`, `rcpt_ok == 1`, `state_persisted_ok == 1`.
- **Root `PQ-1` (`os-vlt-pq-wrap-ok`):** Mandatory `AOSVLTSYNC2` hybrid wrap + receiver-local key commitment + full wire-length bounds: `0 <= ep < MAX-EP`, `recipient_active == 1`, `recipient_revoked == 0`, `eph_pk_len == 32`, `x25519_ok == 1`, `mlkem_ek_valid == 1`, `mlkem_ct_len == 1088`, `nonce_len == 12`, `wrapped_len == 48`, `transcript_bound == 1`, `aead_ok == 1`, `my_wrap_key_commit_ok == 1`.
- **Root `PQ-2` (`os-vlt-pq-sig-ok`):** Domain-separated dual signature check against finalized parent table (PQ requirement derived directly from `next_pq`): `sig_role in {1, 2}`, `next_pq in {0, 1}`, `signer_active_in_parent == 1`, `signer_revoked == 0`, `domain_sep_ok == 1`, `ed25519_ok == 1`, and when `next_pq == 1`: `mldsa65_pk_len == 1952`, `mldsa65_sig_len == 3309`, `mldsa65_ctx_match == 1`, `mldsa65_ok == 1`.
- **Root `PQ-3` (`os-vlt-pq-epoch-transition-ok`):** Strict 3-state migration machine, exact `vault_uuid` match, exact bounded relational `min_sync_epoch` equation, proposer provenance, monotonic `enrollment_frozen`, irreversible revocation, and bounded counts:
  - Lineage: `vault_uuid_match == 1`, `0 <= prev_ep`, `next_ep == prev_ep + 1`, `next_ep < MAX-EP`, **`revocation_occurred in {0, 1}`**, `0 <= prev_min_ep <= prev_ep`, **`0 <= next_min_ep <= next_ep`**, `(revocation_occurred == 1 -> next_min_ep == next_ep)`, `(revocation_occurred == 0 -> next_min_ep == prev_min_ep)`, `parent_digest_match == 1`.
  - Flags: `parent_had_pq in {0, 1}`, `prev_pq in {0, 1}`, `next_has_pq == 1`, `next_pq in {0, 1}`, `prev_pq <= next_pq`, `prev_frozen in {0, 1}`, `next_frozen in {0, 1}`, `prev_frozen <= next_frozen`.
  - Migration discriminator: `(parent_had_pq == 0 -> prev_pq == 0 /\ next_pq == 0 /\ classical_keys_preserved_ok == 1)` AND `(parent_had_pq == 1 /\ prev_pq == 0 -> next_pq == 1 /\ parent_keys_immutable_ok == 1)` AND `(parent_had_pq == 1 /\ prev_pq == 1 -> next_pq == 1 /\ parent_keys_immutable_ok == 1)`.
  - Roster: `proposer_in_parent_ok == 1`, `1 <= active_count <= 16`, `0 <= tomb_count <= 64`, `0 <= new_enroll_count <= 16`, `0 <= key_change_count <= 16`, `0 <= min_member_quota`, `0 <= total_quota <= 192`, `members_pop_ok == 1`, `unique_member_keys_ok == 1`, `revoked_monotonic_ok == 1`, `(next_frozen == 1 -> new_enroll_count == 0 /\ key_change_count == 0)`.
  - Wraps & signatures: `wraps_cover_all_active == 1`, `all_wraps_hybrid_pq == 1`, `revoked_wrap_count == 0`, `rcpt_ok == 1`, `proposer_ed25519_ok == 1`, and when `next_pq == 1`: `proposer_mldsa65_ok == 1`.
- **Root `PQ-4` (`os-vlt-pq-quorum-finalize-ok`):** Bounded single-certificate parent-quorum finality with mandatory continuing voter (`continuing_voters_count >= 1`): `1 <= parent_active <= 16`, `0 <= valid_distinct_signers <= parent_active`, `valid_distinct_signers * 2 > parent_active`, `1 <= continuing_voters_count <= valid_distinct_signers`, `duplicate_signer_found == 0`, `revoked_signer_found == 0`, `parent_table_lookup_ok == 1`, `vote_domain_sep_ok == 1`,
  `prev_pq in {0, 1}`, `next_pq in {0, 1}`, `prev_pq <= next_pq`, `all_signers_ed25519_ok == 1`, and when `next_pq == 1`: `all_signers_mldsa65_ok == 1`.
- **Root `PQ-5` (`os-vlt-pq-epoch-accept-ok`):** Composite normal acceptance gate requiring `PQ-3` AND `PQ-4` AND `my_wrap_key_commit_ok == 1` AND `state_persisted_ok == 1` AND `(did_vote == 0 \/ vote_persisted_ok == 1)` AND `no_conflicting_sibling_cert == 1` AND `sync_halted == 0`.
- **Root `PQ-6` (`os-vlt-pq-fork-rotate-ok`):** Fresh-vault `MIG-2` rotation gate from any halted state (`ERR_FORK` or `ERR_AUTH`): `old_sync_halted == 1`, `halt_reason_valid == 1`, `new_uuid_fresh == 1`, `next_ep == 0`, `next_min_ep == 0`, `next_has_pq == 1`, `next_pq == 1`, `active_count == 1`, `tomb_count == 0`, `next_frozen == 0`, `next_sync_halted == 0`, `genesis_pop_ok == 1`, `genesis_wrap_hybrid_ok == 1`, `genesis_key_commit_ok == 1`, `rcpt_ok == 1`, `state_persisted_ok == 1`.

Mechanically extracted **`bench/verify/vault/OsVaultPqExtracted.lean`** + **`bench/verify/vault/OsVaultPqSafety.lean`** (Init-only, `-DwarningAsError=true`, `0 sorry`, `0 axiom`, `#print axioms` audited) prove 11 theorems (`PQ1..PQ11`) plus a concrete non-vacuity witness:

- `PQ1..PQ8`: Gate properties over `PQ-0..PQ-6`, each paired with BOTH a positive non-vacuity witness AND a negative rejection lemma, covering fresh `MIG-2` genesis + `has_voted = false`, mandatory hybrid wrap + full length checks + key commitment, revoked exclusion, `PQ-2` role/domain separation, strict 3-state migration forbidding direct `MIG-0 -> MIG-2` and repeated `MIG-1 -> MIG-1`,
  exact deterministic `min_sync_epoch` equation with bounded `revocation_occurred in {0, 1}`, monotonic `enrollment_frozen` latch forbidding both new enrollments AND key changes, `continuing_voters_count >= 1`, `next_ep < MAX-EP`, irreversible `1 -> 0` downgrade rejection, and `PQ-6` fresh-vault `MIG-2` rotation.
- `PQ9` (Relational Digest-Linked Trace Safety Theorem -- Split Into `MIG-0/1` Prefix, Irreversible `MIG-2` Suffix, & Concrete Non-Vacuity Witness): models states explicitly as `(vault_uuid, epoch, min_sync_epoch, has_pq_keys, pq_enforced, enrollment_frozen, checkpoint_epoch, checkpoint_digest, ctrl_digest, sync_halted)`.
  - Transition equations: `step.parent_digest = prev.ctrl_digest`, `(checkpoint_epoch, checkpoint_digest)` update equations at genesis, unconditional Step B compaction `checkpoint_epoch := step_b_ep`, and periodic `next_ep % 64 == 0`, with the exact `min_sync_epoch` equation derived from `PQ-3`.
  - Hypothesis: **trace-local collision-freeness** `TraceCollisionFree trace` (no two distinct control bodies in the finite trace share a digest).
  - (a) **Safety prefix:** every accepted normal `PQ-5` successor of `MIG-1` is `MIG-2` (updating `checkpoint_epoch := next_ep`), and every two consecutive accepted normal `PQ-5` transitions from `MIG-0` land in `MIG-2`.
  - (b) **Irreversible `MIG-2` suffix:** from any `MIG-2` state, every future state (across both `PQ-5` and `PQ-6`) satisfies `pq_enforced = 1` AND `has_pq_keys = 1`, while within an unrotated `vault_uuid`, `enrollment_frozen`, `checkpoint_epoch`, and `min_sync_epoch` are monotonic, `epoch` strictly increases `< MAX-EP`, and every epoch maintains an unbroken digest-linked ancestry chain to `(checkpoint_epoch, checkpoint_digest)`.
  - (c) **Non-vacuity witness:** constructs a concrete 4-state `MIG-0 -> MIG-1 -> MIG-2 -> MIG-2` trace (including a non-multiple-of-64 Step B epoch) satisfying all hypotheses simultaneously.
- `PQ10` (Majority Quorum Intersection over Explicit Finite Signer Lists): theorem `PQ10_majority_quorum_intersection` proves in Init-only Lean 4 that for any parent roster `P : List Nat` and any two duplicate-free lists `S1, S2 : List Nat` whose elements belong to `P` with `2 * S1.length > P.length` and `2 * S2.length > P.length`, there exists `d : Nat` with `d in S1 /\ d in S2`.
- `PQ11` (Inductive Chain-Wide Vault-Namespaced Vote-Linearization & Crash-Fault Unique Finality): explicitly models the persisted monotonic vote state machine per `(device, vault_uuid)` `(has_voted, last_ep, last_dig)` initialized at `(false, 0, "")` on `PQ-0`/`PQ-6` and obeying the linearization rule.
  - It is conditioned explicitly on **lifetime-fresh `vault_uuid` generation** across rotations (never reusing any historical `vault_uuid`, justified probabilistically by 128-bit CSPRNG uniqueness).
  - It proves inductively that every honest device's emitted vote relation `EmittedVote d vault_uuid ep dig` is **single-valued per `(d, vault_uuid, ep)`**.
  - It proves **inductively along the chain `e = 0, 1, ..., k`** (anchored at genesis or Step B under trace-local collision-freeness) that unique finality at `e - 1` yields a unique parent roster at `e`, which by `PQ10` + vote single-valuedness proves unique finality across ALL epochs `e` of `vault_uuid` (`d1 = d2`).

**Scope Honesty:** `PQ1..PQ8` verify extracted scalar gates; `PQ9` verifies relational trace safety derived directly from accepted `PQ-5`/`PQ-6` transitions under stated transition/checkpoint equations and trace-local collision-freeness (verified non-vacuous by concrete witness); `PQ10..PQ11` prove finite-set quorum intersection and vault-namespaced vote-linearization unique finality mathematically.
Byte-to-flag adapter fidelity in `lib/os/vault_pq_sync.aln` is tested (not formally proved) via single-check mutants across all 7 roots (`PQ-0..PQ-6`, including `revocation_occurred = 2`) plus end-to-end cryptographic and negative tests.

## 4. Opt-In Integration Boundary, Modularity & Executable Size Gates

- **Opt-In Execution Boundary:**
  - `lib/os/vault_pq_access.aln` (zero imports, `--caps none --strict-types`, extracted to `OsVaultPqExtracted.lean`).
  - `lib/os/vault_pq_sync.aln` (`--caps none --strict-types`, `CRYPTO_HITS = 0`, pure protocol engine accepting `VaultRngPort`; persisted state owned by `lib/os/vault_store_v2.aln` `AOSVLT2`).
  - Optional interactive Desktop Lab integration lives strictly in lazy `examples/alien_os/desktop/vaultd_v2_wasm.aln` (executable gzip-9 build gate **`<= 384 KiB`** / `393,216 B` in `build_desktop.aln`; cold `vaultd.wasm` retains its executable **`<= 170 KiB` gz9** gate with zero ML-KEM/ML-DSA imports).
- **Structural Import-Closure & Artifact Gates (`tests/os/run_os_vault_modularity_test.aln`):**
  - Verifies `os.vault_pq_access`, `os.vault_pq_sync`, `crypto_mlkem`, and `crypto_mldsa` are absent from the transitive import closures of `examples/alien_os/boot_stage1/stage1.aln`, `lib/os/boot_access.aln`, `lib/os/fs_core.aln`, `lib/os/fs_crypto.aln`, `lib/os/net_t1_tls_loop.aln`, `lib/os/net_core_t1.aln`, `examples/alien_browser/browser_wasm_web.aln`, and `examples/alien_os/desktop/vaultd_wasm.aln`, alongside executable raw/gzip size gates on compiled Wasm outputs.
- **Mandatory Wave Tests:**
  - Lean 4 proof verification (`-DwarningAsError=true`, `0 sorry`, `#print axioms` audited) + single-check mutants across all 7 roots (`PQ-0..PQ-6`, including `MIG-0 -> MIG-2` jump rejection, `MIG-1 -> MIG-1` repeat rejection, departing-only quorum `continuing_voters_count == 0` rejection, `min_sync_epoch` mismatch rejection, `next_ep == MAX-EP` rejection, `enrollment_frozen` clearing rejection, and `PQ-6` fresh-vault `MIG-2` rotation).
  - Live 3-device (`A`, `B`, `C`) E2E suite:
    - Canonical 142 B header + 140 B wrap + worst-case 16-member envelope size verification (`<= 256 KiB`).
    - `PQ-0` genesis `MIG-2` + two-step `MIG-0 -> MIG-1 -> MIG-2` migration + full checkpoint bootstrap package catch-up.
    - Unconditional dual-PRF `ML-KEM-768 + X25519` hybrid wrap/unwrap; split-key proposer caught by receiver-local `epoch_key_commit` (uniform `ERR_AUTH` + `sync_halted = 1`).
    - Duplicate public key across active+tombstone rejected, post-migration parent-key substitution rejected, non-parent proposer rejected, and proposer-vs-vote domain separation.
    - `Ed25519 + ML-DSA-65` 2-of-3 parent-quorum finality, stale/conflicting vote rejected, and idempotent reinstall preserving `sender_msg_count`.
    - `1 -> 0` downgrade and `AOSVLTSYNC1` post-`MIG-1` rejected (`ERR_DOWNGRADE`).
    - Delayed sibling fork detection within 64-epoch window + persistent `sync_halted = 1` (`ERR_FORK`) + `ERR_STALE_EPOCH` pre-checkpoint rejection + `PQ-6` fresh-vault `MIG-2` rotation (`new_vault_uuid != old_vault_uuid`).
    - 65th revocation latching `enrollment_frozen = 1` + `overflow_tomb_chain` without eviction.
    - **Relay-tampered `kem_ct` attachment under unchanged certified hash returning transient non-latching `ERR_FRAME` (zero decapsulation, no halt)** vs **quorum-certified undecryptable/mismatched `kem_ct` returning uniform `ERR_AUTH` + durable `sync_halted = 1`**.
    - Checkpoint bootstrap with zero subsequent envelopes; tampered `mldsa65_sig` rejected.
    - Device `C` revocation setting `min_sync_epoch = next_ep` and rejecting delayed old-epoch frames from `C`.
