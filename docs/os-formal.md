# AlienOS Layer-0 Microkernel Formal Verification (`bench/verify/os/`)

Machine-checked **Init-only Lean 4.36.0** formal verification suite for the AlienOS Layer-0 microkernel primitives and capability-mediated multi-domain state machine, paired with direct `alien --verify` and `--verify-native` extraction of pure-Alien kernel contracts.

- **Zero Mathlib / zero external Lean packages:** core Lean 4 `Init` only (`lean -DwarningAsError=true`).
- **Zero `sorry`, zero custom axioms, zero `native_decide` / `bv_decide`:** every public theorem is audited 1-to-1 with `#print axioms`, allowing only standard Lean axioms `propext`, `Quot.sound`, and `Classical.choice`.
- **Verified proof inventory:**
  - **Hand-written Init-only proof suite** (`bench/verify/os/*.lean`, 6 modules): **215 public theorems** (**389 total** including 174 `private` helpers), covering **38/38 headline invariants**, with `0 sorry`, `0 sorryAx`, and `0` warnings.
  - **Exact declaration enforcement:** the gate enforces exact counts, requires all headline names and the public T23..T26, T27..T30, T31..T34, and T35..T38 witnesses, and matches all **215/215** public declarations to their `#print axioms` reports by name and order.
  - **Drift checks:** the runner verifies 16 inventory claims across this guide, the OS [design](designs/os/alien-os-design.md), [API](os.md), [example README](../examples/alien_os/README.md), and broader proof summaries.
  - **Implementation anchors:** the runner requires 344 whitespace-normalized source fragments covering T19..T38; the T35..T38 pins quote whole definitions or guards with their neighbors, never test assertions. These pins catch source edits; they do not establish binary refinement.
  - **Direct Alien-to-Lean extraction** ([`bench/verify/os/os_spec_extract.aln`](../bench/verify/os/os_spec_extract.aln)):
    - **22 pure (`--caps none`) contracts** discharged by **22 contract theorems** (`0 sorry`) via `build/alien --verify`.
    - **231 VCs / 169 kernel certificates** via `build/alien --verify-native`.
    - **106 Lean 4.36.0 theorem declarations** including 84 generated support facts.

## Module Map

- **[`AlienOSModel.lean`](../bench/verify/os/AlienOSModel.lean):**
  - **Role:** Layer-0 capability, PTE, frame, ring, and 14-action kernel model; separate SDK slot-retirement projection.
  - **Public (total incl. private):** 0 (0)
- **[`CapProofs.lean`](../bench/verify/os/CapProofs.lean):**
  - **Role:** **T1** monotonic attenuation, **T2** object epoch revocation and SDK slot retirement, **T7** bitfield round-trip and PTE hardware checks.
  - **Public (total incl. private):** 75 (82)
- **[`FrameProofs.lean`](../bench/verify/os/FrameProofs.lean):**
  - **Role:** **T5** frame bitmap disjointness, conservation, reclamation, and multi-word bitmap refinement.
  - **Public (total incl. private):** 33 (45)
- **[`IpcProofs.lean`](../bench/verify/os/IpcProofs.lean):**
  - **Role:** **T6** sequential SPSC ring safety, FIFO refinement, and 64-bit unsigned counter wraparound.
  - **Public (total incl. private):** 26 (31)
- **[`MovePageProofs.lean`](../bench/verify/os/MovePageProofs.lean):**
  - **Role:** **T4** zero-copy page ownership, `MOVED` tombstones, voluntary unmap, W^X, and domain isolation.
  - **Public (total incl. private):** 23 (23)
- **[`KernelInvariants.lean`](../bench/verify/os/KernelInvariants.lean):**
  - **Role:**
    - **T3** capability gating, provenance, partition integrity, and 15-step full-protocol witness.
    - **T15..T18** VFS, launcher, and scheduler rollback invariants with the T15->T16 `VfsInv` bridge.
    - **T19..T22** branchless and selected-epoch rejection, `obj_init` retirement, 32-bit ring distance, and staged-transfer invariants.
    - **T23..T26** ELF64 page safety, x86-64 return and entry flags, K3 teardown equivalence, and staged IPC authority transitions.
    - **T27..T30** borrowed SDK revocation, VirtIO-Net DMA and fault latching, KVM port and memslot policy, and snapshot delegation.
    - **T31..T34** canonical VFS and host confinement, service reply isolation, ELF64 entry coverage, and K4 I/O and entry flags.
    - **T35..T38** SDK frame custody, tombstone isolation, reservation headroom, and bounded audit plus Wasm recovery with the T35<->T36 unified-table refinement bridge.
  - **Public (total incl. private):** 58 (208)
- **Total (Init-only suite):**
  - **Role:** **6 Lean 4.36.0 files**
  - **Public (total incl. private):** **215 (389)**

## Core Security & Safety Theorems (T1 through T7)

### T1: Monotonic Authority Attenuation ([`CapProofs.lean`](../bench/verify/os/CapProofs.lean))

- [`cap_derive_monotonic`](../bench/verify/os/CapProofs.lean#L622): `cap_derive` never grants any right bit absent from the parent (`(cap_rights child &&& ~~~cap_rights parent) = 0#8`), preserves `obj_id` and `epoch`, and sets `cap_rights child = cap_rights parent &&& mask`.
- [`cap_derive_some_iff`](../bench/verify/os/CapProofs.lean#L610) and [`cap_derive_preserves_validity`](../bench/verify/os/CapProofs.lean#L639): derivation succeeds iff the parent passes `cap_check` with `RIGHT_G` (bit 5 = 32, matching `lib/os/sys.aln` and `tests/alien_s_os_selftest.aln`), preserving object validity.
- [`derived_chain_monotonic`](../bench/verify/os/CapProofs.lean#L688): proves monotonicity across arbitrarily deep transitive derivation chains (`DerivedFrom`).

### T2: O(1) Epoch Revocation Soundness & Zero ABA ([`CapProofs.lean`](../bench/verify/os/CapProofs.lean), [`KernelInvariants.lean`](../bench/verify/os/KernelInvariants.lean))

- **Monotonic epoch bump & saturation:** [`cap_revoke_epoch_monotonic_no_aba`](../bench/verify/os/CapProofs.lean#L702) and [`cap_epoch_saturation_witness`](../bench/verify/os/CapProofs.lean#L850) prove bumping an object's 31-bit epoch either increments `obj_epoch.toNat` by `+1` or retires the object permanently at `maxEpoch` (`2^31 - 1`), preventing wraparound.
- **Descendant & slot invalidation:**
  - [`cap_revoke_epoch_invalidates_descendants`](../bench/verify/os/CapProofs.lean#L752) and [`cap_revoke_epoch_preserves_other_objects`](../bench/verify/os/CapProofs.lean#L772): one O(1) epoch bump invalidates the root and every derived descendant without touching any distinct `oid' != oid`.
  - [`cap_revoke_slot_invalidates`](../bench/verify/os/CapProofs.lean#L785) and [`cap_revoke_slot_step_invalidates`](../bench/verify/os/KernelInvariants.lean#L983): Layer-0 slot revocation clears only the targeted active bit, rejects every requested rights mask on that target, and leaves all other slots valid.
- **SDK slot retirement (separate from the packed object epoch):**
  - [`ref_slot_revoke_establishes_retirement`](../bench/verify/os/CapProofs.lean#L933): revoking an issued slot at `2^52 - 1` clears `active`, sets `retired`, and does not wrap the epoch.
  - [`ref_slot_retired_trace_rejects_all_tokens`](../bench/verify/os/CapProofs.lean#L1015): every future state of the projected trace rejects the old slot ID and all saved reservation epochs, even after eviction and fresh mints.
  - [`ref_slot_operational_saturation_witness`](../bench/verify/os/CapProofs.lean#L1033) exercises the ceiling boundary, including rejection of a previously matching one-shot reservation.
  - [`ref_slot_mint_to_retirement_witness`](../bench/verify/os/CapProofs.lean#L1129) constructs a symbolic projected trace from an epoch-1 mint through `2^52 - 1` authorized revocations to retirement.
- **Global invalidation & zero ABA:** [`cap_revoke_obj_global_invalidation`](../bench/verify/os/KernelInvariants.lean#L438) and [`retired_oid_never_reallocated`](../bench/verify/os/KernelInvariants.lean#L472), combined with [`OSInvariant`](../bench/verify/os/AlienOSModel.lean#L941) (`cap_epoch <= obj_epoch`) and freshness on object creation (`obj_epoch = 0 /\ retired = false`), prevent resurrection and retired-`ObjId` reuse across all domains.

### T3: Unforgeable Channel Binding, Capability-Mediated Non-Escalation & Partition Integrity ([`KernelInvariants.lean`](../bench/verify/os/KernelInvariants.lean))

- **Inductive kernel invariant:**
  - [`os_step_preserves_inv`](../bench/verify/os/KernelInvariants.lean#L133), [`reachable_preserves_inv`](../bench/verify/os/KernelInvariants.lean#L433), and [`channel_binding_unique`](../bench/verify/os/KernelInvariants.lean#L458) preserve the 9-clause [`OSInvariant`](../bench/verify/os/AlienOSModel.lean#L941) (including [`ChanBoundInv`](../bench/verify/os/AlienOSModel.lean#L922)) across all **14** transitions of [`OSStep`](../bench/verify/os/AlienOSModel.lean#L684).
  - `createObj` mints only `.generic` objects; `spawnDomain` exclusively mints `.domain` objects; `createChannel` exclusively mints `.channel` objects with unique 1-to-1 `chan_bound` registration (`ipcPush`/`ipcPop` check both `chan_bound` and `.channel chan`).
  - Every capability-writing step requires an empty destination slot (`cap_active = false`).
- **Negative capability-gating proofs:** [`createObj_cannot_forge_channel`](../bench/verify/os/KernelInvariants.lean#L533), [`ipcPush_requires_send_right`](../bench/verify/os/KernelInvariants.lean#L539), [`killDomain_requires_domain_kill_cap`](../bench/verify/os/KernelInvariants.lean#L547), and [`capSend_requires_shared_channel`](../bench/verify/os/KernelInvariants.lean#L557).
- **Transfer safety & partition integrity:**
  - [`cross_domain_transfer_preserves_active_caps`](../bench/verify/os/KernelInvariants.lean#L507): empty-target-slot discipline prevents cross-domain capability clobbering.
  - [`partition_integrity_step`](../bench/verify/os/KernelInvariants.lean#L571): under bidirectional [`NoCrossBoundaryAuthority`](../bench/verify/os/AlienOSModel.lean#L908), any single step by `actor not in S` leaves every `d in S`'s capability table, liveness/generation, page tables, frame ownership, and bound IPC rings strictly unchanged.
- **Provenance & confinement:** [`reachableTrace_cap_provenance`](../bench/verify/os/KernelInvariants.lean#L828), [`reachable_global_non_escalation`](../bench/verify/os/KernelInvariants.lean#L836), and [`domain_isolation_confinement`](../bench/verify/os/KernelInvariants.lean#L896) trace every valid capability via object-exact [`HasAuth`](../bench/verify/os/AlienOSModel.lean#L874) along creation and transfer events, never exceeding `creator_rights` and staying confined outside any partition `S` without cross-boundary transfer.
- **Dead-domain cleanup:** [`dead_domain_cannot_step`](../bench/verify/os/KernelInvariants.lean#L713), [`dead_domain_all_caps_inactive`](../bench/verify/os/KernelInvariants.lean#L719), [`dead_domain_no_pages`](../bench/verify/os/KernelInvariants.lean#L723), and [`kill_domain_inert_and_isolated`](../bench/verify/os/KernelInvariants.lean#L736) prove killed domains cannot step and satisfy full cleanup (`cap_active = false`, no mapped PTEs, no owned frames, bumped `dom_gen`, reclaimed frames).
- **End-to-end safety & 15-step witness:**
  - [`alienos_master_kernel_safety`](../bench/verify/os/KernelInvariants.lean#L910) combines the full safety guarantees.
  - [`kernel_reachable_witness`](../bench/verify/os/KernelInvariants.lean#L1182) constructs a concrete **15-step trace covering all 14 `OSAction` constructors**, linking a 12-action `ReachableTrace` prefix to three explicit `OSStep`s: slot revocation, object revocation across three capabilities, and killing domain 2 while it owns frame 1.
  - The witness verifies both revocations against every rights mask, frame reclamation, generation bump, and dead-domain cleanup.

### T4: Zero-Copy Ownership Exclusivity, `MOVED` Tombstones & Voluntary Unmap ([`MovePageProofs.lean`](../bench/verify/os/MovePageProofs.lean))

- **Pairwise exclusivity across kernel steps:** [`os_step_frame_ownership_pairwise`](../bench/verify/os/KernelInvariants.lean#L972) proves that after any invariant-preserving `OSStep` (`allocMapPage`, `movePage`, `unmapFreePage`), any two mapped PTEs for the same physical frame belong to the same domain regardless of write/execute permissions.
- **Access exclusivity & W^X:** [`page_access_exclusive`](../bench/verify/os/MovePageProofs.lean#L48), [`page_write_exclusive`](../bench/verify/os/MovePageProofs.lean#L70), and [`page_wx_invariant`](../bench/verify/os/MovePageProofs.lean#L77) enforce at most one live domain per mapped user frame and never simultaneous write+execute.
- **Atomic `move_page` & tombstones:**
  - [`move_page_preserves_inv`](../bench/verify/os/MovePageProofs.lean#L222), [`move_page_src_tombstone_and_err_moved`](../bench/verify/os/MovePageProofs.lean#L281), [`move_page_dst_exclusive`](../bench/verify/os/MovePageProofs.lean#L295), [`move_page_double_move_fails`](../bench/verify/os/MovePageProofs.lean#L307), and [`move_page_hw_pte_tombstone`](../bench/verify/os/MovePageProofs.lean#L317).
  - `move_page` atomically installs a canonical `.moved` tombstone (`ERR_MOVED` on reads/writes, `pte_present = false`, `pte_moved = true`, `pte_nx = true`) on `src` and exclusive ownership on `dst`.
- **Voluntary unmap:** [`unmap_page_preserves_inv`](../bench/verify/os/MovePageProofs.lean#L333) and [`unmap_page_hw_pte_unmapped`](../bench/verify/os/MovePageProofs.lean#L385) clear `d`'s PTE to `.unmapped` (`ERR_UNMAPPED`, `pte_present = false`, `pte_moved = false`, canonical), reserving `.moved` strictly for linear transfer.

### T5: Physical Frame Bitmap Allocator Disjointness, Conservation & Multi-Word Refinement ([`FrameProofs.lean`](../bench/verify/os/FrameProofs.lean))

- **Abstract allocator conservation & disjointness:**
  - [`bitmap_conservation`](../bench/verify/os/FrameProofs.lean#L41), [`frame_alloc_fresh`](../bench/verify/os/FrameProofs.lean#L235), [`frame_alloc_preserves_inv`](../bench/verify/os/FrameProofs.lean#L262), and [`frame_alloc_consecutive_disjoint`](../bench/verify/os/FrameProofs.lean#L309).
  - [`frame_free_no_double_free`](../bench/verify/os/FrameProofs.lean#L342), [`frame_free_post`](../bench/verify/os/FrameProofs.lean#L347), [`frame_free_preserves_inv`](../bench/verify/os/FrameProofs.lean#L374), [`frame_free_reallocatable`](../bench/verify/os/FrameProofs.lean#L412), and [`frame_free_from_full_reallocates_same`](../bench/verify/os/FrameProofs.lean#L430).
- **Domain reclamation coherence:** [`reclaim_domain_frames_spec`](../bench/verify/os/FrameProofs.lean#L556) assumes bitmap/owner coherence (`bm.bits f = decide (owner f ≠ .free)`), proving reclaiming domain `d` preserves `FrameBitmapInv`, never frees another domain's frames, and stays coherent with `revoke_domain`.
- **Multi-word `BitVec 64` refinement:**
  - [`WordBitmapRefines`](../bench/verify/os/AlienOSModel.lean#L347), [`word_bitmap_init_refines`](../bench/verify/os/FrameProofs.lean#L726), [`word_bitmap_alloc_refines`](../bench/verify/os/FrameProofs.lean#L873), [`word_bitmap_free_refines`](../bench/verify/os/FrameProofs.lean#L960), and [`word_bitmap_partial_tail_witness`](../bench/verify/os/FrameProofs.lean#L1056).
  - [`word_ctz64_of_not_full`](../bench/verify/os/FrameProofs.lean#L661), [`word_set_bit_spec`](../bench/verify/os/FrameProofs.lean#L617), and [`word_clear_bit_spec`](../bench/verify/os/FrameProofs.lean#L627).
  - Matches `phys_alloc_frame` / `phys_free_frame` ([`tests/alien_s_os_selftest.aln`](../tests/alien_s_os_selftest.aln#L189)) lockstep, including partial tail-word padding (`total_frames % 64 ≠ 0`) so `ctz64(~~~w)` never returns an out-of-range frame.

### T6: Sequential SPSC IPC Ring FIFO Preservation & 64-Bit Counter Wraparound ([`IpcProofs.lean`](../bench/verify/os/IpcProofs.lean))

- **FIFO refinement against `List`:**
  - [`ring_mask_eq_mod`](../bench/verify/os/IpcProofs.lean#L46), [`ring_live_mask_distinct`](../bench/verify/os/IpcProofs.lean#L72), [`ipc_push_none_iff_full`](../bench/verify/os/IpcProofs.lean#L137), [`ipc_push_preserves_inv`](../bench/verify/os/IpcProofs.lean#L151), and [`ipc_push_no_corrupt_existing`](../bench/verify/os/IpcProofs.lean#L167).
  - [`ipc_push_refines_snoc`](../bench/verify/os/IpcProofs.lean#L190), [`ipc_pop_refines_cons`](../bench/verify/os/IpcProofs.lean#L269), and [`ipc_fifo_exact_roundtrip`](../bench/verify/os/IpcProofs.lean#L370) under `RingInv` (`pow < 64 ∧ head <= tail ∧ tail - head <= 2^pow`).
- **64-bit modular counter wraparound:**
  - [`u64_ring_wrap_refines_nat`](../bench/verify/os/IpcProofs.lean#L415), [`u64_push_refines`](../bench/verify/os/IpcProofs.lean#L456), [`u64_pop_refines`](../bench/verify/os/IpcProofs.lean#L481), and [`u64_wraparound_witness`](../bench/verify/os/IpcProofs.lean#L506).
  - Proves exact `BitVec 64` modular counter correspondence (`(tail64 - head64).toNat = tail - head` and `(idx64 &&& mask64).toNat = idx % 2^pow`) even when `tail` wraps past `2^64` so `tail64.toNat < head64.toNat`.

### T7: 64-Bit Capability & Canonical PTE Bitfield Round-Trip ([`CapProofs.lean`](../bench/verify/os/CapProofs.lean))

- **64-bit capability word bijection:**
  - [`cap_masks_disjoint`](../bench/verify/os/CapProofs.lean#L60), [`cap_masks_cover_all_64_bits`](../bench/verify/os/CapProofs.lean#L69), [`cap_rights_pack`](../bench/verify/os/CapProofs.lean#L74), [`cap_obj_id_pack`](../bench/verify/os/CapProofs.lean#L86), [`cap_epoch_pack`](../bench/verify/os/CapProofs.lean#L103), [`cap_active_pack`](../bench/verify/os/CapProofs.lean#L121), and [`cap_pack_unpack_eq`](../bench/verify/os/CapProofs.lean#L130).
  - Proves a complete 64-bit partition (`8b rights | 24b obj_id | 31b epoch | 1b active`) and exact `BitVec 64` round-trip.
- **Canonical x86-64 PTE bitfields & hardware checks:**
  - [`pte_masks_disjoint`](../bench/verify/os/CapProofs.lean#L174), [`pte_pfn_pack`](../bench/verify/os/CapProofs.lean#L192), [`pte_phys_pack`](../bench/verify/os/CapProofs.lean#L223) (`0x000FFFFFFFFFF000 = 4503599627366400`), and [`pte_present_pack`](../bench/verify/os/CapProofs.lean#L274) through [`pte_nx_pack`](../bench/verify/os/CapProofs.lean#L322).
  - [`pte_pack_canonical`](../bench/verify/os/CapProofs.lean#L349), [`pte_pack_no_hugepage_ps`](../bench/verify/os/CapProofs.lean#L383), [`pte_pack_unpack_eq`](../bench/verify/os/CapProofs.lean#L393), [`pte_pack_wx_enforces_wx`](../bench/verify/os/CapProofs.lean#L438), [`pte_pack_wx_enforces_tombstone`](../bench/verify/os/CapProofs.lean#L460), [`pte_mk_moved_properties`](../bench/verify/os/CapProofs.lean#L480), [`pte_check_hw_ro_allows_read`](../bench/verify/os/CapProofs.lean#L492), and [`pte_wx_denies_rwx_check`](../bench/verify/os/CapProofs.lean#L513).

### VFS, Launcher & Scheduler Rollback Invariants (T15 through T18, [`KernelInvariants.lean`](../bench/verify/os/KernelInvariants.lean))

Four headline theorems (plus the public T15->T16 [`vfs_init_establishes_vfs_inv`](../bench/verify/os/KernelInvariants.lean#L1420) bridge) formalize Tier-1/Tier-2 VFS, launcher, and scheduler invariants. Together with the 14 Layer-0 invariants and T19..T38 below, they form the required headline set audited in [`tests/run_os_formal_test.aln`](../tests/run_os_formal_test.aln):

- **14 Layer-0 headline invariants:**
  - T1: `cap_derive_monotonic`
  - T2: `cap_revoke_epoch_monotonic_no_aba`, `cap_revoke_obj_global_invalidation`, `retired_oid_never_reallocated`
  - T3: `os_step_preserves_inv`, `channel_binding_unique`, `partition_integrity_step`, `domain_isolation_confinement`, `kill_domain_inert_and_isolated`
  - T4: `move_page_preserves_inv`
  - T5: `bitmap_conservation`, `word_bitmap_alloc_refines`
  - T6: `ipc_fifo_exact_roundtrip`
  - T7: `cap_pack_unpack_eq`
- **T15 ([`vfs_ancestor_conflict_order_independent`](../bench/verify/os/KernelInvariants.lean#L1455)) & bridge ([`vfs_init_establishes_vfs_inv`](../bench/verify/os/KernelInvariants.lean#L1420)):**
  - Models whole-manifest VFS initialization ([`init-files`](../lib/os/vfs.aln#L52) and [`os-vfs-new`](../lib/os/vfs.aln#L63)): file count `m.length <= maxFiles`, per-file quota, cumulative `used + size <= quota_total`, and segment-boundary ancestor conflicts (`parent-file-p init p 1`, modeled by `vfsStrictPrefix`).
  - Proves that for any `List.Perm m1 m2`, `vfsInitManifest` returns identical acceptance/rejection and byte accounting regardless of insertion order, rejects any ancestor/descendant pair in both orders, and establishes T16's [`VfsInv`](../bench/verify/os/KernelInvariants.lean#L1313) for every accepted duplicate-free manifest.
- **T16 ([`vfs_write_no_mutation_on_reject_and_quota`](../bench/verify/os/KernelInvariants.lean#L1673)):**
  - Models all 12 guard classes of [`os-vfs-write`](../lib/os/vfs.aln#L130): invalid path, root `"/"`, immutable scope, create-on-existing conflict, update-on-missing target, create-CAS `expectedRev != 0`, update-CAS `expectedRev != f.rev`, ancestor/descendant overlap, file-count quota, per-file quota, total-byte quota, and the 52-bit revision ceiling (`2^52 - 1`).
  - Proves every rejected write returns `res.state = s` unchanged, and every accepted write preserves [`VfsInv`](../bench/verify/os/KernelInvariants.lean#L1313) (unique paths, tree non-overlap, exact `used = vfsFilesTotalSize files <= quota_total`, `files.length <= max_files`, and `rev = s.rev + 1 <= 2^52 - 1`).
- **T17 ([`launch_role_intersection_containment`](../bench/verify/os/KernelInvariants.lean#L1926)):**
  - Models [`os-launch-for`](../lib/os.aln#L731) (`filterRoleRows` followed by atomic `launchLoop` / `launchGrantsLoop`).
  - Proves every admitted `(role, principal, grants)` tuple lies in `declaredRoles ∩ hostRows`, undeclared roles receive zero grants and never appear in `res.admitted`, admitted role names are duplicate-free (`Nodup`), any failure rolls back atomically to `kst0`, and adding or removing undeclared host rows leaves `osLaunchFor` and `kst` identical.
- **T18 ([`atomic_step_rollback_consistency`](../bench/verify/os/KernelInvariants.lean#L2127)):**
  - Models [`os-trap`](../lib/os/sys.aln#L173), [`trap`](../lib/os.aln#L280), compound [`h-clock`](../lib/os.aln#L512) `advance` (`yield` + `clock_ns`), and [`run-loop`](../lib/os.aln#L596) over parametric `(K, E)` with the 1,024-effect ceiling and reversed-list accumulator (`pushEffects` + `reverse`).
  - Proves any failed trap (including malformed driver results or compound `advance` failing on `clock_ns` after `yield`) or effect-log overflow leaves output state and materialized effects 1-to-1 equal to pre-step values, while accepted steps preserve `SchedRunInv` and append drained effects in chronological order.

### Ring-0 Leaf & Reference-Kernel IPC Invariants (T19 through T22, [`KernelInvariants.lean`](../bench/verify/os/KernelInvariants.lean))

Four headline theorems formalize the Typed Alien-S Layer-0 leaves in [`tests/alien_s_os_selftest.aln`](../tests/alien_s_os_selftest.aln) (`cap_check`, `obj_init`, `obj_revoke_all`, `ipc_ring_push`, `ipc_ring_pop`) and the reference kernel's staged IPC in [`lib/os/ref_ipc.aln`](../lib/os/ref_ipc.aln). All four are proved over exact `BitVec` / `List` models with `0 sorry`, no `decide` over 64-bit or 32-bit domains, and standard Lean axioms only:

- **T19 ([`cap_epoch_branchless_nonpos_reject`](../bench/verify/os/KernelInvariants.lean#L2378)):**
  - Proves for all `2^64` epoch words `cep` (including `0`, `-1`, `INT64_MIN`, `INT64_MAX`) that `(cep ||| (cep - 1#64)).msb = true <-> cep.toInt <= 0`, [`epochNonPosMask`](../bench/verify/os/KernelInvariants.lean#L2303) is the exact sign fill, and `((cep ^^^ cur) ||| fill) = 0#64 <-> (cep = cur /\ cep.toInt > 0)`.
  - [`capEpochAccept`](../bench/verify/os/KernelInvariants.lean#L2308) therefore rejects every forged non-positive epoch (including `-1` matching `obj_get_epoch`'s out-of-range sentinel or `INT64_MIN`) and accepts every matching positive epoch.
  - [`capCheckSelected`](../bench/verify/os/KernelInvariants.lean#L2345) models the selected-epoch guard in `cap_check` (mapping a rights failure to epoch `0` and rejecting `checked <= 0` before lookup) and proves it equals `rightsOk && capEpochAccept cep cur` for every input (`rightsOk /\ cep = cur /\ cep > 0`).
- **T20 ([`obj_init_monotonic_no_resurrection`](../bench/verify/os/KernelInvariants.lean#L2526)):**
  - Models the 16-byte `ObjEntry` state machine ([`objInit`](../bench/verify/os/KernelInvariants.lean#L2418), [`objRevokeAll`](../bench/verify/os/KernelInvariants.lean#L2426), [`objRun`](../bench/verify/os/KernelInvariants.lean#L2443); `epoch = 0` fresh, `> 0` active, `-1` retired, `INT64_MAX` saturated).
  - Once retired (`epoch < 0`), no finite `obj_init`/`obj_revoke_all` sequence yields a positive epoch; every non-empty sequence leaves `epoch = -1` and `state = 0`.
  - Re-initializing an active object advances its epoch by `+1` (returning `0`) or retires it at `INT64_MAX` (returning `-2`) without wrapping to `INT64_MIN`.
  - After any non-empty sequence, every capability with epoch at most the pre-sequence epoch is permanently rejected by the T19 test.
- **T21 ([`ipc_ring32_modular_distance_sound`](../bench/verify/os/KernelInvariants.lean#L2613)):**
  - Models raw 32-bit counters with `used = tail - head` ([`ring32Used`](../bench/verify/os/KernelInvariants.lean#L2564)) and any mask `m < 2^32 - 1`.
  - [`ring32Push`](../bench/verify/os/KernelInvariants.lean#L2569) succeeds iff `used <= m` (storing at `tail & m` with `used' = used + 1`), and [`ring32Pop`](../bench/verify/os/KernelInvariants.lean#L2576) succeeds iff `0 < used <= m + 1` (returning slot `head & m` with `used' = used - 1`), covering wraparound across `0xffffffff -> 0`.
  - Every corrupted header with `used > m + 1` (such as `head = 5, tail = 2`) fails closed on both push and pop, and for power-of-two `m + 1`, a push never overwrites any live slot `(head + i) & m`.
- **T22 ([`staged_xfer_seq_reservation_send_recheck`](../bench/verify/os/KernelInvariants.lean#L3204)):**
  - [`stagedStep`](../bench/verify/os/KernelInvariants.lean#L2760) models direct sends, reservations, commits ([`stagedCommitFor`](../bench/verify/os/KernelInvariants.lean#L2743)), aborts, receives, and sender-slot revocation under the [`send-seq-room-p`](../lib/os/ref_ipc.aln#L226) rule [`stagedSeqRoom`](../bench/verify/os/KernelInvariants.lean#L2701).
  - [`StagedInv`](../bench/verify/os/KernelInvariants.lean#L2802) holds across all finite traces: `next_ipc + |xfers| <= 2^52 - 1`, audit logs are monotonic, `next_ipc` never decreases, and issued sequence numbers are strictly increasing below `2^52 - 1`.
  - With effect room, committing any pending reservation always succeeds (delivered or quarantined) and never fails with "ipc sequence exhausted".
  - A commit whose sender lost its `SEND` right ([`commit-err`](../lib/os/ref_ipc.aln#L556)) leaves receiver queues and `next_ipc` unchanged, appends only a `quarantine` audit record, reclaims the frame, and retires the reservation; along every later trace, no commit record or queue entry carries that reservation's id ([`NeverDelivered`](../bench/verify/os/KernelInvariants.lean#L2818)).
- **Implementation correspondence:** `test-staged-ipc-model-invariants` in [`tests/os/os_app_api_test.aln`](../tests/os/os_app_api_test.aln) replays 24 seeded 300-step traces of the reference kernel (half at the 52-bit ceiling, a third with 40-slot / 12-frame / 4-entry tables) checking `StagedInv` and quarantine invariants after every step.
- **Non-vacuity (`wave11_nonvacuity_witness`):**
  - Checks accepted (`5 = 5`, `INT64_MAX`) and rejected (`0`, `-1`, `INT64_MIN`, mismatch, missing rights) epochs in both `cap_check` formulations.
  - Exercises `0 -> 1 -> 2` re-initialization, retired and saturated objects, wraparound pushes/pops across `0xffffffff -> 0 -> 1`, and the corrupted `head = 5, tail = 2` header.
  - Runs concrete staged traces covering revoked-sender quarantine, sequence-`0` delivery, replayed-commit rejection, and ceiling-state commit headroom.

### ELF64, x86-64 Entry, K3 Teardown, and IPC Authority (T23 through T26)

- **T23 ([`elf64_load_page_wx_reserved_sound`](../bench/verify/os/KernelInvariants.lean#L3515)):**
  - Every accepted list of nonempty `PT_LOAD` spans is readable, has non-wrapping memory/file extents, has no 4 KiB physical page that is both writable and executable, and excludes page 0 and each profile's reserved pages.
  - Boot and SMP+Net reject differing W/X flags on a shared page; K1 accumulates permissions; K3 rejects all page sharing; K4 requires one RX and one RW load (in either order) plus linked image bounds.
  - Reserved pages: Boot protects PVH (and witness pages in warm mode); SMP+Net protects PVH, DMA, and the domain pool.
- **T24 ([`x64_sysret_window_entry_flags_sound`](../bench/verify/os/KernelInvariants.lean#L3556)):**
  - K3's unsigned `RIP - U_CODE < 8192` and K4's exact code PFN admit only lower-half canonical RIPs (`RIP < 2^47`), ruling out the CVE-2012-0217 noncanonical `SYSRET` hazard.
  - Return state guards: K3 bounds stack delta to `<= 4096` with `0xed7` RFLAGS allowlist (requiring bit 1); K4 uses a separate stack PFN and fixed RFLAGS `2`; Boot checks address/PTE permissions with `(flags & 0x8d5) | 2`. Modeled returns never set TF, IOPL, NT, or AC.
  - Entry flag scrubbing: for all incoming RFLAGS words, K3/K4 `SFMASK = 0x57700`, K1 `0x47700`, boot `0x3f7fd5`, or an IDT prologue with both clears leaves live DF and AC clear.
- **T25 ([`k3_teardown_four_pte_exact`](../bench/verify/os/KernelInvariants.lean#L3697)):**
  - For every 512-entry vector of raw 64-bit PTEs, both four-PTE fast-skip walks produce the exact same ordered reclaim log and `0`/`-2` result as a linear walk; a zero OR implies all four words are zero.
  - Both raw per-PTE formulas reclaim exactly present+owned dynamic frames (PFNs 8200..16383), ignore other entries without modifying status, record `-2` for any out-of-window present+owned entry without halting, and agree on bitmap word/bit indices.
- **T26 ([`staged_grant_send_revoke_dst_sound`](../bench/verify/os/KernelInvariants.lean#L3750)):**
  - A fresh durable SEND grant changes no counters, reservation authority, queues, audit records, or custody.
  - Destination-authority revocation blocks sends, reservations, and receives to that binding; an admitted commit then quarantines the frame without consuming an IPC sequence (or no-ops without effect room).
  - A receive grant can restore a still-live binding before commit, never delivers an already quarantined reservation, and every staged delivery still requires the reservation's own SEND slot at commit time.
- **Non-vacuity ([`wave14_nonvacuity_witness`](../bench/verify/os/KernelInvariants.lean#L3822)):** covers all five loader projections, byte-disjoint RX/RW shared-page rejection, reserved-page rejection, accepted/rejected return contexts, DF/AC clearing, a 512-word table with a static violation before dynamic reclaims, and IPC grant/denial/restore traces.

### Borrowed Handles, VirtIO-Net, KVM Policy, and Snapshot Delegation (T27 through T30)

- **T27 ([`borrowed_derive_revoke_noninterference`](../bench/verify/os/KernelInvariants.lean#L3908)):**
  - The first [`derive-mask`](../lib/os.aln#L762) intersection clears `K = 64` for `derive`, `subdir`, and both `derive-oneshot` variants (one-shot also clears `G = 32`); subsequent kernel intersections preserve the absence of `K` at any depth.
  - An issued non-borrowed descendant fails `revoke-obj` with `ERR_RIGHTS` before the driver runs (leaving object epochs and sibling slots unchanged), and direct revocation of an issued borrowed slot returns `ERR_PERM` before testing `K`.
- **T28 ([`vnet_dma_exclusion_reset_latching`](../bench/verify/os/KernelInvariants.lean#L4035)):**
  - Every admitted RX/TX descriptor byte lies in `[net_base + 0x1000, net_base + 0x43000)`, and the offset-first aperture check uses the same captured address and length as packet access.
  - A malformed descriptor or ring fault latches `DEVICE_NEEDS_RESET` and the host's `broken` flag; nonreset status writes preserve the latch, subsequent processing touches no guest RAM while set, and a status-zero reset clears device status without clearing the host flag.
- **T29 ([`kvm_io_policy_hybrid_partition_sound`](../bench/verify/os/KernelInvariants.lean#L4185)):**
  - Boot's [`boot_io_allowed`](../examples/alien_os/boot_x64/kvm_boot_policy.h#L7) and SMP+Net's [`handle_io`](../examples/alien_os/smp_net_x64/kvm_smp_net.c#L235) admit only COM1 (byte-wide, plus boot's negotiated THR extension with DLAB clear) and a single 16-bit ACPI OUT.
  - Widened `uint64_t` multiplication (`count` in boot, `size` in SMP+Net) prevents overflow and keeps payloads past the `kvm_run` header within its mmap.
  - The hybrid slot check guarantees a page-aligned, nonempty, pairwise-disjoint partition of `[0, 8 MiB)`, with two dirty-logged ranges flanking the hot RW slot.
- **T30 ([`snapshot_delegation_forest_epochs_sound`](../bench/verify/os/KernelInvariants.lean#L4337)):**
  - In the accepted snapshot projection ([`parent-p`](../examples/alien_os/os_snapshot.aln#L69)), every parent lookup reaches a strictly smaller slot ID, so every ancestor walk terminates at a root within the starting slot's hop bound.
  - Every ancestor contains the descendant's rights on the same object and epoch; captured object epochs are positive and at most the authoritative epoch; active slots have `slot_epoch = 1`, inactive slots have `slot_epoch > 1`, and inactive objects have `epoch = 10^12`.
- **Non-vacuity ([`wave16_nonvacuity_witness`](../bench/verify/os/KernelInvariants.lean#L4388)):** exercises borrowed/authorized revokes, aperture endpoints, malformed DMA, RAM-silent post-fault suffixes, status resets, boot and SMP+Net port admission and payload rejection, hybrid layouts, and a two-hop snapshot forest with rejected cycle, rights, and epoch cases.

### Canonical VFS, Service Replay, ELF64 Entry, and K4 I/O (T31 through T34)

- **T31 ([`vfs_canonical_fold_commit_sound`](../bench/verify/os/KernelInvariants.lean#L4622)):**
  - [`os-vfs-canon-p`](../lib/os/vfs.aln#L29) accepts `/` or an absolute path of at most 1,024 bytes and 32 nonempty segments (each `<= 255` bytes) with no empty, `.`, `..`, control, non-ASCII, or backslash components.
  - [`record-fold-path`](../lib/os/host.aln#L31) assigns distinct ASCII lowercase keys to differently spelled leaves and ancestors; [`commit-path`](../lib/os/host.aln#L197) strictly extends the root with no dot-prefixed segments.
  - Both walks reconfirm the root, check directory listings at each segment, follow no links, and cap new content and checked regular targets at 64 KiB.
- **T32 ([`service_endpoint_replay_isolation`](../bench/verify/os/KernelInvariants.lean#L4751)):**
  - [`os-service-exec`](../lib/os/service.aln#L265) maintains a global nondecreasing latest request ID (whose cached bytes decode to that ID) and a FIFO of at most 64 replies.
  - Only the original endpoint can replay its byte-identical latest request; a foreign endpoint or altered bytes for that ID receive `-4`, and valid older requests receive `-2`, never running the handler or mutating state.
  - [`os-service-read`](../lib/os/service.aln#L283) returns exact cached bytes to the original endpoint for any retained ID, and `-2` with no bytes to foreign callers.
- **T33 ([`elf64_pre_kvm_entry_page_sound`](../bench/verify/os/KernelInvariants.lean#L4822)):**
  - Density's [`k4_elf_validate_buf`](../bench/alien_os/density/kvm_host.c#L451) and boot's [`elf64_load_image`](../examples/alien_os/boot_x64/kvm_boot_elf.h#L41) require readable, identity-linked loads with file/virtual alignment congruent modulo 4096, forbidding W+X on any physical page even across byte-disjoint loads.
  - Inclusive PFNs `[p_paddr / 4096, (p_paddr + p_memsz - 1) / 4096]` exclude page 0 and each loader's reserved regions (density control/sample/stack/heap, or boot PVH/witness pages).
  - The entry point must lie inside file-backed bytes of a readable, executable load, not merely within its memory span.
- **T34 ([`k4_io_payload_entry_flags_sound`](../bench/verify/os/KernelInvariants.lean#L4889)):**
  - Density's [`k4_io_allowed`](../bench/alien_os/density/kvm_policy.h#L13) admits only a single-byte write to port `0xe9`; dispatch fails before reading on non-I/O exits or policy failures, and widened arithmetic keeps payloads past the header inside the mmap.
  - On `SYSCALL`, `IA32_FMASK = 0x57700` clears AC and DF; all 32 exception stubs in [`kvm_guest.S`](../bench/alien_os/density/kvm_guest.S) clear both via `cld; clac` before the common supervisor path.
- **Non-vacuity ([`wave18_nonvacuity_witness`](../bench/verify/os/KernelInvariants.lean#L4939)):** checks path/fold cases, 64 KiB commit/load bounds, rejected hidden paths and listings, owner/foreign retries across eviction, ELF reserved-page/shared-page/unreadable/BSS-entry rejections, I/O admission and rejection, and dirty flags on `SYSCALL` and all 32 exception vectors.

### SDK Frame Custody, Tombstones, Reservations, and Wasm Recovery (T35 through T38)

- **T35 ([`sdk_frame_custody_conserved`](../bench/verify/os/KernelInvariants.lean#L5187)):**
  - At default limits, every trace holds at most 256 live frames total and at most 128 in any domain name's custody; ordinary and pinned DMA allocations share that quota.
  - Owned, staged, and outgoing queued frames count against the owner/sender; send, reserve, delivery commit, and abort keep the sender's charge, while quarantine removes one.
  - A distinct-destination [`ipc-recv`](../lib/os/ref_ipc.aln#L513) moves exactly one charge without increasing the total or altering other domains; at quota it returns `ERR_LIMIT` with the entire original state unchanged.
  - A sender crash leaves outgoing queued frames charged to its name; a receiver crash reclaims them.
- **T35<->T36 bridge ([`sdk_custody_tombstone_refinement`](../bench/verify/os/KernelInvariants.lean#L5880)):**
  - One unified frame table holds T36's owner, state, move count, and tombstones alongside pending destination, channel, and pinned bit, using the source guards and tombstone-based [`custody-p`](../lib/os/ref_ipc.aln#L706) quota count.
  - Every unified step (accepted or rejected) projects to a valid T35 step, so T35's table and per-name bounds hold for the source count itself.
  - On every reachable table, each queued frame is charged to exactly one name: the sender whose tombstone holds the previous generation.
  - A full receiver's `ipc-recv` returns `ERR_LIMIT` unchanged; a successful receive moves one charge from sender to receiver.
  - After a domain crashes, its remaining charge equals its outgoing queued frames until received or until the receiver crashes.
- **T36 ([`sdk_incarnation_tombstone_isolation`](../bench/verify/os/KernelInvariants.lean#L5436)):**
  - [`ipc-handle-check`](../lib/os/ref_ipc.aln#L36) checks ownership before frame state; [`ref-principal-err`](../lib/os/ref.aln#L319) checks unknown name, then stale generation, then non-running state from the caller's own registry entry.
  - Stopped and non-live callers receive identical error text regardless of frame, handle, or parse result.
  - On the foreign branch, a live caller probing a well-formed handle gets the `ERR_PERM` text of an absent frame regardless of state or move count, unless its own tombstone matches its instance and the probed generation is at most the recorded one (`ERR_MOVED`).
  - Frames reclaimed by receiver crash (no tombstone) and respawned successors (different instance generation) are proved directly.
  - Induction shows the source's `moves - 1` test on reachable queued frames matches T35's sender charge; non-self quarantine stamps the previous owner, while crash and kernel self-quarantine add no stamp.
- **T37 ([`sdk_reservation_cap_and_headroom`](../bench/verify/os/KernelInvariants.lean#L5233)):**
  - The default sender cap is 32 pending reservations across all channels, and each channel holds at most 64 queued frames plus pending reservations; an at-cap reserve returns `ERR_LIMIT` unchanged.
  - One sender's reservations leave at least `32 - other` of the 64 channel slots (where `other` is the rest of the channel load, including that sender's queued frames), so a lone sender at 32 leaves 32 free.
  - Any eligible peer below cap can reserve immediately whenever `other` is below the guaranteed headroom (`32` by default).
- **T38 ([`sdk_audit_fifo_and_wasm_recovery`](../bench/verify/os/KernelInvariants.lean#L6055)):**
  - [`ref-audit`](../lib/os/ref.aln#L75) appends in FIFO order and drops the oldest entry on overflow, retaining the last `min(n, 64)` of any `n` events.
  - The Wasm reset model follows [`xa-be-wasm-reset-state-body`](../src/xa_be_wasm.aln#L1615): unwinding pops arena/FFI records to the saved mark (mark 0 empties the stack; nonzero keeps records below it).
  - Unwind returns to idle when no host import record is suspended, or restores the innermost record via [`xa-be-wasm-restore-imp-rec`](../src/xa_be_wasm.aln#L1594).
  - The `alien_wasm_reset` export clears all import records so it always reaches idle; the [browser host](../examples/alien_os/web/os_demo.mjs) calls it after a trap while retaining its snapshot, so the next service call runs from the retained root.
  - Modeled scratch state fields:
    - `imports` (`$imp_rec` chain, cleared to 0 by the export).
    - `shadowDepth` (`$ssp` below `xa-be-wasm-shadow-hi`) and `framePtr` (`$fp`), restored to shadow-stack top and zero on idle.
    - `arenas` (with-arena depth in TC[65496], unwound by `rt_arena_unwind_to_depth`; each [`os-step-json`](../examples/alien_os/os_wasm.aln#L153) step runs inside `with-arena`).
    - `ffiChain` (FFI cleanup list head in TC[70064], unwound by `rt_ffi_cleanup_unwind`).
    - `cstrTop` (c-str scratch top in TC[70080]) and `active` (`$act`), both cleared.
  - Untouched state: the heap, the GC-rooted FFI state slot holding the [stateful instance's](../examples/alien_os/os_wasm_live.aln) service root, and the browser's snapshot passed to `os_step_json`.
  - Clean application boot is separate: the [snapshot adapter](../examples/alien_os/os_wasm.aln) and shell reboot select the seed, and a fresh stateful instance boots with manifest caps, empty tables, and one boot audit entry; re-booting the same stateful instance after a workload returns `-6`, even after runtime reset.
- **Non-vacuity ([`wave19_nonvacuity_witness`](../bench/verify/os/KernelInvariants.lean#L6207)):**
  - Runs 256-frame tables in both models testing third-domain rejection, full-receiver rejection and retry, unified send/reserve/quarantine/abort/release/delivery/receive, sender and receiver crashes, and successor `ERR_PERM` on reclaimed frames.
  - Exercises T37 peer admission beside a 32-reservation sender and a 65-reservation multi-channel trace.
  - Covers foreign/stopped/stale-principal errors, self/non-self quarantine, returned frames with current and older tombstones, 64th/65th audit pushes, nonzero-mark import unwind, post-reset service calls, and clean boot.

## Direct Pure-Alien Verification (`os_spec_extract.aln`)

[`bench/verify/os/os_spec_extract.aln`](../bench/verify/os/os_spec_extract.aln) defines **22** executable pure (`--caps none`) Layer-0 kernel contracts:

- **Covered primitives:** numeric rights clamping (`os-rights-clamp-mask`), fail-closed epoch bump and stale-epoch rejection, frame conservation accounting, per-frame `i64-vec` updates (`os-bitmap-mark-alloc`, `os-bitmap-mark-free`, `os-bitmap-init-free`, `os-bitmap-set-preserves-len`), SPSC ring occupancy and modulo-64 wrap, W^X checking, `PteState` ADT codes (`ERR_MOVED` / `ERR_UNMAPPED` / `ERR_FAULTED`), domain generation bump, and terminating frame reclamation.
- **Discharge results:** `build/alien --verify-native` and `build/alien --verify` (auto-extracted to Lean 4.36.0) discharge all 22 contracts with `0 sorry` (22 Lean contract theorems, 231 native VCs / 169 kernel certificates). Full bit-level cross-frame non-interference is proved in `FrameProofs.lean`.

## Model Scope & Trust Boundaries

The formal suite proves security and memory-safety properties of the Layer-0 algorithmic specification and bit-level data layouts. The following scope boundaries apply:

- **Kernel PTE-write boundary & U/S bit 2:**
  - [`pte_canonical`](../bench/verify/os/AlienOSModel.lean#L215) (`PTE_USED_MASK`, excluding hardware-updated Accessed/Dirty bits 5..6) characterizes PTEs at the kernel write boundary (`pte_pack`, `pte_pack_wx`, `pte_mk_moved`, `pteEntryToWord`); later CPU A/D updates are outside that check.
  - [`pte_check_hw`](../bench/verify/os/AlienOSModel.lean#L240) models R/W/X enforcement, while ring-3 U/S (bit 2) isolation is tracked separately via `pte_user`.
- **Single-step partition integrity scope:**
  - [`partition_integrity_step`](../bench/verify/os/KernelInvariants.lean#L571) proves single-step non-interference over every `d in S`'s `caps`, `dom_live`/`dom_gen`, `pages.ptes`, `pages.owner`, and every IPC ring `c` bound to a live `d in S`.
  - Outside actors may still allocate fresh objects, bind unbound outside channels, or mutate outside rings; multi-step capability confinement is proved separately by `domain_isolation_confinement`.
- **Sequential transition model for IPC & SMP:** `IpcProofs.lean` proves sequential push/pop FIFO refinement and 64-bit counter wraparound; lock-free multi-core acquire/release interleavings, SMP TLB/IOTLB shootdown protocols, and weak hardware memory models are outside the sequential model.
- **Assembly & compiler lowering:** bare-metal x86-64 / AArch64 trap-entry assembly shims (`swapgs`, `iretq`/`eret`, `cr3`/`ttbr`) and lowering from Typed Alien-S (`tests/alien_s_os_selftest.aln`) and the reference driver (`lib/os/ref*.aln`) to machine code are checked separately by AIR/MIR verifiers and execution tests.
- **SDK slot projection:** models slot fields, monotonically minted IDs, and local token/reservation gates within one boot. It assumes handler checks for authority, object/principal validity, resource room, and reservation ownership/pinning, and does not prove whole-handler or binary refinement or alter Layer-0 `OSStep` slot reuse.
- **VFS, launcher, and scheduler models (T15..T18):**
  - [`vfsInitManifest`](../bench/verify/os/KernelInvariants.lean#L1338), [`vfsWrite`](../bench/verify/os/KernelInvariants.lean#L1555), [`osLaunchFor`](../bench/verify/os/KernelInvariants.lean#L1866), and [`schedRunStep`](../bench/verify/os/KernelInvariants.lean#L2073) model the pure Alien implementations in `lib/os/vfs.aln`, `lib/os.aln`, and `lib/os/sys.aln` (checked for non-vacuity by `wave9_10_nonvacuity_witness`).
  - They prove algorithmic invariants over canonical segment lists, finite role/grant lists, and parametric `(K, E)` scheduler states; string canonicalization and machine-code lowering are verified separately.
- **Ring-0 leaf and staged-IPC models (T19..T22, T26):**
  - T19 and T20 model `cap_check` (both formulations, with rights as a Boolean input), `obj_init`, and `obj_revoke_all` on raw 64-bit words after index bounds checks; slice loads/stores, rights masks, and `cap_mint`/`cap_derive` are checked by Alien-S execution tests and the MIR verifier.
  - T21 models `ipc_ring_push` / `ipc_ring_pop` past header-length and descriptor-offset guards over an abstract slot store.
  - T22 and T26 project durable SEND and receive gates of `lib/os/ref_ipc.aln` with fixed channel epochs and domain generations; one-shot consumption, call-slot/caller validation, grant authorization, and crash cleanup lie outside this projection.
  - Reservation IDs and the unbounded audit log are ghost state, not frame-handle IDs or the 64-entry audit window; `revokeSend` is permanent for the old slot identity, whereas `revokeDst` need not be permanent on a still-live binding.
- **Hardware path assumptions (T23..T25):**
  - T23 covers parsed physical load spans per image window, not ELF parsing, entry validation, or subsequent MMU state.
  - T24 covers K3/K4/boot return guards and live entry flags after a hardware mask or two-clear prologue (T34 covers K4 exception stubs); it does not extend K3's guard to K1's benchmark return or prove properties of saved user RFLAGS.
  - T25 checks reclaims, bitmap locations, and error status over a fixed, quiescent, disjoint table and valid bitmap slice, not aliased memory, final table bytes, or TLB/respawn behavior.
- **SDK, VMM, and snapshot projections (T27..T30):**
  - T27 starts at the SDK derivation boundary and abstracts unrelated rejections; it does not grant arbitrary apps raw traps.
  - T28 models locked RX/TX processing and status transitions, not all MMIO; a faulting packet may have read ring metadata before the RAM-silent suffix.
  - T29 covers I/O admission and the hybrid span, not serial/shutdown outcomes, KVM execution, or dirty-bitmap replay.
  - T30 covers decoded caller-owned snapshots, not JSON parsing, snapshot authenticity, or whether a structurally valid capability is currently live.
- **Host, service, and K4 projections (T31..T34):**
  - T31 proves case-fold distinctness for the host load index (not arbitrary raw VFS manifests); path probes are snapshots and do not close concurrent rename/symlink races. The 64 KiB cap covers content and checked files, not path length.
  - T32 assumes a booted service, valid decoded retries within limits, and broker-supplied endpoint identities; it does not prove JSON parsing, handler encoding, durability, or endpoint authentication.
  - T33 covers parsed `PT_LOAD` projections, not ELF/PVH parsing, density metadata, staging allocation, or later PTE updates.
  - T34 models dispatch through the first payload read, assuming architectural `SYSCALL`/`cld`/`clac` semantics and covering live CPL0 flags rather than saved user flags or all CPL0 transitions.
- **Reference IPC and Wasm projections (T35..T38):**
  - T35 and T37 start from consistent frame/reservation projections after unrelated handle, authority, sequence, and effect gates; quota overrides may reach the backing limit. T37 proves capacity isolation, not scheduling fairness or a global 64-entry reservation cap.
  - The T35<->T36 unified table shares those abstractions; its `sender` field is ghost data proved equal to the unique tombstoned sender.
  - T36 covers return text (not timing) and excludes the current owner branch from foreign non-disclosure; a retained free frame still names its owner, so its successor can take the owner branch.
  - T38 bounds ring entries (not string formatting) and proves neither linear-memory zeroization nor rollback of committed state; it models the reset body and export, not the host-return path, `export-c` wrapper, or suspended import liveness.
- **Bitwise vs linear arithmetic split:** exact 64-bit bitwise `&&&` capability attenuation is machine-checked in `CapProofs.lean`; `os_spec_extract.aln` uses linear-arithmetic numeric bounds (`os-rights-clamp-mask`) and ADT contracts supported by `alien --verify` and `--verify-native`.

## Companion Verified AlienOS Suites

Alongside the core Layer-0 microkernel suite in `bench/verify/os/*.lean` (`make verify-os`), six companion Init-only Lean 4.36.0 suites verify extracted S1/SMP primitives and the five v2 OS decision kernels (all `0 sorry`, standard axioms only, wired into `make verify`):

- **Extracted S1 & SMP refinement** (`make verify-os-extract`):
  - Guide: [`docs/designs/os/alien-os-formal-extract.md`](designs/os/alien-os-formal-extract.md)
  - Modules: `bench/verify/os/extract/`
- **AlienFS Proven Access (`AOSP1`)** (`make verify-alienfs`):
  - Design: [`docs/designs/os/alien-fs-proven-access-design.md`](designs/os/alien-fs-proven-access-design.md)
  - Modules: `bench/verify/os/OsAccess*.lean`, `bench/verify/os/AlienOsAccessCert.lean`
- **HW-HAL Device Access (`AOSH1`)** (`make verify-alienhal`):
  - Design: [`docs/designs/os/alien-os-hw-hal-design.md`](designs/os/alien-os-hw-hal-design.md)
  - Modules: `bench/verify/os/OsDevAccess*.lean`, `bench/verify/os/AlienOsDevCert.lean`
- **Boot, Packages & Keystore** (`make verify-alienboot`):
  - Design: [`docs/designs/os/alien-os-boot-pkg-keystore-design.md`](designs/os/alien-os-boot-pkg-keystore-design.md)
  - Modules: `bench/verify/os/OsBootAccess*.lean`, `bench/verify/os/AlienOsBootCert.lean`
- **Desktop Shell (`AOSD1`)** (`make verify-os-ui`):
  - Design: [`docs/designs/os/alien-os-desktop-shell-design.md`](designs/os/alien-os-desktop-shell-design.md)
  - Modules: `bench/verify/os/OsUiAccess*.lean`, `bench/verify/os/AlienOsDesktopCert.lean`
- **AlienNet Proven Egress (`AOSN1`)** (`make verify-aliennet`):
  - Design: [`docs/designs/os/alien-os-networking-design.md`](designs/os/alien-os-networking-design.md)
  - Modules: `bench/verify/os/OsNetAccess*.lean`, `bench/verify/os/AlienOsNetCert.lean`

## Direct Mechanized Typed Alien-S Extraction (`alien-lean --alien-s`)

Alongside the dedicated OS decision-kernel extractors above, `build/alien --lean --alien-s` (and standalone `build/alien-lean --alien-s`) provides first-class Init-only Lean 4 extraction directly over Typed Alien-S modules and standalone portable runtime leaves (see [`docs/alien-s.md`](alien-s.md) and [`docs/designs/compiler/alien-s-freestanding-lean-design.md`](designs/compiler/alien-s-freestanding-lean-design.md)):

- **Shared `AlienSModel` prelude (`--emit-prelude` / `--import-prelude`):**
  - Defines three-way `SRes` outcomes (`ok` / `trap` / `outOfFuel`), `Flow`, checked little-endian RAM/struct/MMIO/64-bit-atomic operations (enforcing both slice base and offset alignment), `(attrs isr)` discipline, and unified stepped `IoEnv` device/ISA transaction traces (`--mmio-model trace|ram`, `--isa-oracle x86-64|aarch64`, strict RAM-vs-MMIO slice partition).
  - Includes byte-exact `--check` drift detection and `--verify-lean` elaboration checks (`--lean-exe <path>` on `build/alien`).
- **Extracted proof suites under `bench/verify/alien_s/`:**
  - **AArch64 HW-HAL 13 leaves** (`examples/alien_os/unified_a64/a64_hal_leaves.aln`): 8 unprivileged GICv3/VirtIO-MMIO leaves plus 5 privileged D4a system-register leaves (`--target aarch64-none` / `--isa-oracle aarch64`, `--mmio-model trace`).
  - **Checked 64-bit atomic and `(attrs isr)` fixture:** alignment trap bounds (including misaligned `base`/`off` pairs), CAS spinlock state threading, and SWAR population-count equivalence.
  - **4 standalone portable runtime leaves (`--standalone-leaves`):** `rt_w1d_cmp_bytes`, `rt_w1d_eq_bytes_raw` (portable body), `rt_w1d_find_byte_raw`, and `rt_w1n_scan_dec_exp`. Scope boundary: x86-64 dispatches `rt_w1d_eq_bytes_raw` to its hand-written SSE2 fast path `rt_w1x_eq_bytes`, which is validated differentially against the portable leaf rather than via Lean extraction.

## Running the Gate

The static scanner rejects `!`-prefixed interpolation (including with spaces, tabs, or comments between `!` and the opening quote) and blocks Init's `Macro.trace` interpolation form. Negative self-tests run even without Lean. The direct runner skips kernel checks when `lean` is absent; `--require-lean` exits `1` instead.

```sh
# Fail-closed Makefile gate (requires `lean` on PATH):
make verify-os

# Direct runner (runs scanner self-test + static + native verifier always; prints [SKIP] if `lean` is absent on PATH):
./build/alien-run --lib-dir lib tests/run_os_formal_test.aln

# Direct pure-Alien extraction checks:
./build/alien --file bench/verify/os/os_spec_extract.aln --verify-native --json
./build/alien --file bench/verify/os/os_spec_extract.aln --verify --json
```
