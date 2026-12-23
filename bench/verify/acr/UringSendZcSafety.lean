/- Wave 11C ACR `io_uring` Phase 3 formal verification (Proof #12): SEND_ZC two-CQE slab ownership,
   UDP RECVMSG multishot buffer-ring / `msghdr` / FIFO safety, and the 64-bit `user_data` namespace.
   Dependency-free Lean 4 (core Init only, no imports, no Lake, no Mathlib). 0 sorry, 0 axiom,
   0 admit, 0 native_decide, 0 partial, 0 unsafe.

   Sources modeled (Wave 11C, `c764db15d`):
   - `src/xa_acr_uring_pbuf.aln`: `rt_acr_upb_token_locked` (:1261, cap at :1264, layout at :1266),
     `rt_acr_upb_accept_arm_locked` (:379, ACCEPT tag at :383), `rt_acr_upb_cqe_locked` (:1030),
     `rt_acr_upb_retire_locked` (:1095, sweep codes at :1116-1119), `rt_acr_upb_put_zc_sqe` (:801),
     `rt_acr_zc_publish` (:1865), `rt_acr_zc_cqe` (:1880), `rt_acr_zc_owned_p` (:1912),
     `rt_acr_zc_abandon` (:1922), `rt_acr_zc_write` (:1933), `rt_acr_zc_sync` (:1981),
     `rt_acr_udp_new` (:2002), `rt_acr_udp_release_msg` (:2045), `rt_acr_udp_cancel` (:2052),
     `rt_acr_udp_forget` (:2068), `rt_acr_udp_stage` (:2088), `rt_acr_udp_stash` (:2110),
     `rt_acr_udp_cqe` (:2212), `rt_acr_udp_spill_all` (:2255).
   - `src/xa_acr_reactor_uring.aln`: `rt_acr_udp_recycle` (:113), `rt_acr_udp_sqe` (:125),
     `rt_acr_udp_ring_dispose` (:146), `rt_acr_p3_discard_sq` (:224), `rt_acr_uring_watch_locked`
     (:690, cap at :701), `rt_acr_uring_harvest_locked` (:798, dispatch at :815-830).
   - `src/xa_acr_reactor_net.aln`: `rt_acr_udp_reclaim` (:1636), `rt_acr_udp_pop` (:1647),
     `rt_acr_udp_arm` (:1753).

   What is proved:
   1. `TokenNamespace`: exact encodings of watch tokens (`gen * 2^17 + (fd + 1) < 2^60`), the four
      kind-tagged op tokens (`(4 + k) << 60`, bit 63 clear), ACCEPT (`65536 | op(kind 0)`) and the
      negative `~id` cancel tokens; pairwise disjointness of all namespaces (`enc_disjoint`), exact
      round-trip decoding, ACCEPT recognised strictly inside kind 4, and a negative witness of the
      collisions an uncapped generation would cause.
   2. `SendZcLifecycle`: an executable model of the `p+16` `refs` bitmask (bit 0 result owed, bit 1
      NOTIF owed, bit 2 NOTIF seen), `w+200` publication, `p+24` retirement-cancel flag, `r+4304`
      retirement and dispose/quarantine. Zero UAF (`zero_uaf`, `free_slab_kernel_idle`,
      `release_only_when_kernel_done`), zero double free (`zero_double_free`), NOTIF result isolation
      (`notif_leaves_waiters`, `notif_usage_never_waiter_result`), the `-ECANCELED -> -1000` retry
      mapping (`zc_retry_iff`), `MSG_WAITALL` clear (`zc_msg_flags_no_waitall`), retry soundness
      (`retry_sound`), final quarantine (`quarantine_final`), exactly-once byte streaming across
      partial attempts and the synchronous fallback (`zc_wire_exact`, `zc_stream_with_fallback`),
      and two mutation counterexamples (`freeOnMore_breaks_zero_uaf`, `noNotifBit_breaks_zero_uaf`).
   3. `UdpMultishot`: `io_uring_recvmsg_out` acceptance bounds and slot containment
      (`stash_in_slot`), the 64-slot FIFO high-water bound (`hw_bounded`), `MADV_DONTNEED` only on a
      drained FIFO (`reclaim_only_when_drained`) and strictly inside the data area, never touching
      the 4 KiB record header page (`reclaim_range_safe`), `msghdr` pinning while the kernel holds it
      (`msghdr_never_unmapped_while_armed`), and bgid-2 buffer recycling on every CQE path with
      exclusive ring/CQ ownership (`udp_recycle_every_path`, `no_pbuf_leak`).
   4. Concrete kernel-reduced witnesses (`wit_*`), each run from the initial state and lifted to a
      reachable state where it matters.

   Modeling boundaries (see `bench/verify/acr/README.md`):
   - The kernel is a ghost per-slab view (`Kern`): an unconsumed SQE, or an acquired request that
     still owes its result and/or NOTIF. The kernel posts each owed CQE at most once and only for an
     acquired SQE, and posts NOTIF only for an `F_MORE` result; these are Linux SEND_ZC guarantees,
     not proved here. NOTIF `res` is an arbitrary integer.
   - Shard locks are modeled by atomic steps: every transition runs under the shard/stripe lock that
     the runtime holds, so interleavings inside a routine are not modeled.
   - `rt_acr_upb_stg_put`/`rt_acr_upb_stg_get` are a pool-or-unmap choice (`toPool`); memory contents,
     the `memcpy` of the payload and the actual `sendmsg` are not modeled, only slab ownership and the
     result codes. Selector 57 (test-only NOTIF hiding, `r+4320 = 2`) is the `hide` flag.
   - The UDP FIFO model abstracts the direct copy to a parked batch (`rt_acr_udp_copy_msg`) as a path
     that does not touch the FIFO; `pg` is any positive page size and `a` any multiple of it (the
     `mmap` result). The `msghdr` model tracks one record; the shard index, detached list and
     snapshot links are not modeled.
   - Generations are capped at `2^43` and fds at `fd < 65536` (`fd < 65535` for ACCEPT, matching
     `rt_acr_upb_accept_state`'s `(u>= fd 65535)` guard). -/

namespace UringSendZcSafety

/-- Point update on a function (shared by both state machines). -/
def upd {α : Type} {β : Type} [DecidableEq α] (f : α → β) (a : α) (b : β) : α → β :=
  fun x => if x = a then b else f x

/-- Reading the updated point returns the new value. -/
theorem upd_same {α β : Type} [DecidableEq α] (f : α → β) (a : α) (b : β) : upd f a b a = b := by
  simp [upd]

/-- Reading any other point returns the old value. -/
theorem upd_other {α β : Type} [DecidableEq α] (f : α → β) {a x : α} (b : β) (h : x ≠ a) :
    upd f a b x = f x := by
  simp [upd, h]

/-! ============================================================================
    Section 1: 64-bit `user_data` namespace (`TokenNamespace`)
    ============================================================================ -/

namespace TokenNamespace

/-- A single-bit mask test is the corresponding bit of the binary expansion. -/
theorem and_pow_ne_zero_iff (x n : Nat) : x &&& 2 ^ n ≠ 0 ↔ x / 2 ^ n % 2 = 1 := by
  rw [← show x.testBit n = true ↔ x / 2 ^ n % 2 = 1 by
        rw [Nat.testBit_eq_decide_div_mod_eq]; simp]
  constructor
  · intro h
    cases hb : x.testBit n
    · exfalso; apply h
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hi : n = i
      · subst hi; simp [hb]
      · simp [hi]
    · rfl
  · intro h h0
    have := congrArg (fun y => y.testBit n) h0
    simp [Nat.testBit_and, h] at this

/-- OR with a value below `2^k` into a multiple of `2^k` is addition (disjoint bits). -/
theorem or_eq_add_low {a b k : Nat} (hb : b < 2 ^ k) : a * 2 ^ k ||| b = a * 2 ^ k + b := by
  rw [← Nat.shiftLeft_eq, Nat.shiftLeft_add_eq_or_of_lt hb]

/-- Concrete powers of two used to unfold the token layout. -/
theorem p16 : (2 : Nat) ^ 16 = 65536 := by decide
theorem p17 : (2 : Nat) ^ 17 = 131072 := by decide
theorem p60 : (2 : Nat) ^ 60 = 1152921504606846976 := by decide
theorem p62 : (2 : Nat) ^ 62 = 4611686018427387904 := by decide

/-- Wave 11C generation cap `2^43` shared by `rt_acr_uring_watch_locked` (`src/xa_acr_reactor_uring.aln:701`)
    and `rt_acr_upb_token_locked` (`src/xa_acr_uring_pbuf.aln:1264`). -/
def GEN_CAP : Nat := 8796093022208
/-- `2^60`: one unit of the completion kind field (bits 60..62). -/
def TAG : Nat := 1152921504606846976
/-- `2^62 = 4611686018427387904`: the op-completion test of `rt_acr_uring_harvest_locked`
    (`src/xa_acr_reactor_uring.aln:829`). -/
def BIT62 : Nat := 4611686018427387904
/-- `131071`: the 17-bit `fd + 1` field (`(and id 131071)`). -/
def LOW_MASK : Nat := 131071

/-- Readiness watch token `(gen << 17) | (fd + 1)` (`rt_acr_uring_watch_locked`, `src/xa_acr_reactor_uring.aln:699`). -/
def watchBits (gen fd : Nat) : Nat := gen <<< 17 ||| (fd + 1)
/-- Op token `((4 + kind) << 60) | (gen << 17) | (fd + 1)` (`rt_acr_upb_token_locked`, `src/xa_acr_uring_pbuf.aln:1266`):
    kind 0 SEND/ACCEPT, 1 UDP RECVMSG, 2 TCP RECV, 3 SEND_ZC. -/
def opBits (kind gen fd : Nat) : Nat := ((4 + kind) <<< 60 ||| gen <<< 17) ||| (fd + 1)
/-- ACCEPT token `65536 | op(kind 0)` (`rt_acr_upb_accept_arm_locked`, `src/xa_acr_uring_pbuf.aln:383`). -/
def acceptBits (gen fd : Nat) : Nat := 65536 ||| opBits 0 gen fd
/-- ASYNC_CANCEL `user_data` `(xor id -1) = ~id = -id - 1` (bit 63 set for every positive `id`). -/
def cancelTok (id : Int) : Int := -id - 1

/-- Arithmetic form of the watch token. -/
theorem watchBits_eq {gen fd : Nat} (hfd : fd < 131071) :
    watchBits gen fd = gen * 131072 + (fd + 1) := by
  unfold watchBits
  rw [Nat.shiftLeft_eq]
  have h3 : fd + 1 < 2 ^ 17 := by rw [p17]; omega
  rw [or_eq_add_low h3, p17]

/-- Arithmetic form of an op token (no carries between the three fields). -/
theorem opBits_eq {kind gen fd : Nat} (hg : gen < GEN_CAP) (hfd : fd < 131071) :
    opBits kind gen fd = (4 + kind) * TAG + gen * 131072 + (fd + 1) := by
  unfold opBits GEN_CAP at *
  unfold TAG
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  have h1 : gen * 2 ^ 17 < 2 ^ 60 := by rw [p17, p60]; omega
  rw [or_eq_add_low h1]
  have h2 : (4 + kind) * 2 ^ 60 + gen * 2 ^ 17 = ((4 + kind) * 8796093022208 + gen) * 2 ^ 17 := by
    rw [p17, p60]; omega
  have h3 : fd + 1 < 2 ^ 17 := by rw [p17]; omega
  rw [h2, or_eq_add_low h3, p17]

/-- Arithmetic form of an ACCEPT token: the low field is `fd + 65537 > 65536`. -/
theorem acceptBits_eq {gen fd : Nat} (hg : gen < GEN_CAP) (hfd : fd < 65535) :
    acceptBits gen fd = 4 * TAG + gen * 131072 + (fd + 65537) := by
  unfold acceptBits
  rw [opBits_eq hg (by omega)]
  have h2 : (4 + 0) * TAG + gen * 131072 = (4 * 8796093022208 + gen) * 2 ^ 17 := by
    unfold TAG; rw [p17]; omega
  have h3 : fd + 1 < 2 ^ 16 := by rw [p16]; omega
  have h4 : 65536 ||| (fd + 1) = 65536 + (fd + 1) := by
    have := or_eq_add_low (a := 1) h3
    rw [p16] at this; simpa using this
  have h5 : 65536 + (fd + 1) < 2 ^ 17 := by rw [p17]; omega
  have h3x : fd + 1 < 2 ^ 17 := by rw [p17]; omega
  rw [h2, ← or_eq_add_low h3x, ← Nat.or_assoc, Nat.or_comm 65536, Nat.or_assoc, h4,
    or_eq_add_low h5, p17]
  omega

/-- The `user_data` namespaces the harvest loop distinguishes (`0` is the internal NOP). -/
inductive NS where
  | internal | watch | send | accept | udpRecvmsg | tcpRecv | sendZc | cancel
  deriving DecidableEq, Repr

/-- CQE dispatch exactly as `rt_acr_uring_harvest_locked` (`src/xa_acr_reactor_uring.aln:815-830`) and
    `rt_acr_upb_cqe_locked` (`src/xa_acr_uring_pbuf.aln:1030-1039`) branch on `id`. -/
def classify (id : Int) : NS :=
  if id = 0 then .internal
  else if id < 0 then .cancel
  else if id.toNat &&& BIT62 ≠ 0 then
    if id.toNat >>> 60 = 6 then .tcpRecv
    else if id.toNat >>> 60 = 4 then
      (if id.toNat &&& LOW_MASK > 65536 then .accept else .send)
    else if id.toNat >>> 60 = 5 then .udpRecvmsg
    else .sendZc
  else .watch

/-- Bit 62 test as a division. -/
theorem bit62_iff (x : Nat) : x &&& BIT62 ≠ 0 ↔ x / BIT62 % 2 = 1 := by
  have := and_pow_ne_zero_iff x 62
  rw [p62] at this; exact this

/-- The low 17-bit field as a remainder. -/
theorem low_eq (x : Nat) : x &&& LOW_MASK = x % 131072 := by
  have := Nat.and_two_pow_sub_one_eq_mod x 17
  rw [p17] at this; exact this

/-- The kind field as a quotient. -/
theorem shr60 (x : Nat) : x >>> 60 = x / TAG := by
  rw [Nat.shiftRight_eq_div_pow, p60]; rfl

/-- Every capped watch token is dispatched to the readiness path (bit 62 clear). -/
theorem classify_watch {gen fd : Nat} (hg : gen < GEN_CAP) (hfd : fd < 131071) :
    classify (watchBits gen fd : Int) = .watch := by
  rw [watchBits_eq hfd]
  unfold classify
  unfold GEN_CAP at hg
  have hne : ((gen * 131072 + (fd + 1) : Nat) : Int) ≠ 0 := by omega
  have hnn : ¬ ((gen * 131072 + (fd + 1) : Nat) : Int) < 0 := by omega
  have hb : ¬ ((gen * 131072 + (fd + 1)) &&& BIT62 ≠ 0) := by
    rw [bit62_iff]; unfold BIT62; omega
  simp only [hne, hnn, Int.toNat_natCast, hb, ite_false]

/-- Every capped op token is dispatched to the handler of its own kind. -/
theorem classify_op {kind gen fd : Nat} (hk : kind < 4) (hg : gen < GEN_CAP) (hfd : fd < 65536) :
    classify (opBits kind gen fd : Int) =
      (if kind = 0 then .send else if kind = 1 then .udpRecvmsg else if kind = 2 then .tcpRecv else .sendZc) := by
  rw [opBits_eq hg (by omega)]
  unfold classify
  unfold GEN_CAP at hg
  have hne : (((4 + kind) * TAG + gen * 131072 + (fd + 1) : Nat) : Int) ≠ 0 := by omega
  have hnn : ¬ (((4 + kind) * TAG + gen * 131072 + (fd + 1) : Nat) : Int) < 0 := by omega
  have hb : ((4 + kind) * TAG + gen * 131072 + (fd + 1)) &&& BIT62 ≠ 0 := by
    rw [bit62_iff]; unfold BIT62 TAG; omega
  have hk60 : ((4 + kind) * TAG + gen * 131072 + (fd + 1)) >>> 60 = 4 + kind := by
    rw [shr60]; unfold TAG; omega
  have hlow : ((4 + kind) * TAG + gen * 131072 + (fd + 1)) &&& LOW_MASK = fd + 1 := by
    rw [low_eq]; unfold TAG; omega
  simp only [hne, hnn, Int.toNat_natCast, hb, ite_false, ite_true, hk60, hlow, ne_eq, not_false_eq_true]
  rcases (by omega : kind = 0 ∨ kind = 1 ∨ kind = 2 ∨ kind = 3) with h | h | h | h <;> subst h <;> simp <;> omega

/-- Every ACCEPT token is recognised strictly inside kind 4 (`(u> (and id 131071) 65536)`). -/
theorem classify_accept {gen fd : Nat} (hg : gen < GEN_CAP) (hfd : fd < 65535) :
    classify (acceptBits gen fd : Int) = .accept := by
  rw [acceptBits_eq hg hfd]
  unfold classify
  unfold GEN_CAP at hg
  have hne : ((4 * TAG + gen * 131072 + (fd + 65537) : Nat) : Int) ≠ 0 := by omega
  have hnn : ¬ ((4 * TAG + gen * 131072 + (fd + 65537) : Nat) : Int) < 0 := by omega
  have hb : (4 * TAG + gen * 131072 + (fd + 65537)) &&& BIT62 ≠ 0 := by
    rw [bit62_iff]; unfold BIT62 TAG; omega
  have hk60 : (4 * TAG + gen * 131072 + (fd + 65537)) >>> 60 = 4 := by
    rw [shr60]; unfold TAG; omega
  have hlow : (4 * TAG + gen * 131072 + (fd + 65537)) &&& LOW_MASK = fd + 65537 := by
    rw [low_eq]; unfold TAG; omega
  simp only [hne, hnn, Int.toNat_natCast, hb, ite_false, hk60, hlow, ne_eq, not_false_eq_true,
    ite_true]
  have hgt : fd + 65537 > 65536 := by omega
  simp only [hgt, ite_true]
  rfl

/-- Every cancel token of a positive `id` is negative and dispatched to the cancel path. -/
theorem classify_cancel {id : Int} (h : 0 < id) : classify (cancelTok id) = .cancel := by
  unfold classify cancelTok
  have h1 : -id - 1 ≠ 0 := by omega
  have h2 : -id - 1 < 0 := by omega
  simp only [h1, h2, ite_false, ite_true]

/-- Every `user_data` encoding the runtime writes, with its validity side condition. -/
inductive Enc where
  | watch (gen fd : Nat)
  | op (kind gen fd : Nat)
  | accept (gen fd : Nat)
  | cancel (id : Nat)
  deriving DecidableEq, Repr

/-- The `user_data` word of an encoding. -/
def Enc.val : Enc → Int
  | .watch g fd => (watchBits g fd : Int)
  | .op k g fd => (opBits k g fd : Int)
  | .accept g fd => (acceptBits g fd : Int)
  | .cancel id => cancelTok id

/-- The namespace an encoding belongs to. -/
def Enc.ns : Enc → NS
  | .watch _ _ => .watch
  | .op k _ _ => if k = 0 then .send else if k = 1 then .udpRecvmsg else if k = 2 then .tcpRecv else .sendZc
  | .accept _ _ => .accept
  | .cancel _ => .cancel

/-- Range side conditions the runtime enforces before writing each encoding. -/
def Enc.valid : Enc → Prop
  | .watch g fd => g < GEN_CAP ∧ fd < 65536
  | .op k g fd => k < 4 ∧ g < GEN_CAP ∧ fd < 65536
  | .accept g fd => g < GEN_CAP ∧ fd < 65535
  | .cancel id => 0 < id

/-- Dispatch decodes every valid encoding to its own namespace. -/
theorem classify_enc {e : Enc} (h : e.valid) : classify e.val = e.ns := by
  cases e with
  | watch g fd => exact classify_watch h.1 (by have := h.2; omega)
  | op k g fd => exact classify_op h.1 h.2.1 h.2.2
  | accept g fd => exact classify_accept h.1 h.2
  | cancel id => exact classify_cancel (by have : 0 < id := h; omega)

/-- Pairwise disjointness of all namespaces: two valid encodings in different namespaces never share
    a `user_data` value. -/
theorem enc_disjoint {e1 e2 : Enc} (h1 : e1.valid) (h2 : e2.valid) (hns : e1.ns ≠ e2.ns) :
    e1.val ≠ e2.val := by
  intro heq
  apply hns
  rw [← classify_enc h1, ← classify_enc h2, heq]

/-- Exact round trip of an op token: kind tag, generation and `fd + 1`, with bit 63 clear. -/
theorem op_decode {kind gen fd : Nat} (hk : kind < 4) (hg : gen < GEN_CAP) (hfd : fd < 65536) :
    opBits kind gen fd >>> 60 = 4 + kind ∧ (opBits kind gen fd >>> 17) % GEN_CAP = gen ∧
      opBits kind gen fd &&& LOW_MASK = fd + 1 ∧ opBits kind gen fd < 2 ^ 63 := by
  rw [opBits_eq hg (by omega), shr60, Nat.shiftRight_eq_div_pow, low_eq, p17]
  have p63 : (2 : Nat) ^ 63 = 9223372036854775808 := by decide
  rw [p63]
  unfold GEN_CAP at *
  unfold TAG
  omega

/-- Exact round trip of a watch token, which stays below `2^60` (bits 60..63 clear). -/
theorem watch_decode {gen fd : Nat} (hg : gen < GEN_CAP) (hfd : fd < 131071) :
    watchBits gen fd >>> 17 = gen ∧ watchBits gen fd &&& LOW_MASK = fd + 1 ∧ watchBits gen fd < 2 ^ 60 := by
  rw [watchBits_eq hfd, Nat.shiftRight_eq_div_pow, low_eq, p17, p60]
  unfold GEN_CAP at hg
  omega

/-- Exact round trip of an ACCEPT token to its listener fd (`(- (and id 131071) 65537)`). -/
theorem accept_decode {gen fd : Nat} (hg : gen < GEN_CAP) (hfd : fd < 65535) :
    acceptBits gen fd >>> 60 = 4 ∧ (acceptBits gen fd &&& LOW_MASK) - 65537 = fd ∧
      (acceptBits gen fd &&& LOW_MASK) > 65536 := by
  rw [acceptBits_eq hg hfd, shr60, low_eq]
  unfold GEN_CAP at hg
  unfold TAG
  omega

/-- A cancel token decodes back to the target token (`(xor id -1)` is an involution). -/
theorem cancel_roundtrip (id : Int) : cancelTok (cancelTok id) = id := by
  unfold cancelTok; omega

/-- Cancel tokens of positive signed `i64` ids are negative `i64` values. -/
theorem cancel_range {id : Nat} (h : 0 < id) (h63 : id < 2 ^ 63) :
    -(2 ^ 63 : Int) ≤ cancelTok id ∧ cancelTok id < 0 := by
  unfold cancelTok
  have p63 : (2 : Nat) ^ 63 = 9223372036854775808 := by decide
  rw [p63] at h63
  have p63i : (2 : Int) ^ 63 = 9223372036854775808 := by decide
  rw [p63i]
  omega

/-- Negative witness: without the `2^43` cap, generation `2^43` carries into bit 60, so a SEND token
    decodes as UDP RECVMSG and a UDP RECVMSG token loses its generation bit; an uncapped watch
    generation `2^45` sets bit 62 and is dispatched as a SEND completion. -/
theorem uncapped_gen_collides :
    classify (opBits 0 8796093022208 0 : Int) = .udpRecvmsg ∧
    classify (opBits 1 8796093022208 0 : Int) = .udpRecvmsg ∧
    opBits 1 8796093022208 0 = opBits 1 0 0 ∧
    classify (watchBits 35184372088832 0 : Int) = .send := by decide

end TokenNamespace

/-! ============================================================================
    Section 2: SEND_ZC two-CQE slab ownership (`SendZcLifecycle`)
    ============================================================================ -/

namespace SendZcLifecycle

/-- Owner of a staging slab: unborn, staging pool, actor (`w+184`), ring list `r+4240` with its
    `p+16` refs and `p+24` cancel flag, quarantine (`rt_acr_zc_abandon`), or unmapped. -/
inductive Loc where
  | fresh
  | pool
  | actor (tok : Nat)
  | ring (tok refs cflag : Nat)
  | quarantine
  | unmapped
  deriving DecidableEq, Repr

/-- Ghost kernel view of one slab: idle, an unconsumed SQE, or an acquired SEND_ZC with its `F_MORE`
    flag, whether the result (`ro`) and the NOTIF (`no`) are still owed. -/
inductive Kern where
  | none
  | raw
  | acq (more ro no : Bool)
  deriving DecidableEq, Repr

/-- The kernel may still read the slab. -/
def Kern.live : Kern → Bool
  | .none => false
  | .raw => true
  | .acq _ ro no => ro || no

/-- Waiter state of one `rt_acr_zc_write` attempt (`w+48` result). -/
inductive W where
  | idle
  | queued
  | linked
  | cancelled
  | done (v : Int)
  | finished
  deriving DecidableEq, Repr

/-- One attempt: waiter state, its slab, `w+200` published flag, ghost acquired flag and the result
    CQE the kernel posted. -/
structure Att where
  w : W
  slab : Nat
  pub : Bool
  acq : Bool
  posted : Option Int
  deriving DecidableEq, Repr

/-- An unused attempt token. -/
def Att.init : Att := ⟨.idle, 0, false, false, none⟩

/-- Global state: slab owners, kernel view, attempts, next token, ring poison / `r+4304` retirement /
    dispose flags, the test-only NOTIF hiding flag, and the log of attempts whose slab was released. -/
structure St where
  loc : Nat → Loc
  kern : Nat → Kern
  att : Nat → Att
  nextTok : Nat
  poisoned : Bool
  retiring : Bool
  disposed : Bool
  hide : Bool
  freeLog : List Nat

/-- Initial state: no slab, no attempt. -/
def St.init (hide : Bool) : St :=
  ⟨fun _ => .fresh, fun _ => .none, fun _ => Att.init, 1, false, false, false, hide, []⟩

/-- The faithful handler and two mutated variants used as negative controls. -/
inductive Mut where
  | faithful
  | noNotifBit
  | freeOnMore
  deriving DecidableEq, Repr

/-- Outcome of `rt_acr_zc_cqe`: the new `refs` (`none`: hidden NOTIF, untouched) and the return code. -/
structure ZcOut where
  refs : Option Nat
  rc : Int
  deriving DecidableEq, Repr

/-- `rt_acr_zc_cqe` (`src/xa_acr_uring_pbuf.aln:1880-1908`) on one matched node: NOTIF (`flags & 8`) sets
    `(refs & 1) | 4`; a result sets `2` if `F_MORE` and NOTIF not yet seen, else `0`, and maps
    `-125` to `-1000` iff retiring and `p+24 = 1`. -/
def zcCqe (m : Mut) (retiring hide : Bool) (refs cflag : Nat) (res : Int) (flags : Nat) : ZcOut :=
  if flags &&& 8 ≠ 0 then
    if retiring = true ∧ hide = true then ⟨none, res⟩
    else ⟨some ((refs &&& 1) ||| 4), res⟩
  else
    ⟨some (if m ≠ .freeOnMore ∧ flags &&& 2 ≠ 0 ∧ refs &&& 4 = 0 then 2 else 0),
     if retiring = true ∧ res = -125 ∧ cflag = 1 then -1000 else res⟩

/-- Whether the node stays linked (`(!= (and refs 3) 0)`); `noNotifBit` tests bit 0 only. -/
def keeps (m : Mut) (r : Nat) : Bool :=
  if m = .noNotifBit then r &&& 1 != 0 else r &&& 3 != 0

/-- `rt_acr_upb_stg_put`: return to the pool or unmap. -/
def relLoc (toPool : Bool) : Loc := if toPool then .pool else .unmapped

/-- Waiter delivery in `rt_acr_upb_cqe_locked` (`:1047`): a detached (cancelled) waiter keeps `-125`
    for a non-positive result. -/
def deliver (w : W) (rc : Int) : W :=
  match w with
  | .linked => .done rc
  | .cancelled => .done (if rc ≤ 0 then -125 else rc)
  | x => x

/-- `rt_acr_uring_dispose`: ring-owned slabs are quarantined, the pool is unmapped. -/
def disposeLoc : Loc → Loc
  | .ring _ _ _ => .quarantine
  | .pool => .unmapped
  | x => x

/-- `rt_acr_zc_owned_p` (`:1912`): the node is linked and still owes its result. -/
def ownedP (s : St) (t : Nat) : Bool :=
  match s.loc (s.att t).slab with
  | .ring t' r _ => t' == t && r &&& 1 != 0
  | _ => false

/-- Apply a `ZcOut` to slab `sl`: keep it linked with the new refs, or unlink and release it. -/
def setNode (m : Mut) (s : St) (sl t c : Nat) (o : ZcOut) (k : Kern) (toPool : Bool) : St :=
  match o.refs with
  | none => { s with kern := upd s.kern sl k }
  | some r' =>
    if keeps m r' then { s with loc := upd s.loc sl (.ring t r' c), kern := upd s.kern sl k }
    else { s with loc := upd s.loc sl (relLoc toPool), kern := upd s.kern sl k,
                  freeLog := t :: s.freeLog }

/-- Every runtime and kernel transition of the SEND_ZC protocol. -/
inductive Act where
  | stage (sl : Nat)
  | abandon (t : Nat) (toPool : Bool)
  | park (t : Nat)
  | parkFail (t : Nat) (v : Int)
  | cancel (t : Nat)
  | publish (t : Nat)
  | acquire (sl : Nat) (more : Bool)
  | result (sl : Nat) (res : Int) (toPool : Bool)
  | notif (sl : Nat) (res : Int) (toPool : Bool)
  | discardSq (sl : Nat) (toPool : Bool)
  | poison
  | retire
  | cancelWrite (sl : Nat)
  | sweep (t : Nat)
  | dispose
  | finish (t : Nat) (toPool : Bool)
  deriving DecidableEq, Repr

/-- Set the waiter state of attempt `t`. -/
def setW (s : St) (t : Nat) (w : W) : St := { s with att := upd s.att t { s.att t with w := w } }

/-- Executable transition function (`none`: the step is not enabled). -/
def exec (m : Mut) (s : St) : Act → Option St
  | .stage sl =>
    if s.loc sl = .pool ∨ s.loc sl = .fresh then
      some { s with loc := upd s.loc sl (.actor s.nextTok),
                    att := upd s.att s.nextTok { Att.init with w := .queued, slab := sl },
                    nextTok := s.nextTok + 1 }
    else none
  | .abandon t toPool =>
    if (s.att t).w = .queued then
      some { s with loc := upd s.loc (s.att t).slab (relLoc toPool),
                    att := upd s.att t { s.att t with w := .finished },
                    freeLog := t :: s.freeLog }
    else none
  | .park t => if (s.att t).w = .queued ∧ s.disposed = false then some (setW s t .linked) else none
  | .parkFail t v =>
    if (s.att t).w = .queued ∧ (v = -4 ∨ v = -9 ∨ v = -12 ∨ v = -1000) then some (setW s t (.done v))
    else none
  | .cancel t => if (s.att t).w = .linked then some (setW s t .cancelled) else none
  | .publish t =>
    if ((s.att t).w = .linked ∨ (s.att t).w = .cancelled) ∧ (s.att t).pub = false ∧
        s.poisoned = false ∧ s.retiring = false ∧ s.disposed = false then
      some { s with loc := upd s.loc (s.att t).slab (.ring t 1 0),
                    kern := upd s.kern (s.att t).slab .raw,
                    att := upd s.att t { s.att t with pub := true } }
    else none
  | .acquire sl more =>
    match s.loc sl, s.kern sl with
    | .ring t _ _, .raw =>
      some { s with kern := upd s.kern sl (.acq more true more),
                    att := upd s.att t { s.att t with acq := true } }
    | _, _ => none
  | .result sl res toPool =>
    match s.loc sl, s.kern sl with
    | .ring t r c, .acq more true no =>
      if s.disposed = false ∧ -4095 ≤ res ∧ res ≤ 65504 then
        let o := zcCqe m s.retiring s.hide r c res (if more then 2 else 0)
        some (setNode m { s with att := upd s.att t { s.att t with posted := some res,
                                                                   w := deliver (s.att t).w o.rc } }
                sl t c o (.acq more false no) toPool)
      else none
    | _, _ => none
  | .notif sl res toPool =>
    match s.loc sl, s.kern sl with
    | .ring t r c, .acq more ro true =>
      if s.disposed = false then
        some (setNode m s sl t c (zcCqe m s.retiring s.hide r c res 8) (.acq more ro false) toPool)
      else none
    | _, _ => none
  | .discardSq sl toPool =>
    match s.loc sl, s.kern sl with
    | .ring t r c, .raw =>
      if s.disposed = false ∧ (s.poisoned = true ∨ s.retiring = true) then
        some (setNode m s sl t c (zcCqe m s.retiring s.hide r c (-125) 0) .none toPool)
      else none
    | _, _ => none
  | .poison => some { s with poisoned := true }
  | .retire => if s.disposed = false then some { s with retiring := true } else none
  | .cancelWrite sl =>
    match s.loc sl with
    | .ring t r c =>
      if c = 0 ∧ s.retiring = true ∧ s.disposed = false ∧ r &&& 1 ≠ 0 then
        some { s with loc := upd s.loc sl (.ring t r 1) }
      else none
    | _ => none
  | .sweep t =>
    if s.retiring = true ∧ s.disposed = false then
      if (s.att t).w = .linked then some (setW s t (.done (if ownedP s t then -5 else -1000)))
      else if (s.att t).w = .cancelled then some (setW s t (.done (-125)))
      else none
    else none
  | .dispose => some { s with disposed := true, loc := fun sl => disposeLoc (s.loc sl) }
  | .finish t toPool =>
    match (s.att t).w with
    | .done _ =>
      if (s.att t).pub = true then some (setW s t .finished)
      else some { s with loc := upd s.loc (s.att t).slab (relLoc toPool),
                         att := upd s.att t { s.att t with w := .finished },
                         freeLog := t :: s.freeLog }
    | _ => none

/-- One enabled step. -/
def Step (m : Mut) (s s' : St) : Prop := ∃ a, exec m s a = some s'

/-- States reachable from `St.init`. -/
inductive Reachable (m : Mut) : St → Prop where
  | init (hide : Bool) : Reachable m (St.init hide)
  | step {s s' : St} : Reachable m s → Step m s s' → Reachable m s'

/-- Run a list of actions, failing if any is not enabled. -/
def run (m : Mut) : St → List Act → Option St
  | s, [] => some s
  | s, a :: as => match exec m s a with
    | some s' => run m s' as
    | none => none

/-- A successful `run` from a reachable state ends in a reachable state. -/
theorem run_reachable {m : Mut} {s : St} (hs : Reachable m s) :
    ∀ (acts : List Act) {s' : St}, run m s acts = some s' → Reachable m s' := by
  intro acts
  induction acts generalizing s with
  | nil => intro s' h; simp [run] at h; subst h; exact hs
  | cons a as ih =>
    intro s' h; simp only [run] at h
    split at h
    . rename_i s1 h1; exact ih (Reachable.step hs (.intro a h1)) h
    . cases h


/-- Zero UAF: a slab the kernel may still read is ring-owned or quarantined. -/
def ZeroUafInv (s : St) : Prop :=
  ∀ sl, (s.kern sl).live = true → (∃ t r c, s.loc sl = .ring t r c) ∨ s.loc sl = .quarantine

/-- Admissible `refs` values for each kernel view. -/
def RefsOk (r : Nat) (more ro no : Bool) : Prop :=
  (r = 1 ∧ ro = true ∧ (no = true → more = true)) ∨ (r = 2 ∧ ro = false) ∨
  (r = 5 ∧ ro = true ∧ no = false)

/-- Ring node invariant tying `refs` to the kernel view and the attempt record. -/
def NodeOk (k : Kern) (r : Nat) (a : Att) : Prop :=
  match k with
  | .none => False
  | .raw => r = 1 ∧ a.acq = false ∧ a.posted = none
  | .acq more ro no => a.acq = true ∧ (ro = true ↔ a.posted = none) ∧ RefsOk r more ro no

/-- Result codes after which `rt_acr_zc_write` retries through `rt_acr_zc_sync`. -/
def IsRetry (v : Int) : Prop := v = -1000 ∨ v = -11 ∨ v = -22 ∨ v = -95

/-- Attempt states whose slab is still in use by the actor or the ring. -/
def Live (w : W) : Prop := w = .queued ∨ w = .linked ∨ w = .cancelled ∨ ∃ v, w = .done v

/-- The inductive invariant of the SEND_ZC model. -/
structure Inv (s : St) : Prop where
  uaf : ZeroUafInv s
  ring : ∀ sl t r c, s.loc sl = .ring t r c →
    (s.att t).slab = sl ∧ (s.att t).pub = true ∧ t < s.nextTok ∧ t ∉ s.freeLog ∧
      NodeOk (s.kern sl) r (s.att t)
  actor : ∀ sl t, s.loc sl = .actor t →
    (s.att t).slab = sl ∧ (s.att t).pub = false ∧ t < s.nextTok ∧ t ∉ s.freeLog
  unpub : ∀ t, (s.att t).pub = false →
    (s.att t).acq = false ∧ (s.att t).posted = none ∧
      (Live (s.att t).w → s.loc (s.att t).slab = .actor t)
  queued : ∀ t, (s.att t).w = .queued → (s.att t).pub = false
  fresh : ∀ t, s.nextTok ≤ t → s.att t = Att.init ∧ t ∉ s.freeLog
  wPosted : ∀ t, ((s.att t).w = .linked ∨ (s.att t).w = .cancelled) → (s.att t).posted = none
  acqNode : ∀ t, (s.att t).acq = true → (s.att t).posted = none →
    (∃ r c, s.loc (s.att t).slab = .ring t r c) ∨
      (s.disposed = true ∧ s.loc (s.att t).slab = .quarantine)
  retry : ∀ t v, (s.att t).w = .done v → IsRetry v →
    (∃ res, (s.att t).posted = some res ∧ res < 0) ∨
      ((s.att t).acq = false ∧ (s.att t).posted = none ∧
        ∀ r c, s.loc (s.att t).slab ≠ .ring t r c)
  range : ∀ t v, (s.att t).w = .done v → -4095 ≤ v ∧ v ≤ 65504
  nodup : s.freeLog.Nodup
  logged : ∀ t, t ∈ s.freeLog → t < s.nextTok

/-- The invariant holds initially. -/
theorem init_inv (hide : Bool) : Inv (St.init hide) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [St.init, ZeroUafInv, Kern.live, Att.init, Live]

theorem inv_stage {s s' : St} {sl : Nat} (hi : Inv s)
    (h : exec .faithful s (.stage sl) = some s') : Inv s' := by
  simp only [exec] at h
  split at h
  . rename_i hsrc
    cases h
    have hfr := hi.fresh s.nextTok (Nat.le_refl _)
    have hne : forall y t r c, (s.loc y = .ring t r c \/ s.loc y = .actor t \/ s.loc y = .quarantine) ->
        Not (y = sl) := by
      intro y t r c h e; subst e; rcases hsrc with h' | h' <;> rw [h'] at h <;> simp at h
    refine Inv.mk ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hi.nodup ?_ <;> try dsimp only
    . intro x hx; dsimp only at hx |-; by_cases e : x = sl
      . subst e; exfalso; rcases hi.uaf x hx with h | h <;> rcases hsrc with h' | h' <;> simp [h'] at h
      . rw [upd_other _ _ e]; exact hi.uaf x hx
    . intro x t r c hx; by_cases e : x = sl
      . subst e; rw [upd_same] at hx; cases hx
      . rw [upd_other _ _ e] at hx; have h := hi.ring x t r c hx
        rw [upd_other _ _ (Nat.ne_of_lt h.2.2.1)]
        exact And.intro h.1 (And.intro h.2.1 (And.intro (Nat.lt_succ_of_lt h.2.2.1) h.2.2.2))
    . intro x t hx; by_cases e : x = sl
      . subst e; rw [upd_same] at hx; cases hx; simp [upd, hfr.2, Att.init]
      . rw [upd_other _ _ e] at hx; have h := hi.actor x t hx
        rw [upd_other _ _ (Nat.ne_of_lt h.2.2.1)]
        exact And.intro h.1 (And.intro h.2.1 (And.intro (Nat.lt_succ_of_lt h.2.2.1) h.2.2.2))
    . intro t ht; by_cases e : t = s.nextTok
      . subst e; simp [upd, Att.init]
      . rw [upd_other _ _ e] at ht |-; have h := hi.unpub t ht
        refine And.intro h.1 (And.intro h.2.1 fun hl => ?_)
        have ha := h.2.2 hl
        rw [upd_other _ _ (hne _ t 0 0 (Or.inr (Or.inl ha)))]; exact ha
    . intro t ht; by_cases e : t = s.nextTok
      . subst e; simp [upd, Att.init]
      . rw [upd_other _ _ e] at ht |-; exact hi.queued t ht
    . intro t ht
      rw [upd_other _ _ (by omega)]; exact hi.fresh t (by omega)
    . intro t ht; by_cases e : t = s.nextTok
      . subst e; simp [upd] at ht
      . rw [upd_other _ _ e] at ht |-; exact hi.wPosted t ht
    . intro t ha hp; by_cases e : t = s.nextTok
      . subst e; simp [upd, Att.init] at ha
      . rw [upd_other _ _ e] at ha hp |-
        by_cases e2 : (s.att t).slab = sl
        . have h := hi.acqNode t ha hp; rw [e2] at h; rcases hsrc with h' | h' <;> simp [h'] at h
        . rw [upd_other _ _ e2]; exact hi.acqNode t ha hp
    . intro t v hw hv; by_cases e : t = s.nextTok
      . subst e; simp [upd] at hw
      . rw [upd_other _ _ e] at hw |-
        refine (hi.retry t v hw hv).imp id fun h => And.intro h.1 (And.intro h.2.1 fun r c => ?_)
        by_cases he : (s.att t).slab = sl
        . rw [he, upd_same]; nofun
        . rw [upd_other _ _ he]; exact h.2.2 r c
    . intro t v hw; by_cases e : t = s.nextTok
      . subst e; simp [upd] at hw
      . rw [upd_other _ _ e] at hw; exact hi.range t v hw
    . intro t ht; have := hi.logged t ht; omega
  . cases h

theorem tok_lt {s : St} {t : Nat} (hi : Inv s) (h : (s.att t).w ≠ .idle) : t < s.nextTok := by
  apply Nat.lt_of_not_le; intro hle
  exact h (by rw [(hi.fresh t hle).1]; rfl)

theorem setW_att (s : St) (t x : Nat) (w : W) :
    (setW s t w).att x = if x = t then { s.att t with w := w } else s.att x := by
  simp [setW, upd]

theorem inv_setW {s : St} {t : Nat} {w' : W} (hi : Inv s) (ht : t < s.nextTok)
    (hq : w' = .queued → (s.att t).pub = false)
    (hlive : (s.att t).pub = false → Live w' → Live (s.att t).w)
    (hwp : (w' = .linked ∨ w' = .cancelled) → (s.att t).posted = none)
    (hretry : ∀ v, w' = .done v → IsRetry v →
      (∃ res, (s.att t).posted = some res ∧ res < 0) ∨
        ((s.att t).acq = false ∧ (s.att t).posted = none ∧
          ∀ r c, s.loc (s.att t).slab ≠ .ring t r c))
    (hrange : ∀ v, w' = .done v → -4095 ≤ v ∧ v ≤ 65504) :
    Inv (setW s t w') := by
  have hA : forall x, Not (x = t) -> (setW s t w').att x = s.att x := fun x e => by rw [setW_att]; simp [e]
  have hT : (setW s t w').att t = { s.att t with w := w' } := by rw [setW_att]; simp
  refine Inv.mk hi.uaf ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hi.nodup hi.logged
  . intro x t' r c hx; by_cases e : t' = t
    . subst e; rw [hT]; exact hi.ring x t' r c hx
    . rw [hA t' e]; exact hi.ring x t' r c hx
  . intro x t' hx; by_cases e : t' = t
    . subst e; rw [hT]; exact hi.actor x t' hx
    . rw [hA t' e]; exact hi.actor x t' hx
  . intro x hx; by_cases e : x = t
    . subst e; rw [hT] at hx |-; have h := hi.unpub x hx
      exact And.intro h.1 (And.intro h.2.1 fun hl => h.2.2 (hlive hx hl))
    . rw [hA x e] at hx |-; exact hi.unpub x hx
  . intro x hx; by_cases e : x = t
    . subst e; rw [hT] at hx |-; exact hq hx
    . rw [hA x e] at hx |-; exact hi.queued x hx
  . intro x hx
    rw [hA x fun e => by subst e; exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le ht hx)]; exact hi.fresh x hx
  . intro x hx; by_cases e : x = t
    . subst e; rw [hT] at hx |-; exact hwp hx
    . rw [hA x e] at hx |-; exact hi.wPosted x hx
  . intro x ha hp; by_cases e : x = t
    . subst e; rw [hT] at ha hp |-; exact hi.acqNode x ha hp
    . rw [hA x e] at ha hp |-; exact hi.acqNode x ha hp
  . intro x v hx hv; by_cases e : x = t
    . subst e; rw [hT] at hx |-; exact hretry v hx hv
    . rw [hA x e] at hx |-; exact hi.retry x v hx hv
  . intro x v hx; by_cases e : x = t
    . subst e; rw [hT] at hx; exact hrange v hx
    . rw [hA x e] at hx; exact hi.range x v hx

theorem live_queued : Live .queued := Or.inl rfl
theorem live_linked : Live .linked := Or.inr (Or.inl rfl)

theorem inv_park {s s' : St} {t : Nat} (hi : Inv s)
    (h : exec .faithful s (.park t) = some s') : Inv s' := by
  simp only [exec] at h
  split at h <;> cases h
  rename_i hc
  exact inv_setW hi (tok_lt hi (by rw [hc.1]; decide)) nofun (fun _ _ => by rw [hc.1]; exact live_queued)
    (fun _ => (hi.unpub t (hi.queued t hc.1)).2.1) (fun v h => nomatch h) (fun v h => nomatch h)

theorem inv_cancel {s s' : St} {t : Nat} (hi : Inv s)
    (h : exec .faithful s (.cancel t) = some s') : Inv s' := by
  simp only [exec] at h
  split at h <;> cases h
  rename_i hc
  exact inv_setW hi (tok_lt hi (by rw [hc]; decide)) nofun (fun _ _ => by rw [hc]; exact live_linked)
    (fun _ => hi.wPosted t (Or.inl hc)) (fun v h => nomatch h) (fun v h => nomatch h)

theorem inv_parkFail {s s' : St} {t : Nat} {v : Int} (hi : Inv s)
    (h : exec .faithful s (.parkFail t v) = some s') : Inv s' := by
  simp only [exec] at h
  split at h <;> cases h
  rename_i hc
  have u := hi.unpub t (hi.queued t hc.1)
  have hact := u.2.2 (by rw [hc.1]; exact live_queued)
  refine inv_setW hi (tok_lt hi (by rw [hc.1]; decide)) nofun (fun _ _ => by rw [hc.1]; exact live_queued)
    (fun h => by rcases h with h | h <;> cases h)
    (fun v' hv _ => by
      cases hv; exact Or.inr (And.intro u.1 (And.intro u.2.1 fun r c he => by rw [hact] at he; cases he)))
    (fun v' hv => by cases hv; rcases hc.2 with h | h | h | h <;> subst h <;> decide)

theorem ownedP_of_ring {s : St} {t r c : Nat} (h : s.loc (s.att t).slab = .ring t r c)
    (hr : r = 1 ∨ r = 5) : ownedP s t = true := by
  unfold ownedP; rw [h]; rcases hr with hr | hr <;> subst hr <;> simp

theorem inv_sweep {s s' : St} {t : Nat} (hi : Inv s)
    (h : exec .faithful s (.sweep t) = some s') : Inv s' := by
  simp only [exec] at h
  split at h
  . rename_i hc
    split at h
    . rename_i hl
      cases h
      refine inv_setW hi (tok_lt hi (by rw [hl]; decide)) nofun (fun _ _ => by rw [hl]; exact live_linked)
        (fun h => by rcases h with h | h <;> cases h) ?_ (fun v hv => by cases hv; split <;> decide)
      intro v hv hr
      cases hv
      have hp := hi.wPosted t (Or.inl hl)
      cases ho : ownedP s t
      . have hnr : forall r c, Not (s.loc (s.att t).slab = .ring t r c) := by
          intro r c hr'
          have hn := (hi.ring _ t r c hr').2.2.2.2
          revert hn
          cases hk : s.kern (s.att t).slab with
          | none => nofun
          | raw => intro hn; rw [ownedP_of_ring hr' (Or.inl hn.1)] at ho; cases ho
          | acq more ro no =>
            intro hn
            rcases hn.2.2 with h1 | h1 | h1
            . rw [ownedP_of_ring hr' (Or.inl h1.1)] at ho; cases ho
            . exact nomatch (hn.2.1.mpr hp).symm.trans h1.2
            . rw [ownedP_of_ring hr' (Or.inr h1.1)] at ho; cases ho
        have hacq : (s.att t).acq = false := by
          cases ha : (s.att t).acq
          . rfl
          . rcases hi.acqNode t ha hp with h1 | h1
            . exact h1.elim fun r h => h.elim fun c h => (hnr r c h).elim
            . exact nomatch hc.2.symm.trans h1.1
        exact Or.inr (And.intro hacq (And.intro hp hnr))
      . simp [ho, IsRetry] at hr
    . split at h <;> cases h
      rename_i _ hcn
      refine inv_setW hi (tok_lt hi (by rw [hcn]; decide)) nofun
        (fun _ _ => by rw [hcn]; exact Or.inr (Or.inr (Or.inl rfl)))
        (fun h => by rcases h with h | h <;> cases h) (fun v hv hr => by cases hv; simp [IsRetry] at hr)
        (fun v hv => by cases hv; decide)
  . cases h

theorem inv_flags {s : St} (hi : Inv s) (p r : Bool) :
    Inv { s with poisoned := p, retiring := r } :=
  ⟨hi.uaf, hi.ring, hi.actor, hi.unpub, hi.queued, hi.fresh, hi.wPosted, hi.acqNode, hi.retry,
    hi.range, hi.nodup, hi.logged⟩

theorem relLoc_cases (tp : Bool) : relLoc tp = .pool ∨ relLoc tp = .unmapped := by
  cases tp <;> simp [relLoc]

private theorem inv_own {s : St} {sl t r0 c0 : Nat} (hi : Inv s)
    (ho : s.loc sl = .ring t r0 c0 \/ s.loc sl = .actor t)
    {Lc : Nat -> Loc} {K : Nat -> Kern} {A : Nat -> Att} {fl : List Nat} {L : Loc} {k : Kern} {a' : Att}
    (hLs : Lc sl = L) (hKs : K sl = k) (hAs : A t = a')
    (hLo : forall y, Not (y = sl) -> Lc y = s.loc y) (hKo : forall y, Not (y = sl) -> K y = s.kern y)
    (hAo : forall x, Not (x = t) -> A x = s.att x)
    (hslab : a'.slab = sl) (hfl : fl = s.freeLog \/ fl = t :: s.freeLog)
    (hna : forall x, Not (L = .actor x))
    (huaf : k.live = true -> (exists t' r c, L = .ring t' r c) \/ L = .quarantine)
    (hring : forall t' r c, L = .ring t' r c -> t' = t /\ a'.pub = true /\ fl = s.freeLog /\ NodeOk k r a')
    (hunpub : a'.pub = false -> a'.acq = false /\ a'.posted = none /\ Not (Live a'.w))
    (hq : a'.w = .queued -> a'.pub = false)
    (hwp : (a'.w = .linked \/ a'.w = .cancelled) -> a'.posted = none)
    (hacq : a'.acq = true -> a'.posted = none -> exists r c, L = .ring t r c)
    (hretry : forall v, a'.w = .done v -> IsRetry v ->
      (exists res, a'.posted = some res /\ res < 0) \/
        (a'.acq = false /\ a'.posted = none /\ forall r c, Not (L = .ring t r c)))
    (hrange : forall v, a'.w = .done v -> -4095 <= v /\ v <= 65504) :
    Inv { s with loc := Lc, kern := K, att := A, freeLog := fl } := by
  have o : (s.att t).slab = sl /\ t < s.nextTok := by
    rcases ho with h | h
    . exact And.intro (hi.ring sl t r0 c0 h).1 (hi.ring sl t r0 c0 h).2.2.1
    . exact And.intro (hi.actor sl t h).1 (hi.actor sl t h).2.2.1
  have o4 : Not (Membership.mem s.freeLog t) := by
    rcases ho with h | h
    . exact (hi.ring sl t r0 c0 h).2.2.2.1
    . exact (hi.actor sl t h).2.2.2
  have hflx : forall x, Not (x = t) -> Not (Membership.mem s.freeLog x) -> Not (Membership.mem fl x) := by
    intro x e h; rcases hfl with hf | hf <;> rw [hf] <;> simp [e, h]
  refine Inv.mk ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> try dsimp only
  . intro y hy; dsimp only at hy |-; by_cases e : y = sl
    . subst e; rw [hKs] at hy; rw [hLs]; exact huaf hy
    . rw [hKo y e] at hy; rw [hLo y e]; exact hi.uaf y hy
  . intro y t' r c hy; by_cases e : y = sl
    . subst e; rw [hLs] at hy; have h := hring t' r c hy; rw [h.1] at hy |-
      rw [hAs, hKs, h.2.2.1]; exact And.intro hslab (And.intro h.2.1 (And.intro o.2 (And.intro o4 h.2.2.2)))
    . rw [hLo y e] at hy; have h := hi.ring y t' r c hy
      have ht : Not (t' = t) := fun ee => by subst ee; exact e (h.1.symm.trans o.1)
      rw [hAo t' ht, hKo y e]
      exact And.intro h.1 (And.intro h.2.1 (And.intro h.2.2.1 (And.intro (hflx t' ht h.2.2.2.1) h.2.2.2.2)))
  . intro y t' hy; by_cases e : y = sl
    . subst e; rw [hLs] at hy; exact absurd hy (hna t')
    . rw [hLo y e] at hy; have h := hi.actor y t' hy
      have ht : Not (t' = t) := fun ee => by subst ee; exact e (h.1.symm.trans o.1)
      rw [hAo t' ht]; exact And.intro h.1 (And.intro h.2.1 (And.intro h.2.2.1 (hflx t' ht h.2.2.2)))
  . intro x hx; by_cases e : x = t
    . subst e; rw [hAs] at hx |-; have h := hunpub hx
      exact And.intro h.1 (And.intro h.2.1 fun hl => absurd hl h.2.2)
    . rw [hAo x e] at hx |-; have h := hi.unpub x hx
      refine And.intro h.1 (And.intro h.2.1 fun hl => ?_)
      have ha := h.2.2 hl
      by_cases e2 : (s.att x).slab = sl
      . rw [e2] at ha; rcases ho with h' | h' <;> simp [h', Ne.symm e] at ha
      . rw [hLo _ e2]; exact ha
  . intro x hx; by_cases e : x = t
    . subst e; rw [hAs] at hx |-; exact hq hx
    . rw [hAo x e] at hx |-; exact hi.queued x hx
  . intro x hx
    have e : Not (x = t) := fun ee => by subst ee; exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le o.2 hx)
    rw [hAo x e]; exact And.intro (hi.fresh x hx).1 (hflx x e (hi.fresh x hx).2)
  . intro x hx; by_cases e : x = t
    . subst e; rw [hAs] at hx |-; exact hwp hx
    . rw [hAo x e] at hx |-; exact hi.wPosted x hx
  . intro x ha hp; by_cases e : x = t
    . subst e; rw [hAs] at ha hp |-; rw [hslab, hLs]; exact Or.inl (hacq ha hp)
    . rw [hAo x e] at ha hp |-
      by_cases e2 : (s.att x).slab = sl
      . have h := hi.acqNode x ha hp; rw [e2] at h; rcases ho with h' | h' <;> simp [h', Ne.symm e] at h
      . rw [hLo _ e2]; exact hi.acqNode x ha hp
  . intro x v hx hv; by_cases e : x = t
    . subst e; rw [hAs] at hx |-; rw [hslab, hLs]; exact hretry v hx hv
    . rw [hAo x e] at hx |-
      refine (hi.retry x v hx hv).imp id fun h => And.intro h.1 (And.intro h.2.1 fun r c => ?_)
      by_cases e2 : (s.att x).slab = sl
      . rw [e2, hLs]; exact fun hr => e (hring x r c hr).1
      . rw [hLo _ e2]; exact h.2.2 r c
  . intro x v hx; by_cases e : x = t
    . subst e; rw [hAs] at hx; exact hrange v hx
    . rw [hAo x e] at hx; exact hi.range x v hx
  . rcases hfl with hf | hf <;> rw [hf]
    . exact hi.nodup
    . exact List.nodup_cons.mpr (And.intro o4 hi.nodup)
  . intro x hx; rcases hfl with hf | hf <;> rw [hf] at hx
    . exact hi.logged x hx
    . rcases List.mem_cons.mp hx with h | h
      . rw [h]; exact o.2
      . exact hi.logged x h


theorem inv_ringUpd {s : St} {sl t r c : Nat} (hi : Inv s) (hl : s.loc sl = .ring t r c)
    (a' : Att) (L : Loc) (k : Kern) (fl : List Nat)
    (hslab : a'.slab = sl) (hpub : a'.pub = true)
    (hL : (∃ r' c', L = .ring t r' c' ∧ NodeOk k r' a' ∧ fl = s.freeLog) ∨
      ((L = .pool ∨ L = .unmapped) ∧ k.live = false ∧ fl = t :: s.freeLog ∧
        ¬ (a'.acq = true ∧ a'.posted = none)))
    (hq : a'.w ≠ .queued)
    (hwp : (a'.w = .linked ∨ a'.w = .cancelled) → a'.posted = none)
    (hretry : ∀ v, a'.w = .done v → IsRetry v →
      (∃ res, a'.posted = some res ∧ res < 0) ∨
        (a'.acq = false ∧ a'.posted = none ∧ ∀ r c, L ≠ .ring t r c))
    (hrange : ∀ v, a'.w = .done v → -4095 ≤ v ∧ v ≤ 65504) :
    Inv { s with loc := upd s.loc sl L, kern := upd s.kern sl k, att := upd s.att t a',
                 freeLog := fl } := by
  have own := inv_own (Lc := upd s.loc sl L) (K := upd s.kern sl k) (A := upd s.att t a') (fl := fl) hi
    (Or.inl hl) (upd_same _ _ _) (upd_same _ _ _) (upd_same _ _ _)
    (fun _ e => upd_other _ _ e) (fun _ e => upd_other _ _ e) (fun _ e => upd_other _ _ e) hslab
    (hunpub := fun hp => nomatch hpub.symm.trans hp) (hq := fun h => absurd h hq) (hwp := hwp)
    (hretry := hretry) (hrange := hrange)
  rcases hL with h | h
  . cases h with
    | intro r' h => cases h with
      | intro c' h =>
        have e := h.1; subst e
        exact own (Or.inl h.2.2) (fun _ => nofun) (fun _ => Or.inl (.intro t (.intro r' (.intro c' rfl))))
          (fun _ _ _ he => by cases he; exact And.intro rfl (And.intro hpub (And.intro h.2.2 h.2.1)))
          (fun _ _ => .intro r' (.intro c' rfl))
  . have hr : forall x r c, Not (L = .actor x) /\ Not (L = .ring x r c) := fun _ _ _ =>
      by rcases h.1 with e | e <;> rw [e] <;> exact And.intro nofun nofun
    exact own (Or.inr h.2.2.1) (fun x => (hr x 0 0).1) (fun hk => nomatch h.2.1.symm.trans hk)
      (fun _ _ _ he => absurd he (hr _ _ _).2) (fun ha hp => absurd (And.intro ha hp) h.2.2.2)

theorem upd_self {α β : Type} [DecidableEq α] (f : α → β) (a : α) : upd f a (f a) = f := by
  funext x; by_cases h : x = a
  · subst h; simp [upd]
  · simp [upd, h]

theorem zc_notif_hidden {m : Mut} {ret hide : Bool} {r c : Nat} {res : Int}
    (h : ret = true ∧ hide = true) : zcCqe m ret hide r c res 8 = ⟨none, res⟩ := by
  simp [zcCqe, h]

theorem zc_notif_vis {m : Mut} {ret hide : Bool} {r c : Nat} {res : Int}
    (h : ¬ (ret = true ∧ hide = true)) :
    zcCqe m ret hide r c res 8 = ⟨some ((r &&& 1) ||| 4), res⟩ := by
  unfold zcCqe
  simp only [h, ite_false]
  rfl

theorem zc_result_faithful (ret hide more : Bool) (r c : Nat) (res : Int) :
    zcCqe .faithful ret hide r c res (if more = true then 2 else 0) =
      ⟨some (if more = true ∧ r &&& 4 = 0 then 2 else 0),
       if ret = true ∧ res = -125 ∧ c = 1 then -1000 else res⟩ := by
  cases more <;> simp [zcCqe]

theorem zc_discard (m : Mut) (ret hide : Bool) (r c : Nat) :
    (zcCqe m ret hide r c (-125) 0).refs = some 0 := by
  simp [zcCqe]

theorem same_conds {s : St} {sl t r c : Nat} (hi : Inv s) (hl : s.loc sl = .ring t r c) (L : Loc) :
    (s.att t).w ≠ .queued ∧
    (((s.att t).w = .linked ∨ (s.att t).w = .cancelled) → (s.att t).posted = none) ∧
    (∀ v, (s.att t).w = .done v → IsRetry v →
      (∃ res, (s.att t).posted = some res ∧ res < 0) ∨
        ((s.att t).acq = false ∧ (s.att t).posted = none ∧ ∀ r c, L ≠ .ring t r c)) ∧
    (∀ v, (s.att t).w = .done v → -4095 ≤ v ∧ v ≤ 65504) := by
  obtain ⟨o1, o2, _, _, _⟩ := hi.ring sl t r c hl
  refine ⟨fun hq => ?_, hi.wPosted t, fun v hv hr => ?_, hi.range t⟩
  · have := hi.queued t hq; rw [o2] at this; cases this
  · rcases hi.retry t v hv hr with h1 | ⟨_, _, h3⟩
    · exact Or.inl h1
    · exact absurd (by rw [o1]; exact hl) (h3 r c)

theorem setNode_release {m : Mut} {s : St} {sl t c r' : Nat} {o : ZcOut} {k : Kern} {tp : Bool}
    (ho : o.refs = some r') (hk : keeps m r' = false) :
    setNode m s sl t c o k tp =
      { s with loc := upd s.loc sl (relLoc tp), kern := upd s.kern sl k,
               att := upd s.att t (s.att t), freeLog := t :: s.freeLog } := by
  simp [setNode, ho, hk, upd_self]

theorem setNode_keep {m : Mut} {s : St} {sl t c r' : Nat} {o : ZcOut} {k : Kern} {tp : Bool}
    (ho : o.refs = some r') (hk : keeps m r' = true) :
    setNode m s sl t c o k tp =
      { s with loc := upd s.loc sl (.ring t r' c), kern := upd s.kern sl k,
               att := upd s.att t (s.att t), freeLog := s.freeLog } := by
  simp [setNode, ho, hk, upd_self]

theorem inv_notif {s s' : St} {sl : Nat} {res : Int} {tp : Bool} (hi : Inv s)
    (h : exec .faithful s (.notif sl res tp) = some s') : Inv s' := by
  simp only [exec] at h
  split at h
  . rename_i t r c more ro hl hk
    split at h <;> cases h
    have o := hi.ring sl t r c hl
    have hn := o.2.2.2.2; rw [hk] at hn
    have hrefs : (r = 1 /\ ro = true /\ more = true) \/ (r = 2 /\ ro = false) := by
      rcases hn.2.2 with h1 | h1 | h1
      . exact Or.inl (And.intro h1.1 (And.intro h1.2.1 (h1.2.2 rfl)))
      . exact Or.inr h1
      . exact nomatch h1.2.2
    by_cases hh : s.retiring = true /\ s.hide = true
    . rw [zc_notif_hidden hh]
      have q := same_conds hi hl (.ring t r c)
      have e : setNode .faithful s sl t c (ZcOut.mk none res) (.acq more ro false) tp =
          { s with loc := upd s.loc sl (.ring t r c), kern := upd s.kern sl (.acq more ro false),
                   att := upd s.att t (s.att t), freeLog := s.freeLog } := by
        simp only [setNode, upd_self]; rw [<- hl, upd_self]
      rw [e]
      refine inv_ringUpd hi hl (s.att t) _ _ _ o.1 o.2.1 (Or.inl (.intro r (.intro c (And.intro rfl
        (And.intro (And.intro hn.1 (And.intro hn.2.1 ?_)) rfl))))) q.1 q.2.1 q.2.2.1 q.2.2.2
      rcases hrefs with h1 | h1
      . exact Or.inl (And.intro h1.1 (And.intro h1.2.1 fun _ => h1.2.2))
      . exact Or.inr (Or.inl h1)
    . rw [zc_notif_vis hh]
      rcases hrefs with h1 | h1 <;> rw [h1.1]
      . have q := same_conds hi hl (.ring t 5 c)
        rw [setNode_keep (r' := 5) rfl rfl]
        exact inv_ringUpd hi hl (s.att t) _ _ _ o.1 o.2.1 (Or.inl (.intro 5 (.intro c (And.intro rfl
          (And.intro (And.intro hn.1 (And.intro hn.2.1 (Or.inr (Or.inr (And.intro rfl (And.intro h1.2.1 rfl))))))
            rfl))))) q.1 q.2.1 q.2.2.1 q.2.2.2
      . have q := same_conds hi hl (relLoc tp)
        rw [setNode_release (r' := 4) rfl rfl]
        exact inv_ringUpd hi hl (s.att t) _ _ _ o.1 o.2.1 (Or.inr (And.intro (relLoc_cases tp)
          (And.intro (by simp [Kern.live, h1.2]) (And.intro rfl fun hh =>
            nomatch h1.2.symm.trans (hn.2.1.mpr hh.2))))) q.1 q.2.1 q.2.2.1 q.2.2.2
  . cases h

theorem inv_discard {s s' : St} {sl : Nat} {tp : Bool} (hi : Inv s)
    (h : exec .faithful s (.discardSq sl tp) = some s') : Inv s' := by
  simp only [exec] at h
  split at h
  . rename_i t r c hl hk
    split at h <;> cases h
    have o := hi.ring sl t r c hl
    have hn := o.2.2.2.2; rw [hk] at hn
    rw [setNode_release (zc_discard _ _ _ _ _) (by decide)]
    have q := same_conds hi hl (relLoc tp)
    exact inv_ringUpd hi hl (s.att t) _ _ _ o.1 o.2.1 (Or.inr (And.intro (relLoc_cases tp) (And.intro rfl
      (And.intro rfl fun hh => nomatch hn.2.1.symm.trans hh.1)))) q.1 q.2.1 q.2.2.1 q.2.2.2
  . cases h

theorem inv_cancelWrite {s s' : St} {sl : Nat} (hi : Inv s)
    (h : exec .faithful s (.cancelWrite sl) = some s') : Inv s' := by
  simp only [exec] at h
  split at h
  . rename_i t r c hl
    split at h <;> cases h
    have o := hi.ring sl t r c hl
    have q := same_conds hi hl (.ring t r 1)
    have e : ({ s with loc := upd s.loc sl (.ring t r 1) } : St) =
        { s with loc := upd s.loc sl (.ring t r 1), kern := upd s.kern sl (s.kern sl),
                 att := upd s.att t (s.att t), freeLog := s.freeLog } := by
      simp only [upd_self]
    rw [e]
    exact inv_ringUpd hi hl (s.att t) _ _ _ o.1 o.2.1
      (Or.inl (.intro r (.intro 1 (And.intro rfl (And.intro o.2.2.2.2 rfl))))) q.1 q.2.1 q.2.2.1 q.2.2.2
  . cases h

theorem inv_acquire {s s' : St} {sl : Nat} {more : Bool} (hi : Inv s)
    (h : exec .faithful s (.acquire sl more) = some s') : Inv s' := by
  simp only [exec] at h
  split at h
  . rename_i t r c hl hk
    cases h
    have o := hi.ring sl t r c hl
    have hn := o.2.2.2.2; rw [hk] at hn
    have q := same_conds hi hl (.ring t r c)
    have e : ({ s with kern := upd s.kern sl (.acq more true more),
                       att := upd s.att t { s.att t with acq := true } } : St) =
        { s with loc := upd s.loc sl (.ring t r c), kern := upd s.kern sl (.acq more true more),
                 att := upd s.att t { s.att t with acq := true }, freeLog := s.freeLog } := by
      rw [<- hl, upd_self]
    rw [e]
    exact inv_ringUpd hi hl { s.att t with acq := true } _ _ _ o.1 o.2.1
      (Or.inl (.intro r (.intro c (And.intro rfl (And.intro (And.intro rfl (And.intro (by simp [hn.2.2])
        (Or.inl (And.intro hn.1 (And.intro rfl id))))) rfl))))) q.1 q.2.1
      (fun v hv hrr => (q.2.2.1 v hv hrr).elim Or.inl fun h3 => absurd rfl (h3.2.2 r c)) q.2.2.2
  . cases h

theorem deliver_done {w : W} {rc v : Int} (h : deliver w rc = .done v) :
    (w = .linked ∧ v = rc) ∨ (w = .cancelled ∧ v = (if rc ≤ 0 then -125 else rc)) ∨ w = .done v := by
  cases w <;> simp [deliver] at h ⊢ <;> first | exact h.symm | exact h | skip

theorem deliver_ne {w : W} {rc : Int} (hq : w ≠ .queued) :
    deliver w rc ≠ .queued ∧ deliver w rc ≠ .linked ∧ deliver w rc ≠ .cancelled := by
  cases w <;> simp [deliver] at hq ⊢

theorem inv_result {s s' : St} {sl : Nat} {res : Int} {tp : Bool} (hi : Inv s)
    (h : exec .faithful s (.result sl res tp) = some s') : Inv s' := by
  simp only [exec] at h
  split at h
  . rename_i t r c more no hl hk
    split at h <;> cases h
    rename_i hcond
    have o := hi.ring sl t r c hl
    have hn := o.2.2.2.2; rw [hk] at hn
    have hp : (s.att t).posted = none := hn.2.1.mp rfl
    have hrefs : (r = 1 /\ (no = true -> more = true)) \/ (r = 5 /\ no = false) := by
      rcases hn.2.2 with h1 | h1 | h1
      . exact Or.inl (And.intro h1.1 h1.2.2)
      . exact nomatch h1.2
      . exact Or.inr (And.intro h1.1 h1.2.2)
    have q := same_conds hi hl (.ring t r c)
    rw [zc_result_faithful]
    generalize hrc : (if s.retiring = true /\ res = -125 /\ c = 1 then -1000 else res) = rc
    have hres : rc = res \/ (rc = -1000 /\ res < 0) := by
      rw [<- hrc]; split
      . rename_i hh; exact Or.inr (And.intro rfl (by rw [hh.2.1]; decide))
      . exact Or.inl rfl
    have hb := hcond.2
    let a' : Att := { s.att t with posted := some res, w := deliver (s.att t).w rc }
    have d := deliver_ne (rc := rc) q.1
    have hwp' : (a'.w = .linked \/ a'.w = .cancelled) -> a'.posted = none := fun hh =>
      hh.elim (fun e => absurd e d.2.1) fun e => absurd e d.2.2
    have hretry' : forall L : Loc, forall v, a'.w = .done v -> IsRetry v ->
        (exists res', a'.posted = some res' /\ res' < 0) \/
          (a'.acq = false /\ a'.posted = none /\ forall r c, Not (L = .ring t r c)) := by
      intro L v hv hr; refine Or.inl (.intro res (And.intro rfl ?_)); unfold IsRetry at hr
      rcases deliver_done hv with h1 | h1 | h1
      . rw [h1.2] at hr; omega
      . rw [h1.2] at hr; split at hr <;> omega
      . exact False.elim ((hi.retry t v h1 hr).elim (fun h2 => h2.elim fun _ h3 => nomatch hp.symm.trans h3.1)
          fun h2 => nomatch hn.1.symm.trans h2.1)
    have hrange' : forall v, a'.w = .done v -> -4095 <= v /\ v <= 65504 := by
      intro v hv
      rcases deliver_done hv with h1 | h1 | h1
      . rw [h1.2]; omega
      . rw [h1.2]; split <;> omega
      . exact hi.range t v h1
    have hrel : no = false -> Inv (setNode .faithful { s with att := upd s.att t a' } sl t c
        (ZcOut.mk (some 0) rc) (.acq more false no) tp) := fun hno => by
      rw [setNode_release (r' := 0) rfl (by decide), upd_self]
      exact inv_ringUpd hi hl a' _ _ _ o.1 o.2.1
        (Or.inr (And.intro (relLoc_cases tp) (And.intro (by simp [Kern.live, hno]) (And.intro rfl (by simp [a'])))))
        d.1 hwp' (hretry' _) hrange'
    rcases hrefs with h1 | h1 <;> rw [h1.1]
    . cases hm : more
      . subst hm; rw [show (if false = true /\ 1 &&& 4 = 0 then 2 else 0) = 0 by decide]
        exact hrel (by cases hh : no; rfl; exact nomatch (h1.2 hh).symm)
      . rw [setNode_keep (r' := 2) (by simp) (by decide), upd_self]
        exact inv_ringUpd hi hl a' _ _ _ o.1 o.2.1
          (Or.inl (.intro 2 (.intro c (And.intro rfl (And.intro (And.intro hn.1 (And.intro (by simp [a'])
            (Or.inr (Or.inl (And.intro rfl rfl))))) rfl))))) d.1 hwp' (hretry' _) hrange'
    . have e : (if more = true /\ 5 &&& 4 = 0 then 2 else 0) = 0 := by simp
      rw [e]; exact hrel h1.2
  . cases h

theorem inv_dispose {s : St} (hi : Inv s) :
    Inv { s with disposed := true, loc := fun sl => disposeLoc (s.loc sl) } := by
  have hact : ∀ x t, disposeLoc (s.loc x) = .actor t ↔ s.loc x = .actor t := by
    intro x t; cases s.loc x <;> simp [disposeLoc]
  have hnr : ∀ x t r c, disposeLoc (s.loc x) ≠ .ring t r c := by
    intro x t r c; cases s.loc x <;> simp [disposeLoc]
  have hq : forall x, ((exists t r c, s.loc x = .ring t r c) \/ s.loc x = .quarantine) ->
      disposeLoc (s.loc x) = .quarantine := by
    intro x h; rcases h with h | h
    . exact h.elim fun t h => h.elim fun r h => h.elim fun c h => by rw [h]; rfl
    . rw [h]; rfl
  refine Inv.mk (fun x hx => Or.inr (hq x (hi.uaf x hx))) (fun x t r c hx => absurd hx (hnr x t r c))
    (fun x t hx => hi.actor x t ((hact x t).mp hx)) (fun t ht => ?_) hi.queued hi.fresh hi.wPosted
    (fun t ha hp => Or.inr (And.intro rfl (hq _ ((hi.acqNode t ha hp).imp (.intro t) And.right)))) ?_
    hi.range hi.nodup hi.logged
  . have h := hi.unpub t ht; exact And.intro h.1 (And.intro h.2.1 fun hl => (hact _ t).mpr (h.2.2 hl))
  . intro t v hw hr
    exact (hi.retry t v hw hr).imp id fun h => And.intro h.1 (And.intro h.2.1 fun r c => hnr _ t r c)

/-- Shared shape of `abandon` and the unpublished `finish`: the actor's own `stg_put`. -/
theorem inv_actor_put {s : St} {t : Nat} {tp : Bool} (hi : Inv s)
    (hpub : (s.att t).pub = false) (hlive : Live (s.att t).w) :
    Inv { s with loc := upd s.loc (s.att t).slab (relLoc tp),
                 att := upd s.att t { s.att t with w := .finished },
                 freeLog := t :: s.freeLog } := by
  have u := hi.unpub t hpub
  have hact := u.2.2 hlive
  have hrel : forall t' r c, Not (relLoc tp = .ring t' r c) /\ Not (relLoc tp = .actor t') := by
    intro t' r c; cases tp <;> exact And.intro nofun nofun
  exact inv_own (r0 := 0) (c0 := 0) hi (Or.inr hact) (upd_same _ _ _) rfl (upd_same _ _ _)
    (fun _ e => upd_other _ _ e) (fun _ _ => rfl) (fun _ e => upd_other _ _ e) rfl (Or.inr rfl)
    (fun x => (hrel x 0 0).2) (fun hk => by rcases hi.uaf _ hk with h | h <;> simp [hact] at h)
    (fun _ _ _ h => absurd h (hrel _ _ _).1) (fun _ => And.intro u.1 (And.intro u.2.1 (by simp [Live])))
    nofun (fun h => by rcases h with h | h <;> cases h) (fun ha => nomatch u.1.symm.trans ha) nofun nofun

theorem inv_abandon {s s' : St} {t : Nat} {tp : Bool} (hi : Inv s)
    (h : exec .faithful s (.abandon t tp) = some s') : Inv s' := by
  simp only [exec] at h
  split at h <;> cases h
  rename_i hq; exact inv_actor_put hi (hi.queued t hq) (by rw [hq]; exact live_queued)

theorem inv_finish {s s' : St} {t : Nat} {tp : Bool} (hi : Inv s)
    (h : exec .faithful s (.finish t tp) = some s') : Inv s' := by
  simp only [exec] at h
  split at h
  . rename_i v hw
    split at h <;> cases h
    . exact inv_setW hi (tok_lt hi (by rw [hw]; simp)) nofun (by intro hp; rename_i hpt; rw [hpt] at hp; cases hp)
        (fun h => by rcases h with h | h <;> cases h) (fun v h => nomatch h) (fun v h => nomatch h)
    . rename_i hp
      exact inv_actor_put hi (by simpa using hp) (by rw [hw]; exact Or.inr (Or.inr (Or.inr (.intro v rfl))))
  . cases h

theorem inv_publish {s s' : St} {t : Nat} (hi : Inv s)
    (h : exec .faithful s (.publish t) = some s') : Inv s' := by
  simp only [exec] at h
  split at h
  . rename_i hc
    cases h
    have hwl := hc.1
    have u := hi.unpub t hc.2.1
    have hact := u.2.2 (by rcases hwl with h | h <;> rw [h]; exact live_linked; exact Or.inr (Or.inr (Or.inl rfl)))
    have hnq : forall w, (s.att t).w = w -> Not (w = .queued) /\ forall v, Not (w = .done v) := by
      intro w hw; rw [<- hw]; rcases hwl with h | h <;> rw [h] <;> exact And.intro nofun fun _ => nofun
    exact inv_own (r0 := 0) (c0 := 0) hi (Or.inr hact) (upd_same _ _ _) (upd_same _ _ _) (upd_same _ _ _)
      (fun _ e => upd_other _ _ e) (fun _ e => upd_other _ _ e) (fun _ e => upd_other _ _ e) rfl (Or.inl rfl)
      (fun _ => nofun) (fun _ => Or.inl (.intro t (.intro 1 (.intro 0 rfl))))
      (fun _ _ _ he => by cases he; exact And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl
        (And.intro u.1 u.2.1))))) nofun (fun h => absurd h (hnq _ rfl).1) (fun _ => u.2.1)
      (fun ha => nomatch u.1.symm.trans ha) (fun v h => absurd h ((hnq _ rfl).2 v))
      (fun v h => absurd h ((hnq _ rfl).2 v))
  . cases h

/-- Every faithful step preserves the invariant. -/
theorem step_inv {s s' : St} (hi : Inv s) (h : Step .faithful s s') : Inv s' := by
  obtain ⟨a, h⟩ := h
  cases a with
  | stage sl => exact inv_stage hi h
  | abandon t tp => exact inv_abandon hi h
  | park t => exact inv_park hi h
  | parkFail t v => exact inv_parkFail hi h
  | cancel t => exact inv_cancel hi h
  | publish t => exact inv_publish hi h
  | acquire sl more => exact inv_acquire hi h
  | result sl res tp => exact inv_result hi h
  | notif sl res tp => exact inv_notif hi h
  | discardSq sl tp => exact inv_discard hi h
  | poison => simp only [exec] at h; cases h; exact inv_flags hi true s.retiring
  | retire => simp only [exec] at h; split at h <;> cases h; exact inv_flags hi s.poisoned true
  | cancelWrite sl => exact inv_cancelWrite hi h
  | sweep t => exact inv_sweep hi h
  | dispose => simp only [exec] at h; cases h; exact inv_dispose hi
  | finish t tp => exact inv_finish hi h

/-- The invariant holds in every reachable faithful state. -/
theorem reachable_inv {s : St} (h : Reachable .faithful s) : Inv s := by
  induction h with
  | init hide => exact init_inv hide
  | step _ hst ih => exact step_inv ih hst

/-! ### Safety theorems -/

/-- Zero UAF: in every reachable state, a slab the kernel may still read (an unconsumed SQE, an
    unreported result or an unposted NOTIF) is either linked on the ring list `r+4240` or
    quarantined; it is never in the staging pool, actor-owned, unmapped or unborn. -/
theorem zero_uaf {s : St} (h : Reachable .faithful s) : ZeroUafInv s :=
  (reachable_inv h).uaf

/-- Pool, unmapped and actor-owned slabs carry no kernel obligation. -/
theorem free_slab_kernel_idle {s : St} (h : Reachable .faithful s) {sl : Nat}
    (hl : s.loc sl = .pool ∨ s.loc sl = .unmapped ∨ s.loc sl = .fresh ∨ ∃ t, s.loc sl = .actor t) :
    (s.kern sl).live = false := by
  cases hk : (s.kern sl).live
  . rfl
  . rcases zero_uaf h sl hk with hr | hr <;> rcases hl with h1 | h1 | h1 | h1 <;>
      first | simp [h1] at hr | exact h1.elim fun _ h1 => by simp [h1] at hr

/-- Step form: every transition that moves a ring-owned slab to the pool or unmaps it leaves no
    result and no NOTIF owed by the kernel (the runtime only frees at `refs &&& 3 = 0`). -/
theorem release_only_when_kernel_done {s s' : St} (h : Reachable .faithful s)
    (hs : Step .faithful s s') {sl t r c : Nat} (_hl : s.loc sl = .ring t r c)
    (hl' : s'.loc sl = .pool ∨ s'.loc sl = .unmapped) : (s'.kern sl).live = false := by
  have h' : Reachable .faithful s' := Reachable.step h hs
  rcases hl' with h1 | h1
  · exact free_slab_kernel_idle h' (Or.inl h1)
  · exact free_slab_kernel_idle h' (Or.inr (Or.inl h1))

/-- Zero double free: the ring and the actor return each attempt's slab at most once in total,
    and only slabs of staged attempts are ever returned. -/
theorem zero_double_free {s : St} (h : Reachable .faithful s) :
    s.freeLog.Nodup ∧ ∀ t, t ∈ s.freeLog → t < s.nextTok :=
  ⟨(reachable_inv h).nodup, (reachable_inv h).logged⟩

/-- A ring-owned slab is never also actor-owned: the actor's `w+200` check means a published slab
    is released only by `rt_acr_zc_cqe`, an unpublished one only by the actor. -/
theorem published_slab_owned_by_ring {s : St} (h : Reachable .faithful s) {sl t r c : Nat}
    (hl : s.loc sl = .ring t r c) : (s.att t).pub = true ∧ (s.att t).slab = sl :=
  ⟨((reachable_inv h).ring sl t r c hl).2.1, ((reachable_inv h).ring sl t r c hl).1⟩

/-- NOTIF isolation (step form, every variant): a NOTIF CQE never touches any waiter or attempt. -/
theorem notif_leaves_waiters {m : Mut} {s s' : St} {sl : Nat} {res : Int} {tp : Bool}
    (h : exec m s (.notif sl res tp) = some s') : s'.att = s.att := by
  simp only [exec] at h
  split at h
  . split at h <;> cases h
    unfold setNode; split
    . rfl
    . split <;> rfl
  . cases h

/-- NOTIF isolation (reachable form): a waiter result is a byte count `<= 65504` or an errno, so
    the `IORING_NOTIF_USAGE_ZC_COPIED` usage word (bit 31, `>= 2^31`) can never be reported. -/
theorem notif_usage_never_waiter_result {s : St} (h : Reachable .faithful s) {t : Nat} {v res : Int}
    (hw : (s.att t).w = .done v) (hres : (2147483648 : Int) ≤ res) : v ≠ res := by
  have := (reachable_inv h).range t v hw
  omega

/-- `rt_acr_zc_cqe`'s retry mapping: for any kernel result other than the reserved `-1000`, the
    returned code is `-1000` iff the CQE is a result (not NOTIF), the ring is retiring
    (`r+4304`), the result is `-ECANCELED` and the node's `p+24` retirement-cancel flag is `1`. -/
theorem zc_retry_iff (m : Mut) (ret hide : Bool) (r c flags : Nat) (res : Int) (hres : res ≠ -1000) :
    (zcCqe m ret hide r c res flags).rc = -1000 ↔
      (flags &&& 8 = 0 ∧ ret = true ∧ res = -125 ∧ c = 1) := by
  unfold zcCqe
  by_cases h8 : flags &&& 8 = 0
  · simp only [h8, ne_eq, not_true_eq_false, ite_false, true_and]
    by_cases hc : ret = true ∧ res = -125 ∧ c = 1
    · simp [hc]
    · simp only [hc, ite_false, iff_false]; exact hres
  · simp only [h8, ne_eq, not_false_eq_true, ite_true, false_and, iff_false]
    split <;> exact hres

/-- `rt_acr_upb_put_zc_sqe` stores `len | (16384 << 32)` at SQE offset 24, so `msg_flags` is exactly
    `MSG_NOSIGNAL` (`0x4000`): `MSG_WAITALL` (`0x100`) is clear, and a send that moved any byte
    reports a positive count instead of `-ECANCELED`. -/
theorem zc_msg_flags_no_waitall {len : Nat} (hlen : len ≤ 65504) :
    (len ||| (16384 <<< 32)) >>> 32 = 16384 ∧ 16384 &&& 256 = 0 := by
  refine ⟨?_, by decide⟩
  have hb : len < 2 ^ 32 := by
    have : (2 : Nat) ^ 32 = 4294967296 := by decide
    rw [this]; omega
  rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt hb, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have : (2 : Nat) ^ 32 = 4294967296 := by decide
  rw [this]; omega

/-- Bytes the kernel reported for an attempt (a negative result moved no byte without
    `MSG_WAITALL`). -/
def sentBytes (a : Att) : Nat :=
  match a.posted with
  | some r => if r > 0 then r.toNat else 0
  | none => 0

/-- Stalled-peer retirement soundness (`H1`): whenever the actor retries from its unadvanced
    offset (`-1000`, `-11`, `-22`, `-95` all fall back to `rt_acr_zc_sync`), the kernel either
    never acquired the SEND_ZC SQE or reported a negative result, so no byte of that attempt was
    sent and the retry never duplicates data. -/
theorem retry_sound {s : St} (h : Reachable .faithful s) {t : Nat} {v : Int}
    (hw : (s.att t).w = .done v) (hr : IsRetry v) :
    sentBytes (s.att t) = 0 ∧ ((s.att t).acq = true → (s.att t).posted ≠ none) := by
  rcases (reachable_inv h).retry t v hw hr with ⟨res, hp, hneg⟩ | ⟨ha, hp, _⟩
  · refine ⟨?_, fun _ => by rw [hp]; simp⟩
    have hn : ¬ (res > 0) := by omega
    unfold sentBytes; rw [hp]; simp only [hn, ite_false]
  · refine ⟨by unfold sentBytes; rw [hp], fun h1 => ?_⟩
    rw [ha] at h1; cases h1

/-- Quarantine is final: once `rt_acr_uring_dispose` abandons a still-owed slab
    (`rt_acr_zc_abandon`), no step ever returns, reuses or unmaps it. -/
theorem quarantine_final {s s' : St} (h : Reachable .faithful s) (hs : Step .faithful s s') {sl : Nat}
    (hq : s.loc sl = .quarantine) : s'.loc sl = .quarantine := by
  have hi := reachable_inv h
  have hne : ∀ x (L : Loc), s.loc x ≠ .quarantine → upd s.loc x L sl = s.loc sl := by
    intro x L hx; apply upd_other; intro he; subst he; exact hx hq
  have hown : forall t, (s.att t).pub = false -> Live (s.att t).w -> s.loc (s.att t).slab = .quarantine -> False :=
    fun t hp hl e => by rw [(hi.unpub t hp).2.2 hl] at e; cases e
  have hr : forall x t r c (L : Loc), s.loc x = .ring t r c -> upd s.loc x L sl = s.loc sl :=
    fun x t r c L h => hne x L (by rw [h]; nofun)
  obtain ⟨a, he⟩ := hs
  cases a with
  | stage sl0 =>
    simp only [exec] at he; split at he <;> cases he
    rename_i hsrc; simp only; rw [hne]; exact hq; rcases hsrc with h1 | h1 <;> rw [h1] <;> simp
  | abandon t tp =>
    simp only [exec] at he; split at he <;> cases he
    rename_i hw; simp only; rw [hne]; exact hq
    exact hown t (hi.queued t hw) (by rw [hw]; exact live_queued)
  | publish t =>
    simp only [exec] at he; split at he <;> cases he
    rename_i hc; simp only; rw [hne]; exact hq
    exact hown t hc.2.1 (by rcases hc.1 with h1 | h1 <;> rw [h1]; exact live_linked; exact Or.inr (Or.inr (Or.inl rfl)))
  | finish t tp =>
    simp only [exec] at he; split at he <;> (try split at he) <;> cases he
    . exact hq
    . rename_i v hw hp; simp only; rw [hne]; exact hq
      exact hown t (by simpa using hp) (by rw [hw]; exact Or.inr (Or.inr (Or.inr (.intro v rfl))))
  | dispose => simp only [exec] at he; cases he; simp only; rw [hq]; rfl
  | _ =>
    simp only [exec] at he
    repeat' split at he
    all_goals cases he
    all_goals first
      | exact hq
      | (unfold setNode; split; exact hq; split <;> (simp only; rw [hr _ _ _ _ _ (by assumption)]; exact hq))
      | (simp only; rw [hr _ _ _ _ _ (by assumption)]; exact hq)

/-! ### `rt_acr_zc_write` cursor: no byte is sent twice -/

/-- Bytes the kernel moved for one attempt result (`MSG_WAITALL` clear: a non-positive result
    moved none). -/
def sentOf (rc : Int) : Nat := if rc > 0 then rc.toNat else 0

/-- The four codes after which `rt_acr_zc_write` hands the untouched suffix to `rt_acr_zc_sync`. -/
def retryCode (rc : Int) : Bool := rc == -1000 || rc == -11 || rc == -22 || rc == -95

/-- Chunk size of one attempt: `(if (> (- total off) 65504) 65504 (- total off))`. -/
def chunk (total off : Nat) : Nat := min 65504 (total - off)

/-- The `rt_acr_zc_write` loop over the attempt results: returns the final offset and whether it
    fell back to `rt_acr_zc_sync` from that offset. -/
def zcLoop (total : Nat) : Nat → List Int → Nat × Bool
  | off, [] => (off, false)
  | off, rc :: rest =>
    if total ≤ off then (off, false)
    else if retryCode rc then (off, true)
    else if rc ≤ 0 ∨ rc > (chunk total off : Int) then (off, false)
    else zcLoop total (off + rc.toNat) rest

/-- Bytes on the wire: each attempt's kernel send covers the first `sentOf rc` bytes of its own
    slab copy of `data[off, off + chunk)` (each attempt stages a distinct slab). -/
def wire {α : Type} (data : List α) : Nat → List Int → List α
  | _, [] => []
  | off, rc :: rest =>
    if data.length ≤ off then []
    else
      if retryCode rc then ((data.drop off).take (chunk data.length off)).take (sentOf rc)
      else if rc ≤ 0 ∨ rc > (chunk data.length off : Int) then
        ((data.drop off).take (chunk data.length off)).take (sentOf rc)
      else ((data.drop off).take (chunk data.length off)).take (sentOf rc) ++
        wire data (off + rc.toNat) rest

theorem retry_sends_nothing {rc : Int} (h : retryCode rc = true) : sentOf rc = 0 := by
  unfold retryCode at h; unfold sentOf
  have : ¬ rc > 0 := by
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    omega
  simp [this]

theorem zcLoop_mono (total : Nat) (rcs : List Int) : ∀ off, off ≤ (zcLoop total off rcs).1 := by
  induction rcs with
  | nil => intro off; simp [zcLoop]
  | cons rc rest ih =>
    intro off; unfold zcLoop
    repeat' split
    all_goals first | exact Nat.le_refl _ | exact Nat.le_trans (Nat.le_add_right _ _) (ih _)

/-- No double send, no gap: whenever the loop completes the buffer or falls back to
    `rt_acr_zc_sync` from its offset `off'`, the kernel sent exactly `data[off, off')` across all
    attempts, so the synchronous suffix `data[off', len)` completes the stream exactly once. -/
theorem zc_wire_exact {α : Type} (data : List α) (rcs : List Int) : ∀ off,
    ((zcLoop data.length off rcs).2 = true ∨ (zcLoop data.length off rcs).1 = data.length) →
    wire data off rcs = (data.drop off).take ((zcLoop data.length off rcs).1 - off) := by
  induction rcs with
  | nil =>
    intro off _
    simp [wire, zcLoop]
  | cons rc rest ih =>
    intro off hdone
    unfold zcLoop at hdone ⊢
    unfold wire
    by_cases hlen : data.length ≤ off
    · simp [hlen]
    · simp only [hlen, ite_false] at hdone ⊢
      by_cases hr : retryCode rc = true
      · simp only [hr, ite_true]
        rw [retry_sends_nothing hr]; simp
      · simp only [hr, Bool.false_eq_true, ite_false] at hdone ⊢
        by_cases hb : rc ≤ 0 ∨ rc > (chunk data.length off : Int)
        · simp only [hb, ite_true] at hdone
          simp at hdone
          omega
        · simp only [hb, ite_false] at hdone ⊢
          have hpos : rc > 0 := by omega
          have hle : rc.toNat ≤ chunk data.length off := by omega
          have hsent : sentOf rc = rc.toNat := by unfold sentOf; simp [hpos]
          rw [ih (off + rc.toNat) hdone, hsent, List.take_take, Nat.min_eq_left hle]
          have hmono := zcLoop_mono data.length rest (off + rc.toNat)
          have hsplit : (zcLoop data.length (off + rc.toNat) rest).1 - off =
              rc.toNat + ((zcLoop data.length (off + rc.toNat) rest).1 - (off + rc.toNat)) := by
            omega
          rw [hsplit, List.take_add, List.drop_drop]

/-- The full stream of one `tcp-write` that falls back: the ring attempts and the synchronous
    suffix together put exactly `data` on the wire. -/
theorem zc_stream_with_fallback {α : Type} (data : List α) (rcs : List Int)
    (hfb : (zcLoop data.length 0 rcs).2 = true) :
    wire data 0 rcs ++ data.drop (zcLoop data.length 0 rcs).1 = data := by
  rw [zc_wire_exact data rcs 0 (Or.inl hfb)]
  simp only [List.drop_zero, Nat.sub_zero]
  exact List.take_append_drop _ _

/-! ### Concrete kernel-reduced traces and mutation counterexamples

Every witness below runs the executable `exec` model from `St.init` with `decide` (kernel
reduction, no `native_decide`), and `run_obs` lifts each trace to a `Reachable` state, so none of
them is a definitional tautology about an unreachable state. -/

/-- A concrete `run` that succeeds yields a reachable state with the projected observation. -/
theorem run_obs {α : Type} {m : Mut} (hide : Bool) (acts : List Act) (f : St → α) {a : α}
    (h : (run m (St.init hide) acts).map f = some a) : ∃ s, Reachable m s ∧ f s = a := by
  cases hr : run m (St.init hide) acts with
  | none => rw [hr] at h; cases h
  | some s =>
    rw [hr] at h
    exact ⟨s, run_reachable (Reachable.init hide) acts hr, by simpa using h⟩

/-- Common prefix: stage slab 0 for attempt 1, park the waiter, publish the SQE
    (`rt_acr_zc_publish`: `refs = 1`, `w+200 = 1`) and let the kernel acquire it with `F_MORE`. -/
def pre : List Act := [.stage 0, .park 1, .publish 1, .acquire 0 true]

/-- Observation of slab 0 and attempt 1: location, kernel view, attempt record and free log. -/
def obs (s : St) : Loc × Kern × Att × List Nat := (s.loc 0, s.kern 0, s.att 1, s.freeLog)

/-- Witness 1 (result then NOTIF): the `F_MORE` result keeps the slab linked with `refs = 2`
    (NOTIF still owed) and wakes the waiter with the byte count; only the NOTIF releases the slab,
    exactly once. -/
theorem wit_result_then_notif :
    (run .faithful (St.init false) (pre ++ [.result 0 65504 true])).map obs =
      some (.ring 1 2 0, .acq true false true, ⟨.done 65504, 0, true, true, some 65504⟩, []) ∧
    (run .faithful (St.init false)
        (pre ++ [.result 0 65504 true, .notif 0 0 true, .finish 1 true])).map obs =
      some (.pool, .acq true false false, ⟨.finished, 0, true, true, some 65504⟩, [1]) := by
  decide

/-- Witness 2 (NOTIF then result): an early NOTIF sets `refs = 5` (bit 2: NOTIF seen) and keeps the
    slab; the later `F_MORE` result sees bit 2, clears every reference and releases it once. -/
theorem wit_notif_then_result :
    (run .faithful (St.init false) (pre ++ [.notif 0 0 true])).map obs =
      some (.ring 1 5 0, .acq true true false, ⟨.linked, 0, true, true, none⟩, []) ∧
    (run .faithful (St.init false) (pre ++ [.notif 0 0 true, .result 0 100 true])).map obs =
      some (.pool, .acq true false false, ⟨.done 100, 0, true, true, some 100⟩, [1]) := by
  decide

/-- Witness 3 (immediate `!F_MORE` error): a result without `F_MORE` owes no NOTIF, so
    `rt_acr_zc_cqe` releases the slab at once and the waiter gets the errno. -/
theorem wit_immediate_error :
    (run .faithful (St.init false)
        [.stage 0, .park 1, .publish 1, .acquire 0 false, .result 0 (-104) true]).map obs =
      some (.pool, .acq false false false, ⟨.done (-104), 0, true, true, some (-104)⟩, [1]) := by
  decide

/-- Witness 4 (partial write, two slabs): after a partial `F_MORE` result the next attempt stages a
    distinct slab while slab 0 stays ring-owned for its NOTIF, and restaging slab 0 is impossible. -/
theorem wit_partial_two_slabs :
    (run .faithful (St.init false)
        (pre ++ [.result 0 1000 true, .finish 1 true, .stage 1, .park 2, .publish 2])).map
        (fun s => (s.loc 0, s.loc 1, s.att 2)) =
      some (.ring 1 2 0, .ring 2 1 0, ⟨.linked, 1, true, false, none⟩) ∧
    (run .faithful (St.init false) (pre ++ [.result 0 1000 true, .finish 1 true, .stage 0])).isSome =
      false := by
  decide

/-- Witness 5 (stalled-peer retirement, `H1`): with `r+4304` set and the node's `p+24 = 1`, the
    kernel's `-ECANCELED` becomes the retry code `-1000`; the slab still waits for its NOTIF. Without
    the `p+24` flag the same `-125` is reported as is (the `iff` of `zc_retry_iff`). -/
theorem wit_stalled_peer_retry :
    (run .faithful (St.init false) (pre ++ [.retire, .cancelWrite 0, .result 0 (-125) true])).map obs =
      some (.ring 1 2 1, .acq true false true, ⟨.done (-1000), 0, true, true, some (-125)⟩, []) ∧
    (run .faithful (St.init false)
        (pre ++ [.retire, .cancelWrite 0, .result 0 (-125) true, .notif 0 0 true])).map obs =
      some (.pool, .acq true false false, ⟨.done (-1000), 0, true, true, some (-125)⟩, [1]) ∧
    (run .faithful (St.init false) (pre ++ [.retire, .result 0 (-125) true])).map obs =
      some (.ring 1 2 0, .acq true false true, ⟨.done (-125), 0, true, true, some (-125)⟩, []) := by
  exact ⟨by decide, by decide, by decide⟩

/-- The retried attempt of witness 5 provably sent no byte (`retry_sound` on a concrete state). -/
theorem wit_stalled_peer_retry_sends_nothing :
    ∃ s, Reachable .faithful s ∧ (s.att 1).w = .done (-1000) ∧ sentBytes (s.att 1) = 0 := by
  obtain ⟨s, hr, hobs⟩ := run_obs (m := .faithful) false
    (pre ++ [.retire, .cancelWrite 0, .result 0 (-125) true]) (fun s => (s.att 1).w)
    (a := .done (-1000)) (by decide)
  exact ⟨s, hr, hobs, (retry_sound hr hobs (Or.inl rfl)).1⟩

/-- Witness 6 (quarantine under a stalled NOTIF): disposing the ring while the kernel still owes
    the NOTIF quarantines the slab instead of unmapping it (`rt_acr_zc_abandon`), and the stalled
    NOTIF is still live there. The test-only hidden NOTIF (selector 57, `r+4320 = 2`) ends the same. -/
theorem wit_quarantine_stalled_notif :
    (run .faithful (St.init false) (pre ++ [.result 0 65504 true, .retire, .dispose])).map obs =
      some (.quarantine, .acq true false true, ⟨.done 65504, 0, true, true, some 65504⟩, []) ∧
    (run .faithful (St.init true)
        (pre ++ [.result 0 65504 true, .retire, .notif 0 0 true, .dispose])).map obs =
      some (.quarantine, .acq true false false, ⟨.done 65504, 0, true, true, some 65504⟩, []) := by
  decide

/-- Witness 7 (NOTIF isolation): a NOTIF carrying `IORING_NOTIF_USAGE_ZC_COPIED` (bit 31) releases
    the slab but leaves the waiter's result at the byte count of the result CQE. -/
theorem wit_notif_copied_isolated :
    (run .faithful (St.init false) (pre ++ [.result 0 100 true, .notif 0 2147483648 true])).map obs =
      some (.pool, .acq true false false, ⟨.done 100, 0, true, true, some 100⟩, [1]) := by
  decide

/-- Witness 8 (unconsumed SQE discard, `rt_acr_p3_discard_sq`): retirement drops the raw SQE through
    `rt_acr_zc_cqe(-125, 0)`, releasing the slab once, and the sweep then hands the unacquired
    attempt `-1000` (safe retry: the kernel never saw it). -/
theorem wit_discard_then_retry :
    (run .faithful (St.init false)
        [.stage 0, .park 1, .publish 1, .retire, .discardSq 0 true, .sweep 1]).map obs =
      some (.pool, .none, ⟨.done (-1000), 0, true, false, none⟩, [1]) := by
  decide

/-- Mutation trace shared by both counterexamples: a published, acquired attempt whose `F_MORE`
    result has arrived while its NOTIF is still owed. -/
def mutTrace : List Act := pre ++ [.result 0 65504 true]

private theorem mut_breaks {m : Mut}
    (h : (run m (St.init false) mutTrace).map (fun s => (s.loc 0, s.kern 0)) = some (.pool, .acq true false true)) :
    exists s, Reachable m s /\ Not (ZeroUafInv s) := by
  refine (run_obs false mutTrace (fun s => (s.loc 0, s.kern 0)) h).elim fun s hs => .intro s (And.intro hs.1 ?_)
  intro hz; simp only [Prod.mk.injEq] at hs
  have := hz 0 (by rw [hs.2.2]; rfl)
  rw [hs.2.1] at this
  exact this.elim (fun he => he.elim fun _ h => h.elim fun _ h => h.elim fun _ h => nomatch h) nofun

/-- Negative counterexample 1 (`freeOnMore`): freeing the slab on an `F_MORE` result returns it to the
    send pool while the kernel still owes the NOTIF, so a reachable state violates `ZeroUafInv`. -/
theorem freeOnMore_breaks_zero_uaf : ∃ s, Reachable .freeOnMore s ∧ ¬ ZeroUafInv s := by
  exact mut_breaks (by decide)

/-- Negative counterexample 2 (`noNotifBit`): testing only bit 0 (`refs & 1`) instead of
    `refs & 3` releases the slab with `refs = 2`, again reaching a `ZeroUafInv` violation. -/
theorem noNotifBit_breaks_zero_uaf : ∃ s, Reachable .noNotifBit s ∧ ¬ ZeroUafInv s := by
  exact mut_breaks (by decide)

/-- The faithful handler on the very same trace keeps the slab ring-owned (control for the two
    counterexamples above). -/
theorem faithful_keeps_slab_on_more :
    (run .faithful (St.init false) mutTrace).map (fun s => (s.loc 0, s.kern 0)) =
      some (.ring 1 2 0, .acq true false true) := by
  decide
end SendZcLifecycle

/-! ============================================================================
    Section 3: UDP RECVMSG multishot, `msghdr`, bounds and `MADV_DONTNEED` (`UdpMultishot`)
    ============================================================================ -/

namespace UdpMultishot


/-! ### `io_uring_recvmsg_out` validation (`rt_acr_udp_stash`) and slot bounds -/

/-- Fixed header `sizeof(io_uring_recvmsg_out) + 28` reserved name bytes. -/
def HDR : Nat := 44
/-- Bytes per provided buffer and per FIFO slot. -/
def SLOT : Nat := 69632
/-- FIFO slots per record. -/
def NSLOT : Nat := 64
/-- Record mapping: one 4 KiB header page plus 64 slots (`rt_acr_udp_new`). -/
def MAP : Nat := 4460544

/-- The record mapping is one header page plus 64 slots. -/
theorem map_eq : MAP = 4096 + NSLOT * SLOT := by decide

/-- The validated `io_uring_recvmsg_out` words plus the sockaddr family at `src+16`. -/
structure RecvOut where
  namelen : Nat
  controllen : Nat
  payload : Nat
  flags : Nat
  family : Nat
  deriving DecidableEq, Repr

/-- `rt_acr_udp_stash`'s acceptance test: `44 <= res <= 69632`, an IPv4 (`16`, `AF_INET`) or IPv6
    (`28`, `AF_INET6`) name, no control data, neither `MSG_TRUNC` nor `MSG_CTRUNC` (`flags & 40`),
    and a payload that fits after the 44-byte header. -/
def stashOk (res : Int) (o : RecvOut) : Bool :=
  decide (44 ≤ res) && decide (res ≤ 69632) &&
  ((o.namelen == 16 && o.family == 2) || (o.namelen == 28 && o.family == 10)) &&
  o.controllen == 0 && o.flags &&& 40 == 0 && decide ((o.payload : Int) ≤ res - 44)

/-- `(and tail 63)` is `tail % 64`. -/
theorem slot_mask (tail : Nat) : tail &&& 63 = tail % 64 := by
  have := Nat.and_two_pow_sub_one_eq_mod tail 6
  exact this

/-- An accepted datagram copied to slot `tail & 63` stays inside that slot and inside the 64-slot
    data area: `off + 44 + payload <= (slot + 1) * 69632 <= 64 * 69632`. -/
theorem stash_in_slot {res : Int} {o : RecvOut} (h : stashOk res o = true) (tail : Nat) :
    (tail &&& 63) * SLOT + (HDR + o.payload) ≤ ((tail &&& 63) + 1) * SLOT ∧
    ((tail &&& 63) + 1) * SLOT ≤ NSLOT * SLOT ∧ HDR + o.payload ≤ SLOT := by
  simp only [stashOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, _⟩, _⟩, _⟩, h6⟩ := h
  rw [slot_mask]
  have h64 := Nat.mod_lt tail (show 0 < 64 by decide)
  unfold SLOT HDR NSLOT
  omega

/-! ### 64-slot demand-paged FIFO and `MADV_DONTNEED` reclaim (`rt_acr_udp_reclaim`) -/

/-- Record FIFO: `a+40` head, `a+48` tail, `a+88` high-water byte count, per-slot lengths. -/
structure Fifo where
  head : Nat
  tail : Nat
  hw : Nat
  len : Nat → Nat

/-- A fresh record FIFO. -/
def Fifo.empty : Fifo := ⟨0, 0, 0, fun _ => 0⟩

/-- Copy one accepted datagram of `bytes = 44 + payload` bytes into slot `tail & 63`; a full FIFO
    (`tail - head >= 64`) drops it (`rt_acr_udp_stash` returns 0). -/
def stash (f : Fifo) (bytes : Nat) : Fifo :=
  if NSLOT ≤ f.tail - f.head then f
  else { f with tail := f.tail + 1, len := upd f.len (f.tail % 64) bytes,
                hw := max f.hw ((f.tail % 64) * SLOT + bytes) }

/-- `(and (+ x (- pg 1)) (- 0 pg))` for a power-of-two page size `pg`. -/
def roundUp (x pg : Nat) : Nat := (x + pg - 1) / pg * pg

/-- `rt_acr_udp_pop`: copy up to `cnt` whole entries, and only when the FIFO drained run
    `rt_acr_udp_reclaim` on `[roundUp(a + 4096, pg), a + 4096 + hw)` (`ok`: madvise succeeded).
    Returns the new FIFO, the number of entries copied out and the `MADV_DONTNEED` range. -/
def pop (a pg : Nat) (f : Fifo) (cnt : Nat) (ok : Bool) : Fifo × Nat × Option (Nat × Nat) :=
  let i := min cnt (f.tail - f.head)
  if 0 < i ∧ f.head + i = f.tail then
    let lo := roundUp (a + 4096) pg
    let hi := a + 4096 + f.hw
    ({ f with head := 0, tail := 0, hw := if hi ≤ lo ∨ ok then 0 else f.hw }, i,
      if hi ≤ lo then none else some (lo, hi))
  else ({ f with head := f.head + i }, i, none)

/-- FIFO invariant: at most 64 live entries, the high-water mark within the 64 slots, and every
    live entry inside its own slot below the high-water mark. -/
structure FifoInv (f : Fifo) : Prop where
  order : f.head ≤ f.tail
  cap : f.tail - f.head ≤ NSLOT
  hwBound : f.hw ≤ NSLOT * SLOT
  live : ∀ i, f.head ≤ i → i < f.tail →
    (i % 64) * SLOT + f.len (i % 64) ≤ f.hw ∧ f.len (i % 64) ≤ SLOT

/-- The FIFO invariant holds for a fresh record. -/
theorem empty_inv : FifoInv Fifo.empty := by
  refine ⟨Nat.le_refl _, by decide, by decide, ?_⟩
  intro i h1 h2; simp [Fifo.empty] at h2

/-- A stash never overwrites a live unread entry: its slot differs from every live slot. -/
theorem stash_no_overwrite {f : Fifo} (hi : FifoInv f) (hroom : f.tail - f.head < NSLOT) :
    ∀ i, f.head ≤ i → i < f.tail → i % 64 ≠ f.tail % 64 := by
  intro i h1 h2 he
  unfold NSLOT at hroom
  have := hi.order
  omega

/-- A stash of at most one slot preserves the FIFO invariant. -/
theorem stash_inv {f : Fifo} (hi : FifoInv f) {bytes : Nat} (hb : bytes ≤ SLOT) :
    FifoInv (stash f bytes) := by
  unfold stash
  split
  . exact hi
  . rename_i hroom
    have hno := stash_no_overwrite hi (by omega)
    have h64 := Nat.mod_lt f.tail (show 0 < 64 by decide)
    have ho := hi.order; have hw := hi.hwBound; unfold NSLOT SLOT at *
    refine FifoInv.mk (by simp only; omega) (by simp only [NSLOT]; omega) (by simp only [NSLOT, SLOT]; omega)
      fun i h1 h2 => ?_
    simp only at h1 h2 |-
    by_cases hit : i = f.tail
    . subst hit; simp only [upd, ite_true, SLOT]; exact And.intro (by omega) hb
    . have hlt : i < f.tail := by omega
      simp only [upd, hno i h1 hlt, ite_false]
      exact And.intro (by have := (hi.live i h1 hlt).1; omega) (hi.live i h1 hlt).2

/-- A pop preserves the FIFO invariant. -/
theorem pop_inv (a pg : Nat) {f : Fifo} (hi : FifoInv f) (cnt : Nat) (ok : Bool) :
    FifoInv (pop a pg f cnt ok).1 := by
  unfold pop
  by_cases hc : 0 < min cnt (f.tail - f.head) ∧ f.head + min cnt (f.tail - f.head) = f.tail
  · simp only [hc, and_self, ite_true]
    refine ⟨Nat.le_refl _, by simp only; unfold NSLOT; omega, ?_, ?_⟩
    · by_cases hle : a + 4096 + f.hw ≤ roundUp (a + 4096) pg ∨ ok = true
      · simp only [hle, ite_true]; unfold NSLOT SLOT; omega
      · simp only [hle, ite_false]; exact hi.hwBound
    · intro i h1 h2; simp only at h2; omega
  · simp only [hc, ite_false]
    refine ⟨?_, ?_, hi.hwBound, ?_⟩
    · simp only; have := hi.order; omega
    · simp only; have := hi.cap; omega
    · intro i h1 h2; simp only at h1
      exact hi.live i (by omega) h2

/-- FIFO reachability from the empty record through stashes of accepted datagrams and pops. -/
inductive FifoReach (a pg : Nat) : Fifo → Prop where
  | init : FifoReach a pg Fifo.empty
  | stash {f : Fifo} {bytes : Nat} : FifoReach a pg f → HDR ≤ bytes → bytes ≤ SLOT →
      FifoReach a pg (stash f bytes)
  | pop {f : Fifo} (cnt : Nat) (ok : Bool) : FifoReach a pg f → FifoReach a pg (pop a pg f cnt ok).1

/-- The FIFO invariant holds in every reachable FIFO. -/
theorem fifo_reachable_inv {a pg : Nat} {f : Fifo} (h : FifoReach a pg f) : FifoInv f := by
  induction h with
  | init => exact empty_inv
  | stash _ _ hb ih => exact stash_inv ih hb
  | pop cnt ok _ ih => exact pop_inv a pg ih cnt ok

/-- High-water mark bound: `a+88 <= 64 * 69632` in every reachable record. -/
theorem hw_bounded {a pg : Nat} {f : Fifo} (h : FifoReach a pg f) : f.hw ≤ NSLOT * SLOT :=
  (fifo_reachable_inv h).hwBound

/-- `MADV_DONTNEED` runs only after the pop copied out every live entry (`head == tail` after the
    loop), so no live unread datagram slot is ever zapped. -/
theorem reclaim_only_when_drained {a pg cnt : Nat} {ok : Bool} {f : Fifo} {lo hi : Nat}
    (hz : (pop a pg f cnt ok).2.2 = some (lo, hi)) :
    (pop a pg f cnt ok).2.1 = f.tail - f.head ∧ 0 < f.tail - f.head ∧
      (pop a pg f cnt ok).1.head = (pop a pg f cnt ok).1.tail := by
  unfold pop at hz ⊢
  by_cases hc : 0 < min cnt (f.tail - f.head) ∧ f.head + min cnt (f.tail - f.head) = f.tail
  · simp only [hc, and_self, ite_true] at hz ⊢
    exact ⟨by omega, by omega, trivial⟩
  · simp only [hc, ite_false] at hz
    cases hz

/-- Rounding up never decreases. -/
theorem roundUp_ge (x pg : Nat) (hpg : 0 < pg) : x ≤ roundUp x pg := by
  unfold roundUp
  have h1 := Nat.div_add_mod (x + pg - 1) pg
  have h2 := Nat.mod_lt (x + pg - 1) hpg
  rw [Nat.mul_comm] at h1
  omega

/-- Rounding up is monotone. -/
theorem roundUp_mono {x y pg : Nat} (hxy : x ≤ y) : roundUp x pg ≤ roundUp y pg :=
  Nat.mul_le_mul_right _ (Nat.div_le_div_right (by omega))

/-- Rounding up commutes with adding a page multiple. -/
theorem roundUp_add_mul (k m pg : Nat) (hpg : 0 < pg) :
    roundUp (k * pg + m) pg = k * pg + roundUp m pg := by
  unfold roundUp
  have : k * pg + m + pg - 1 = (m + pg - 1) + pg * k := by rw [Nat.mul_comm]; omega
  rw [this, Nat.add_mul_div_left _ _ hpg, Nat.add_mul, Nat.mul_comm k pg, Nat.add_comm]

/-- Reclaim range safety: for a page-aligned record base `a` (an `mmap` result), the zapped range
    `[lo, hi)` starts at or after `a + 4096` (the record header page `[a, a + 4096)` is never
    touched), ends at or before `a + 4460544`, and even Linux's page-rounded end stays inside the
    page-rounded mapping `[a, a + roundUp(4460544, pg))`. -/
theorem reclaim_range_safe {a pg cnt k : Nat} {ok : Bool} {f : Fifo} {lo hi : Nat}
    (hpg : 0 < pg) (ha : a = k * pg) (hf : FifoReach a pg f)
    (hz : (pop a pg f cnt ok).2.2 = some (lo, hi)) :
    a + 4096 ≤ lo ∧ lo < hi ∧ hi ≤ a + MAP ∧ roundUp hi pg ≤ a + roundUp MAP pg := by
  have hw := hw_bounded hf
  unfold pop at hz
  by_cases hc : 0 < min cnt (f.tail - f.head) ∧ f.head + min cnt (f.tail - f.head) = f.tail
  · simp only [hc, and_self, ite_true] at hz
    by_cases hle : a + 4096 + f.hw ≤ roundUp (a + 4096) pg
    · simp only [hle, ite_true] at hz; cases hz
    · simp only [hle, ite_false, Option.some.injEq, Prod.mk.injEq] at hz
      obtain ⟨h1, h2⟩ := hz
      subst h1; subst h2
      have hge := roundUp_ge (a + 4096) pg hpg
      have hmap : a + 4096 + f.hw ≤ a + MAP := by rw [map_eq]; omega
      refine ⟨hge, by omega, hmap, ?_⟩
      have := roundUp_mono (pg := pg) hmap
      rw [ha, roundUp_add_mul k MAP pg hpg] at this
      rw [ha]; exact this
  · simp only [hc, ite_false] at hz
    cases hz

/-! ### `msghdr` pinning (`a+32` staged bit) -/

/-- Mapping state of the record's separate 4 KiB `msghdr` page (`a+64`). -/
inductive Mem where
  | mapped
  | unmapped
  | leaked
  deriving DecidableEq, Repr

/-- Kernel view of the RECVMSG multishot SQE (ghost): none, an unconsumed SQE, or an armed request
    that may still read the `msghdr` until it posts its terminal (`!F_MORE`) CQE. -/
inductive KMsg where
  | none
  | raw
  | armed
  deriving DecidableEq, Repr

/-- UDP record flags (`a+24` token, `a+32` bits staged/cancelling/closed), ghost kernel view of the
    RECVMSG SQE, `msghdr` page state and the ring `r+4304` retirement flag. -/
structure Rec where
  token : Bool
  staged : Bool
  cancelling : Bool
  closed : Bool
  kq : KMsg
  msg : Mem
  retiring : Bool
  deriving DecidableEq, Repr

/-- A fresh record from `rt_acr_udp_new` with its `msghdr` mapped. -/
def Rec.init : Rec := ⟨false, false, false, false, .none, .mapped, false⟩

/-- `rt_acr_udp_release_msg`: only an unstaged record unmaps its `msghdr`; a staged one keeps it
    (the caller drops the pointer, so the page stays reserved: quarantine). -/
def releaseMsg (r : Rec) : Mem := if r.staged then (if r.msg = .unmapped then .unmapped else .leaked) else .unmapped

/-- Record transitions under the shard lock. -/
inductive RecStep : Rec → Rec → Prop where
  /-- `rt_acr_udp_arm`: a logical arm (token queued, no SQE yet). -/
  | arm (r : Rec) (h : r.token = false) (hm : r.msg = .mapped) : RecStep r { r with token := true }
  /-- `rt_acr_udp_stage` + `rt_acr_udp_sqe`: publish the SQE pointing at the `msghdr`. -/
  | stage (r : Rec) (h : r.token = true) (hs : r.staged = false) (hm : r.msg = .mapped) (hr : r.retiring = false) :
      RecStep r { r with staged := true, kq := .raw }
  /-- Kernel consumes the SQE. -/
  | acquire (r : Rec) (h : r.kq = .raw) : RecStep r { r with kq := .armed }
  /-- A datagram CQE with `F_MORE`: the request stays armed. -/
  | more (r : Rec) (h : r.kq = .armed) : RecStep r r
  /-- Terminal CQE (`rt_acr_udp_cqe`, `!F_MORE`): the kernel's last access is over; clear the token
      and staged bits and drop a closed record unless retiring. -/
  | terminal (r : Rec) (h : r.kq = .armed) :
      RecStep r (let r1 := { r with kq := .none, token := false, staged := false, cancelling := false }
                 if r.closed = true ∧ r.retiring = false then { r1 with msg := releaseMsg r1 } else r1)
  /-- `rt_acr_p3_discard_sq` (op 10): an unconsumed SQE is dropped; `a+32 &= 12`, `a+24 = 0`. -/
  | discardSq (r : Rec) (h : r.kq = .raw) :
      RecStep r { r with kq := .none, token := false, staged := false, cancelling := false }
  /-- `rt_acr_udp_cancel`: a staged arm requests ASYNC_CANCEL and stays pinned; a logical arm is
      invalidated in place. -/
  | cancel (r : Rec) (h : r.token = true) (hc : r.cancelling = false) :
      RecStep r (if r.staged then { r with cancelling := true } else { r with token := false })
  /-- `rt_acr_udp_forget` (close): mark closed, cancel, and drop the record if it has no token. -/
  | forget (r : Rec) :
      RecStep r (let r1 := { r with closed := true }
                 let r2 := if r1.token = true ∧ r1.cancelling = false then
                   (if r1.staged then { r1 with cancelling := true } else { r1 with token := false }) else r1
                 if r2.token = false then { r2 with msg := releaseMsg r2 } else r2)
  /-- `rt_acr_upb_retire_locked` sets `r+4304`. -/
  | retire (r : Rec) : RecStep r { r with retiring := true }
  /-- `rt_acr_udp_spill_all` / `rt_acr_udp_ring_dispose`: release (or quarantine) the `msghdr`. -/
  | teardown (r : Rec) (h : r.retiring = true) : RecStep r { r with msg := releaseMsg r }

/-- Records reachable from `Rec.init`. -/
inductive RecReach : Rec → Prop where
  | init : RecReach Rec.init
  | step {r r' : Rec} : RecReach r → RecStep r r' → RecReach r'

/-- Pinning invariant: the kernel holds the `msghdr` only while it is staged, staged implies a
    live token, and a staged `msghdr` is never unmapped. -/
structure RecInv (r : Rec) : Prop where
  kq_staged : r.kq ≠ .none → r.staged = true
  staged_token : r.staged = true → r.token = true
  staged_mapped : r.staged = true → r.msg ≠ .unmapped

/-- The terminal, discard and drop paths keep the invariant once the staged bit is clear. -/
theorem inv_unstaged {r : Rec} (hk : r.kq = .none) (hs : r.staged = false) : RecInv r :=
  ⟨fun h => absurd hk h, fun h => (by rw [hs] at h; cases h), fun h => (by rw [hs] at h; cases h)⟩

/-- Releasing the `msghdr` of a record whose token is gone preserves the invariant. -/
theorem inv_release {r : Rec} (hi : RecInv r) :
    RecInv (if r.token = false then { r with msg := releaseMsg r } else r) := by
  split
  . rename_i htk
    exact RecInv.mk hi.kq_staged (fun hs => nomatch htk.symm.trans (hi.staged_token hs))
      fun hs => nomatch htk.symm.trans (hi.staged_token hs)
  . exact hi

/-- `rt_acr_udp_cancel` on a live token: pin (staged) or invalidate (logical arm). -/
theorem inv_cancel_arm {r : Rec} (hi : RecInv r) (ht : r.token = true) :
    RecInv (if r.staged = true then { r with cancelling := true } else { r with token := false }) := by
  split
  · exact ⟨hi.kq_staged, fun _ => ht, hi.staged_mapped⟩
  · rename_i hs
    have hs' : r.staged = false := by simpa using hs
    exact RecInv.mk (fun hk => nomatch hs'.symm.trans (hi.kq_staged hk)) (fun h => nomatch hs'.symm.trans h)
      fun h => nomatch hs'.symm.trans h

/-- The close-time cancel step of `rt_acr_udp_forget`. -/
theorem inv_forget_mid {r : Rec} (hi : RecInv r) :
    RecInv (if r.token = true ∧ r.cancelling = false then
      (if r.staged = true then { r with cancelling := true } else { r with token := false }) else r) := by
  split
  · rename_i hc; exact inv_cancel_arm hi hc.1
  · exact hi

/-- Every `RecStep` preserves the pinning invariant. -/
theorem rec_step_inv {r r' : Rec} (hi : RecInv r) (h : RecStep r r') : RecInv r' := by
  cases h with
  | arm _ _ => exact RecInv.mk hi.kq_staged (fun _ => rfl) hi.staged_mapped
  | stage ht _ hm _ => exact RecInv.mk (fun _ => rfl) (fun _ => ht) fun _ => by simp [hm]
  | acquire hk =>
    exact RecInv.mk (fun _ => hi.kq_staged (by rw [hk]; decide)) hi.staged_token hi.staged_mapped
  | more => exact hi
  | terminal _ => simp only; split <;> exact inv_unstaged rfl rfl
  | discardSq _ => exact inv_unstaged rfl rfl
  | cancel ht _ => exact inv_cancel_arm hi ht
  | forget =>
    exact inv_release (inv_forget_mid (r := { r with closed := true })
      (RecInv.mk hi.kq_staged hi.staged_token hi.staged_mapped))
  | retire => exact RecInv.mk hi.kq_staged hi.staged_token hi.staged_mapped
  | teardown _ =>
    refine RecInv.mk hi.kq_staged hi.staged_token fun hs => ?_
    have hs' : r.staged = true := hs
    simp [releaseMsg, hs', hi.staged_mapped hs']

/-- The pinning invariant holds in every reachable record. -/
theorem rec_reachable_inv {r : Rec} (h : RecReach r) : RecInv r := by
  induction h with
  | init => exact ⟨fun h => absurd rfl h, (fun h => by cases h), (fun h => by cases h)⟩
  | step _ hs ih => exact rec_step_inv ih hs

/-- `msghdr` zero UAF: while the kernel may read it (unconsumed or armed RECVMSG multishot SQE,
    up to its terminal CQE), the `msghdr` page is never unmapped. -/
theorem msghdr_never_unmapped_while_armed {r : Rec} (h : RecReach r) (hk : r.kq ≠ .none) :
    r.msg ≠ .unmapped :=
  (rec_reachable_inv h).staged_mapped ((rec_reachable_inv h).kq_staged hk)

/-! ### bgid-2 provided-buffer recycling on every path (`rt_acr_udp_cqe`) -/

/-- What the CQE handler did with the datagram: no record (`rt_acr_udp_cqe_record` found none),
    a detached closed record, copied straight to a parked batch, queued in the FIFO, or rejected by
    `rt_acr_udp_stash` (failed bounds check, truncation, or a full FIFO). -/
inductive Path where
  | unmatched
  | detached
  | delivered
  | queued
  | rejected
  deriving DecidableEq, Repr

/-- Record facts the UDP CQE handler consults. -/
structure View where
  present : Bool
  closed : Bool
  waiterRoom : Bool
  fifoFull : Bool
  deriving DecidableEq, Repr

/-- Datagram routing in `rt_acr_udp_cqe` and `rt_acr_udp_stash`. -/
def path (v : View) (res : Int) (o : RecvOut) : Path :=
  if v.present = false then .unmatched
  else if v.closed = true then .detached
  else if stashOk res o = false then .rejected
  else if v.waiterRoom = true then .delivered
  else if v.fifoFull = true then .rejected
  else .queued

/-- `rt_acr_udp_cqe`: for `F_BUFFER` (`flags & 1`), `bid = flags >> 16 < 256` and `res != -ENOBUFS`,
    route the datagram and then recycle `bid` unconditionally (`rt_acr_udp_recycle`). Returns the
    recycled buffer and the path taken. -/
def udpCqe (v : View) (flags : Nat) (res : Int) (o : RecvOut) : Option Nat × Option Path :=
  if flags &&& 1 ≠ 0 ∧ flags >>> 16 < 256 ∧ res ≠ -105 then
    (some (flags >>> 16), some (path v res o))
  else (none, none)

/-- Every `F_BUFFER` completion returns its buffer on every path (delivered, queued, closed,
    unmatched, truncated, failed validation or overflow), so the 256-entry group never leaks. -/
theorem udp_recycle_every_path (v : View) {flags : Nat} {res : Int} (o : RecvOut)
    (hb : flags &&& 1 ≠ 0) (hbid : flags >>> 16 < 256) (hres : res ≠ -105) :
    (udpCqe v flags res o).1 = some (flags >>> 16) := by
  unfold udpCqe
  rw [ite_eq_left ⟨hb, hbid, hres⟩]

/-- Kernel-side buffer ownership: `inRing` buffers are available to the kernel, `cq` lists the
    buffers of posted `F_BUFFER` completions not yet harvested. -/
structure Bufs where
  inRing : Nat → Bool
  cq : List (Nat × View × Int × RecvOut)

/-- Kernel posts and runtime harvests of provided buffers. -/
inductive BufStep : Bufs → Bufs → Prop where
  /-- The kernel selects a ring buffer for a datagram and posts an `F_BUFFER` CQE carrying it. -/
  | post (b : Bufs) (bid : Nat) (v : View) (res : Int) (o : RecvOut) (hbid : bid < 256)
      (hin : b.inRing bid = true) (hres : res ≠ -105) :
      BufStep b { b with inRing := upd b.inRing bid false, cq := b.cq ++ [(bid, v, res, o)] }
  /-- Harvest the oldest CQE through `rt_acr_udp_cqe` and return the buffer it names. -/
  | harvest (b : Bufs) (bid : Nat) (v : View) (res : Int) (o : RecvOut) rest
      (hcq : b.cq = (bid, v, res, o) :: rest) (rb : Nat)
      (hrec : (udpCqe v (1 + bid * 65536) res o).1 = some rb) :
      BufStep b { b with inRing := upd b.inRing rb true, cq := rest }

/-- Buffer states reachable from a full ring. -/
inductive BufReach : Bufs → Prop where
  | init : BufReach ⟨fun _ => true, []⟩
  | step {b b' : Bufs} : BufReach b → BufStep b b' → BufReach b'

/-- Exclusive ownership of every buffer id below 256 between the ring and the CQ, and every CQ
    entry is a valid, distinct buffer. -/
structure BufInv (b : Bufs) : Prop where
  part : ∀ bid, bid < 256 → (b.inRing bid = true ↔ bid ∉ b.cq.map Prod.fst)
  valid : ∀ e, e ∈ b.cq → e.1 < 256 ∧ e.2.2.1 ≠ -105
  nodup : (b.cq.map Prod.fst).Nodup

/-- The CQE flags word of buffer `bid` has `F_BUFFER` set and decodes back to `bid`. -/
theorem flags_bid (bid : Nat) :
    (1 + bid * 65536) &&& 1 ≠ 0 ∧ (1 + bid * 65536) >>> 16 = bid := by
  constructor
  · rw [show (1 : Nat) = 2 ^ 1 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    omega
  · rw [Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ 16 = 65536 by decide]
    omega

/-- Every buffer step preserves exclusive ownership. -/
theorem buf_step_inv {b b' : Bufs} (hi : BufInv b) (h : BufStep b b') : BufInv b' := by
  cases h with
  | post bid v res o hbid hin hres =>
    have hnot := (hi.part bid hbid).mp hin
    refine BufInv.mk (fun x hx => ?_) (fun e he => ?_) ?_
    . by_cases hxb : x = bid
      . subst hxb; simp [upd, hnot]
      . simp [upd, hxb, hi.part x hx]
    . simp only [List.mem_append, List.mem_singleton] at he
      exact he.elim (hi.valid e) fun he => by subst he; exact And.intro hbid hres
    . simp only [List.map_append, List.map_cons, List.map_nil]
      exact List.nodup_append.mpr (And.intro hi.nodup (And.intro (List.nodup_cons.mpr (And.intro (by simp)
        List.nodup_nil)) fun x hx y hy he => by simp at hy; subst hy; subst he; exact hnot hx))
  | harvest bid v res o rest hcq rb hrec =>
    have hv := hi.valid (bid, v, res, o) (by rw [hcq]; exact List.mem_cons_self)
    have hf := flags_bid bid
    have hrb : rb = bid := by
      rw [udp_recycle_every_path v o hf.1 (by rw [hf.2]; exact hv.1) hv.2, hf.2] at hrec
      cases hrec; rfl
    subst hrb
    have hnd := hi.nodup
    rw [hcq] at hnd
    simp only [List.map_cons, List.nodup_cons] at hnd
    refine BufInv.mk (fun x hx => ?_) (fun e he => hi.valid e (by rw [hcq]; exact List.mem_cons_of_mem _ he)) hnd.2
    by_cases hxb : x = rb
    . subst hxb; simp [upd, hnd.1]
    . simp only [upd, hxb, ite_false]; rw [hi.part x hx, hcq]; simp [hxb]

/-- Exclusive ownership holds in every reachable buffer state. -/
theorem buf_reachable_inv {b : Bufs} (h : BufReach b) : BufInv b := by
  induction h with
  | init => exact ⟨fun _ _ => (by simp), fun _ h => (by simp at h), List.nodup_nil⟩
  | step _ hs ih => exact buf_step_inv ih hs

/-- Zero provided-buffer exhaustion: once every posted CQE is harvested, all 256 buffers are back
    in the bgid-2 ring, whatever path each datagram took. -/
theorem no_pbuf_leak {b : Bufs} (h : BufReach b) (hcq : b.cq = []) :
    ∀ bid, bid < 256 → b.inRing bid = true := by
  intro bid hb
  rw [(buf_reachable_inv h).part bid hb, hcq]
  simp


/-! ### Concrete FIFO fill-and-drain witnesses -/

/-- Stash `n` full-slot datagrams (`44 + payload = 69632` bytes each). -/
def fill : Nat → Fifo → Fifo
  | 0, f => f
  | n + 1, f => fill n (stash f SLOT)

/-- `fill` stays inside the reachable FIFO states. -/
theorem fill_reach {a pg : Nat} : ∀ (n : Nat) {f : Fifo}, FifoReach a pg f → FifoReach a pg (fill n f) := by
  intro n
  induction n with
  | zero => intro f h; exact h
  | succ n ih =>
    intro f h
    exact ih (FifoReach.stash h (by decide) (Nat.le_refl _))

/-- Head, tail and high-water mark. -/
def fobs (f : Fifo) : Nat × Nat × Nat := (f.head, f.tail, f.hw)

/-- Witness: 64 full datagrams fill every slot up to `hw = 64 * 69632`; a 65th is dropped. A pop of
    10 leaves 54 live entries and runs no `MADV_DONTNEED`; the pop that drains the rest zaps exactly
    `[a + 4096, a + 4460544)` on 4 KiB pages and resets the FIFO. -/
theorem wit_fifo_fill_drain :
    fobs (fill 64 Fifo.empty) = (0, 64, 4456448) ∧
    fobs (fill 65 Fifo.empty) = (0, 64, 4456448) ∧
    (let p := pop 0 4096 (fill 64 Fifo.empty) 10 true; (fobs p.1, p.2.1, p.2.2)) =
      ((10, 64, 4456448), 10, none) ∧
    (let p := pop 0 4096 (pop 0 4096 (fill 64 Fifo.empty) 10 true).1 54 true; (fobs p.1, p.2.1, p.2.2)) =
      ((0, 0, 0), 54, some (4096, 4460544)) := by
  decide +kernel

/-- Witness (64 KiB pages): the zap starts at the rounded-up `a + 65536`, never inside the header
    page; a failed `madvise` keeps `hw`, and a short burst that fits in the header page skips it. -/
theorem wit_large_page_reclaim :
    (let p := pop 0 65536 (fill 64 Fifo.empty) 64 false; (fobs p.1, p.2.1, p.2.2)) =
      ((0, 0, 4456448), 64, some (65536, 4460544)) ∧
    (let p := pop 0 65536 (stash Fifo.empty 44) 64 true; (fobs p.1, p.2.1, p.2.2)) =
      ((0, 0, 0), 1, none) := by
  decide +kernel

/-- Negative witness: after the partial pop of 10, live entry 10 occupies bytes that lie inside the
    range `[roundUp(a + 4096), a + 4096 + hw)`, so a mutated reclaim that ignored the `head == tail`
    test would zap an unread datagram. -/
theorem wit_partial_pop_live_in_zap_range :
    (let f := (pop 0 4096 (fill 64 Fifo.empty) 10 true).1
     f.head < f.tail ∧ roundUp 4096 4096 ≤ 4096 + (f.head % 64) * SLOT ∧
       4096 + (f.head % 64) * SLOT + f.len (f.head % 64) ≤ 4096 + f.hw ∧ 0 < f.len (f.head % 64)) := by
  decide +kernel

/-- The fill-and-drain trace is reachable, so `reclaim_range_safe` applies to it. -/
theorem wit_fifo_trace_reachable :
    FifoReach 0 4096 (pop 0 4096 (pop 0 4096 (fill 64 Fifo.empty) 10 true).1 54 true).1 :=
  FifoReach.pop 54 true (FifoReach.pop 10 true (fill_reach 64 FifoReach.init))

/-- Witness (`io_uring_recvmsg_out` bounds): an IPv4 datagram with 100 payload bytes is accepted;
    a truncated one (`MSG_TRUNC`), one with control data, an `AF_UNIX`-sized name, a payload longer
    than `res - 44`, and `res > 69632` are all rejected. -/
theorem wit_stash_bounds :
    stashOk 144 ⟨16, 0, 100, 0, 2⟩ = true ∧ stashOk 144 ⟨16, 0, 100, 32, 2⟩ = false ∧
    stashOk 144 ⟨16, 8, 100, 0, 2⟩ = false ∧ stashOk 144 ⟨110, 0, 100, 0, 1⟩ = false ∧
    stashOk 144 ⟨28, 0, 101, 0, 10⟩ = false ∧ stashOk 69633 ⟨16, 0, 100, 0, 2⟩ = false := by
  decide

/-- Witness (`msghdr` pinned across close): arm, stage, kernel acquire, then `rt_acr_udp_forget`
    keeps the staged `msghdr` mapped (an unguarded `munmap` here would be a UAF: `releaseMsg` would
    leak it rather than unmap it), and only the terminal `!F_MORE` CQE of the closed record unmaps it. -/
theorem wit_msghdr_close_while_armed :
    ∃ r, RecReach r ∧ r.kq = .armed ∧ r.closed = true ∧ r.cancelling = true ∧
      r.msg = .mapped ∧ releaseMsg r = .leaked ∧
      ∃ r', RecStep r r' ∧ r'.msg = .unmapped ∧ r'.kq = .none ∧ r'.staged = false := by
  refine ⟨_, RecReach.step (RecReach.step (RecReach.step (RecReach.step RecReach.init
      (RecStep.arm _ rfl rfl)) (RecStep.stage _ rfl rfl rfl rfl)) (RecStep.acquire _ rfl))
      (RecStep.forget _), by decide, by decide, by decide, by decide, by decide,
      _, RecStep.terminal _ (by decide), by decide, by decide, by decide⟩
end UdpMultishot

end UringSendZcSafety

#print axioms UringSendZcSafety.upd_same
#print axioms UringSendZcSafety.upd_other
#print axioms UringSendZcSafety.TokenNamespace.and_pow_ne_zero_iff
#print axioms UringSendZcSafety.TokenNamespace.or_eq_add_low
#print axioms UringSendZcSafety.TokenNamespace.p16
#print axioms UringSendZcSafety.TokenNamespace.p17
#print axioms UringSendZcSafety.TokenNamespace.p60
#print axioms UringSendZcSafety.TokenNamespace.p62
#print axioms UringSendZcSafety.TokenNamespace.watchBits_eq
#print axioms UringSendZcSafety.TokenNamespace.opBits_eq
#print axioms UringSendZcSafety.TokenNamespace.acceptBits_eq
#print axioms UringSendZcSafety.TokenNamespace.bit62_iff
#print axioms UringSendZcSafety.TokenNamespace.low_eq
#print axioms UringSendZcSafety.TokenNamespace.shr60
#print axioms UringSendZcSafety.TokenNamespace.classify_watch
#print axioms UringSendZcSafety.TokenNamespace.classify_op
#print axioms UringSendZcSafety.TokenNamespace.classify_accept
#print axioms UringSendZcSafety.TokenNamespace.classify_cancel
#print axioms UringSendZcSafety.TokenNamespace.classify_enc
#print axioms UringSendZcSafety.TokenNamespace.enc_disjoint
#print axioms UringSendZcSafety.TokenNamespace.op_decode
#print axioms UringSendZcSafety.TokenNamespace.watch_decode
#print axioms UringSendZcSafety.TokenNamespace.accept_decode
#print axioms UringSendZcSafety.TokenNamespace.cancel_roundtrip
#print axioms UringSendZcSafety.TokenNamespace.cancel_range
#print axioms UringSendZcSafety.TokenNamespace.uncapped_gen_collides
#print axioms UringSendZcSafety.SendZcLifecycle.run_reachable
#print axioms UringSendZcSafety.SendZcLifecycle.init_inv
#print axioms UringSendZcSafety.SendZcLifecycle.inv_stage
#print axioms UringSendZcSafety.SendZcLifecycle.tok_lt
#print axioms UringSendZcSafety.SendZcLifecycle.setW_att
#print axioms UringSendZcSafety.SendZcLifecycle.inv_setW
#print axioms UringSendZcSafety.SendZcLifecycle.live_queued
#print axioms UringSendZcSafety.SendZcLifecycle.live_linked
#print axioms UringSendZcSafety.SendZcLifecycle.inv_park
#print axioms UringSendZcSafety.SendZcLifecycle.inv_cancel
#print axioms UringSendZcSafety.SendZcLifecycle.inv_parkFail
#print axioms UringSendZcSafety.SendZcLifecycle.ownedP_of_ring
#print axioms UringSendZcSafety.SendZcLifecycle.inv_sweep
#print axioms UringSendZcSafety.SendZcLifecycle.inv_flags
#print axioms UringSendZcSafety.SendZcLifecycle.relLoc_cases
#print axioms UringSendZcSafety.SendZcLifecycle.inv_ringUpd
#print axioms UringSendZcSafety.SendZcLifecycle.upd_self
#print axioms UringSendZcSafety.SendZcLifecycle.zc_notif_hidden
#print axioms UringSendZcSafety.SendZcLifecycle.zc_notif_vis
#print axioms UringSendZcSafety.SendZcLifecycle.zc_result_faithful
#print axioms UringSendZcSafety.SendZcLifecycle.zc_discard
#print axioms UringSendZcSafety.SendZcLifecycle.same_conds
#print axioms UringSendZcSafety.SendZcLifecycle.inv_notif
#print axioms UringSendZcSafety.SendZcLifecycle.setNode_release
#print axioms UringSendZcSafety.SendZcLifecycle.setNode_keep
#print axioms UringSendZcSafety.SendZcLifecycle.inv_discard
#print axioms UringSendZcSafety.SendZcLifecycle.inv_cancelWrite
#print axioms UringSendZcSafety.SendZcLifecycle.inv_acquire
#print axioms UringSendZcSafety.SendZcLifecycle.deliver_done
#print axioms UringSendZcSafety.SendZcLifecycle.deliver_ne
#print axioms UringSendZcSafety.SendZcLifecycle.inv_result
#print axioms UringSendZcSafety.SendZcLifecycle.inv_dispose
#print axioms UringSendZcSafety.SendZcLifecycle.inv_actor_put
#print axioms UringSendZcSafety.SendZcLifecycle.inv_abandon
#print axioms UringSendZcSafety.SendZcLifecycle.inv_finish
#print axioms UringSendZcSafety.SendZcLifecycle.inv_publish
#print axioms UringSendZcSafety.SendZcLifecycle.step_inv
#print axioms UringSendZcSafety.SendZcLifecycle.reachable_inv
#print axioms UringSendZcSafety.SendZcLifecycle.zero_uaf
#print axioms UringSendZcSafety.SendZcLifecycle.free_slab_kernel_idle
#print axioms UringSendZcSafety.SendZcLifecycle.release_only_when_kernel_done
#print axioms UringSendZcSafety.SendZcLifecycle.zero_double_free
#print axioms UringSendZcSafety.SendZcLifecycle.published_slab_owned_by_ring
#print axioms UringSendZcSafety.SendZcLifecycle.notif_leaves_waiters
#print axioms UringSendZcSafety.SendZcLifecycle.notif_usage_never_waiter_result
#print axioms UringSendZcSafety.SendZcLifecycle.zc_retry_iff
#print axioms UringSendZcSafety.SendZcLifecycle.zc_msg_flags_no_waitall
#print axioms UringSendZcSafety.SendZcLifecycle.retry_sound
#print axioms UringSendZcSafety.SendZcLifecycle.quarantine_final
#print axioms UringSendZcSafety.SendZcLifecycle.retry_sends_nothing
#print axioms UringSendZcSafety.SendZcLifecycle.zcLoop_mono
#print axioms UringSendZcSafety.SendZcLifecycle.zc_wire_exact
#print axioms UringSendZcSafety.SendZcLifecycle.zc_stream_with_fallback
#print axioms UringSendZcSafety.SendZcLifecycle.run_obs
#print axioms UringSendZcSafety.SendZcLifecycle.wit_result_then_notif
#print axioms UringSendZcSafety.SendZcLifecycle.wit_notif_then_result
#print axioms UringSendZcSafety.SendZcLifecycle.wit_immediate_error
#print axioms UringSendZcSafety.SendZcLifecycle.wit_partial_two_slabs
#print axioms UringSendZcSafety.SendZcLifecycle.wit_stalled_peer_retry
#print axioms UringSendZcSafety.SendZcLifecycle.wit_stalled_peer_retry_sends_nothing
#print axioms UringSendZcSafety.SendZcLifecycle.wit_quarantine_stalled_notif
#print axioms UringSendZcSafety.SendZcLifecycle.wit_notif_copied_isolated
#print axioms UringSendZcSafety.SendZcLifecycle.wit_discard_then_retry
#print axioms UringSendZcSafety.SendZcLifecycle.freeOnMore_breaks_zero_uaf
#print axioms UringSendZcSafety.SendZcLifecycle.noNotifBit_breaks_zero_uaf
#print axioms UringSendZcSafety.SendZcLifecycle.faithful_keeps_slab_on_more
#print axioms UringSendZcSafety.UdpMultishot.map_eq
#print axioms UringSendZcSafety.UdpMultishot.slot_mask
#print axioms UringSendZcSafety.UdpMultishot.stash_in_slot
#print axioms UringSendZcSafety.UdpMultishot.empty_inv
#print axioms UringSendZcSafety.UdpMultishot.stash_no_overwrite
#print axioms UringSendZcSafety.UdpMultishot.stash_inv
#print axioms UringSendZcSafety.UdpMultishot.pop_inv
#print axioms UringSendZcSafety.UdpMultishot.fifo_reachable_inv
#print axioms UringSendZcSafety.UdpMultishot.hw_bounded
#print axioms UringSendZcSafety.UdpMultishot.reclaim_only_when_drained
#print axioms UringSendZcSafety.UdpMultishot.roundUp_ge
#print axioms UringSendZcSafety.UdpMultishot.roundUp_mono
#print axioms UringSendZcSafety.UdpMultishot.roundUp_add_mul
#print axioms UringSendZcSafety.UdpMultishot.reclaim_range_safe
#print axioms UringSendZcSafety.UdpMultishot.inv_unstaged
#print axioms UringSendZcSafety.UdpMultishot.inv_release
#print axioms UringSendZcSafety.UdpMultishot.inv_cancel_arm
#print axioms UringSendZcSafety.UdpMultishot.inv_forget_mid
#print axioms UringSendZcSafety.UdpMultishot.rec_step_inv
#print axioms UringSendZcSafety.UdpMultishot.rec_reachable_inv
#print axioms UringSendZcSafety.UdpMultishot.msghdr_never_unmapped_while_armed
#print axioms UringSendZcSafety.UdpMultishot.udp_recycle_every_path
#print axioms UringSendZcSafety.UdpMultishot.flags_bid
#print axioms UringSendZcSafety.UdpMultishot.buf_step_inv
#print axioms UringSendZcSafety.UdpMultishot.buf_reachable_inv
#print axioms UringSendZcSafety.UdpMultishot.no_pbuf_leak
#print axioms UringSendZcSafety.UdpMultishot.fill_reach
#print axioms UringSendZcSafety.UdpMultishot.wit_fifo_fill_drain
#print axioms UringSendZcSafety.UdpMultishot.wit_large_page_reclaim
#print axioms UringSendZcSafety.UdpMultishot.wit_partial_pop_live_in_zap_range
#print axioms UringSendZcSafety.UdpMultishot.wit_fifo_trace_reachable
#print axioms UringSendZcSafety.UdpMultishot.wit_stash_bounds
#print axioms UringSendZcSafety.UdpMultishot.wit_msghdr_close_while_armed
