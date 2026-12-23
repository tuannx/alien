/- AlienServe-Scale Formal Safety Proofs, Part 2:
   Per-Destination Double-Buffered 2-Slot Flag & Payload Overwrite Freedom (non-atomic remote-only `src ≠ dst` publication),
   Full 32-Bit Modular Epoch Wraparound Soundness (|obs - target| < 2^31, incl. stale ep - 2),
   Multi-Rank `mb=2` & Single-Batch PeerDMA Event-DAG Buffer Hazard Freedom (Zero RAW/WAR/WAW, strict `src ≠ dst`, normal non-aborted scope),
   Cross-Step CUDA Graph Replay Epoch Monotonicity across 32-bit Wraparound,
   2-Slot Pipelined Per-Row Argmax & `h_sampled_shared` Buffer Reuse Safety (64-bit monotonic `step_gen`, arbitrary stale rejection),
   and 2-Slot Pipelined Poison-Latch Admission (`InFlight` rejection, `slot_logits_gen`) & Commit Safety.

   Pure Lean 4 `Init` only (no Mathlib). Zero `sorry`, zero custom `axiom`.
   Models the collective synchronization, `mb=2` / single-batch PeerDMA event DAGs,
   sampling slot reuse, and error-containment invariants of `docs/ALIEN-SERVE-SCALE-DESIGN.md`.
-/

namespace AlienServeScale.CollectiveProtocol

/-! ## 1. Per-Destination Double-Buffered (`buf = ep % 2`) 2-Slot Flag & Payload Protocol -/

/-- Staging slot index selected by epoch `ep`. -/
def slotOf (ep : Nat) : Nat := ep % 2

theorem consecutive_epochs_disjoint_slots (ep : Nat) :
    slotOf ep ≠ slotOf (ep + 1) := by
  unfold slotOf; omega

/-- Per-rank protocol state with explicit payload-write (`wr`), non-atomic per-destination
    release-publish (`pubTo dst src` for remote pairs `src ≠ dst`), and read-complete (`done`)
    phases, plus explicit per-destination 2-slot flag storage `flagSlot dst src b` recording the
    last epoch published by remote sender `src ≠ dst` into destination `dst`'s slot `b ∈ {0, 1}`.
    A rank never publishes or polls a self-flag (`src = dst`). -/
structure RowSyncState (tp : Nat) where
  wr       : Fin tp → Nat
  pubTo    : Fin tp → Fin tp → Nat
  done     : Fin tp → Nat
  flagSlot : Fin tp → Fin tp → Nat → Nat

/-- Protocol invariant quantifying `pubTo` and `flagSlot` strictly over remote peer pairs
    (`src ≠ dst`, closing `R1-09`), since a rank never publishes or spins on a self-flag. -/
def SyncInv {tp : Nat} (s : RowSyncState tp) : Prop :=
  (∀ r, s.done r ≤ s.wr r) ∧
  (∀ r dst, r ≠ dst → s.done r ≤ s.pubTo dst r) ∧
  (∀ dst src, src ≠ dst → s.pubTo dst src ≤ s.wr src) ∧
  (∀ r, s.wr r ≤ s.done r + 1) ∧
  (∀ r p, p ≠ r → s.done r ≤ s.pubTo r p) ∧
  -- Per-destination flag slot `b` for remote pair `src ≠ dst` holds the exact latest epoch published by `src` to `dst` of parity `b`:
  (∀ dst src, src ≠ dst → s.flagSlot dst src 0 =
    if s.pubTo dst src % 2 = 0 then s.pubTo dst src else s.pubTo dst src - 1) ∧
  (∀ dst src, src ≠ dst → s.flagSlot dst src 1 =
    if s.pubTo dst src % 2 = 1 then s.pubTo dst src
    else if s.pubTo dst src = 0 then 0 else s.pubTo dst src - 1)

def initSync (tp : Nat) : RowSyncState tp :=
  { wr       := fun _ => 0
    pubTo    := fun _ _ => 0
    done     := fun _ => 0
    flagSlot := fun _ _ _ => 0 }

theorem initSync_inv (tp : Nat) : SyncInv (initSync tp) := by
  simp_all [SyncInv, initSync]

/-- Phase 1: rank `r` writes payload for epoch `s.done r + 1` into slot `(s.done r + 1) % 2`. -/
def stepWrite {tp : Nat} (s : RowSyncState tp) (r : Fin tp) : RowSyncState tp :=
  { s with wr := fun i => if i = r then s.done r + 1 else s.wr i }

theorem stepWrite_inv {tp : Nat} (s : RowSyncState tp) (r : Fin tp)
    (hinv : SyncInv s) (hready : s.wr r = s.done r) :
    SyncInv (stepWrite s r) := by
  rcases hinv with ⟨h0, h1, h2, h3, h4, hf0, hf1⟩
  refine ⟨?_, h1, ?_, ?_, h4, hf0, hf1⟩
  · intro i; unfold stepWrite; dsimp
    split
    · next hi => subst hi; omega
    · exact h0 i
  · intro dst src hne; unfold stepWrite; dsimp
    split
    · next hsr => subst hsr; have := h2 dst src hne; omega
    · exact h2 dst src hne
  · intro i; unfold stepWrite; dsimp
    split
    · next hi => subst hi; omega
    · exact h3 i

/-- Phase 2 (non-atomic remote per-destination publication, `src ≠ dst`): sender `src` executes
    a single `st.release.sys` storing `ep = s.wr src` into remote destination `dst`'s receiver-HBM
    flag slot `ep % 2` (`P2PFused`, or mapped-host flag slot in `HostFused`). Models that CUDA
    publishes sequentially to each remote peer `dst ≠ src` rather than atomically across all peers
    at once, and never writes a self-flag (`src = dst`). -/
def stepPublishTo {tp : Nat} (s : RowSyncState tp) (src dst : Fin tp) : RowSyncState tp :=
  let ep := s.wr src
  { s with
    pubTo    := fun d k => if d = dst ∧ k = src then ep else s.pubTo d k
    flagSlot := fun d k b => if d = dst ∧ k = src ∧ b = ep % 2 then ep else s.flagSlot d k b }

theorem stepPublishTo_inv {tp : Nat} (s : RowSyncState tp) (src dst : Fin tp)
    (hinv : SyncInv s) (hne : src ≠ dst) (hwr : s.wr src = s.pubTo dst src + 1) :
    SyncInv (stepPublishTo s src dst) := by
  rcases hinv with ⟨h0, h1, h2, h3, h4, hf0, hf1⟩
  refine ⟨h0, ?_, ?_, h3, ?_, ?_, ?_⟩
  · intro i d hid; unfold stepPublishTo; dsimp
    by_cases h : d = dst ∧ i = src
    · rcases h with ⟨rfl, rfl⟩
      have := h1 i d hid
      simp; omega
    · simp [h]; exact h1 i d hid
  · intro d k hkd; unfold stepPublishTo; dsimp
    by_cases h : d = dst ∧ k = src
    · rcases h with ⟨rfl, rfl⟩
      simp
    · simp [h]; exact h2 d k hkd
  · intro i p hpi; unfold stepPublishTo; dsimp
    by_cases h : i = dst ∧ p = src
    · rcases h with ⟨rfl, rfl⟩
      have := h4 i p hpi
      simp; omega
    · simp [h]; exact h4 i p hpi
  · intro d k hkd; unfold stepPublishTo; dsimp
    by_cases h : d = dst ∧ k = src
    · rcases h with ⟨rfl, rfl⟩
      have h0f := hf0 d k hne
      by_cases hp : s.wr k % 2 = 0
      · simp [hp]
      · have hpe : s.pubTo d k % 2 = 0 := by omega
        have hne0 : (0 : Nat) ≠ s.wr k % 2 := by omega
        simp [hp, hne0, h0f, hpe]; omega
    · have h' : ¬ (d = dst ∧ k = src ∧ (0 : Nat) = s.wr src % 2) := fun ⟨hd, hk, _⟩ => h ⟨hd, hk⟩
      simp [h, h']; exact hf0 d k hkd
  · intro d k hkd; unfold stepPublishTo; dsimp
    by_cases h : d = dst ∧ k = src
    · rcases h with ⟨rfl, rfl⟩
      have h1f := hf1 d k hne
      by_cases hp : s.wr k % 2 = 1
      · simp [hp]
      · have hpo : s.pubTo d k % 2 = 1 := by omega
        have hne1 : (1 : Nat) ≠ s.wr k % 2 := by omega
        have hnz : s.wr k ≠ 0 := by omega
        simp [hp, hne1, hnz, h1f, hpo]; omega
    · have h' : ¬ (d = dst ∧ k = src ∧ (1 : Nat) = s.wr src % 2) := fun ⟨hd, hk, _⟩ => h ⟨hd, hk⟩
      simp [h, h']; exact hf1 d k hkd

/-- Phase 3: rank `r` completes reading all remote peers' payloads for epoch `s.wr r` after
    (a) rank `r` has published `s.wr r` to every remote destination `dst ≠ r`, and
    (b) every remote sender `p ≠ r` has published `s.wr r` into receiver `r`'s flag slot
        `s.flagSlot r p (s.wr r % 2)`. No self-flag (`p = r` or `dst = r`) is ever required. -/
def stepComplete {tp : Nat} (s : RowSyncState tp) (r : Fin tp) : RowSyncState tp :=
  { s with done := fun i => if i = r then s.wr r else s.done i }

theorem stepComplete_inv {tp : Nat} (s : RowSyncState tp) (r : Fin tp)
    (hinv : SyncInv s)
    (hpub_all : ∀ dst, r ≠ dst → s.pubTo dst r = s.wr r)
    (hbar : ∀ p, p ≠ r → s.wr r ≤ s.pubTo r p) :
    SyncInv (stepComplete s r) := by
  rcases hinv with ⟨h0, h1, h2, h3, h4, hf0, hf1⟩
  refine ⟨?_, ?_, h2, ?_, ?_, hf0, hf1⟩
  · intro i; unfold stepComplete; dsimp
    split
    · next hi => subst hi; exact Nat.le_refl _
    · exact h0 i
  · intro i dst hid; unfold stepComplete; dsimp
    split
    · next hi => subst hi; rw [hpub_all dst hid]; exact Nat.le_refl _
    · exact h1 i dst hid
  · intro i; unfold stepComplete; dsimp
    split
    · next hi => subst hi; omega
    · exact h3 i
  · intro i p hpi; unfold stepComplete; dsimp
    split
    · next hi => subst hi; exact hbar p hpi
    · exact h4 i p hpi

/-- Exact 2-slot double-buffer overwrite freedom theorem cited in Section 7:
    Even with non-atomic remote-only per-destination publication (`stepPublishTo` on `src ≠ dst`),
    whenever rank `r` begins writing epoch `e_w = s.done r + 1` into slot `slotOf e_w`:
    (1) Every peer `p` (remote or self) has already completed at least `e_w - 2` (`e_w ≤ s.done p + 2`,
        so NO peer can still be reading slot `slotOf e_w` from epoch `e_w - 2` or earlier!).
    (2) If peer `p` is currently reading an earlier epoch `e_p = s.done p + 1 < e_w`,
        then `e_p = e_w - 1` and `slotOf e_p ≠ slotOf e_w` (strictly opposite staging slot!). -/
theorem tp_double_buf_no_overwrite {tp : Nat} (s : RowSyncState tp) (hinv : SyncInv s)
    (r p : Fin tp) (_hready : s.wr r = s.done r) :
    let e_w := s.done r + 1
    let e_p := s.done p + 1
    e_w ≤ s.done p + 2 ∧
    (e_p < e_w → e_p + 1 = e_w ∧ slotOf e_p ≠ slotOf e_w) := by
  by_cases hpr : p = r
  · subst hpr
    constructor
    · omega
    · intro hlt; omega
  · rcases hinv with ⟨_, _, h2, h3, h4, _, _⟩
    have hrp : s.done r ≤ s.pubTo r p := h4 r p hpr
    have hp_wr : s.pubTo r p ≤ s.wr p := h2 r p hpr
    have hwr_p : s.wr p ≤ s.done p + 1 := h3 p
    constructor
    · omega
    · intro hlt
      have heq : s.done p + 1 + 1 = s.done r + 1 := by omega
      refine ⟨heq, ?_⟩
      rw [← heq]
      exact consecutive_epochs_disjoint_slots (s.done p + 1)

/-- Exact remote per-destination 2-slot observed flag bound (`p ≠ r`):
    When receiver `r` polls remote sender `p`'s (`p ≠ r`) actual per-destination flag
    `s.flagSlot r p (ep % 2)` for `ep = s.wr r` (`1 ≤ ep`), even under arbitrary non-atomic
    per-peer interleaving:
    `obs ≤ ep + 1 ∧ ep ≤ obs + 2 ∧ (ep ≤ obs ↔ ep ≤ s.pubTo r p)`. -/
theorem flagSlot_skew_le_two {tp : Nat} (s : RowSyncState tp) (hinv : SyncInv s)
    (r p : Fin tp) (hne : p ≠ r) (hpos : 1 ≤ s.wr r) :
    let ep := s.wr r
    let obs := s.flagSlot r p (ep % 2)
    obs ≤ ep + 1 ∧ ep ≤ obs + 2 ∧ (ep ≤ obs ↔ ep ≤ s.pubTo r p) := by
  rcases hinv with ⟨_, _, h2, h3, h4, hf0, hf1⟩
  have hne' : r ≠ p := Ne.symm hne
  have hr_done : s.done r ≤ s.pubTo r p := h4 r p hne
  have hr_wrd : s.wr r ≤ s.done r + 1 := h3 r
  have hp_pub : s.pubTo r p ≤ s.wr p := h2 r p hne
  have hp_wrd : s.wr p ≤ s.done p + 1 := h3 p
  have hp_done : s.done p ≤ s.pubTo p r := h4 p r hne'
  have hpr_wr : s.pubTo p r ≤ s.wr r := h2 p r hne'
  have hskew1 : s.wr r ≤ s.pubTo r p + 1 := by omega
  have hskew2 : s.pubTo r p ≤ s.wr r + 1 := by omega
  dsimp only
  by_cases hpar : s.wr r % 2 = 0
  · rw [hpar, hf0 r p hne]
    split <;> omega
  · have hpar1 : s.wr r % 2 = 1 := by omega
    rw [hpar1, hf1 r p hne]
    split
    · omega
    · split <;> omega

/-- Direct corollary (remote-only, closing `R1-09`): polling `s.flagSlot r p (s.wr r % 2) ≥ s.wr r`
    strictly for remote senders `p ≠ r` (after publishing to all remote destinations `dst ≠ r`)
    preserves `SyncInv` across `stepComplete` without ever touching any self-flag `p = r`. -/
theorem stepComplete_from_flags_inv {tp : Nat} (s : RowSyncState tp) (r : Fin tp)
    (hinv : SyncInv s) (hpos : 1 ≤ s.wr r)
    (hpub_all : ∀ dst, r ≠ dst → s.pubTo dst r = s.wr r)
    (hflags : ∀ p, p ≠ r → s.wr r ≤ s.flagSlot r p (s.wr r % 2)) :
    SyncInv (stepComplete s r) := by
  apply stepComplete_inv s r hinv hpub_all
  intro p hne
  have hskew := flagSlot_skew_le_two s hinv r p hne hpos
  exact hskew.2.2.1 (hflags p hne)

/-- Concrete `TP = 2` epoch-1 execution trace witnessing that `stepComplete_from_flags_inv` is
    satisfied by purely remote publications (`0 → 1` and `1 → 0`) while both self-flags
    (`flagSlot 0 0 1 = 0`, `flagSlot 1 1 1 = 0`) and self-publications (`pubTo 0 0 = 0`,
    `pubTo 1 1 = 0`) remain untouched at `0` (closes `R1-09`). -/
theorem tp2_epoch1_remote_only_trace :
    let r0 : Fin 2 := ⟨0, by omega⟩
    let r1 : Fin 2 := ⟨1, by omega⟩
    let s0 := initSync 2
    let s1 := stepWrite s0 r0
    let s2 := stepWrite s1 r1
    let s3 := stepPublishTo s2 r0 r1
    let s4 := stepPublishTo s3 r1 r0
    let s5 := stepComplete s4 r0
    let s6 := stepComplete s5 r1
    SyncInv s4 ∧
    (1 ≤ s4.wr r0 ∧ (∀ dst, r0 ≠ dst → s4.pubTo dst r0 = s4.wr r0) ∧
      (∀ p, p ≠ r0 → s4.wr r0 ≤ s4.flagSlot r0 p (s4.wr r0 % 2))) ∧
    SyncInv s5 ∧
    (1 ≤ s5.wr r1 ∧ (∀ dst, r1 ≠ dst → s5.pubTo dst r1 = s5.wr r1) ∧
      (∀ p, p ≠ r1 → s5.wr r1 ≤ s5.flagSlot r1 p (s5.wr r1 % 2))) ∧
    SyncInv s6 ∧
    s6.done r0 = 1 ∧ s6.done r1 = 1 ∧
    s6.pubTo r0 r0 = 0 ∧ s6.pubTo r1 r1 = 0 ∧
    s6.flagSlot r0 r0 1 = 0 ∧ s6.flagSlot r1 r1 1 = 0 := by
  let r0 : Fin 2 := ⟨0, by omega⟩
  let r1 : Fin 2 := ⟨1, by omega⟩
  have hne01 : r0 ≠ r1 := by decide
  have hne10 : r1 ≠ r0 := by decide
  let s0 := initSync 2
  have hs0 : SyncInv s0 := initSync_inv 2
  let s1 := stepWrite s0 r0
  have hs1 : SyncInv s1 := stepWrite_inv s0 r0 hs0 (by simp [s0, initSync])
  let s2 := stepWrite s1 r1
  have hs2 : SyncInv s2 := stepWrite_inv s1 r1 hs1 (by simp [s1, s0, stepWrite, initSync, r0, r1])
  let s3 := stepPublishTo s2 r0 r1
  have hs3 : SyncInv s3 := stepPublishTo_inv s2 r0 r1 hs2 hne01 (by decide)
  let s4 := stepPublishTo s3 r1 r0
  have hs4 : SyncInv s4 := stepPublishTo_inv s3 r1 r0 hs3 hne10 (by decide)
  have hpos0 : 1 <= s4.wr r0 := by decide
  have hpub0 : forall dst, Not (r0 = dst) -> s4.pubTo dst r0 = s4.wr r0 := by decide
  have hflg0 : forall p, Not (p = r0) -> s4.wr r0 <= s4.flagSlot r0 p (s4.wr r0 % 2) := by decide
  let s5 := stepComplete s4 r0
  have hs5 : SyncInv s5 := stepComplete_from_flags_inv s4 r0 hs4 hpos0 hpub0 hflg0
  have hpos1 : 1 <= s5.wr r1 := by decide
  have hpub1 : forall dst, Not (r1 = dst) -> s5.pubTo dst r1 = s5.wr r1 := by decide
  have hflg1 : forall p, Not (p = r1) -> s5.wr r1 <= s5.flagSlot r1 p (s5.wr r1 % 2) := by decide
  let s6 := stepComplete s5 r1
  have hs6 : SyncInv s6 := stepComplete_from_flags_inv s5 r1 hs5 hpos1 hpub1 hflg1
  exact .intro hs4 (.intro (.intro hpos0 (.intro hpub0 hflg0)) (.intro hs5 (.intro (.intro hpos1 (.intro hpub1 hflg1))
    (.intro hs6 (by decide)))))

/-! ## 2. Full 32-Bit Modular Epoch Wraparound Soundness (`|obs - target| < 2^31`) -/

def MOD32  : Nat := 4294967296  -- 2^32
def HALF32 : Nat := 2147483648  -- 2^31

/-- Modular 32-bit signed-difference comparison `(int32_t)(obs - target) >= 0`. -/
def u32Ge (obs target : Nat) : Bool :=
  ((obs % MOD32 + MOD32 - target % MOD32) % MOD32) < HALF32

/-- General wraparound theorem cited in Section 7:
    For ANY unbounded epochs `obs` and `target` with `obs < target + 2^31` and `target ≤ obs + 2^31`
    (which includes ALL stale 2-slot flag values `obs = target - 2`, `target - 1`, `target`, `target + 1`),
    the 32-bit modular comparison `u32Ge` equals exact `target ≤ obs` across arbitrary `2^32` wraparounds! -/
theorem tp_u32_wrap_order_sound (obs target : Nat)
    (hhi : obs < target + HALF32) (hlo : target ≤ obs + HALF32) :
    u32Ge obs target = decide (target ≤ obs) := by
  unfold u32Ge MOD32 HALF32 at *
  by_cases hge : target ≤ obs
  · have hdiff : obs - target < 2147483648 := by omega
    have hmod : (obs % 4294967296 + 4294967296 - target % 4294967296) % 4294967296 = obs - target := by
      omega
    simp [hge, hmod, hdiff]
  · have hdiff : target - obs ≤ 2147483648 := by omega
    have hpos : 0 < target - obs := by omega
    have hmod : (obs % 4294967296 + 4294967296 - target % 4294967296) % 4294967296 = 4294967296 - (target - obs) := by
      omega
    have hnotlt : ¬ (4294967296 - (target - obs) < 2147483648) := by omega
    simp [hge, hmod, hnotlt]

/-- End-to-end connection between remote per-destination `flagSlot` polling (`p ≠ r`) and
    32-bit wraparound: `u32Ge (s.flagSlot r p (ep % 2)) ep` equals exact `decide (ep ≤ s.pubTo r p)`. -/
theorem flagSlot_u32Ge_exact {tp : Nat} (s : RowSyncState tp) (hinv : SyncInv s)
    (r p : Fin tp) (hne : p ≠ r) (hpos : 1 ≤ s.wr r) :
    let ep := s.wr r
    u32Ge (s.flagSlot r p (ep % 2)) ep = decide (ep ≤ s.pubTo r p) := by
  have ⟨hhi, hlo, hiff⟩ := flagSlot_skew_le_two s hinv r p hne hpos
  dsimp only
  rw [tp_u32_wrap_order_sound (s.flagSlot r p (s.wr r % 2)) (s.wr r)
        (by unfold HALF32; omega) (by unfold HALF32; omega)]
  by_cases h : s.wr r ≤ s.pubTo r p
  · have h' : s.wr r ≤ s.flagSlot r p (s.wr r % 2) := hiff.2 h
    simp [h, h']
  · have h' : ¬ (s.wr r ≤ s.flagSlot r p (s.wr r % 2)) := fun hc => h (hiff.1 hc)
    simp [h, h']

/-! ## 3. Multi-Rank `mb=2` & Single-Batch PeerDMA Event-DAG Hazard Freedom + Cross-Replay Epoch Monotonicity -/

/-- Microbatch partition arithmetic for even buckets `B >= 32`. -/
def mbASize (B : Nat) : Nat := B / 2
def mbBOff  (B : Nat) : Nat := B / 2
def mbBSize (B : Nat) : Nat := B - B / 2

theorem mb2_exact_partition (B : Nat) (heven : B % 2 = 0) (hge : 32 ≤ B) :
    0 < mbASize B ∧ 0 < mbBSize B ∧ mbASize B = mbBSize B ∧ mbASize B + mbBSize B = B := by
  unfold mbASize mbBSize; omega

/-- Microbatch identifier (`A` = `[0, B/2)`, `B` = `[B/2, B)`). -/
inductive Mb | A | B deriving DecidableEq, Repr

/-- Collective site within a transformer layer (`O` = attention output proj, `D` = MLP down proj).
    Crucially, `O` and `D` use SEPARATE source buffers (`d_proj_o`, `d_proj_d`) and SEPARATE
    receive buffers (`d_recv_o`, `d_recv_d`), eliminating the Round-1 WAR hazard! -/
inductive Site | O | D deriving DecidableEq, Repr

/-- Every distinct physical buffer slice involved in `mb=2` PeerDMA across `tp` ranks:
    - `Src r site mb`: rank `r`'s own projection output slice (`d_proj_o` or `d_proj_d` for A or B).
    - `Recv dst src site mb`: rank `dst`'s receive staging slice for distinct sender `src ≠ dst`. -/
inductive BufId (tp : Nat)
  | Src  (r : Fin tp) (site : Site) (mb : Mb)
  | Recv (dst src : Fin tp) (site : Site) (mb : Mb)
deriving DecidableEq

/-- An operation node in the multi-rank execution schedule for global layer `L : Nat`
    (spanning replays via `L = k * numLayers + l`), rank `r : Fin tp`, site `site : Site`,
    microbatch `mb : Mb`:
    - `Produce`: `compute_stream[r]` writes `Src r site mb` (O_proj or Down_proj)
    - `Dma`:     `comm_stream[r]` reads `Src r site mb`, writes `Recv p r site mb` for all `p ≠ r`,
                 signals receiver `p`'s flag after payload copy, and records `ev_src_done[site][mb][r]`
    - `Consume`: `compute_stream[r]` waits on peers' flags for all `p ≠ r`, reads own `Src r site mb`
                 and remote `Recv r p site mb` (`k_add_multi_rmsnorm`) -/
inductive OpKind | Produce | Dma | Consume deriving DecidableEq, Repr

structure EventNode (tp : Nat) where
  layer : Nat
  rank  : Fin tp
  site  : Site
  mb    : Mb
  kind  : OpKind
deriving DecidableEq

/-- Logical timestamp embedding `ts : EventNode tp → Nat` that witnesses a strict topological order
    respecting EVERY intra-stream and cross-rank synchronization edge in our `mb=2` CUDA Graph:
    Within each global layer `L` (stride 12):
      0: Produce(O, A)   1: Dma(O, A)   2: Produce(O, B)   3: Dma(O, B)
      4: Consume(O, A)   5: Produce(D, A)   6: Dma(D, A)   7: Consume(O, B)
      8: Produce(D, B)   9: Dma(D, B)  10: Consume(D, A)  11: Consume(D, B) -/
def opSlot : Site → Mb → OpKind → Nat
  | .O, .A, .Produce => 0
  | .O, .A, .Dma     => 1
  | .O, .B, .Produce => 2
  | .O, .B, .Dma     => 3
  | .O, .A, .Consume => 4
  | .D, .A, .Produce => 5
  | .D, .A, .Dma     => 6
  | .O, .B, .Consume => 7
  | .D, .B, .Produce => 8
  | .D, .B, .Dma     => 9
  | .D, .A, .Consume => 10
  | .D, .B, .Consume => 11

def ts {tp : Nat} (e : EventNode tp) : Nat :=
  12 * e.layer + opSlot e.site e.mb e.kind

/-- Direct happens-before edges enforced by our `mb=2` CUDA Graph (`ev_*` events + hardware publication flags).
    Hardware publication semantics (`R3-02`):
    - `DirectHB.peer_flag` models the empirically qualified **Method 1 PeerDMA** publication edge:
      on `compute_stream[src]`, sender `src` runs 1-thread `k_inc_u32` incrementing
      `d_dma_sig_ep[src][s][m]` before recording `ev_ready` (safe via the prior `ev_src_done` edge);
      on `comm_stream[src]`, sender `src` waits `ev_ready` and executes strictly two back-to-back
      Copy-Engine UVA `cudaMemcpyAsync` D2D calls with zero SM launches (payload into receiver
      `dst`'s HBM buffer `dma_recv_o`/`dma_recv_d`, immediately followed by 4-byte `d_dma_sig_ep`
      into receiver `dst`'s HBM flag `d_dma_flags[s][m][peer_idx]`) over the exact same Copy Engine
      to the exact same receiver-HBM destination; receiver `dst` acquires that flag via
      `ld.acquire.sys` inside `k_wait_dma_flag` on `compute_stream[dst]` before reading `Recv dst src s m`.
    - Separately, `P2PFused` (modeled in Section 1 `RowSyncState`/`stepPublishTo`) uses direct
      `st.release.sys` to receiver `dst`'s HBM flag + `ld.acquire.sys` from own HBM (zero RMW
      atomics, qualified even when `nativeAtomic == 0`), and `StagedHostDMA` / `HostFused` uses a
      coherent mapped-host staging & flag publication edge when P2P is unavailable.
    - Strictly cross-rank (`src ≠ dst`); same-rank `Produce -> Consume` relies exclusively on `comp_seq`.
    Abort scope (`R1-02`):
    - This DAG and `tp_mb2_dag_hazard_free` prove RAW/WAR/WAW hazard freedom on **normal (non-aborted)
      execution** where all ranks complete their collective exchanges; on any collective timeout or
      rank abort (`h_abort != 0`, mirrored to local HBM `d_local_abort[r]`), downstream kernels
      early-return without consuming peer payloads, and `tp_poison_monotone_fail_closed` guarantees
      fail-closed non-consumption across both pipeline slots. -/
inductive DirectHB {tp : Nat} : EventNode tp → EventNode tp → Prop
  -- 1. Compute stream intra-layer & cross-layer sequential order on rank `r`:
  | comp_seq (L1 L2 : Nat) (r : Fin tp) (s1 s2 : Site) (m1 m2 : Mb) (k1 k2 : OpKind) :
      k1 ≠ .Dma → k2 ≠ .Dma →
      ts ⟨L1, r, s1, m1, k1⟩ < ts ⟨L2, r, s2, m2, k2⟩ →
      DirectHB ⟨L1, r, s1, m1, k1⟩ ⟨L2, r, s2, m2, k2⟩
  -- 2. Same-rank `ev_proj_ready`: Produce(r, s, m, L) -> Dma(r, s, m, L)
  | proj_ready (L : Nat) (r : Fin tp) (s : Site) (m : Mb) :
      DirectHB ⟨L, r, s, m, .Produce⟩ ⟨L, r, s, m, .Dma⟩
  -- 3. Same-rank `ev_src_done`: Dma(r, s, m, L) -> Produce(r, s, m, L+1) (closes sender-side WAR!)
  | src_done (L : Nat) (r : Fin tp) (s : Site) (m : Mb) :
      DirectHB ⟨L, r, s, m, .Dma⟩ ⟨L + 1, r, s, m, .Produce⟩
  -- 4. Strictly cross-rank (`src ≠ dst`) empirically qualified Method 1 PeerDMA publication edge:
  --    same-stream 4-byte Copy-Engine peer-HBM flag copy after payload D2D copy on `comm_stream[src]`
  --    (or mapped-host flag edge in `StagedHostDMA`), acquired on `compute_stream[dst]`.
  | peer_flag (L : Nat) (src dst : Fin tp) (s : Site) (m : Mb) :
      src ≠ dst →
      DirectHB ⟨L, src, s, m, .Dma⟩ ⟨L, dst, s, m, .Consume⟩

/-- Transitive happens-before relation `HB`. -/
inductive HB {tp : Nat} : EventNode tp → EventNode tp → Prop
  | step {a b} : DirectHB a b → HB a b
  | trans {a b c} : HB a b → HB b c → HB a c

/-- Every direct happens-before edge strictly increases `ts` (proving the DAG is acyclic!). -/
theorem directHB_ts_lt {tp : Nat} {a b : EventNode tp} (h : DirectHB a b) : ts a < ts b := by
  cases h with
  | comp_seq _ _ _ _ _ _ _ _ _ _ _ hlt => exact hlt
  | proj_ready L r s m => cases s <;> cases m <;> simp [ts, opSlot] <;> omega
  | src_done L r s m => cases s <;> cases m <;> simp [ts, opSlot] <;> omega
  | peer_flag L src dst s m _ => cases s <;> cases m <;> simp [ts, opSlot] <;> omega

theorem hb_acyclic {tp : Nat} {a b : EventNode tp} (h : HB a b) : ts a < ts b := by
  induction h with
  | step h => exact directHB_ts_lt h
  | trans _ _ ih1 ih2 => omega

/-- Helper: same-rank compute stream reaches any later compute op. -/
theorem comp_hb {tp : Nat} (L1 L2 : Nat) (r : Fin tp) (s1 s2 : Site) (m1 m2 : Mb) (k1 k2 : OpKind)
    (hk1 : k1 ≠ .Dma) (hk2 : k2 ≠ .Dma)
    (hlt : ts (⟨L1, r, s1, m1, k1⟩ : EventNode tp) < ts ⟨L2, r, s2, m2, k2⟩) :
    HB ⟨L1, r, s1, m1, k1⟩ ⟨L2, r, s2, m2, k2⟩ :=
  HB.step (DirectHB.comp_seq L1 L2 r s1 s2 m1 m2 k1 k2 hk1 hk2 hlt)

/-- Multi-rank `mb=2` event-DAG buffer hazard-freedom theorem cited in Section 7:
    Proves RAW/WAR/WAW hazard freedom on **normal (non-aborted) execution** (on any rank abort
    or timeout, `d_local_abort[r]` skips downstream consumption and `tp_poison_monotone_fail_closed`
    guarantees fail-closed non-consumption across both pipeline slots).
    For EVERY global layer `L` (including cross-replay boundary `k * numLayers + (numLayers - 1) -> (k+1) * numLayers`),
    EVERY pair of ranks `src, dst : Fin tp`, EVERY site `s ∈ {O, D}`, and EVERY microbatch `m ∈ {A, B}`:
      (1) RAW on `Src`: `Produce(src, s, m, L)` -> `Dma(src, s, m, L)` AND `Consume(src, s, m, L)`
          (derived strictly via `comp_seq`, NO self `peer_flag`!)
      (2) Sender WAR on `Src`: `Dma(src, s, m, L)` -> `Produce(src, s, m, L+1)` AND `Consume(src, s, m, L)` -> `Produce(src, s, m, L+1)`
      (3) RAW on `Recv` (`src ≠ dst`): `Dma(src, s, m, L)` -> `Consume(dst, s, m, L)`
      (4) Receiver WAR on `Recv` (`src ≠ dst`): `Consume(dst, s, m, L)` -> `Dma(src, s, m, L+1)` (transitively closed!)
      (5) WAW on `Src`/`Recv`: `Produce(src, s, m, L)` -> `Produce(src, s, m, L+1)` AND `Dma(src, s, m, L)` -> `Dma(src, s, m, L+1)`. -/
theorem tp_mb2_dag_hazard_free {tp : Nat} (L : Nat) (src dst : Fin tp) (s : Site) (m : Mb) :
    -- (1) RAW on Src (strictly proj_ready + comp_seq, NO self peer_flag)
    HB ⟨L, src, s, m, .Produce⟩ ⟨L, src, s, m, .Dma⟩ ∧
    HB ⟨L, src, s, m, .Produce⟩ ⟨L, src, s, m, .Consume⟩ ∧
    -- (2) Sender WAR on Src
    HB ⟨L, src, s, m, .Dma⟩ ⟨L + 1, src, s, m, .Produce⟩ ∧
    HB ⟨L, src, s, m, .Consume⟩ ⟨L + 1, src, s, m, .Produce⟩ ∧
    -- (3) RAW on Recv (strictly distinct peer ranks src ≠ dst)
    (src ≠ dst → HB ⟨L, src, s, m, .Dma⟩ ⟨L, dst, s, m, .Consume⟩) ∧
    -- (4) Receiver WAR on Recv (strictly distinct peer ranks src ≠ dst, transitive cross-rank closure)
    (src ≠ dst → HB ⟨L, dst, s, m, .Consume⟩ ⟨L + 1, src, s, m, .Dma⟩) ∧
    -- (5) WAW on Src and Recv
    HB ⟨L, src, s, m, .Produce⟩ ⟨L + 1, src, s, m, .Produce⟩ ∧
    HB ⟨L, src, s, m, .Dma⟩ ⟨L + 1, src, s, m, .Dma⟩ := by
  have hraw_dma : HB ⟨L, src, s, m, .Produce⟩ ⟨L, src, s, m, .Dma⟩ :=
    HB.step (DirectHB.proj_ready L src s m)
  have hwar_dma : HB ⟨L, src, s, m, .Dma⟩ ⟨L + 1, src, s, m, .Produce⟩ :=
    HB.step (DirectHB.src_done L src s m)
  refine .intro hraw_dma (.intro ?_ (.intro hwar_dma (.intro ?_ (.intro (fun hne => HB.step (DirectHB.peer_flag
    L src dst s m hne)) (.intro ?_ (.intro (HB.trans hraw_dma hwar_dma)
    (HB.trans hwar_dma (HB.step (DirectHB.proj_ready (L + 1) src s m)))))))))
  . exact comp_hb L L src s s m m .Produce .Consume (by decide) (by decide)
      (by cases s <;> cases m <;> simp [ts, opSlot])
  . exact comp_hb L (L + 1) src s s m m .Consume .Produce (by decide) (by decide)
      (by cases s <;> cases m <;> simp [ts, opSlot] <;> omega)
  . intro hne
    cases s with
    | O =>
      -- Consume(dst, O, m, L) -> Produce(dst, D, m, L) -> Dma(dst, D, m, L)
      -- -> Consume(src, D, m, L) -> Produce(src, O, m, L+1) -> Dma(src, O, m, L+1)
      exact HB.trans (comp_hb L L dst .O .D m m .Consume .Produce (by decide) (by decide)
        (by cases m <;> simp [ts, opSlot]))
        (HB.trans (HB.step (DirectHB.proj_ready L dst .D m)) (HB.trans (HB.step (DirectHB.peer_flag L dst src .D m
        (Ne.symm hne))) (HB.trans (comp_hb L (L + 1) src .D .O m m .Consume .Produce (by decide) (by decide)
        (by cases m <;> simp [ts, opSlot] <;> omega)) (HB.step (DirectHB.proj_ready (L + 1) src .O m)))))
    | D =>
      -- Consume(dst, D, m, L) -> Produce(dst, O, m, L+1) -> Dma(dst, O, m, L+1)
      -- -> Consume(src, O, m, L+1) -> Produce(src, D, m, L+1) -> Dma(src, D, m, L+1)
      exact HB.trans (comp_hb L (L + 1) dst .D .O m m .Consume .Produce (by decide) (by decide)
        (by cases m <;> simp [ts, opSlot] <;> omega)) (HB.trans (HB.step (DirectHB.proj_ready (L + 1) dst .O m))
        (HB.trans (HB.step (DirectHB.peer_flag (L + 1) dst src .O m (Ne.symm hne))) (HB.trans (comp_hb (L + 1) (L + 1)
        src .O .D m m .Consume .Produce (by decide) (by decide) (by cases m <;> simp [ts, opSlot]))
        (HB.step (DirectHB.proj_ready (L + 1) src .D m)))))

/-! ### 3.1 Single-Batch (A-Only, Eager / Prefill / Mixed / Overlap-Off) PeerDMA Schedule -/

/-- Event node for the single-batch (A-only) PeerDMA schedule (separate `O` and `D` buffers,
    no microbatch `B`). Covers eager prefill, mixed prefill+decode, and `--disable-mb-overlap`. -/
structure SingleEventNode (tp : Nat) where
  layer : Nat
  rank  : Fin tp
  site  : Site
  kind  : OpKind
deriving DecidableEq

/-- Logical timestamp embedding within each global layer `L` (stride 6):
      0: Produce(O)   1: Dma(O)   2: Consume(O)
      3: Produce(D)   4: Dma(D)   5: Consume(D) -/
def opSlotSingle : Site → OpKind → Nat
  | .O, .Produce => 0
  | .O, .Dma     => 1
  | .O, .Consume => 2
  | .D, .Produce => 3
  | .D, .Dma     => 4
  | .D, .Consume => 5

def tsSingle {tp : Nat} (e : SingleEventNode tp) : Nat :=
  6 * e.layer + opSlotSingle e.site e.kind

/-- Direct happens-before edges for the single-batch (A-only) PeerDMA schedule.
    Hardware publication semantics (`R3-02`):
    - `peer_flag` models the empirically qualified **Method 1 PeerDMA** publication edge:
      `k_inc_u32` on `compute_stream[src]` before `ev_ready`, followed by strictly two back-to-back
      Copy-Engine UVA `cudaMemcpyAsync` D2D calls (payload + 4-byte peer-HBM flag) on
      `comm_stream[src]` with zero SM launches, acquired by `k_wait_dma_flag`
      (`ld.acquire.sys`) on `compute_stream[dst]` strictly for distinct peer ranks (`src ≠ dst`)
      (and separately, `P2PFused` uses direct `st.release.sys` to receiver HBM while `StagedHostDMA`
      uses the coherent mapped-host edge).
    Abort scope (`R1-02`):
    - `tp_single_batch_dma_hazard_free` proves RAW/WAR/WAW hazard freedom on **normal (non-aborted)
      execution**; on any collective timeout or rank abort, downstream kernels early-return via
      `d_local_abort[r]` and `tp_poison_monotone_fail_closed` guarantees fail-closed non-consumption. -/
inductive DirectHBSingle {tp : Nat} : SingleEventNode tp → SingleEventNode tp → Prop
  | comp_seq (L1 L2 : Nat) (r : Fin tp) (s1 s2 : Site) (k1 k2 : OpKind) :
      k1 ≠ .Dma → k2 ≠ .Dma →
      tsSingle ⟨L1, r, s1, k1⟩ < tsSingle ⟨L2, r, s2, k2⟩ →
      DirectHBSingle ⟨L1, r, s1, k1⟩ ⟨L2, r, s2, k2⟩
  | proj_ready (L : Nat) (r : Fin tp) (s : Site) :
      DirectHBSingle ⟨L, r, s, .Produce⟩ ⟨L, r, s, .Dma⟩
  | src_done (L : Nat) (r : Fin tp) (s : Site) :
      DirectHBSingle ⟨L, r, s, .Dma⟩ ⟨L + 1, r, s, .Produce⟩
  | peer_flag (L : Nat) (src dst : Fin tp) (s : Site) :
      src ≠ dst →
      DirectHBSingle ⟨L, src, s, .Dma⟩ ⟨L, dst, s, .Consume⟩

inductive HBSingle {tp : Nat} : SingleEventNode tp → SingleEventNode tp → Prop
  | step {a b} : DirectHBSingle a b → HBSingle a b
  | trans {a b c} : HBSingle a b → HBSingle b c → HBSingle a c

theorem directHBSingle_ts_lt {tp : Nat} {a b : SingleEventNode tp} (h : DirectHBSingle a b) :
    tsSingle a < tsSingle b := by
  cases h with
  | comp_seq _ _ _ _ _ _ _ _ _ hlt => exact hlt
  | proj_ready L r s => cases s <;> simp [tsSingle, opSlotSingle]
  | src_done L r s => cases s <;> simp [tsSingle, opSlotSingle] <;> omega
  | peer_flag L src dst s _ => cases s <;> simp [tsSingle, opSlotSingle]

theorem hbSingle_acyclic {tp : Nat} {a b : SingleEventNode tp} (h : HBSingle a b) :
    tsSingle a < tsSingle b := by
  induction h with
  | step h => exact directHBSingle_ts_lt h
  | trans _ _ ih1 ih2 => omega

theorem compSingle_hb {tp : Nat} (L1 L2 : Nat) (r : Fin tp) (s1 s2 : Site) (k1 k2 : OpKind)
    (hk1 : k1 ≠ .Dma) (hk2 : k2 ≠ .Dma)
    (hlt : tsSingle (⟨L1, r, s1, k1⟩ : SingleEventNode tp) < tsSingle ⟨L2, r, s2, k2⟩) :
    HBSingle ⟨L1, r, s1, k1⟩ ⟨L2, r, s2, k2⟩ :=
  HBSingle.step (DirectHBSingle.comp_seq L1 L2 r s1 s2 k1 k2 hk1 hk2 hlt)

/-- Single-batch (A-only, eager/prefill/mixed/overlap-off) PeerDMA buffer hazard-freedom theorem:
    Proves RAW/WAR/WAW hazard freedom on **normal (non-aborted) execution** (on any rank abort
    or timeout, `d_local_abort[r]` skips downstream consumption and `tp_poison_monotone_fail_closed`
    guarantees fail-closed non-consumption across both pipeline slots).
    With split `O` and `D` source/receive buffers and no microbatch `B`, every RAW, sender-WAR,
    receiver-WAR (transitively closed across `O <-> D` via distinct peers `src ≠ dst`), and WAW
    hazard is eliminated across all layers `L -> L+1`. -/
theorem tp_single_batch_dma_hazard_free {tp : Nat} (L : Nat) (src dst : Fin tp) (s : Site) :
    -- (1) RAW on Src (strictly proj_ready + comp_seq, NO self peer_flag)
    HBSingle ⟨L, src, s, .Produce⟩ ⟨L, src, s, .Dma⟩ ∧
    HBSingle ⟨L, src, s, .Produce⟩ ⟨L, src, s, .Consume⟩ ∧
    -- (2) Sender WAR on Src
    HBSingle ⟨L, src, s, .Dma⟩ ⟨L + 1, src, s, .Produce⟩ ∧
    HBSingle ⟨L, src, s, .Consume⟩ ⟨L + 1, src, s, .Produce⟩ ∧
    -- (3) RAW on Recv (strictly distinct peer ranks src ≠ dst)
    (src ≠ dst → HBSingle ⟨L, src, s, .Dma⟩ ⟨L, dst, s, .Consume⟩) ∧
    -- (4) Receiver WAR on Recv (strictly distinct peer ranks src ≠ dst, transitive cross-rank closure)
    (src ≠ dst → HBSingle ⟨L, dst, s, .Consume⟩ ⟨L + 1, src, s, .Dma⟩) ∧
    -- (5) WAW on Src and Recv
    HBSingle ⟨L, src, s, .Produce⟩ ⟨L + 1, src, s, .Produce⟩ ∧
    HBSingle ⟨L, src, s, .Dma⟩ ⟨L + 1, src, s, .Dma⟩ := by
  have hraw_dma : HBSingle ⟨L, src, s, .Produce⟩ ⟨L, src, s, .Dma⟩ :=
    HBSingle.step (DirectHBSingle.proj_ready L src s)
  have hwar_dma : HBSingle ⟨L, src, s, .Dma⟩ ⟨L + 1, src, s, .Produce⟩ :=
    HBSingle.step (DirectHBSingle.src_done L src s)
  refine .intro hraw_dma (.intro ?_ (.intro hwar_dma (.intro ?_ (.intro (fun hne => HBSingle.step
    (DirectHBSingle.peer_flag L src dst s hne)) (.intro ?_ (.intro (HBSingle.trans hraw_dma hwar_dma)
    (HBSingle.trans hwar_dma (HBSingle.step (DirectHBSingle.proj_ready (L + 1) src s)))))))))
  . exact compSingle_hb L L src s s .Produce .Consume (by decide) (by decide)
      (by cases s <;> simp [tsSingle, opSlotSingle])
  . exact compSingle_hb L (L + 1) src s s .Consume .Produce (by decide) (by decide)
      (by cases s <;> simp [tsSingle, opSlotSingle] <;> omega)
  . intro hne
    cases s with
    | O =>
      exact HBSingle.trans (compSingle_hb L L dst .O .D .Consume .Produce (by decide) (by decide)
        (by simp [tsSingle, opSlotSingle])) (HBSingle.trans (HBSingle.step (DirectHBSingle.proj_ready L dst .D))
        (HBSingle.trans (HBSingle.step (DirectHBSingle.peer_flag L dst src .D (Ne.symm hne))) (HBSingle.trans
        (compSingle_hb L (L + 1) src .D .O .Consume .Produce (by decide) (by decide)
        (by simp [tsSingle, opSlotSingle]; omega))
        (HBSingle.step (DirectHBSingle.proj_ready (L + 1) src .O)))))
    | D =>
      exact HBSingle.trans (compSingle_hb L (L + 1) dst .D .O .Consume .Produce (by decide) (by decide)
        (by simp [tsSingle, opSlotSingle]; omega))
        (HBSingle.trans (HBSingle.step (DirectHBSingle.proj_ready (L + 1) dst .O))
        (HBSingle.trans (HBSingle.step (DirectHBSingle.peer_flag (L + 1) dst src .O (Ne.symm hne))) (HBSingle.trans
        (compSingle_hb (L + 1) (L + 1) src .O .D .Consume .Produce (by decide) (by decide)
        (by simp [tsSingle, opSlotSingle]))
        (HBSingle.step (DirectHBSingle.proj_ready (L + 1) src .D)))))

/-! ### 3.2 Cross-Step CUDA Graph Replay Epoch Monotonicity & Wraparound Stale-Flag Rejection -/

/-- Exact device epoch counter value signaled and waited on at replay `k` (`k = 0, 1, ...`)
    and layer `L` (`0 ≤ L < numLayers`), after quiescent post-capture zero-reset (`d_epoch = 0`,
    `h_dma_flags = 0`). Notice `dmaEpochAt numLayers k L = globalLayer + 1` where
    `globalLayer = k * numLayers + L`, linking cross-replay boundaries directly into
    `tp_mb2_dag_hazard_free` and `tp_single_batch_dma_hazard_free`. -/
def dmaEpochAt (numLayers k L : Nat) : Nat :=
  k * numLayers + L + 1

/-- Device-side counter advancement across `n` consecutive layers within one graph replay. -/
def advanceLayers (ep : Nat) : Nat → Nat
  | 0     => ep
  | n + 1 => advanceLayers (ep + 1) n

theorem advanceLayers_eq (ep n : Nat) : advanceLayers ep n = ep + n := by
  induction n generalizing ep with
  | zero => simp [advanceLayers]
  | succ m ih =>
    simp only [advanceLayers]
    rw [ih]
    omega

/-- Within a single replay `k`, earlier layers `L1 < L2 < numLayers` have strictly smaller epochs
    and are rejected by `u32Ge` across arbitrary `2^32` wraparounds. -/
theorem dmaEpochAt_same_replay_monotone (numLayers k L1 L2 : Nat)
    (hsmall : numLayers ≤ HALF32) (hlt : L1 < L2) (hL2 : L2 < numLayers) :
    dmaEpochAt numLayers k L1 < dmaEpochAt numLayers k L2 ∧
    u32Ge (dmaEpochAt numLayers k L1) (dmaEpochAt numLayers k L2) = false := by
  refine ⟨by unfold dmaEpochAt; omega, ?_⟩
  rw [tp_u32_wrap_order_sound (dmaEpochAt numLayers k L1) (dmaEpochAt numLayers k L2)]
  · have hnot : ¬ (dmaEpochAt numLayers k L2 ≤ dmaEpochAt numLayers k L1) := by
      unfold dmaEpochAt; omega
    simp [hnot]
  · unfold dmaEpochAt HALF32 at *; omega
  · unfold dmaEpochAt HALF32 at *; omega

/-- Cross-step CUDA Graph replay epoch monotonicity theorem:
    With per-rank device epoch counters incremented on every layer and replay (starting from
    quiescent post-capture zero-reset `0`, with step-completion fence `ev_done[0..tp-1][slot]`
    bounding replay skew to adjacent replays):
    For any `numLayers > 0` with `2 * numLayers ≤ HALF32`, any replay `k`, and any layers
    `L_prev < numLayers`, `L_next < numLayers`:
      (1) Replay `k+1`'s expected epoch at `L_next` is strictly greater than replay `k`'s
          signaled epoch at `L_prev` (and replay `k`'s final layer `numLayers - 1` advances by
          exactly `+1` into replay `k+1`'s layer `0`).
      (2) Post-capture zero-reset flag `0` is strictly below replay `0`'s expected epoch and
          rejected by `u32Ge`.
      (3) `u32Ge` rejects EVERY stale flag from replay `k` when waiting in replay `k+1`,
          across arbitrary `2^32` wraparounds!
      (4) `u32Ge` accepts replay `k+1`'s freshly signaled epoch across arbitrary `2^32` wraparounds!
      (5) Executing `numLayers` layers advances the device counter cleanly from `k * numLayers`
          to `(k + 1) * numLayers`. -/
theorem tp_dma_replay_epoch_monotone (numLayers k L_prev L_next : Nat)
    (hNL : 0 < numLayers) (hsmall : 2 * numLayers ≤ HALF32)
    (hLp : L_prev < numLayers) (hLn : L_next < numLayers) :
    dmaEpochAt numLayers k L_prev < dmaEpochAt numLayers (k + 1) L_next ∧
    dmaEpochAt numLayers k (numLayers - 1) + 1 = dmaEpochAt numLayers (k + 1) 0 ∧
    (0 < dmaEpochAt numLayers 0 L_next ∧ u32Ge 0 (dmaEpochAt numLayers 0 L_next) = false) ∧
    u32Ge (dmaEpochAt numLayers k L_prev) (dmaEpochAt numLayers (k + 1) L_next) = false ∧
    u32Ge (dmaEpochAt numLayers (k + 1) L_next) (dmaEpochAt numLayers (k + 1) L_next) = true ∧
    advanceLayers (k * numLayers) numLayers = (k + 1) * numLayers := by
  have hmul : (k + 1) * numLayers = k * numLayers + numLayers := by
    rw [Nat.add_mul, Nat.one_mul]
  have hlt : dmaEpochAt numLayers k L_prev < dmaEpochAt numLayers (k + 1) L_next := by
    unfold dmaEpochAt; omega
  have hbound : dmaEpochAt numLayers k (numLayers - 1) + 1 = dmaEpochAt numLayers (k + 1) 0 := by
    unfold dmaEpochAt; omega
  have hzero_lt : 0 < dmaEpochAt numLayers 0 L_next := by
    unfold dmaEpochAt; omega
  have hzero_rej : u32Ge 0 (dmaEpochAt numLayers 0 L_next) = false := by
    rw [tp_u32_wrap_order_sound 0 (dmaEpochAt numLayers 0 L_next)]
    · have hnot : ¬ (dmaEpochAt numLayers 0 L_next ≤ 0) := by omega
      simp [hnot]
    · unfold dmaEpochAt HALF32 at *; omega
    · unfold dmaEpochAt HALF32 at *; omega
  have hstale_rej :
      u32Ge (dmaEpochAt numLayers k L_prev) (dmaEpochAt numLayers (k + 1) L_next) = false := by
    rw [tp_u32_wrap_order_sound (dmaEpochAt numLayers k L_prev) (dmaEpochAt numLayers (k + 1) L_next)]
    · have hnot : ¬ (dmaEpochAt numLayers (k + 1) L_next ≤ dmaEpochAt numLayers k L_prev) := by omega
      simp [hnot]
    · unfold dmaEpochAt HALF32 at *; omega
    · unfold dmaEpochAt HALF32 at *; omega
  have hfresh_ok :
      u32Ge (dmaEpochAt numLayers (k + 1) L_next) (dmaEpochAt numLayers (k + 1) L_next) = true := by
    rw [tp_u32_wrap_order_sound (dmaEpochAt numLayers (k + 1) L_next) (dmaEpochAt numLayers (k + 1) L_next)]
    · simp
    · unfold HALF32; omega
    · unfold HALF32; omega
  have hadv : advanceLayers (k * numLayers) numLayers = (k + 1) * numLayers := by
    rw [advanceLayers_eq, hmul]
  exact ⟨hlt, hbound, ⟨hzero_lt, hzero_rej⟩, hstale_rej, hfresh_ok, hadv⟩

/-! ## 4. Per-Slot Argmax & `h_sampled_shared` Buffer Reuse Safety (64-Bit Monotonic `step_gen`) -/

def U64_LIMIT  : Nat := 18446744073709551616  -- 2^64
def STEPS_1E14 : Nat := 100000000000000       -- 10^14

/-- Exact 64-bit monotonic readiness predicate `obs >= target` (NO 32-bit wraparound!).
    Models `ld.acquire.sys.global.u64(&h_argmax_flags[slot][r][row]) >= meta->step_gen`
    and `ld.acquire.sys.global.u64(&h_sampled_flag[slot]) >= meta->expected_prev_gen`
    (closes `R3-01` / `F21` / `R3-S01`). -/
def u64Ge (obs target : Nat) : Bool :=
  decide (target ≤ obs)

/-- Exact 64-bit monotonic `step_gen` stale-flag rejection theorem (`R3-01` / `F21` / `R3-S01`):
    For ANY prior 64-bit flag value `g_old < g_cur` with `g_cur < 2^64` (including untouched `0`,
    arbitrary skipped stochastic / zero-logit prefill steps, or `> 2^31` idle steps on a sparse
    high row `row`), the readiness predicate `g_cur ≤ g_old` is strictly `false` in both `Nat`
    and `UInt64`, while `g_cur ≤ g_cur` holds; and `g_cur < 2^64` holds across `>= 10^14` steps. -/
theorem tp_u64_gen_rejects_arbitrary_stale (g_old g_cur : Nat)
    (hlt : g_old < g_cur) (hu64 : g_cur < U64_LIMIT) :
    ¬ (g_cur ≤ g_old) ∧
    u64Ge g_old g_cur = false ∧
    ¬ (UInt64.ofNat g_cur ≤ UInt64.ofNat g_old) ∧
    u64Ge g_cur g_cur = true ∧
    (UInt64.ofNat g_cur ≤ UInt64.ofNat g_cur) := by
  have hnot : ¬ (g_cur ≤ g_old) := by omega
  have hge_false : u64Ge g_old g_cur = false := by
    unfold u64Ge; simp [hnot]
  have hge_true : u64Ge g_cur g_cur = true := by
    unfold u64Ge; simp
  have h_old_lt : g_old < UInt64.size := by
    unfold U64_LIMIT at hu64
    change g_old < 18446744073709551616
    omega
  have h_cur_lt : g_cur < UInt64.size := by
    unfold U64_LIMIT at hu64
    change g_cur < 18446744073709551616
    omega
  have h_old_nat : (UInt64.ofNat g_old).toNat = g_old := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h_old_lt]
  have h_cur_nat : (UInt64.ofNat g_cur).toNat = g_cur := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h_cur_lt]
  have hu64_not : ¬ (UInt64.ofNat g_cur ≤ UInt64.ofNat g_old) := by
    intro hle
    have hnat : (UInt64.ofNat g_cur).toNat ≤ (UInt64.ofNat g_old).toNat := hle
    rw [h_cur_nat, h_old_nat] at hnat
    omega
  have hu64_refl : UInt64.ofNat g_cur ≤ UInt64.ofNat g_cur :=
    Nat.le_refl (UInt64.ofNat g_cur).toNat
  exact ⟨hnot, hge_false, hu64_not, hge_true, hu64_refl⟩

/-- 64-bit generation headroom: for all step counts up to and beyond `10^14` steps
    (including slot-reuse generations `g + 1`, `g + 3`), `step_gen < 2^64` never wraps. -/
theorem tp_u64_gen_no_overflow_1e14 (g : Nat) (hg : g ≤ STEPS_1E14) :
    g + 1 < U64_LIMIT ∧ g + 3 < U64_LIMIT := by
  unfold STEPS_1E14 U64_LIMIT at *; omega

/-- Explicit sparse-row / untouched-zero / skipped-step instantiation:
    even when a sparse row `row` has been idle for `> 2^31` steps (or untouched at `0` while
    `g_cur > 2^31`, where 32-bit `u32Ge` would falsely accept!), 64-bit monotonic `u64Ge`
    rejects `g_old` unconditionally. -/
theorem tp_u64_gen_rejects_sparse_gt_2p31 (g_old g_cur : Nat)
    (hgap : HALF32 < g_cur - g_old) (hu64 : g_cur < U64_LIMIT) :
    ¬ (g_cur ≤ g_old) ∧
    u64Ge g_old g_cur = false ∧
    ¬ (UInt64.ofNat g_cur ≤ UInt64.ofNat g_old) := by
  have hlt : g_old < g_cur := by unfold HALF32 at hgap; omega
  have ⟨h1, h2, h3, _, _⟩ := tp_u64_gen_rejects_arbitrary_stale g_old g_cur hlt hu64
  exact ⟨h1, h2, h3⟩

/-- Per-slot, per-rank, per-row 64-bit monotonic argmax flag storage modeling
    `uint64_t h_argmax_flags[slot][r][row]`. Each CTA `row` of `k_local_argmax_row` writes ONLY
    its own `(slot, r, row)` 64-bit flag after writing `h_argmax_buf[slot][r][row]`. -/
structure ArgmaxFlagState (tp B : Nat) where
  flag : Fin 2 → Fin tp → Fin B → Nat

/-- CTA `row` on rank `r` executes `st.release.sys.global.u64` on `h_argmax_flags[slot][r][row] = gen`. -/
def signalRowFlag {tp B : Nat} (st : ArgmaxFlagState tp B)
    (slot : Fin 2) (r : Fin tp) (row : Fin B) (gen : Nat) : ArgmaxFlagState tp B :=
  { flag := fun s k j => if s = slot ∧ k = r ∧ j = row then gen else st.flag s k j }

/-- Single-CTA `k_reduce_global_argmax` 64-bit monotonic readiness predicate: EVERY rank `r` AND
    EVERY active row `row` must have published `>= gen` into `h_argmax_flags[slot][r][row]`. -/
def reduceReady {tp B : Nat} (st : ArgmaxFlagState tp B) (slot : Fin 2) (gen : Nat) : Prop :=
  ∀ (r : Fin tp) (row : Fin B), gen ≤ st.flag slot r row

theorem signalRowFlag_ne_row {tp B : Nat} (st : ArgmaxFlagState tp B)
    (slot : Fin 2) (r : Fin tp) (row0 j : Fin B) (gen : Nat) (hne : j ≠ row0) :
    (signalRowFlag st slot r row0 gen).flag slot r j = st.flag slot r j := by
  unfold signalRowFlag; simp [hne]

theorem signalRowFlag_ne_slot {tp B : Nat} (st : ArgmaxFlagState tp B)
    (slot slot' : Fin 2) (r k : Fin tp) (row0 j : Fin B) (gen : Nat) (hne : slot' ≠ slot) :
    (signalRowFlag st slot r row0 gen).flag slot' k j = st.flag slot' k j := by
  unfold signalRowFlag; simp [hne]

/-- Zero premature read from per-row 64-bit monotonic flag isolation (`R3-01` / `F21` / `R3-S01`):
    signaling row `row0` NEVER releases `k_reduce_global_argmax` to read any unready row `j ≠ row0`
    holding ANY prior 64-bit value `st.flag slot r j < gen` (untouched `0`, skipped stochastic
    steps, or `> 2^31` idle steps on sparse row `j`). -/
theorem signalRowFlag_no_premature_read {tp B : Nat} (st : ArgmaxFlagState tp B)
    (slot : Fin 2) (r : Fin tp) (row0 j : Fin B) (gen : Nat)
    (hne : j ≠ row0) (hstale : st.flag slot r j < gen) (hu64 : gen < U64_LIMIT) :
    ¬ (gen ≤ (signalRowFlag st slot r row0 gen).flag slot r j) ∧
    u64Ge ((signalRowFlag st slot r row0 gen).flag slot r j) gen = false ∧
    ¬ (UInt64.ofNat gen ≤ UInt64.ofNat ((signalRowFlag st slot r row0 gen).flag slot r j)) ∧
    ¬ reduceReady (signalRowFlag st slot r row0 gen) slot gen := by
  have heq := signalRowFlag_ne_row st slot r row0 j gen hne
  have ⟨hnot, hge, hu64_not, _, _⟩ := tp_u64_gen_rejects_arbitrary_stale (st.flag slot r j) gen hstale hu64
  refine ⟨by rw [heq]; exact hnot, by rw [heq]; exact hge, by rw [heq]; exact hu64_not, ?_⟩
  intro hready
  have hj := hready r j
  rw [heq] at hj
  exact hnot hj

/-- Event nodes for the 2-slot pipelined vocab-sharded sampling & `prev_out` forwarding lifecycle
    at step `g : Nat` (64-bit monotonic generation `gen = g + 1`, pipeline slot `slot = g % 2`):
    - `Embed g r`: `k_embed_tokens` on rank `r` (`compute_stream[r]`); for `g ≥ 1`, waits on
      64-bit `h_sampled_flag[(g - 1) % 2] >= g` and reads `h_sampled_shared[(g - 1) % 2]` (i.e. `slot ^ 1`).
    - `LocalArgmax g r row`: CTA `row` of `k_local_argmax_row` on rank `r`; writes
      `h_argmax_buf[g % 2][r][row]` and signals 64-bit `h_argmax_flags[g % 2][r][row] = g + 1`.
    - `ReduceArgmax g`: single-CTA `k_reduce_global_argmax` on rank `0`; waits on ALL 64-bit
      `h_argmax_flags[g % 2][0..tp-1][0..B-1] >= g + 1`, reads `h_argmax_buf[g % 2]`,
      writes `h_sampled_shared[g % 2]`, and signals 64-bit `h_sampled_flag[g % 2] = g + 1`.
    - `EvDone g r`: `ev_done[r][g % 2]` recorded on `compute_stream[r]` at step end.
    - `HostWait g`: `as_engine_wait_step` syncing ALL `ev_done[0..tp-1][g % 2]` before step `g + 2`
      reuses `slot = g % 2`. -/
inductive SampNode (tp B : Nat)
  | Embed        (g : Nat) (r : Fin tp)
  | LocalArgmax  (g : Nat) (r : Fin tp) (row : Fin B)
  | ReduceArgmax (g : Nat)
  | EvDone       (g : Nat) (r : Fin tp)
  | HostWait     (g : Nat)
deriving DecidableEq

/-- Logical timestamp embedding (stride 5 per step) certifying acyclicity of the 2-slot
    sampling + `prev_out` + `ev_done` DAG. -/
def sampTs {tp B : Nat} : SampNode tp B → Nat
  | .Embed g _          => 5 * g + 0
  | .LocalArgmax g _ _  => 5 * g + 1
  | .ReduceArgmax g     => 5 * g + 2
  | .EvDone g _         => 5 * g + 3
  | .HostWait g         => 5 * g + 4

/-- Direct happens-before edges of the 2-slot pipelined sampling & `prev_out` protocol
    (normal non-aborted execution; on abort, `tp_poison_monotone_fail_closed` blocks commit). -/
inductive SampDirectHB {tp : Nat} (B : Nat) (htp : 0 < tp) : SampNode tp B → SampNode tp B → Prop
  -- 1. Same-rank `compute_stream[r]`: Embed(g, r) -> LocalArgmax(g, r, row)
  | embed_to_local (g : Nat) (r : Fin tp) (row : Fin B) :
      SampDirectHB B htp (.Embed g r) (.LocalArgmax g r row)
  -- 2. Per-row 64-bit `h_argmax_flags[g%2][r][row]`: LocalArgmax(g, r, row) -> ReduceArgmax(g)
  | argmax_row_flag (g : Nat) (r : Fin tp) (row : Fin B) :
      SampDirectHB B htp (.LocalArgmax g r row) (.ReduceArgmax g)
  -- 3. Same-rank `compute_stream[r]`: LocalArgmax(g, r, row) -> EvDone(g, r)
  | local_to_done (g : Nat) (r : Fin tp) (row : Fin B) :
      SampDirectHB B htp (.LocalArgmax g r row) (.EvDone g r)
  -- 4. Rank-0 `compute_stream[0]`: ReduceArgmax(g) -> EvDone(g, rank 0)
  | reduce_to_done0 (g : Nat) :
      SampDirectHB B htp (.ReduceArgmax g) (.EvDone g ⟨0, htp⟩)
  -- 5. Host `as_engine_wait_step`: EvDone(g, r) -> HostWait(g) for EVERY rank r
  | done_to_host (g : Nat) (r : Fin tp) :
      SampDirectHB B htp (.EvDone g r) (.HostWait g)
  -- 6. Same-rank `compute_stream[r]` sequential execution across consecutive steps: EvDone(g, r) -> Embed(g+1, r)
  | done_to_next_embed (g : Nat) (r : Fin tp) :
      SampDirectHB B htp (.EvDone g r) (.Embed (g + 1) r)
  -- 7. 64-bit `h_sampled_flag[g%2]` publication edge: ReduceArgmax(g) -> Embed(g+1, r) on `slot ^ 1`
  | sampled_flag (g : Nat) (r : Fin tp) :
      SampDirectHB B htp (.ReduceArgmax g) (.Embed (g + 1) r)
  -- 8. Host slot-reuse gate (`ev_done[0..tp-1][slot]`): HostWait(g) -> Embed(g+2, r)
  | host_reuse_slot (g : Nat) (r : Fin tp) :
      SampDirectHB B htp (.HostWait g) (.Embed (g + 2) r)

inductive SampHB {tp : Nat} (B : Nat) (htp : 0 < tp) : SampNode tp B → SampNode tp B → Prop
  | step {a b} : SampDirectHB B htp a b → SampHB B htp a b
  | trans {a b c} : SampHB B htp a b → SampHB B htp b c → SampHB B htp a c

theorem sampDirectHB_ts_lt {tp B : Nat} {htp : 0 < tp} {a b : SampNode tp B}
    (h : SampDirectHB B htp a b) : sampTs a < sampTs b := by
  cases h <;> simp [sampTs] <;> omega

theorem sampHB_acyclic {tp B : Nat} {htp : 0 < tp} {a b : SampNode tp B}
    (h : SampHB B htp a b) : sampTs a < sampTs b := by
  induction h with
  | step h => exact sampDirectHB_ts_lt h
  | trans _ _ ih1 ih2 => omega

/-- 2-slot pipelined sampling & `h_sampled_shared` buffer reuse safety theorem (`R3-01` / `F21` / `R3-S01`):
    For EVERY world size `tp > 0`, batch size `B > 0`, step `g`, rank `r : Fin tp`, and row `row : Fin B`:
      (1) Zero premature read: signaling any row `row0` into 64-bit `h_argmax_flags[slot][r][row0]`
          leaves every `j ≠ row0` untouched and NEVER satisfies `reduceReady` (or `u64Ge`) while
          row `j` holds ANY prior generation `st.flag slot r j < g_cur` (`g_cur < 2^64`).
      (2) RAW on `h_argmax_buf[slot][r][row]`: `LocalArgmax(g, r, row)` -> `ReduceArgmax(g)`.
      (3) WAR on `h_argmax_buf[slot][r][row]` across slot reuse (`g -> g + 2`), gated by
          `ev_done[0..tp-1][slot]` (`HostWait g`): `ReduceArgmax(g)` -> `LocalArgmax(g + 2, r, row)`.
      (4) RAW on `h_sampled_shared[slot]` (`prev_out` handoff from `slot` to `slot ^ 1`):
          `ReduceArgmax(g)` -> `Embed(g + 1, r)`, with `slotOf g ≠ slotOf (g + 1)` and `slotOf g = slotOf (g + 2)`.
      (5) Zero overwrite (WAR) of `h_sampled_shared[slot]` while ANY rank `r`'s `slot ^ 1`
          `k_embed_tokens` is still reading it: `Embed(g + 1, r)` -> `ReduceArgmax(g + 2)`.
      (6) WAW on `h_argmax_buf[slot][r][row]` and `h_sampled_shared[slot]` across `g -> g + 2`.
      (7) 64-bit monotonic `step_gen` arbitrary stale-flag rejection (no 32-bit wraparound!):
          for ANY `g_old < g_cur < 2^64` (untouched `0`, skipped stochastic steps, or `> 2^31`
          idle steps on sparse row `row`), `¬ (g_cur ≤ g_old)`, `u64Ge g_old g_cur = false`,
          `¬ (UInt64.ofNat g_cur ≤ UInt64.ofNat g_old)`, `u64Ge g_cur g_cur = true`; and
          `g ≤ 10^14 → g + 3 < 2^64`. -/
theorem tp_sampling_slot_reuse_safe {tp B : Nat} (htp : 0 < tp)
    (g : Nat) (r : Fin tp) (row : Fin B) :
    -- (1) Zero premature read via per-row 64-bit argmax flags
    (∀ (st : ArgmaxFlagState tp B) (slot : Fin 2) (row0 j : Fin B) (g_cur : Nat),
      j ≠ row0 → st.flag slot r j < g_cur → g_cur < U64_LIMIT →
      (signalRowFlag st slot r row0 g_cur).flag slot r j = st.flag slot r j ∧
      ¬ (g_cur ≤ (signalRowFlag st slot r row0 g_cur).flag slot r j) ∧
      u64Ge ((signalRowFlag st slot r row0 g_cur).flag slot r j) g_cur = false ∧
      ¬ reduceReady (signalRowFlag st slot r row0 g_cur) slot g_cur) ∧
    -- (2) RAW on h_argmax_buf[slot][r][row]
    SampHB B htp (.LocalArgmax g r row) (.ReduceArgmax g) ∧
    -- (3) WAR on h_argmax_buf[slot][r][row] across slot reuse (gated by ev_done[0..tp-1][slot])
    SampHB B htp (.ReduceArgmax g) (.LocalArgmax (g + 2) r row) ∧
    -- (4) RAW on h_sampled_shared[slot] to next-step prev_out reader on slot ^ 1
    (SampHB B htp (.ReduceArgmax g) (.Embed (g + 1) r) ∧
      slotOf g ≠ slotOf (g + 1) ∧ slotOf g = slotOf (g + 2)) ∧
    -- (5) Zero overwrite (WAR) of h_sampled_shared[slot] while any rank's slot ^ 1 k_embed_tokens reads it
    SampHB B htp (.Embed (g + 1) r) (.ReduceArgmax (g + 2)) ∧
    -- (6) WAW on h_argmax_buf[slot][r][row] and h_sampled_shared[slot]
    (SampHB B htp (.LocalArgmax g r row) (.LocalArgmax (g + 2) r row) ∧
      SampHB B htp (.ReduceArgmax g) (.ReduceArgmax (g + 2))) ∧
    -- (7) 64-bit monotonic step_gen arbitrary stale-flag rejection + 10^14-step overflow freedom
    ((∀ g_old g_cur, g_old < g_cur → g_cur < U64_LIMIT →
        ¬ (g_cur ≤ g_old) ∧ u64Ge g_old g_cur = false ∧
        ¬ (UInt64.ofNat g_cur ≤ UInt64.ofNat g_old) ∧ u64Ge g_cur g_cur = true) ∧
      (g ≤ STEPS_1E14 → g + 3 < U64_LIMIT)) := by
  have h1 : ∀ (st : ArgmaxFlagState tp B) (slot : Fin 2) (row0 j : Fin B) (g_cur : Nat),
      j ≠ row0 → st.flag slot r j < g_cur → g_cur < U64_LIMIT →
      (signalRowFlag st slot r row0 g_cur).flag slot r j = st.flag slot r j ∧
      ¬ (g_cur ≤ (signalRowFlag st slot r row0 g_cur).flag slot r j) ∧
      u64Ge ((signalRowFlag st slot r row0 g_cur).flag slot r j) g_cur = false ∧
      ¬ reduceReady (signalRowFlag st slot r row0 g_cur) slot g_cur := by
    intro st slot row0 j g_cur hne hstale hu64
    have hnr := signalRowFlag_no_premature_read st slot r row0 j g_cur hne hstale hu64
    exact ⟨signalRowFlag_ne_row st slot r row0 j g_cur hne, hnr.1, hnr.2.1, hnr.2.2.2⟩
  have h2 : SampHB B htp (.LocalArgmax g r row) (.ReduceArgmax g) :=
    SampHB.step (SampDirectHB.argmax_row_flag g r row)
  have h3 : SampHB B htp (.ReduceArgmax g) (.LocalArgmax (g + 2) r row) :=
    SampHB.trans (SampHB.step (SampDirectHB.reduce_to_done0 g))
      (SampHB.trans (SampHB.step (SampDirectHB.done_to_host g ⟨0, htp⟩))
        (SampHB.trans (SampHB.step (SampDirectHB.host_reuse_slot g r))
          (SampHB.step (SampDirectHB.embed_to_local (g + 2) r row))))
  have h4_hb : SampHB B htp (.ReduceArgmax g) (.Embed (g + 1) r) :=
    SampHB.step (SampDirectHB.sampled_flag g r)
  have h4_disj : slotOf g ≠ slotOf (g + 1) := consecutive_epochs_disjoint_slots g
  have h4_same : slotOf g = slotOf (g + 2) := by unfold slotOf; omega
  have h5 : SampHB B htp (.Embed (g + 1) r) (.ReduceArgmax (g + 2)) :=
    SampHB.trans (SampHB.step (SampDirectHB.embed_to_local (g + 1) r row))
      (SampHB.trans (SampHB.step (SampDirectHB.local_to_done (g + 1) r row))
        (SampHB.trans (SampHB.step (SampDirectHB.done_to_next_embed (g + 1) r))
          (SampHB.trans (SampHB.step (SampDirectHB.embed_to_local (g + 2) r row))
            (SampHB.step (SampDirectHB.argmax_row_flag (g + 2) r row)))))
  have h6_arg : SampHB B htp (.LocalArgmax g r row) (.LocalArgmax (g + 2) r row) :=
    SampHB.trans h2 h3
  have h6_red : SampHB B htp (.ReduceArgmax g) (.ReduceArgmax (g + 2)) :=
    SampHB.trans h4_hb h5
  have h7_stale : ∀ g_old g_cur, g_old < g_cur → g_cur < U64_LIMIT →
      ¬ (g_cur ≤ g_old) ∧ u64Ge g_old g_cur = false ∧
      ¬ (UInt64.ofNat g_cur ≤ UInt64.ofNat g_old) ∧ u64Ge g_cur g_cur = true := by
    intro g_old g_cur hlt hu64
    have ⟨ha, hb, hc, hd, _⟩ := tp_u64_gen_rejects_arbitrary_stale g_old g_cur hlt hu64
    exact ⟨ha, hb, hc, hd⟩
  have h7_cap : g ≤ STEPS_1E14 → g + 3 < U64_LIMIT :=
    fun hg => (tp_u64_gen_no_overflow_1e14 g hg).2
  exact ⟨h1, h2, h3, ⟨h4_hb, h4_disj, h4_same⟩, h5, ⟨h6_arg, h6_red⟩, ⟨h7_stale, h7_cap⟩⟩

/-! ## 5. 2-Slot Pipelined Poison-Latch Admission (`InFlight` Rejection & `slot_logits_gen`) & Commit Safety -/

/-- Per-slot lifecycle status tracked by `EngineState` / `PoisonState` (closes `R3-04`). -/
inductive SlotState | Idle | InFlight | Done | Aborted deriving DecidableEq, Repr

/-- Opposite pipeline slot `slot ^ 1` in the 2-slot ring. -/
def otherSlot (slot : Fin 2) : Fin 2 :=
  ⟨(slot.val + 1) % 2, by omega⟩

theorem otherSlot_ne (slot : Fin 2) : otherSlot slot ≠ slot := by
  rcases slot with ⟨v, hv⟩
  intro h
  have hv' : (v + 1) % 2 = v := congrArg Fin.val h
  omega

/-- Engine admission & poison state tracking poison latch, collective abort flag, per-slot
    lifecycle status (`Idle | InFlight | Done | Aborted`), per-slot 64-bit `slot_logits_gen`,
    and monotonic `next_logits_gen`. -/
structure EngineState where
  poisoned      : Bool
  abortFlag     : Nat
  slots         : Fin 2 → SlotState
  slotLogitsGen : Fin 2 → Nat
  nextLogitsGen : Nat

abbrev PoisonState := EngineState

/-- Admission gate (`R3-04`):
    1. Rejects and latches `poisoned := true` if `st.poisoned ∨ st.abortFlag ≠ 0`.
    2. Rejects launching into any slot whose status is `InFlight` (or `Aborted`), leaving
       the in-flight slot and its `slot_logits_gen` completely untouched!
    3. Rejects `needsPrevOut = true` if the opposite slot `slot ^ 1` has `slot_logits_gen == 0`.
    4. Otherwise marks `slot` as `InFlight` and advances `slot_logits_gen[slot]` monotonically
       (or clears it to `0` on zero-logit chunked-prefill steps with `hasLogits = false`). -/
def admitLaunch (st : EngineState) (slot : Fin 2)
    (hasLogits : Bool := true) (needsPrevOut : Bool := false) : EngineState × Bool :=
  if st.poisoned ∨ st.abortFlag ≠ 0 then
    ({ st with poisoned := true }, false)
  else if st.slots slot = .InFlight ∨ st.slots slot = .Aborted then
    (st, false)
  else if needsPrevOut ∧ st.slotLogitsGen (otherSlot slot) = 0 then
    (st, false)
  else
    let newGen := if hasLogits then st.nextLogitsGen + 1 else 0
    let newNext := if hasLogits then st.nextLogitsGen + 1 else st.nextLogitsGen
    ({ st with
       slots := fun i => if i = slot then .InFlight else st.slots i
       slotLogitsGen := fun i => if i = slot then newGen else st.slotLogitsGen i
       nextLogitsGen := newNext }, true)

/-- Failure on launch or collective abort poisons the engine irreversibly, invalidates BOTH
    pipeline slots to `Aborted`, and clears both `slot_logits_gen` entries to `0` so no
    in-flight `slot ^ 1` work can ever commit corrupted tokens or forward stale `prev_out`. -/
def onFailure (st : EngineState) (newAbort : Nat) : EngineState :=
  { poisoned      := true
    abortFlag     := max 1 (max st.abortFlag newAbort)
    slots         := fun _ => .Aborted
    slotLogitsGen := fun _ => 0
    nextLogitsGen := st.nextLogitsGen }

/-- Wait / poll commit gate: succeeds ONLY if `!st.poisoned ∧ st.abortFlag = 0 ∧ st.slots slot = .InFlight`,
    transitioning `slot` from `InFlight` to `Done` (leaving `slot_logits_gen` intact for `slot ^ 1`
    `prev_out` validation). On poison/abort, transitions `slot` to `Aborted` and zeroes `slot_logits_gen[slot]`. -/
def tryCommitWait (st : EngineState) (slot : Fin 2) : EngineState × Bool :=
  if st.poisoned ∨ st.abortFlag ≠ 0 then
    ({ st with
       poisoned := true
       slots := fun i => if i = slot then .Aborted else st.slots i
       slotLogitsGen := fun i => if i = slot then 0 else st.slotLogitsGen i }, false)
  else if st.slots slot = .InFlight then
    ({ st with slots := fun i => if i = slot then .Done else st.slots i }, true)
  else
    (st, false)

/-- Explicit `InFlight` slot-reuse rejection theorem (`R3-04`):
    (1) Whenever `st.slots slot = .InFlight`, `admitLaunch` unconditionally returns `false`,
        preserves `slots slot = .InFlight`, and preserves `slotLogitsGen slot` untouched.
    (2) Immediately after ANY admitted launch into `slot`, a second `admitLaunch` into the
        same `slot` without an intervening `tryCommitWait` is always rejected. -/
theorem tp_admit_rejects_inflight (st : EngineState) (slot : Fin 2)
    (hasLogits needsPrevOut : Bool) :
    (st.slots slot = .InFlight →
      (admitLaunch st slot hasLogits needsPrevOut).2 = false ∧
      (admitLaunch st slot hasLogits needsPrevOut).1.slots slot = .InFlight ∧
      (admitLaunch st slot hasLogits needsPrevOut).1.slotLogitsGen slot = st.slotLogitsGen slot) ∧
    (∀ hasLogits2 needsPrevOut2,
      (admitLaunch st slot hasLogits needsPrevOut).2 = true →
      let st1 := (admitLaunch st slot hasLogits needsPrevOut).1
      st1.slots slot = .InFlight ∧
      (admitLaunch st1 slot hasLogits2 needsPrevOut2).2 = false ∧
      (admitLaunch st1 slot hasLogits2 needsPrevOut2).1.slotLogitsGen slot = st1.slotLogitsGen slot) := by
  constructor
  · intro hinf
    unfold admitLaunch
    by_cases hp : st.poisoned ∨ st.abortFlag ≠ 0
    · simp [hp, hinf]
    · simp [hp, hinf]
  · intro hasLogits2 needsPrevOut2 hok
    unfold admitLaunch at hok
    by_cases hp : st.poisoned ∨ st.abortFlag ≠ 0
    · simp [hp] at hok
    · by_cases hs : st.slots slot = .InFlight ∨ st.slots slot = .Aborted
      · simp [hp, hs] at hok
      · by_cases hprev : needsPrevOut ∧ st.slotLogitsGen (otherSlot slot) = 0
        · simp [hp, hs, hprev] at hok
        . unfold admitLaunch; simp [hp, hs, hprev]

/-- `slot_logits_gen` validation & monotonicity theorem (`R3-04`):
    (1) Launching with `needsPrevOut = true` is rejected whenever `slot_logits_gen[slot ^ 1] = 0`.
    (2) Every admitted logits-producing launch (`hasLogits = true`) assigns a strictly positive,
        strictly increasing `slot_logits_gen[slot] = st.nextLogitsGen + 1` while leaving
        `slot_logits_gen[slot ^ 1]` untouched.
    (3) Every admitted zero-logit launch (`hasLogits = false`) sets `slot_logits_gen[slot] = 0`
        so a subsequent `slot ^ 1` launch with `needsPrevOut = true` is rejected. -/
theorem tp_admit_slot_logits_gen_safe (st : EngineState) (slot : Fin 2)
    (hasLogits needsPrevOut : Bool) :
    (st.slotLogitsGen (otherSlot slot) = 0 →
      (admitLaunch st slot hasLogits true).2 = false) ∧
    ((admitLaunch st slot true needsPrevOut).2 = true →
      let st1 := (admitLaunch st slot true needsPrevOut).1
      st1.slotLogitsGen slot = st.nextLogitsGen + 1 ∧
      0 < st1.slotLogitsGen slot ∧
      st1.slotLogitsGen (otherSlot slot) = st.slotLogitsGen (otherSlot slot)) ∧
    ((admitLaunch st slot false needsPrevOut).2 = true →
      let st1 := (admitLaunch st slot false needsPrevOut).1
      st1.slotLogitsGen slot = 0 ∧
      (admitLaunch st1 (otherSlot slot) hasLogits true).2 = false) := by
  have hrej_zero : ∀ (s : EngineState) (sl : Fin 2),
      s.slotLogitsGen (otherSlot sl) = 0 →
      (admitLaunch s sl hasLogits true).2 = false := by
    intro s sl hzero
    unfold admitLaunch
    by_cases hp : s.poisoned ∨ s.abortFlag ≠ 0
    · simp [hp]
    · by_cases hs : s.slots sl = .InFlight ∨ s.slots sl = .Aborted
      · simp [hp, hs]
      · simp [hp, hs, hzero]
  refine ⟨hrej_zero st slot, ?_, ?_⟩
  · intro hok
    unfold admitLaunch at hok
    by_cases hp : st.poisoned ∨ st.abortFlag ≠ 0
    · simp [hp] at hok
    · by_cases hs : st.slots slot = .InFlight ∨ st.slots slot = .Aborted
      · simp [hp, hs] at hok
      · by_cases hprev : needsPrevOut ∧ st.slotLogitsGen (otherSlot slot) = 0
        · simp [hp, hs, hprev] at hok
        · have hne : otherSlot slot ≠ slot := otherSlot_ne slot
          unfold admitLaunch
          simp [hp, hs, hprev, hne]
  · intro hok
    unfold admitLaunch at hok
    by_cases hp : st.poisoned ∨ st.abortFlag ≠ 0
    · simp [hp] at hok
    · by_cases hs : st.slots slot = .InFlight ∨ st.slots slot = .Aborted
      · simp [hp, hs] at hok
      · by_cases hprev : needsPrevOut ∧ st.slotLogitsGen (otherSlot slot) = 0
        · simp [hp, hs, hprev] at hok
        . have hother_inv : otherSlot (otherSlot slot) = slot := by
            apply Fin.ext; have := slot.isLt; simp [otherSlot]; omega
          have hzero : (admitLaunch st slot false needsPrevOut).1.slotLogitsGen slot = 0 := by
            unfold admitLaunch; simp [hp, hs, hprev]
          refine .intro hzero (hrej_zero _ (otherSlot slot) ?_)
          rw [hother_inv]; exact hzero

/-- Monotone fail-closed poison theorem cited in Section 7:
    Once `onFailure` runs (from ANY rank abort or launch error):
    (1) `poisoned` stays `true` irreversibly across future launches and waits;
    (2) Both slots are `Aborted` with `slot_logits_gen = 0`;
    (3) NO subsequent launch is admitted (`admitLaunch` returns `false`);
    (4) NO in-flight slot (including the other pipelined slot `slot ^ 1`) can commit (`tryCommitWait` returns `false`). -/
theorem tp_poison_monotone_fail_closed (st : EngineState) (code : Nat) (s1 s2 : Fin 2)
    (hasLogits : Bool := true) (needsPrevOut : Bool := false) :
    let st' := onFailure st code
    st'.poisoned = true ∧
    st'.slots s1 = .Aborted ∧
    st'.slotLogitsGen s1 = 0 ∧
    (admitLaunch st' s1 hasLogits needsPrevOut).2 = false ∧
    (admitLaunch st' s1 hasLogits needsPrevOut).1.poisoned = true ∧
    (tryCommitWait st' s2).2 = false ∧
    (tryCommitWait st' s2).1.poisoned = true := by
  simp [onFailure, admitLaunch, tryCommitWait]

end AlienServeScale.CollectiveProtocol
