/- Split Chase-Lev lock-free work-stealing deque formal safety verification (Proof #18):
   atomic-step sequentially consistent (SC) transition model of the bounded 256-slot
   power-of-2 ring buffer in `sched_tc`, 3-index split ownership (`CL_TOP <= CL_SPLIT <= CL_BOT`)
   with immediate publish on idle peers/preemption/delivery and reclaim-at-most-1 when peers are
   idle, locked overflow FIFO fallback for unbounded bursts, and the Dekker idle-sleeper wakeup
   protocol. Hardware memory barriers on x86-64 (`lock xchg`, TSO) and AArch64 (`stlr`/`ldar`/
   `dmb ish`/`ldaxr`/`stlxr`) are assumed to provide SC step ordering as in the other ACR proofs
   and are verified separately via `objdump` disassembly audit.
   Dependency-free Lean 4 (core Init only, no imports, no Lake, no Mathlib). 0 sorry, 0 axiom,
   0 admit, 0 native_decide, 0 partial, 0 unsafe.

   Sources modeled:
   - `src/xa_acr_compile.aln`: `xa-acr-cl-len-set-form`, `xa-acr-cl-owner-depth-form`,
     `xa-acr-cl-owner-empty-form`, `xa-acr-cl-push-ex-form`, `xa-acr-cl-pop-bottom-form`,
     `xa-acr-cl-pop-top-form`, `xa-acr-cl-drain-ovf-unlock-form`, `xa-acr-cl-steal-victim-form`.
   - `src/xa_acr_runtime_core.aln`: `rt_acr_wake_sleeping_peer`, `rt_acr_wake_sleeping_peer_io`,
     `rt_acr_peer_runnext_locked` (`CL_TOP < CL_SPLIT` scan), `rt_acr_runq_dec_locked`,
     `rt_acr_try_steal`.
   - `src/xa_acr_runtime_sched.aln`: `rt_acr_deliver_msg` (both the napper-gated local fast
     Chase-Lev path and locked delivery), `rt_acr_worker_entry` (split two-RMW napper-to-sleep
     protocol, departing-prober rescue scan, and `ran == 0` consumed-wake pass-on),
     `rt_acr_park_wait_io`.

   What is proved:
   1. `SchedTcLayout`: exact 64-byte aligned offsets for `CL_TOP`, `CL_STOLEN`, `CL_SPLIT`,
      `CL_BOT`, `CL_CTOP`, `CL_SKIP_EP`, and `CL_BUF[0..255]` inside `sched_tc` (131,072 B),
      strictly above old-gen magazines (`127936`) with zero overlap (`layout_in_bounds`,
      `layout_cacheline_aligned`, `layout_distinct_cachelines`, `buf_slot_in_bounds`,
      `buf_slot_distinct`).
   2. `SplitChaseLev`: atomic-step SC state machine (`CAP = 256`) with stalled thief
      snapshots `(tSnap, sSnap)` (modeling arbitrary scheduler delay between reading
      `CL_TOP`/`CL_SPLIT` and executing `cas(CL_TOP, t, t+1)`), unique monotonic actor tokens
      (handling index reuse across `push`/`pop`/`push` and ring-buffer wraparound), locked
      overflow FIFO fallback, and a shadow sequential deque `absQ`. One inductive invariant
      (`CLInv`) preserved by all 16 transitions (`step_preserves_inv`, `reachable_inv`):
      - Zero duplicate pops or steals across deque and overflow (`reachable_no_dup`),
      - Zero lost elements (`reachable_total_conserved`),
      - Bounded capacity and zero slot overwrite (`reachable_cap_bound`, `reachable_live_inj`),
      - Exact sequential deque linearizability (`reachable_linearizable`),
      - Owner fast-empty `cachedTop` soundness (`cachedTop_empty_sound`),
      - Winning thief CAS always claims an in-bounds live element (`thief_win_valid`).
   3. `SplitDekkerWake`: two genuine inductive transition-system proofs covering both Chase-Lev
      publication wakeup protocols:
      (a) Unconditional publish-on-idle-sleeper paths (spawn local, locked delivery, drain-ovf,
          `YIELD_PREEMPT` via `rt_acr_wake_sleeping_peer`): `DekStep` / `DekReach` / `DekInv`
          (`dek_step_preserves_inv`, `dek_reachable_inv`, `dekker_no_lost_wakeup`,
          `dekker_both_outcomes_reachable`, plus negative control `dekker_no_fence_loses_wakeup`).
      (b) Napper-gated local fast Chase-Lev publication (`rt_acr_deliver_msg` local path and
          `rt_acr_wake_sleeping_peer_io`) paired with split two-RMW napper-to-sleep entry,
          departing-prober rescue (`napperLeaveToRun`), and `ran == 0` consumed-wake pass-on
          (`idleDispatchPassOn`), all scanning `CL_TOP < CL_SPLIT` in `rt_acr_peer_runnext_locked`:
          `NapperDekStep` / `NapperDekReach` / `NapperDekInv` (`napper_dek_step_preserves_inv`,
          `napper_dek_reachable_inv`, `napper_dekker_no_lost_wakeup`,
          `napper_dekker_zero_nappers_must_signal`, `napper_dekker_published_work_covered`,
          `napper_dekker_all_paths_reachable`, plus mutated negative controls
          `mut_napper_leave_without_cl_scan_strands_sleeper` and
          `mut_idle_passon_without_cl_scan_strands_sleeper`, and `decide`-verified concrete
          non-vacuity witnesses `wit_napper_dekker_*` / `wit_mut_napper_no_cl_scan_decide`).
   4. Mutated-transition negative controls starting from `Reachable` states proving non-vacuity:
      - `MutBatchCas2Step`: multi-element thief `cas(top, t, t+2)` breaks `listNodup`
        (`mut_batch_cas2_breaks_nodup`),
      - `MutNoFenceReclaimStep`: omitting the reclaim fence/CAS lets a concurrent thief win
        the same slot and breaks `listNodup` (`mut_no_fence_breaks_nodup`),
      - `MutDropOnFullStep`: dropping a push at reachable `bot - top = 256` without overflow
        fallback breaks conservation (`mut_no_overflow_breaks_conservation`, `mut_drop_full_reachable`).
-/

namespace ChaseLevDequeSafety

-- ============================================================================
-- Section 1: Sched TC Memory Layout Safety (src/xa_acr_compile.aln)
-- ============================================================================

def clCap : Nat := 256
def clMask : Nat := 255
def schedTcSize : Nat := 131072
def oldMagEnd : Nat := 127936

def offClTop : Nat := 127936
def offClStolen : Nat := 127944
def offClSplit : Nat := 128000
def offClBot : Nat := 128064
def offClCtop : Nat := 128072
def offClSkipEp : Nat := 128080
def offClBuf : Nat := 128128
def offClBufEnd : Nat := offClBuf + clCap * 8

theorem clCap_pos : 0 < clCap := by decide

theorem clMask_eq : clMask = clCap - 1 := by decide

theorem layout_cacheline_aligned :
    offClTop % 64 = 0 ∧ offClSplit % 64 = 0 ∧ offClBot % 64 = 0 ∧ offClBuf % 64 = 0 := by
  decide

theorem layout_distinct_cachelines :
    offClTop / 64 < offClSplit / 64 ∧
    offClSplit / 64 < offClBot / 64 ∧
    offClBot / 64 < offClBuf / 64 := by
  decide

theorem layout_in_bounds :
    oldMagEnd ≤ offClTop ∧ offClStolen + 8 ≤ offClSplit ∧
    offClSplit + 8 ≤ offClBot ∧ offClSkipEp + 8 ≤ offClBuf ∧
    offClBufEnd ≤ schedTcSize := by
  decide

theorem buf_slot_in_bounds (idx : Nat) :
    offClBuf + (idx % clCap) * 8 + 8 ≤ offClBufEnd := by
  have h : idx % clCap < clCap := Nat.mod_lt idx clCap_pos
  unfold offClBufEnd
  omega

theorem buf_slot_distinct {i j : Nat} (hi : i < j) (hcap : j - i < clCap) :
    i % clCap ≠ j % clCap := by
  intro heq
  have h1 : i = clCap * (i / clCap) + i % clCap := (Nat.div_add_mod i clCap).symm
  have h2 : j = clCap * (j / clCap) + j % clCap := (Nat.div_add_mod j clCap).symm
  rcases Nat.lt_or_ge (i / clCap) (j / clCap) with hdiv | hge
  · have hstep : clCap * (i / clCap + 1) ≤ clCap * (j / clCap) :=
      Nat.mul_le_mul_left clCap hdiv
    have hmul : clCap * (i / clCap + 1) = clCap * (i / clCap) + clCap :=
      Nat.mul_succ clCap (i / clCap)
    omega
  · have hstep : clCap * (j / clCap) ≤ clCap * (i / clCap) :=
      Nat.mul_le_mul_left clCap hge
    omega

-- ============================================================================
-- Section 2: Ring-Buffer Slice, No-Duplicates & List Lemmas
-- ============================================================================

def bufWrite (f : Nat → Nat) (slot v : Nat) : Nat → Nat :=
  fun k => if k = slot then v else f k

theorem bufWrite_eq (f : Nat → Nat) (slot v : Nat) :
    bufWrite f slot v slot = v := by
  simp [bufWrite]

theorem bufWrite_ne (f : Nat → Nat) (slot v k : Nat) (h : k ≠ slot) :
    bufWrite f slot v k = f k := by
  simp [bufWrite, h]

def listNodup : List Nat → Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ listNodup xs

theorem listNodup_cons {x : Nat} {xs : List Nat} (hnot : x ∉ xs) (hnd : listNodup xs) :
    listNodup (x :: xs) :=
  ⟨hnot, hnd⟩

theorem listNodup_append_singleton {xs : List Nat} {x : Nat}
    (hnd : listNodup xs) (hnot : x ∉ xs) : listNodup (xs ++ [x]) := by
  induction xs with
  | nil =>
    constructor
    · intro hm; cases hm
    · trivial
  | cons hd tl ih =>
    have hhd_not : hd ∉ tl := hnd.1
    have htl_nd : listNodup tl := hnd.2
    have hne : hd ≠ x := fun heq => hnot (heq ▸ List.Mem.head _)
    have hx_not_tl : x ∉ tl := fun hm => hnot (List.Mem.tail _ hm)
    refine ⟨?_, ih htl_nd hx_not_tl⟩
    intro hm
    rcases List.mem_append.mp hm with h1 | h2
    · exact hhd_not h1
    · rcases List.mem_cons.mp h2 with heq | hnil
      · exact hne heq
      · cases hnil

/-- Materialize live ring-buffer slice `[lo .. lo + len)` in FIFO order (`top` to `bot - 1`). -/
def ringSlice (buf : Nat → Nat) (lo : Nat) : Nat → List Nat
  | 0 => []
  | k + 1 => buf (lo % clCap) :: ringSlice buf (lo + 1) k

theorem ringSlice_length (buf : Nat → Nat) (lo len : Nat) :
    (ringSlice buf lo len).length = len := by
  induction len generalizing lo with
  | zero => rfl
  | succ k ih => simp [ringSlice, ih]

theorem ringSlice_congr {f g : Nat → Nat} {lo len : Nat}
    (heq : ∀ i, lo ≤ i → i < lo + len → f (i % clCap) = g (i % clCap)) :
    ringSlice f lo len = ringSlice g lo len := by
  induction len generalizing lo with
  | zero => rfl
  | succ k ih =>
    simp only [ringSlice]
    have h0 : f (lo % clCap) = g (lo % clCap) := heq lo (Nat.le_refl lo) (by omega)
    rw [h0]
    congr 1
    apply ih
    intro i h1 h2
    exact heq i (by omega) (by omega)

theorem ringSlice_append_one (buf : Nat → Nat) (lo len : Nat) :
    ringSlice buf lo (len + 1) = ringSlice buf lo len ++ [buf ((lo + len) % clCap)] := by
  induction len generalizing lo with
  | zero => simp [ringSlice]
  | succ k ih =>
    simp only [ringSlice, List.cons_append]
    congr 1
    have h := ih (lo + 1)
    have hidx : lo + 1 + k = lo + (k + 1) := by omega
    rw [hidx] at h
    exact h

theorem ringSlice_cons_head (buf : Nat → Nat) (lo len : Nat) (hpos : 0 < len) :
    ringSlice buf lo len = buf (lo % clCap) :: ringSlice buf (lo + 1) (len - 1) := by
  cases len with
  | zero => omega
  | succ k => simp [ringSlice]

theorem ringSlice_snoc_tail (buf : Nat → Nat) (lo len : Nat) (hpos : 0 < len) :
    ringSlice buf lo len = ringSlice buf lo (len - 1) ++ [buf ((lo + (len - 1)) % clCap)] := by
  cases len with
  | zero => omega
  | succ k =>
    simpa using ringSlice_append_one buf lo k

-- ============================================================================
-- Section 3: Atomic-Step SC Split Chase-Lev State Machine & Overflow FIFO
-- ============================================================================

structure ThiefSnap where
  tSnap : Nat
  sSnap : Nat
  deriving DecidableEq

structure CLState where
  top : Nat
  split : Nat
  bot : Nat
  cachedTop : Nat
  buf : Nat → Nat
  nextId : Nat
  popped : List Nat
  ovf : List Nat
  absQ : List Nat

structure SysState where
  cl : CLState
  thieves : List ThiefSnap

def initSys : SysState :=
  { cl := {
      top := 0
      split := 0
      bot := 0
      cachedTop := 0
      buf := fun _ => 0
      nextId := 0
      popped := []
      ovf := []
      absQ := []
    }
    thieves := [] }

/-- Master inductive invariant of the 3-index Split Chase-Lev deque + overflow FIFO +
    stalled in-flight thief snapshots + shadow sequential deque `absQ` (SC atomic-step model). -/
structure CLInv (sys : SysState) : Prop where
  ct_le_top : sys.cl.cachedTop ≤ sys.cl.top
  top_le_split : sys.cl.top ≤ sys.cl.split
  split_le_bot : sys.cl.split ≤ sys.cl.bot
  cap_bound : sys.cl.bot - sys.cl.top ≤ clCap
  absQ_eq : sys.cl.absQ = ringSlice sys.cl.buf sys.cl.top (sys.cl.bot - sys.cl.top)
  live_lt : ∀ i, sys.cl.top ≤ i → i < sys.cl.bot → sys.cl.buf (i % clCap) < sys.cl.nextId
  live_inj : ∀ i j, sys.cl.top ≤ i → i < j → j < sys.cl.bot →
    sys.cl.buf (i % clCap) ≠ sys.cl.buf (j % clCap)
  ovf_lt : ∀ x, x ∈ sys.cl.ovf → x < sys.cl.nextId
  ovf_nodup : listNodup sys.cl.ovf
  live_disj_ovf : ∀ i, sys.cl.top ≤ i → i < sys.cl.bot → sys.cl.buf (i % clCap) ∉ sys.cl.ovf
  pop_lt : ∀ x, x ∈ sys.cl.popped → x < sys.cl.nextId
  pop_nodup : listNodup sys.cl.popped
  pop_disj_live : ∀ i, sys.cl.top ≤ i → i < sys.cl.bot → sys.cl.buf (i % clCap) ∉ sys.cl.popped
  pop_disj_ovf : ∀ x, x ∈ sys.cl.ovf → x ∉ sys.cl.popped
  total_conserved : sys.cl.popped.length + (sys.cl.bot - sys.cl.top) + sys.cl.ovf.length = sys.cl.nextId
  thief_bound : ∀ th, th ∈ sys.thieves →
    th.tSnap ≤ sys.cl.top ∧ (th.tSnap = sys.cl.top → th.tSnap < sys.cl.split)

theorem initSys_inv : CLInv initSys := by
  refine ⟨Nat.le_refl 0, Nat.le_refl 0, Nat.le_refl 0, by decide, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_⟩
  · intro i _ hlt; simp [initSys] at hlt
  · intro i j _ _ hlt; simp [initSys] at hlt
  · intro x hm; cases hm
  · trivial
  · intro i _ hlt; simp [initSys] at hlt
  · intro x hm; cases hm
  · trivial
  · intro i _ hlt; simp [initSys] at hlt
  · intro x hm; cases hm
  · intro th hm; cases hm

/-- All 16 atomic SC transitions of the Split Chase-Lev work-stealing deque, locked overflow FIFO,
    and concurrent stalled thieves (matching `src/xa_acr_compile.aln`). Immediate publish
    (`newSplit = bot + 1` / `newSplit = bot`) and reclaim-at-most-1 (`newSplit = split - 1`) are
    direct instances of `ownerPush`, `drainOverflowToCL`, `ownerPublishSplit`, and `ownerReclaimCase1`. -/
inductive CLStep : SysState → SysState → Prop where
  /-- Owner refreshes `cachedTop := load-acq(CL_TOP)`. -/
  | refreshCachedTop (sys : SysState) :
      CLStep sys { sys with cl := { sys.cl with cachedTop := sys.cl.top } }

  /-- Owner pushes fresh actor token `nextId` into `CL_BUF[bot % 256]` and increments `CL_BOT`
      (`bot - top < 256`). Publishes `CL_SPLIT = newSplit` (either `bot + 1` immediately on
      delivery/steal/idle-peer, `bot - 7` when private >= 16, or unchanged when busy). -/
  | ownerPush (sys : SysState) (newSplit : Nat)
      (hroom : sys.cl.bot - sys.cl.top < clCap)
      (hsp_lo : sys.cl.split ≤ newSplit)
      (hsp_hi : newSplit ≤ sys.cl.bot + 1) :
      CLStep sys
        { sys with
          cl := { sys.cl with
            split := newSplit
            bot := sys.cl.bot + 1
            buf := bufWrite sys.cl.buf (sys.cl.bot % clCap) sys.cl.nextId
            nextId := sys.cl.nextId + 1
            absQ := sys.cl.absQ ++ [sys.cl.nextId] } }

  /-- Owner spills fresh actor token `nextId` to locked overflow FIFO `w+8` when full (`bot - top = 256`). -/
  | ownerPushOverflow (sys : SysState)
      (hfull : sys.cl.bot - sys.cl.top = clCap) :
      CLStep sys
        { sys with
          cl := { sys.cl with
            nextId := sys.cl.nextId + 1
            ovf := sys.cl.ovf ++ [sys.cl.nextId] } }

  /-- Remote producer pushes fresh actor token `nextId` to locked overflow FIFO `w+8`. -/
  | remotePushOverflow (sys : SysState) :
      CLStep sys
        { sys with
          cl := { sys.cl with
            nextId := sys.cl.nextId + 1
            ovf := sys.cl.ovf ++ [sys.cl.nextId] } }

  /-- Owner or thief pops head actor `v` directly from locked overflow FIFO `w+8`. -/
  | popOverflow (sys : SysState) (v : Nat) (rest : List Nat)
      (hovf : sys.cl.ovf = v :: rest) :
      CLStep sys
        { sys with
          cl := { sys.cl with
            ovf := rest
            popped := v :: sys.cl.popped } }

  /-- Owner drains head actor `v` of locked overflow FIFO `w+8` into its own Split Chase-Lev deque
      (`xa-acr-cl-drain-ovf-unlock-form`, publishing `newSplit = bot + 1`). -/
  | drainOverflowToCL (sys : SysState) (v : Nat) (rest : List Nat) (newSplit : Nat)
      (hovf : sys.cl.ovf = v :: rest)
      (hroom : sys.cl.bot - sys.cl.top < clCap)
      (hsp_lo : sys.cl.split ≤ newSplit)
      (hsp_hi : newSplit ≤ sys.cl.bot + 1) :
      CLStep sys
        { sys with
          cl := { sys.cl with
            split := newSplit
            bot := sys.cl.bot + 1
            buf := bufWrite sys.cl.buf (sys.cl.bot % clCap) v
            ovf := rest
            absQ := sys.cl.absQ ++ [v] } }

  /-- Owner publishes private slots to thieves via `store-rel(CL_SPLIT, newSplit)` (`YIELD_PREEMPT` / idle peer). -/
  | ownerPublishSplit (sys : SysState) (newSplit : Nat)
      (hlo : sys.cl.split ≤ newSplit)
      (hhi : newSplit ≤ sys.cl.bot) :
      CLStep sys { sys with cl := { sys.cl with split := newSplit } }

  /-- Owner private fast-path pop (`CL_BOT > CL_SPLIT`): zero fence, zero lock, zero CAS. -/
  | ownerPopPrivate (sys : SysState)
      (hpriv : sys.cl.split < sys.cl.bot) :
      CLStep sys
        { sys with
          cl := { sys.cl with
            bot := sys.cl.bot - 1
            popped := sys.cl.buf ((sys.cl.bot - 1) % clCap) :: sys.cl.popped
            absQ := sys.cl.absQ.dropLast } }

  /-- Owner split reclaim Case 1 (`bot = split`, lowers `CL_SPLIT` to `newSplit`, fence,
      observes `top < newSplit`): reclaims `[newSplit .. split - 1]` (1 item when idle peers exist,
      up to 8 when all workers are busy) and pops `split - 1` with zero CAS. -/
  | ownerReclaimCase1 (sys : SysState) (newSplit : Nat)
      (hpriv_empty : sys.cl.bot = sys.cl.split)
      (hns_lt : newSplit < sys.cl.split)
      (ht_lt : sys.cl.top < newSplit) :
      CLStep sys
        { sys with
          cl := { sys.cl with
            split := newSplit
            bot := sys.cl.split - 1
            cachedTop := sys.cl.top
            popped := sys.cl.buf ((sys.cl.split - 1) % clCap) :: sys.cl.popped
            absQ := sys.cl.absQ.dropLast } }

  /-- Owner split reclaim Case 2 (`bot = split`, `newSplit <= top < split - 1`): leaves `top` public
      by setting `CL_SPLIT := top + 1`, reclaims `[top + 1 .. split - 1]` and pops `split - 1` with zero CAS. -/
  | ownerReclaimCase2 (sys : SysState) (newSplit : Nat)
      (hpriv_empty : sys.cl.bot = sys.cl.split)
      (hns_le : newSplit ≤ sys.cl.top)
      (ht_lt : sys.cl.top + 1 < sys.cl.split) :
      CLStep sys
        { sys with
          cl := { sys.cl with
            split := sys.cl.top + 1
            bot := sys.cl.split - 1
            cachedTop := sys.cl.top
            popped := sys.cl.buf ((sys.cl.split - 1) % clCap) :: sys.cl.popped
            absQ := sys.cl.absQ.dropLast } }

  /-- Owner split reclaim Case 3 (`bot = split`, `top = split - 1` last-element race): wins
      `cas(CL_TOP, top, top + 1)` and resets `split = bot = cachedTop = top + 1`. -/
  | ownerReclaimCase3Win (sys : SysState)
      (hpriv_empty : sys.cl.bot = sys.cl.split)
      (hlast : sys.cl.top + 1 = sys.cl.split) :
      CLStep sys
        { sys with
          cl := { sys.cl with
            top := sys.cl.top + 1
            split := sys.cl.top + 1
            bot := sys.cl.top + 1
            cachedTop := sys.cl.top + 1
            popped := sys.cl.buf (sys.cl.top % clCap) :: sys.cl.popped
            absQ := sys.cl.absQ.dropLast } }

  /-- Owner split reclaim Case 4 (`bot = split = top`): observes empty and refreshes `cachedTop`. -/
  | ownerReclaimEmpty (sys : SysState)
      (hempty : sys.cl.top = sys.cl.split)
      (hpriv_empty : sys.cl.bot = sys.cl.split) :
      CLStep sys { sys with cl := { sys.cl with cachedTop := sys.cl.top } }

  /-- Owner FIFO pop from top (`xa-acr-cl-pop-top-form`): single-element `cas(CL_TOP, top, top + 1)`. -/
  | ownerPopTop (sys : SysState)
      (hpub : sys.cl.top < sys.cl.split) :
      CLStep sys
        { sys with
          cl := { sys.cl with
            top := sys.cl.top + 1
            cachedTop := sys.cl.top + 1
            popped := sys.cl.buf (sys.cl.top % clCap) :: sys.cl.popped
            absQ := sys.cl.absQ.tail } }

  /-- Concurrent thief takes atomic SC snapshot `(CL_TOP, CL_SPLIT)` with `top < split`
      and may stall arbitrarily before executing `cas(CL_TOP, t, t + 1)`. -/
  | thiefSnapshot (sys : SysState)
      (hpub : sys.cl.top < sys.cl.split) :
      CLStep sys { sys with thieves := ⟨sys.cl.top, sys.cl.split⟩ :: sys.thieves }

  /-- Stalled thief succeeds `cas(CL_TOP, th.tSnap, th.tSnap + 1)` (`th.tSnap = sys.cl.top`). -/
  | thiefStealWin (sys : SysState) (pre post : List ThiefSnap) (th : ThiefSnap)
      (hmem : sys.thieves = pre ++ th :: post)
      (hcas : th.tSnap = sys.cl.top) :
      CLStep sys
        { cl := { sys.cl with
            top := sys.cl.top + 1
            popped := sys.cl.buf (th.tSnap % clCap) :: sys.cl.popped
            absQ := sys.cl.absQ.tail }
          thieves := pre ++ post }

  /-- Stalled thief fails `cas(CL_TOP, th.tSnap, th.tSnap + 1)` (`th.tSnap != sys.cl.top`) and aborts cleanly. -/
  | thiefStealAbort (sys : SysState) (pre post : List ThiefSnap) (th : ThiefSnap)
      (hmem : sys.thieves = pre ++ th :: post)
      (hne : th.tSnap ≠ sys.cl.top) :
      CLStep sys { sys with thieves := pre ++ post }

inductive Reachable : SysState → Prop where
  | init : Reachable initSys
  | step {s s' : SysState} : Reachable s → CLStep s s' → Reachable s'

-- Helper lemmas for inductive preservation
private theorem dropLast_append_singleton (xs : List Nat) (x : Nat) :
    (xs ++ [x]).dropLast = xs := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    cases tl with
    | nil => rfl
    | cons hd2 tl2 =>
      simp [List.dropLast]

private theorem mem_of_mem_remove {α : Type} {x y : α} {pre post : List α}
    (h : x ∈ pre ++ post) : x ∈ pre ++ y :: post := by
  induction pre with
  | nil => exact List.Mem.tail _ h
  | cons hd tl ih =>
    cases h with
    | head => exact List.Mem.head _
    | tail _ htl => exact List.Mem.tail _ (ih htl)

private theorem mem_split_mid {α : Type} {x : α} {pre post : List α} :
    x ∈ pre ++ x :: post := by
  induction pre with
  | nil => exact List.Mem.head _
  | cons _ _ ih => exact List.Mem.tail _ ih

private theorem ringSlice_push_eq (buf : Nat → Nat) (top bot v : Nat)
    (hle : top ≤ bot) (hroom : bot - top < clCap) :
    ringSlice (bufWrite buf (bot % clCap) v) top (bot + 1 - top) =
      ringSlice buf top (bot - top) ++ [v] := by
  have hlen : bot + 1 - top = (bot - top) + 1 := by omega
  rw [hlen, ringSlice_append_one]
  have hlast : top + (bot - top) = bot := by omega
  rw [hlast, bufWrite_eq]
  congr 1
  apply ringSlice_congr
  intro i h1 h2
  have hlt : i < bot := by omega
  have hdiff : bot - i < clCap := by omega
  exact bufWrite_ne buf (bot % clCap) v (i % clCap) (buf_slot_distinct hlt hdiff)

private theorem ringSlice_pop_bot_eq (buf : Nat → Nat) (top bot : Nat) (hlt : top < bot) :
    (ringSlice buf top (bot - top)).dropLast = ringSlice buf top (bot - 1 - top) := by
  have hpos : 0 < bot - top := by omega
  rw [ringSlice_snoc_tail buf top (bot - top) hpos, dropLast_append_singleton]
  have hsub : bot - top - 1 = bot - 1 - top := by omega
  rw [hsub]

private theorem ringSlice_pop_top_eq (buf : Nat → Nat) (top bot : Nat) (hlt : top < bot) :
    (ringSlice buf top (bot - top)).tail = ringSlice buf (top + 1) (bot - (top + 1)) := by
  have hpos : 0 < bot - top := by omega
  rw [ringSlice_cons_head buf top (bot - top) hpos]
  simp only [List.tail_cons]
  have hsub : bot - top - 1 = bot - (top + 1) := by omega
  rw [hsub]

private theorem CLInv.live_ne {s : SysState} (hinv : CLInv s) {i j : Nat} (hi1 : s.cl.top <= i)
    (hi2 : i < s.cl.bot) (hj1 : s.cl.top <= j) (hj2 : j < s.cl.bot) (hij : Not (i = j)) :
    Not (s.cl.buf (i % clCap) = s.cl.buf (j % clCap)) := by
  rcases Nat.lt_or_gt_of_ne hij with h | h
  . exact hinv.live_inj i j hi1 h hj2
  . exact fun e => hinv.live_inj j i hj1 h hi2 e.symm

-- Removing one live slot `p` (bottom or top) from the live range.
private theorem inv_pop {s : SysState} (hinv : CLInv s) (t' b' p ct sp : Nat) (absQ' : List Nat)
    (ths : List ThiefSnap) (hp1 : s.cl.top <= p) (hp2 : p < s.cl.bot) (ht : s.cl.top <= t')
    (hb : b' <= s.cl.bot) (hout : p < t' \/ b' <= p) (hlen : b' - t' + 1 = s.cl.bot - s.cl.top)
    (hct : ct <= t') (hts : t' <= sp) (hsb : sp <= b')
    (habs : absQ' = ringSlice s.cl.buf t' (b' - t'))
    (hth : forall th, List.Mem th ths -> th.tSnap <= t' /\ (th.tSnap = t' -> th.tSnap < sp)) :
    CLInv { cl := { s.cl with
      top := t', split := sp, bot := b', cachedTop := ct,
      popped := s.cl.buf (p % clCap) :: s.cl.popped, absQ := absQ' }, thieves := ths } := by
  have hc := hinv.total_conserved
  have hcap := hinv.cap_bound
  refine CLInv.mk hct hts hsb (by show b' - t' <= clCap; omega) habs
    (fun i (h1 : t' <= i) (h2 : i < b') => hinv.live_lt i (by omega) (by omega))
    (fun i j (h1 : t' <= i) h2 (h3 : j < b') => hinv.live_inj i j (by omega) h2 (by omega))
    hinv.ovf_lt hinv.ovf_nodup
    (fun i (h1 : t' <= i) (h2 : i < b') => hinv.live_disj_ovf i (by omega) (by omega))
    (fun x hx => ?_) (listNodup_cons (hinv.pop_disj_live p hp1 hp2) hinv.pop_nodup)
    (fun i (h1 : t' <= i) (h2 : i < b') hm => ?_) (fun x hx hm => ?_)
    (by show (s.cl.buf (p % clCap) :: s.cl.popped).length + (b' - t') + s.cl.ovf.length = _
        simp only [List.length_cons]; omega) hth
  . rcases List.mem_cons.mp hx with e | hx
    . rw [e]; exact hinv.live_lt p hp1 hp2
    . exact hinv.pop_lt x hx
  . rcases List.mem_cons.mp hm with e | hm
    . exact hinv.live_ne (by omega) (by omega) hp1 hp2 (by omega) e
    . exact hinv.pop_disj_live i (by omega) (by omega) hm
  . rcases List.mem_cons.mp hm with e | hm
    . rw [e] at hx; exact hinv.live_disj_ovf p hp1 hp2 hx
    . exact hinv.pop_disj_ovf x hx hm

-- Writing token `x` into slot `bot` (owner push or overflow drain).
private theorem inv_push_buf {s : SysState} (hinv : CLInv s) (x sp nid : Nat) (ovf' : List Nat)
    (hroom : s.cl.bot - s.cl.top < clCap) (hsp_lo : s.cl.split <= sp) (hsp_hi : sp <= s.cl.bot + 1)
    (hnid : s.cl.nextId <= nid) (hx : x < nid) (hxo : Not (List.Mem x ovf'))
    (hxp : Not (List.Mem x s.cl.popped))
    (hxl : forall i, s.cl.top <= i -> i < s.cl.bot -> Not (s.cl.buf (i % clCap) = x))
    (hol : forall y, List.Mem y ovf' -> y < nid) (hond : listNodup ovf')
    (hodl : forall i, s.cl.top <= i -> i < s.cl.bot -> Not (List.Mem (s.cl.buf (i % clCap)) ovf'))
    (hodp : forall y, List.Mem y ovf' -> Not (List.Mem y s.cl.popped))
    (hcons : s.cl.popped.length + (s.cl.bot - s.cl.top) + 1 + ovf'.length = nid) :
    CLInv { s with cl := { s.cl with
      split := sp, bot := s.cl.bot + 1, buf := bufWrite s.cl.buf (s.cl.bot % clCap) x,
      nextId := nid, ovf := ovf', absQ := s.cl.absQ ++ [x] } } := by
  have hle : s.cl.top <= s.cl.bot := Nat.le_trans hinv.top_le_split hinv.split_le_bot
  have hw : forall i, s.cl.top <= i -> i < s.cl.bot + 1 ->
      (i = s.cl.bot /\ bufWrite s.cl.buf (s.cl.bot % clCap) x (i % clCap) = x) \/
      (i < s.cl.bot /\ bufWrite s.cl.buf (s.cl.bot % clCap) x (i % clCap) = s.cl.buf (i % clCap)) := by
    intro i h1 h2
    by_cases heq : i = s.cl.bot
    . subst heq; exact Or.inl (And.intro rfl (bufWrite_eq _ _ _))
    . exact Or.inr (And.intro (by omega) (bufWrite_ne _ _ _ _ (buf_slot_distinct (by omega) (by omega))))
  refine CLInv.mk hinv.ct_le_top (Nat.le_trans hinv.top_le_split hsp_lo) hsp_hi
    (by show s.cl.bot + 1 - s.cl.top <= clCap; omega)
    (by show _ ++ _ = _; rw [hinv.absQ_eq, ringSlice_push_eq s.cl.buf s.cl.top s.cl.bot x hle hroom])
    (fun i (h1 : s.cl.top <= i) (h2 : i < s.cl.bot + 1) => ?_)
    (fun i j (h1 : s.cl.top <= i) h2 (h3 : j < s.cl.bot + 1) => ?_) hol hond
    (fun i (h1 : s.cl.top <= i) (h2 : i < s.cl.bot + 1) => ?_) (fun y hy => ?_) hinv.pop_nodup
    (fun i (h1 : s.cl.top <= i) (h2 : i < s.cl.bot + 1) => ?_) hodp ?_
    (fun th hm => And.intro (hinv.thief_bound th hm).1
      (fun e => Nat.lt_of_lt_of_le ((hinv.thief_bound th hm).2 e) hsp_lo))
  all_goals dsimp only
  . rcases hw i h1 h2 with h | h <;> rw [h.2]
    . exact hx
    . exact Nat.lt_of_lt_of_le (hinv.live_lt i h1 h.1) hnid
  . rcases hw j (by omega) h3 with h | h <;> rw [h.2] <;>
      rcases hw i h1 (by omega) with h' | h' <;> rw [h'.2]
    . omega
    . exact hxl i h1 h'.1
    . omega
    . exact hinv.live_inj i j h1 h2 h.1
  . rcases hw i h1 h2 with h | h <;> rw [h.2]
    . exact hxo
    . exact hodl i h1 h.1
  . exact Nat.lt_of_lt_of_le (hinv.pop_lt y hy) hnid
  . rcases hw i h1 h2 with h | h <;> rw [h.2]
    . exact hxp
    . exact hinv.pop_disj_live i h1 h.1
  . omega

private theorem inv_push_ovf {s : SysState} (hinv : CLInv s) :
    CLInv { s with cl := { s.cl with
      nextId := s.cl.nextId + 1, ovf := s.cl.ovf ++ [s.cl.nextId] } } := by
  have hnot_pop : Not (List.Mem s.cl.nextId s.cl.popped) :=
    fun hm => Nat.lt_irrefl _ (hinv.pop_lt _ hm)
  have hnd := listNodup_append_singleton hinv.ovf_nodup (fun hm => Nat.lt_irrefl _ (hinv.ovf_lt _ hm))
  refine { hinv with
    live_lt := fun i h1 h2 => Nat.lt_succ_of_lt (hinv.live_lt i h1 h2),
    ovf_lt := fun x hx => ?_, ovf_nodup := hnd, live_disj_ovf := fun i h1 h2 hm => ?_,
    pop_lt := fun x hx => Nat.lt_succ_of_lt (hinv.pop_lt x hx),
    pop_disj_ovf := fun x hx hm => ?_, total_conserved := ?_ }
  . rcases List.mem_append.mp hx with h | h
    . exact Nat.lt_succ_of_lt (hinv.ovf_lt x h)
    . rw [List.mem_singleton.mp h]; exact Nat.lt_succ_self _
  . rcases List.mem_append.mp hm with h | h
    . exact hinv.live_disj_ovf i h1 h2 h
    . exact Nat.ne_of_lt (hinv.live_lt i h1 h2) (List.mem_singleton.mp h)
  . rcases List.mem_append.mp hx with h | h
    . exact hinv.pop_disj_ovf x h hm
    . rw [List.mem_singleton.mp h] at hm; exact hnot_pop hm
  . have hc := hinv.total_conserved
    show _ + _ + (s.cl.ovf ++ [s.cl.nextId]).length = _
    simp only [List.length_append, List.length_singleton]; omega

theorem step_preserves_inv {s s' : SysState} (hinv : CLInv s) (hstep : CLStep s s') :
    CLInv s' := by
  have hc := hinv.total_conserved
  have h1 := hinv.ct_le_top
  have h2 := hinv.top_le_split
  have h3 := hinv.split_le_bot
  cases hstep with
  | refreshCachedTop => exact { hinv with ct_le_top := Nat.le_refl _ }
  | ownerReclaimEmpty _ _ => exact { hinv with ct_le_top := Nat.le_refl _ }
  | ownerPush newSplit hroom hsp_lo hsp_hi =>
    exact inv_push_buf hinv s.cl.nextId newSplit (s.cl.nextId + 1) s.cl.ovf hroom hsp_lo hsp_hi
      (Nat.le_succ _) (Nat.lt_succ_self _) (fun hm => Nat.lt_irrefl _ (hinv.ovf_lt _ hm))
      (fun hm => Nat.lt_irrefl _ (hinv.pop_lt _ hm)) (fun i h1 h2 => Nat.ne_of_lt (hinv.live_lt i h1 h2))
      (fun y hy => Nat.lt_succ_of_lt (hinv.ovf_lt y hy)) hinv.ovf_nodup hinv.live_disj_ovf
      hinv.pop_disj_ovf (by omega)
  | ownerPushOverflow _ => exact inv_push_ovf hinv
  | remotePushOverflow => exact inv_push_ovf hinv
  | popOverflow v rest hovf =>
    have hv_in : List.Mem v s.cl.ovf := by rw [hovf]; exact List.Mem.head _
    have hin : forall y, List.Mem y rest -> List.Mem y s.cl.ovf :=
      fun y hy => by rw [hovf]; exact List.Mem.tail _ hy
    have hnd_ovf := hinv.ovf_nodup
    rw [hovf] at hnd_ovf hc
    refine { hinv with
      ovf_lt := fun x hx => hinv.ovf_lt x (hin x hx), ovf_nodup := hnd_ovf.2,
      live_disj_ovf := fun i h1 h2 hm => hinv.live_disj_ovf i h1 h2 (hin _ hm),
      pop_lt := fun x hx => ?_, pop_nodup := listNodup_cons (hinv.pop_disj_ovf v hv_in) hinv.pop_nodup,
      pop_disj_live := fun i h1 h2 hm => ?_, pop_disj_ovf := fun x hx hm => ?_, total_conserved := ?_ }
    . rcases List.mem_cons.mp hx with e | e
      . rw [e]; exact hinv.ovf_lt v hv_in
      . exact hinv.pop_lt x e
    . rcases List.mem_cons.mp hm with e | e
      . exact hinv.live_disj_ovf i h1 h2 (by rw [e]; exact hv_in)
      . exact hinv.pop_disj_live i h1 h2 e
    . rcases List.mem_cons.mp hm with e | e
      . subst e; exact hnd_ovf.1 hx
      . exact hinv.pop_disj_ovf x (hin x hx) e
    . show List.length (v :: s.cl.popped) + _ + rest.length = _
      simp only [List.length_cons] at hc |-; omega
  | drainOverflowToCL v rest newSplit hovf hroom hsp_lo hsp_hi =>
    have hv_in : List.Mem v s.cl.ovf := by rw [hovf]; exact List.Mem.head _
    have hin : forall y, List.Mem y rest -> List.Mem y s.cl.ovf :=
      fun y hy => by rw [hovf]; exact List.Mem.tail _ hy
    have hnd_ovf := hinv.ovf_nodup
    rw [hovf] at hnd_ovf hc
    exact inv_push_buf hinv v newSplit s.cl.nextId rest hroom hsp_lo hsp_hi (Nat.le_refl _)
      (hinv.ovf_lt v hv_in) hnd_ovf.1 (hinv.pop_disj_ovf v hv_in)
      (fun i h1 h2 e => hinv.live_disj_ovf i h1 h2 (by rw [e]; exact hv_in))
      (fun y hy => hinv.ovf_lt y (hin y hy)) hnd_ovf.2
      (fun i h1 h2 hm => hinv.live_disj_ovf i h1 h2 (hin _ hm))
      (fun y hy => hinv.pop_disj_ovf y (hin y hy)) (by simp only [List.length_cons] at hc; omega)
  | ownerPublishSplit newSplit hlo hhi =>
    exact { hinv with
      top_le_split := Nat.le_trans hinv.top_le_split hlo, split_le_bot := hhi,
      thief_bound := fun th hm => And.intro (hinv.thief_bound th hm).1
        (fun e => Nat.lt_of_lt_of_le ((hinv.thief_bound th hm).2 e) hlo) }
  | ownerPopPrivate hpriv =>
    exact inv_pop hinv s.cl.top (s.cl.bot - 1) (s.cl.bot - 1) s.cl.cachedTop s.cl.split _ s.thieves
      (by omega) (by omega) (Nat.le_refl _) (by omega) (Or.inr (Nat.le_refl _)) (by omega) h1 h2
      (by omega) (by rw [hinv.absQ_eq, ringSlice_pop_bot_eq _ _ _ (by omega)]) hinv.thief_bound
  | ownerReclaimCase1 newSplit hpriv_empty hns_lt ht_lt =>
    exact inv_pop hinv s.cl.top (s.cl.split - 1) (s.cl.split - 1) s.cl.top newSplit _ s.thieves
      (by omega) (by omega) (Nat.le_refl _) (by omega) (Or.inr (Nat.le_refl _)) (by omega)
      (Nat.le_refl _) (by omega) (by omega)
      (by rw [hinv.absQ_eq, ringSlice_pop_bot_eq _ _ _ (by omega), hpriv_empty])
      (fun th hm => And.intro (hinv.thief_bound th hm).1 (fun e => by omega))
  | ownerReclaimCase2 newSplit hpriv_empty hns_le ht_lt =>
    exact inv_pop hinv s.cl.top (s.cl.split - 1) (s.cl.split - 1) s.cl.top (s.cl.top + 1) _
      s.thieves (by omega) (by omega) (Nat.le_refl _) (by omega) (Or.inr (Nat.le_refl _))
      (by omega) (Nat.le_refl _) (by omega) (by omega)
      (by rw [hinv.absQ_eq, ringSlice_pop_bot_eq _ _ _ (by omega), hpriv_empty])
      (fun th hm => And.intro (hinv.thief_bound th hm).1 (fun e => by omega))
  | ownerReclaimCase3Win hpriv_empty hlast =>
    refine inv_pop hinv (s.cl.top + 1) (s.cl.top + 1) s.cl.top (s.cl.top + 1) (s.cl.top + 1) _
      s.thieves (Nat.le_refl _) (by omega) (by omega) (by omega) (Or.inl (by omega)) (by omega)
      (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) ?_
      (fun th hm => And.intro (Nat.le_succ_of_le (hinv.thief_bound th hm).1)
        (fun e => by have := (hinv.thief_bound th hm).1; omega))
    rw [hinv.absQ_eq, ringSlice_pop_bot_eq _ _ _ (by omega)]
    have hz1 : s.cl.bot - 1 - s.cl.top = 0 := by omega
    rw [hz1, Nat.sub_self]; rfl
  | ownerPopTop hpub =>
    exact inv_pop hinv (s.cl.top + 1) s.cl.bot s.cl.top (s.cl.top + 1) s.cl.split _ s.thieves
      (Nat.le_refl _) (by omega) (by omega) (Nat.le_refl _) (Or.inl (by omega)) (by omega)
      (Nat.le_refl _) hpub h3 (by rw [hinv.absQ_eq, ringSlice_pop_top_eq _ _ _ (by omega)])
      (fun th hm => And.intro (Nat.le_succ_of_le (hinv.thief_bound th hm).1)
        (fun e => by have := (hinv.thief_bound th hm).1; omega))
  | thiefSnapshot hpub =>
    refine { hinv with thief_bound := fun th hm => ?_ }
    rcases List.mem_cons.mp hm with heq | htl
    . rw [heq]; exact And.intro (Nat.le_refl _) (fun _ => hpub)
    . exact hinv.thief_bound th htl
  | thiefStealWin pre post th hmem hcas =>
    have hth_in : List.Mem th s.thieves := by rw [hmem]; exact mem_split_mid
    have hpub : s.cl.top < s.cl.split := hcas ▸ (hinv.thief_bound th hth_in).2 hcas
    exact inv_pop hinv (s.cl.top + 1) s.cl.bot th.tSnap s.cl.cachedTop s.cl.split _ (pre ++ post)
      (by omega) (by omega) (by omega) (Nat.le_refl _) (Or.inl (by omega)) (by omega)
      (by omega) hpub h3 (by rw [hinv.absQ_eq, ringSlice_pop_top_eq _ _ _ (by omega)])
      (fun th2 hm2 => by
        have := (hinv.thief_bound th2 (by rw [hmem]; exact mem_of_mem_remove hm2)).1
        exact And.intro (Nat.le_succ_of_le this) (fun e => by omega))
  | thiefStealAbort pre post th hmem _ =>
    exact { hinv with
      thief_bound := fun th2 hm2 => hinv.thief_bound th2 (by rw [hmem]; exact mem_of_mem_remove hm2) }

-- ============================================================================
-- Section 4: Master Safety, Conservation, Linearizability & Fast-Empty Corollaries
-- ============================================================================

theorem reachable_inv {s : SysState} (hr : Reachable s) : CLInv s := by
  induction hr with
  | init => exact initSys_inv
  | step _ hstep ih => exact step_preserves_inv ih hstep

/-- Zero duplicate pops or steals across any interleaving of owner push/pop/reclaim/popTop,
    overflow spill/drain, and concurrent stalled thieves in the SC model. -/
theorem reachable_no_dup {s : SysState} (hr : Reachable s) : listNodup s.cl.popped :=
  (reachable_inv hr).pop_nodup

/-- Zero lost elements: every actor token pushed (deque or overflow) is either live in the
    Split Chase-Lev deque, waiting in the locked overflow FIFO, or popped exactly once. -/
theorem reachable_total_conserved {s : SysState} (hr : Reachable s) :
    s.cl.popped.length + (s.cl.bot - s.cl.top) + s.cl.ovf.length = s.cl.nextId :=
  (reachable_inv hr).total_conserved

/-- Bounded capacity: the Split Chase-Lev ring buffer never exceeds 256 live elements,
    preventing silent slot overwrite on any burst size (e.g. 100k-500k actors). -/
theorem reachable_cap_bound {s : SysState} (hr : Reachable s) :
    s.cl.bot - s.cl.top ≤ clCap :=
  (reachable_inv hr).cap_bound

/-- Exact linearizability against the shadow sequential deque `absQ`: at every reachable state,
    `absQ` equals the FIFO ring-buffer slice `[CL_TOP .. CL_BOT)`. -/
theorem reachable_linearizable {s : SysState} (hr : Reachable s) :
    s.cl.absQ = ringSlice s.cl.buf s.cl.top (s.cl.bot - s.cl.top) :=
  (reachable_inv hr).absQ_eq

/-- Distinct live positions in `[CL_TOP .. CL_BOT)` always hold distinct actor tokens. -/
theorem reachable_live_inj {s : SysState} (hr : Reachable s) :
    ∀ i j, s.cl.top ≤ i → i < j → j < s.cl.bot →
      s.cl.buf (i % clCap) ≠ s.cl.buf (j % clCap) :=
  (reachable_inv hr).live_inj

/-- Owner zero-fence fast-empty soundness (`xa-acr-cl-owner-empty-form` / `xa-acr-cl-pop-bottom-form`):
    whenever `CL_BOT <= CL_CTOP`, the deque is provably empty (`CL_TOP = CL_BOT`). -/
theorem cachedTop_empty_sound {s : SysState} (hr : Reachable s)
    (hle : s.cl.bot ≤ s.cl.cachedTop) : s.cl.top = s.cl.bot := by
  have hinv := reachable_inv hr
  have h1 := hinv.ct_le_top
  have h2 := hinv.top_le_split
  have h3 := hinv.split_le_bot
  omega

/-- Every winning thief CAS steals a strictly live, in-bounds element at the head of `absQ`. -/
theorem thief_win_valid {s : SysState} (hr : Reachable s)
    {th : ThiefSnap} (hm : th ∈ s.thieves) (hcas : th.tSnap = s.cl.top) :
    s.cl.top < s.cl.bot ∧
    s.cl.absQ = s.cl.buf (th.tSnap % clCap) :: ringSlice s.cl.buf (s.cl.top + 1) (s.cl.bot - s.cl.top - 1) := by
  have hinv := reachable_inv hr
  have hpub : s.cl.top < s.cl.split := hcas ▸ (hinv.thief_bound th hm).2 hcas
  have hlt : s.cl.top < s.cl.bot := Nat.lt_of_lt_of_le hpub hinv.split_le_bot
  refine ⟨hlt, ?_⟩
  rw [hinv.absQ_eq, hcas, ringSlice_cons_head s.cl.buf s.cl.top (s.cl.bot - s.cl.top) (by omega)]

/-- Every popped element is strictly disjoint from all remaining live deque and overflow elements. -/
theorem reachable_pop_disjoint_all {s : SysState} (hr : Reachable s) :
    (∀ i, s.cl.top ≤ i → i < s.cl.bot → s.cl.buf (i % clCap) ∉ s.cl.popped) ∧
    (∀ x, x ∈ s.cl.ovf → x ∉ s.cl.popped) :=
  ⟨(reachable_inv hr).pop_disj_live, (reachable_inv hr).pop_disj_ovf⟩

-- ============================================================================
-- Section 5: Transition-System Dekker Idle-Sleeper Wakeup Protocol
-- ============================================================================

/-- Owner program counter for the publish-on-idle-sleeper Dekker protocol
    (`xa-acr-cl-push-ex-form` / `xa-acr-cl-drain-ovf-unlock-form` / `YIELD_PREEMPT`
    paired with `rt_acr_wake_sleeping_peer`). -/
inductive OwnerPC where
  | idle
  | published
  | done
  deriving DecidableEq, Repr

/-- Idle peer worker program counter (`rt_acr_worker_entry` + `rt_acr_try_steal`). -/
inductive SleeperPC where
  | active
  | registered
  | probed (seenLen : Nat)
  | sleeping
  | awake
  deriving DecidableEq, Repr

/-- Joint state of the owner publish-and-wake path and an idle peer entering unbounded sleep. -/
structure DekState where
  top : Nat
  split : Nat
  bot : Nat
  extraSleepers : Nat
  ownerPC : OwnerPC
  sleeperPC : SleeperPC
  wakeSignaled : Bool
  deriving DecidableEq, Repr

/-- Total `acr_idle_sleepers` observed by `load-acq`. -/
def DekState.sleepers (s : DekState) : Nat :=
  (match s.sleeperPC with
   | .registered | .probed _ | .sleeping => 1
   | _ => 0) + s.extraSleepers

/-- Initial state before the owner publishes work to `CL_SPLIT` and before the peer registers sleep. -/
def DekInit (s : DekState) : Prop :=
  s.top = s.split ∧ s.split ≤ s.bot ∧ s.ownerPC = .idle ∧ s.sleeperPC = .active ∧ s.wakeSignaled = false

/-- Atomic SC steps of the publish-on-idle-sleeper Dekker wakeup protocol.
    Hardware StoreLoad fences (`rt_acr_wake_sleeping_peer` `(fence)` and `rt_acr_worker_entry`
    `xadd(acr_idle_sleepers, +1) + (fence)`) serialize publication before reading `sleepers`
    and registration before reading `CL_SPLIT - CL_TOP`. -/
inductive DekStep : DekState → DekState → Prop where
  /-- Owner pushes an actor and immediately publishes `CL_SPLIT := CL_BOT` (delivery / drain / idle peer). -/
  | ownerPushAndPublish (s : DekState) (h : s.ownerPC = .idle) :
      DekStep s { s with bot := s.bot + 1, split := s.bot + 1, ownerPC := .published }
  /-- Owner exposes already-private items (`split < bot`) via `store-rel(CL_SPLIT, bot)` (preempt / idle peer). -/
  | ownerPublishPending (s : DekState) (h : s.ownerPC = .idle) (hpriv : s.split < s.bot) :
      DekStep s { s with split := s.bot, ownerPC := .published }
  /-- Owner executes `(fence)` and reads `acr_idle_sleepers`, signaling a sleeper if nonzero. -/
  | ownerCheckSleepers (s : DekState) (h : s.ownerPC = .published) :
      DekStep s { s with
        ownerPC := .done
        wakeSignaled := s.wakeSignaled || decide (0 < s.sleepers) }
  /-- Idle peer executes `xadd(acr_idle_sleepers, +1)` + `(fence)`. -/
  | sleeperRegister (s : DekState) (h : s.sleeperPC = .active) :
      DekStep s { s with sleeperPC := .registered }
  /-- Idle peer probes `CL_SPLIT - CL_TOP` in `rt_acr_try_steal`. -/
  | sleeperProbe (s : DekState) (h : s.sleeperPC = .registered) :
      DekStep s { s with sleeperPC := .probed (s.split - s.top) }
  /-- Idle peer commits to unbounded `futex_wait` after observing empty public deque (`seenLen = 0`). -/
  | sleeperCommitSleep (s : DekState) (h : s.sleeperPC = .probed 0) :
      DekStep s { s with sleeperPC := .sleeping }
  /-- Idle peer aborts sleep after observing nonempty public deque (`seenLen > 0`). -/
  | sleeperAbortSleep (s : DekState) (n : Nat) (h : s.sleeperPC = .probed (n + 1)) :
      DekStep s { s with sleeperPC := .awake }
  /-- Sleeping peer wakes on `rt_acr_signal_sleeping_peer` (`wakeSignaled = true`). -/
  | sleeperWake (s : DekState) (h : s.sleeperPC = .sleeping) (hsig : s.wakeSignaled = true) :
      DekStep s { s with sleeperPC := .awake }
  /-- Another peer worker enters unbounded sleep. -/
  | extraSleeperJoin (s : DekState) :
      DekStep s { s with extraSleepers := s.extraSleepers + 1 }
  /-- Another peer worker leaves unbounded sleep. -/
  | extraSleeperLeave (s : DekState) (h : 0 < s.extraSleepers) :
      DekStep s { s with extraSleepers := s.extraSleepers - 1 }

inductive DekReach : DekState → Prop where
  | init {s : DekState} : DekInit s → DekReach s
  | step {s s' : DekState} : DekReach s → DekStep s s' → DekReach s'

/-- Inductive invariant of the publish-on-idle-sleeper Dekker wakeup protocol. -/
structure DekInv (s : DekState) : Prop where
  top_le_split : s.top ≤ s.split
  split_le_bot : s.split ≤ s.bot
  pub_vis : s.ownerPC ≠ .idle → s.top < s.split
  zero_probe_safe :
    (s.sleeperPC = .probed 0 ∨ s.sleeperPC = .sleeping) →
    (s.ownerPC = .idle ∨ s.ownerPC = .published ∨ s.wakeSignaled = true)

theorem dek_init_inv {s : DekState} (hi : DekInit s) : DekInv s := by
  obtain ⟨h1, h2, ho, hs, _⟩ := hi
  refine ⟨by omega, h2, ?_, ?_⟩
  · intro hne; exact absurd ho hne
  · intro hbad
    rcases hbad with h | h <;> rw [hs] at h <;> cases h

theorem dek_step_preserves_inv {s s' : DekState} (hinv : DekInv s) (hst : DekStep s s') :
    DekInv s' := by
  have h1 := hinv.top_le_split
  have h2 := hinv.split_le_bot
  have hp := hinv.pub_vis
  have hz := hinv.zero_probe_safe
  cases hst with
  | ownerPushAndPublish _ | ownerPublishPending _ _ =>
    exact DekInv.mk (by dsimp only; omega) (Nat.le_refl _) (fun _ => by dsimp only; omega)
      (fun _ => Or.inr (Or.inl rfl))
  | ownerCheckSleepers h =>
    refine DekInv.mk h1 h2 (fun _ => hp (by rw [h]; intro hc; cases hc)) (fun hbad => ?_)
    dsimp only at hbad |-
    have hsl : 0 < s.sleepers := by
      rcases hbad with hs | hs <;> simp [DekState.sleepers, hs] <;> omega
    exact Or.inr (Or.inr (by simp [hsl]))
  | sleeperProbe _ =>
    refine DekInv.mk h1 h2 hp (fun hbad => ?_)
    rcases hbad with e | e <;> dsimp only at e
    . injection e with e
      cases ho : s.ownerPC with
      | idle => exact Or.inl rfl
      | published | done => have hlt := hp (by rw [ho]; intro hc; cases hc); omega
    . cases e
  | sleeperRegister _ | sleeperAbortSleep _ _ | sleeperWake _ _ =>
    exact DekInv.mk h1 h2 hp (fun hbad => by rcases hbad with e | e <;> cases e)
  | sleeperCommitSleep h => exact DekInv.mk h1 h2 hp (fun _ => hz (Or.inl h))
  | extraSleeperJoin | extraSleeperLeave _ => exact DekInv.mk h1 h2 hp hz

theorem dek_reachable_inv {s : DekState} (hr : DekReach s) : DekInv s := by
  induction hr with
  | init hi => exact dek_init_inv hi
  | step _ hst ih => exact dek_step_preserves_inv ih hst

/-- **Dekker no-lost-wakeup (genuine transition-system theorem)**: in every reachable interleaving
    of `DekStep`, if the owner finished publishing + checking sleepers (`ownerPC = .done`) and the
    idle peer committed to unbounded sleep (`sleeperPC = .sleeping`), `wakeSignaled = true` MUST hold. -/
theorem dekker_no_lost_wakeup {s : DekState} (hr : DekReach s)
    (ho : s.ownerPC = .done) (hs : s.sleeperPC = .sleeping) :
    s.wakeSignaled = true := by
  have hsafe := (dek_reachable_inv hr).zero_probe_safe (Or.inr hs)
  rcases hsafe with h1 | h2 | h3
  · rw [ho] at h1; cases h1
  · rw [ho] at h2; cases h2
  · exact h3

/-- Non-vacuity witness for `SplitDekkerWake`: both interleaving outcomes are reachable from
    `DekInit`: (1) peer sees published work and aborts sleep without a signal, and
    (2) peer probes before publication, commits to sleep, and receives `wakeSignaled = true`. -/
theorem dekker_both_outcomes_reachable :
    (∃ s1, DekReach s1 ∧ s1.ownerPC = .done ∧ s1.sleeperPC = .awake ∧ s1.wakeSignaled = false) ∧
    (∃ s2, DekReach s2 ∧ s2.ownerPC = .done ∧ s2.sleeperPC = .sleeping ∧ s2.wakeSignaled = true) := by
  let s0 : DekState := ⟨0, 0, 0, 0, .idle, .active, false⟩
  have h0 : DekReach s0 := DekReach.init ⟨rfl, Nat.le_refl 0, rfl, rfl, rfl⟩
  -- Outcome 1: owner publishes and finishes while peer is still active; peer registers, probes 1, aborts.
  have h1a : DekReach ⟨0, 1, 1, 0, .published, .active, false⟩ :=
    DekReach.step h0 (DekStep.ownerPushAndPublish s0 rfl)
  have h1b : DekReach ⟨0, 1, 1, 0, .done, .active, false⟩ :=
    DekReach.step h1a (DekStep.ownerCheckSleepers _ rfl)
  have h1c : DekReach ⟨0, 1, 1, 0, .done, .registered, false⟩ :=
    DekReach.step h1b (DekStep.sleeperRegister _ rfl)
  have h1d : DekReach ⟨0, 1, 1, 0, .done, .probed 1, false⟩ :=
    DekReach.step h1c (DekStep.sleeperProbe _ rfl)
  have h1e : DekReach ⟨0, 1, 1, 0, .done, .awake, false⟩ :=
    DekReach.step h1d (DekStep.sleeperAbortSleep _ 0 rfl)
  -- Outcome 2: peer registers, probes 0, sleeps; owner publishes and checks sleepers -> wakeSignaled = true.
  have h2a : DekReach ⟨0, 0, 0, 0, .idle, .registered, false⟩ :=
    DekReach.step h0 (DekStep.sleeperRegister s0 rfl)
  have h2b : DekReach ⟨0, 0, 0, 0, .idle, .probed 0, false⟩ :=
    DekReach.step h2a (DekStep.sleeperProbe _ rfl)
  have h2c : DekReach ⟨0, 0, 0, 0, .idle, .sleeping, false⟩ :=
    DekReach.step h2b (DekStep.sleeperCommitSleep _ rfl)
  have h2d : DekReach ⟨0, 1, 1, 0, .published, .sleeping, false⟩ :=
    DekReach.step h2c (DekStep.ownerPushAndPublish _ rfl)
  have h2e : DekReach ⟨0, 1, 1, 0, .done, .sleeping, true⟩ :=
    DekReach.step h2d (DekStep.ownerCheckSleepers _ rfl)
  exact ⟨⟨_, h1e, rfl, rfl, rfl⟩, ⟨_, h2e, rfl, rfl, rfl⟩⟩

/-- Mutated Dekker transition modeling StoreLoad reordering when the owner omits `(fence)` and
    reads `acr_idle_sleepers` before `CL_SPLIT` becomes visible to the peer. -/
inductive MutDekNoFenceStep : DekState → DekState → Prop where
  | normal {s s' : DekState} : DekStep s s' → MutDekNoFenceStep s s'
  | ownerReadBeforePublish (s : DekState) (h : s.ownerPC = .idle) (hzero : s.sleepers = 0) :
      MutDekNoFenceStep s { s with ownerPC := .done, wakeSignaled := false }
  | ownerLatePublish (s : DekState) (h : s.ownerPC = .done) :
      MutDekNoFenceStep s { s with bot := s.bot + 1, split := s.bot + 1 }

inductive MutDekReach : DekState → Prop where
  | init {s : DekState} : DekInit s → MutDekReach s
  | step {s s' : DekState} : MutDekReach s → MutDekNoFenceStep s s' → MutDekReach s'

/-- Negative control for `SplitDekkerWake`: omitting the owner `(fence)` reaches a lost-wakeup
    state where work is published (`top < split`), the owner is `.done`, the peer is `.sleeping`,
    and `wakeSignaled = false`. -/
theorem dekker_no_fence_loses_wakeup :
    ∃ s, MutDekReach s ∧ s.top < s.split ∧ s.ownerPC = .done ∧
      s.sleeperPC = .sleeping ∧ s.wakeSignaled = false := by
  let s0 : DekState := ⟨0, 0, 0, 0, .idle, .active, false⟩
  have h0 : MutDekReach s0 := MutDekReach.init ⟨rfl, Nat.le_refl 0, rfl, rfl, rfl⟩
  have h1 : MutDekReach ⟨0, 0, 0, 0, .done, .active, false⟩ :=
    MutDekReach.step h0 (MutDekNoFenceStep.ownerReadBeforePublish s0 rfl rfl)
  have h2 : MutDekReach ⟨0, 0, 0, 0, .done, .registered, false⟩ :=
    MutDekReach.step h1 (MutDekNoFenceStep.normal (DekStep.sleeperRegister _ rfl))
  have h3 : MutDekReach ⟨0, 0, 0, 0, .done, .probed 0, false⟩ :=
    MutDekReach.step h2 (MutDekNoFenceStep.normal (DekStep.sleeperProbe _ rfl))
  have h4 : MutDekReach ⟨0, 0, 0, 0, .done, .sleeping, false⟩ :=
    MutDekReach.step h3 (MutDekNoFenceStep.normal (DekStep.sleeperCommitSleep _ rfl))
  have h5 : MutDekReach ⟨0, 1, 1, 0, .done, .sleeping, false⟩ :=
    MutDekReach.step h4 (MutDekNoFenceStep.ownerLatePublish _ rfl)
  exact ⟨_, h5, by decide, rfl, rfl, rfl⟩

-- ============================================================================
-- Section 5b: Napper-Gated Local Chase-Lev Publication & Departing-Prober Rescue
-- ============================================================================

/-- Owner program counter for the napper-gated local Chase-Lev publication path
    (`src/xa_acr_runtime_sched.aln:345-355` and `rt_acr_wake_sleeping_peer_io` at
    `src/xa_acr_runtime_core.aln:2139-2144`). Models two separate acquire loads
    after the StoreLoad `(fence)`: `acr_idle_nappers` first, then `acr_idle_sleepers`. -/
inductive NapperOwnerPC where
  | idle
  | published
  | readNappers (n : Nat)
  | done
  deriving DecidableEq, Repr

/-- Tracked idle peer program counter (`src/xa_acr_runtime_sched.aln:1052-1110`):
    models both a non-probing peer (`active -> enteringSleep`) and a probing napper
    splitting sleep entry into two RMWs (`napping -> nappingAndSleeper -> enteringSleep`)
    before executing `rt_acr_peer_runnext_locked` (`CL_TOP < CL_SPLIT` scan). -/
inductive NapperSleeperPC where
  | active
  | napping
  | nappingAndSleeper
  | enteringSleep
  | probed (seenLen : Nat)
  | sleeping
  | awake
  deriving DecidableEq, Repr

/-- Joint state of the napper-gated local Chase-Lev publisher, a tracked idle peer,
    and arbitrary background nappers (`extraNappers`) and sleepers (`extraSleepers`). -/
structure NapperDekState where
  top : Nat
  split : Nat
  bot : Nat
  extraNappers : Nat
  extraSleepers : Nat
  ownerPC : NapperOwnerPC
  sleeperPC : NapperSleeperPC
  wakeSignaled : Bool
  deriving DecidableEq, Repr

/-- Total `acr_idle_nappers` observed by `load-acq`. -/
def NapperDekState.nappers (s : NapperDekState) : Nat :=
  (match s.sleeperPC with
   | .napping | .nappingAndSleeper => 1
   | _ => 0) + s.extraNappers

/-- Total `acr_idle_sleepers` observed by `load-acq`. -/
def NapperDekState.sleepers (s : NapperDekState) : Nat :=
  (match s.sleeperPC with
   | .nappingAndSleeper | .enteringSleep | .probed _ | .sleeping => 1
   | _ => 0) + s.extraSleepers

/-- Initial state before the owner publishes work to `CL_SPLIT` and before the tracked
    peer registers unbounded sleep (starting either active or already probing). -/
def NapperDekInit (s : NapperDekState) : Prop :=
  s.top = s.split ∧
  s.split ≤ s.bot ∧
  s.ownerPC = .idle ∧
  (s.sleeperPC = .active ∨ s.sleeperPC = .napping) ∧
  s.wakeSignaled = false

/-- Atomic SC steps of the napper-gated local Chase-Lev publication & departing-prober
    rescue protocol (`src/xa_acr_runtime_sched.aln:345-355`, `:1089-1097`, `:1360-1367`,
    and `rt_acr_peer_runnext_locked` at `src/xa_acr_runtime_core.aln:2150-2162`). -/
inductive NapperDekStep : NapperDekState → NapperDekState → Prop where
  /-- Owner pushes an actor and publishes `CL_SPLIT := CL_BOT + 1` + `(fence)`. -/
  | ownerPushAndPublish (s : NapperDekState) (h : s.ownerPC = .idle) :
      NapperDekStep s { s with bot := s.bot + 1, split := s.bot + 1, ownerPC := .published }
  /-- Owner publishes already-private items (`split < bot`) via `store-rel(CL_SPLIT, bot)` + `(fence)`. -/
  | ownerPublishPending (s : NapperDekState) (h : s.ownerPC = .idle) (hpriv : s.split < s.bot) :
      NapperDekStep s { s with split := s.bot, ownerPC := .published }
  /-- Owner executes `load-acq(acr_idle_nappers)` after the StoreLoad `(fence)`. -/
  | ownerReadNappers (s : NapperDekState) (h : s.ownerPC = .published) :
      NapperDekStep s { s with ownerPC := .readNappers s.nappers }
  /-- Owner executes `load-acq(acr_idle_sleepers)` and signals iff `nappers == 0 ∧ sleepers > 0`. -/
  | ownerReadSleepers (s : NapperDekState) (n : Nat) (h : s.ownerPC = .readNappers n) :
      NapperDekStep s { s with
        ownerPC := .done
        wakeSignaled := s.wakeSignaled || (decide (n = 0) && decide (0 < s.sleepers)) }
  /-- Non-probing tracked peer executes `xadd(acr_idle_sleepers, +1)` + `(fence)`. -/
  | sleeperActiveRegister (s : NapperDekState) (h : s.sleeperPC = .active) :
      NapperDekStep s { s with sleeperPC := .enteringSleep }
  /-- Probing tracked peer RMW 1 (`sched.aln:1052-1054`): `xadd(acr_idle_sleepers, +1)` + `(fence)`
      while still counted in `acr_idle_nappers` (counted in BOTH `nappers` and `sleepers`). -/
  | sleeperNapperIncSleepers (s : NapperDekState) (h : s.sleeperPC = .napping) :
      NapperDekStep s { s with sleeperPC := .nappingAndSleeper }
  /-- Probing tracked peer RMW 2 (`sched.aln:1093-1096`): `set! probing 0; xadd(acr_idle_nappers, -1)`
      before calling `rt_acr_peer_runnext_locked`. -/
  | sleeperNapperDecNappers (s : NapperDekState) (h : s.sleeperPC = .nappingAndSleeper) :
      NapperDekStep s { s with sleeperPC := .enteringSleep }
  /-- Tracked peer calls `rt_acr_peer_runnext_locked`: `(fence)` + `load-acq(CL_TOP) < load-acq(CL_SPLIT)`. -/
  | sleeperProbeCl (s : NapperDekState) (h : s.sleeperPC = .enteringSleep) :
      NapperDekStep s { s with sleeperPC := .probed (s.split - s.top) }
  /-- Tracked peer commits to unbounded `futex_wait` ONLY when the deque probe is empty (`seenLen = 0`). -/
  | sleeperCommitSleep (s : NapperDekState) (h : s.sleeperPC = .probed 0) :
      NapperDekStep s { s with sleeperPC := .sleeping }
  /-- Tracked peer aborts unbounded sleep on non-empty public deque (`seenLen > 0`), setting `watch = 1`
      and re-entering `acr_idle_nappers` (`sched.aln:1097-1106`). -/
  | sleeperAbortToWatch (s : NapperDekState) (k : Nat) (h : s.sleeperPC = .probed (k + 1)) :
      NapperDekStep s { s with sleeperPC := .napping }
  /-- Tracked probing peer steals/dispatches an actor (`sched.aln:1360-1367`), decrementing `nappers`,
      fencing, scanning `CL_TOP < CL_SPLIT`, and signaling a sleeper if it was the last napper. -/
  | sleeperNapperLeaveToRun (s : NapperDekState) (h : s.sleeperPC = .napping) :
      NapperDekStep s { s with
        sleeperPC := .awake
        wakeSignaled := s.wakeSignaled ||
          (decide (s.nappers = 1) && decide (0 < s.sleepers) && decide (s.top < s.split)) }
  /-- Tracked sleeper wakes on `rt_acr_signal_sleeping_peer` (`wakeSignaled = true`). -/
  | sleeperWake (s : NapperDekState) (h : s.sleeperPC = .sleeping) (hsig : s.wakeSignaled = true) :
      NapperDekStep s { s with sleeperPC := .awake }
  /-- Another peer worker enters bounded nap probing (`xadd(acr_idle_nappers, +1)`). -/
  | napperJoin (s : NapperDekState) :
      NapperDekStep s { s with extraNappers := s.extraNappers + 1 }
  /-- Departing probing peer leaves nap to run an actor (`sched.aln:1360-1367`, `probing != 0`):
      decrements `acr_idle_nappers`, fences, scans `CL_TOP < CL_SPLIT` in `rt_acr_peer_runnext_locked`,
      and signals a sleeper when it was the last napper (`s.nappers = 1`) with `sleepers > 0`
      and a non-empty public Chase-Lev deque. -/
  | napperLeaveToRun (s : NapperDekState) (hn : 0 < s.extraNappers) :
      NapperDekStep s { s with
        extraNappers := s.extraNappers - 1
        wakeSignaled := s.wakeSignaled ||
          (decide (s.nappers = 1) && decide (0 < s.sleepers) && decide (s.top < s.split)) }
  /-- Non-probing worker dispatching from idle (`sched.aln:1360-1367`, `ran == 0 && probing == 0`):
      consumes a rescue wake to run its own timer/I/O actor, reads `acr_idle_nappers`, fences,
      scans `CL_TOP < CL_SPLIT` in `rt_acr_peer_runnext_locked`, and passes on the wake when
      `nappers == 0 ∧ sleepers > 0 ∧ CL_TOP < CL_SPLIT`. -/
  | idleDispatchPassOn (s : NapperDekState) (hsig : s.wakeSignaled = true) :
      NapperDekStep s { s with
        wakeSignaled :=
          decide (s.nappers = 0) && decide (0 < s.sleepers) && decide (s.top < s.split) }
  /-- Background probing peer transitions to unbounded sleep (`sched.aln:1052-1097`): registers
      sleeper before leaving `probing`, fences, scans `CL_TOP < CL_SPLIT`, and commits to
      unbounded sleep ONLY when the peer public Chase-Lev deque probe is empty (`top = split`). -/
  | napperLeaveToSleep (s : NapperDekState) (hn : 0 < s.extraNappers) (hempty : s.top = s.split) :
      NapperDekStep s { s with
        extraNappers := s.extraNappers - 1
        extraSleepers := s.extraSleepers + 1 }
  /-- Another peer worker enters unbounded sleep. -/
  | extraSleeperJoin (s : NapperDekState) :
      NapperDekStep s { s with extraSleepers := s.extraSleepers + 1 }
  /-- Another peer worker leaves unbounded sleep. -/
  | extraSleeperLeave (s : NapperDekState) (hs : 0 < s.extraSleepers) :
      NapperDekStep s { s with extraSleepers := s.extraSleepers - 1 }

inductive NapperDekReach : NapperDekState → Prop where
  | init {s : NapperDekState} : NapperDekInit s → NapperDekReach s
  | step {s s' : NapperDekState} : NapperDekReach s → NapperDekStep s s' → NapperDekReach s'

/-- Master inductive invariant of the napper-gated local Chase-Lev publication & departing-prober
    rescue protocol. -/
structure NapperDekInv (s : NapperDekState) : Prop where
  top_le_split : s.top ≤ s.split
  split_le_bot : s.split ≤ s.bot
  pub_vis : s.ownerPC ≠ .idle → s.top < s.split
  zero_probe_safe :
    (s.sleeperPC = .probed 0 ∨ s.sleeperPC = .sleeping) →
    (s.ownerPC = .idle ∨
     s.ownerPC = .published ∨
     s.ownerPC = .readNappers 0 ∨
     s.wakeSignaled = true ∨
     0 < s.nappers)

theorem napper_dek_init_inv {s : NapperDekState} (hi : NapperDekInit s) : NapperDekInv s := by
  obtain ⟨h1, h2, ho, hs, _⟩ := hi
  refine ⟨by omega, h2, ?_, ?_⟩
  · intro hne; exact absurd ho hne
  · intro hbad
    rcases hs with hact | hnap
    · rcases hbad with h | h <;> rw [hact] at h <;> cases h
    · rcases hbad with h | h <;> rw [hnap] at h <;> cases h

private theorem nd_goal {s : NapperDekState} (hinv : NapperDekInv s) {P : Prop}
    (hpub : s.top < s.split -> P) : s.ownerPC = .idle \/ s.ownerPC = .published \/ P := by
  cases ho : s.ownerPC with
  | idle => exact Or.inl rfl
  | published => exact Or.inr (Or.inl rfl)
  | readNappers _ | done => exact Or.inr (Or.inr (hpub (hinv.pub_vis (by rw [ho]; intro hc; cases hc))))

private theorem nd_sl {s : NapperDekState} (h : s.sleeperPC = .probed 0 \/ s.sleeperPC = .sleeping) :
    0 < s.sleepers /\ s.nappers = s.extraNappers := by
  rcases h with h | h <;> simp [NapperDekState.sleepers, NapperDekState.nappers, h] <;> omega

theorem napper_dek_step_preserves_inv {s s' : NapperDekState}
    (hinv : NapperDekInv s) (hst : NapperDekStep s s') : NapperDekInv s' := by
  have h1 := hinv.top_le_split
  have h2 := hinv.split_le_bot
  have hp := hinv.pub_vis
  have hz := hinv.zero_probe_safe
  cases hst with
  | ownerPushAndPublish _ | ownerPublishPending _ _ =>
    exact NapperDekInv.mk (by dsimp only; omega) (Nat.le_refl _) (fun _ => by dsimp only; omega)
      (fun _ => Or.inr (Or.inl rfl))
  | ownerReadNappers h =>
    refine NapperDekInv.mk h1 h2 (fun _ => hp (by rw [h]; intro hc; cases hc)) (fun _ => ?_)
    cases hn : s.nappers with
    | zero => exact Or.inr (Or.inr (Or.inl rfl))
    | succ k => exact Or.inr (Or.inr (Or.inr (Or.inr (show 0 < s.nappers by omega))))
  | ownerReadSleepers n h =>
    refine NapperDekInv.mk h1 h2 (fun _ => hp (by rw [h]; intro hc; cases hc)) (fun hbad => ?_)
    rcases hz hbad with hi | hi | hi | hi | hi
    any_goals (rw [h] at hi; cases hi)
    . exact Or.inr (Or.inr (Or.inr (Or.inl (by simp [(nd_sl (s := s) hbad).1]))))
    . exact Or.inr (Or.inr (Or.inr (Or.inl (by simp [hi]))))
    . exact Or.inr (Or.inr (Or.inr (Or.inr hi)))
  | sleeperActiveRegister _ | sleeperNapperIncSleepers _ | sleeperNapperDecNappers _
  | sleeperAbortToWatch _ _ | sleeperNapperLeaveToRun _ | sleeperWake _ _ =>
    exact NapperDekInv.mk h1 h2 hp (fun hbad => by rcases hbad with e | e <;> cases e)
  | sleeperProbeCl _ =>
    refine NapperDekInv.mk h1 h2 hp (fun hbad => ?_)
    rcases hbad with e | e <;> dsimp only at e
    . injection e with e
      exact nd_goal hinv (fun hlt => by omega)
    . cases e
  | sleeperCommitSleep h =>
    exact NapperDekInv.mk h1 h2 hp (fun _ => by simpa [NapperDekState.nappers, h] using hz (Or.inl h))
  | napperJoin =>
    exact NapperDekInv.mk h1 h2 hp
      (fun _ => Or.inr (Or.inr (Or.inr (Or.inr (by dsimp [NapperDekState.nappers]; omega)))))
  | napperLeaveToRun hn =>
    refine NapperDekInv.mk h1 h2 hp (fun hbad => ?_)
    have hsl := (nd_sl (s := s) hbad).1
    have hne := (nd_sl (s := s) hbad).2
    rcases hz hbad with hi | hi | hi | hi | hi
    . exact Or.inl hi
    . exact Or.inr (Or.inl hi)
    . exact Or.inr (Or.inr (Or.inl hi))
    . exact Or.inr (Or.inr (Or.inr (Or.inl (by simp [hi]))))
    . refine nd_goal hinv (fun hpub => ?_)
      by_cases he : s.extraNappers = 1
      . exact Or.inr (Or.inl (by simp [hsl, hpub, he, hne]))
      . exact Or.inr (Or.inr (by dsimp [NapperDekState.nappers]; omega))
  | idleDispatchPassOn _ =>
    refine NapperDekInv.mk h1 h2 hp (fun hbad => nd_goal hinv (fun hpub => ?_))
    rcases Nat.eq_zero_or_pos s.nappers with hn | hn
    . exact Or.inr (Or.inl (by simp [hn, (nd_sl (s := s) hbad).1, hpub]))
    . exact Or.inr (Or.inr hn)
  | napperLeaveToSleep _ hempty =>
    exact NapperDekInv.mk h1 h2 hp (fun _ => nd_goal hinv (fun hlt => by omega))
  | extraSleeperJoin | extraSleeperLeave _ =>
    exact NapperDekInv.mk h1 h2 hp hz

theorem napper_dek_reachable_inv {s : NapperDekState} (hr : NapperDekReach s) : NapperDekInv s := by
  induction hr with
  | init hi => exact napper_dek_init_inv hi
  | step _ hst ih => exact napper_dek_step_preserves_inv ih hst

/-- **Napper-gated Chase-Lev Dekker liveness (genuine transition-system theorem)**:
    in every reachable interleaving of `NapperDekStep`, whenever the owner finished publishing
    Chase-Lev work (`ownerPC = .done`) and the tracked peer committed to unbounded sleep
    (`sleeperPC = .sleeping`), either a wake has already been signaled (`wakeSignaled = true`)
    or an active bounded napper remains (`0 < s.nappers`) to probe or rescue on departure. -/
theorem napper_dekker_no_lost_wakeup {s : NapperDekState} (hr : NapperDekReach s)
    (ho : s.ownerPC = .done) (hs : s.sleeperPC = .sleeping) :
    s.wakeSignaled = true ∨ 0 < s.nappers := by
  have hsafe := (napper_dek_reachable_inv hr).zero_probe_safe (Or.inr hs)
  rcases hsafe with h1 | h2 | h3 | h4 | h5
  · rw [ho] at h1; cases h1
  · rw [ho] at h2; cases h2
  · rw [ho] at h3; cases h3
  · exact Or.inl h4
  · exact Or.inr h5

/-- **No stranded sleeper at `nappers = 0`**: when the last napper has departed (`s.nappers = 0`),
    every reachable terminal state with published Chase-Lev work and a sleeping peer MUST satisfy
    `wakeSignaled = true`. -/
theorem napper_dekker_zero_nappers_must_signal {s : NapperDekState} (hr : NapperDekReach s)
    (ho : s.ownerPC = .done) (hs : s.sleeperPC = .sleeping) (hn : s.nappers = 0) :
    s.wakeSignaled = true := by
  rcases napper_dekker_no_lost_wakeup hr ho hs with hsig | hpos
  · exact hsig
  · omega

/-- Every reachable terminal state (`ownerPC = .done`, `sleeperPC = .sleeping`) has visible
    published Chase-Lev work (`top < split`) covered by either a signal or an active napper. -/
theorem napper_dekker_published_work_covered {s : NapperDekState} (hr : NapperDekReach s)
    (ho : s.ownerPC = .done) (hs : s.sleeperPC = .sleeping) :
    s.top < s.split ∧ (s.wakeSignaled = true ∨ 0 < s.nappers) := by
  have hinv := napper_dek_reachable_inv hr
  exact ⟨hinv.pub_vis (by rw [ho]; intro hc; cases hc), napper_dekker_no_lost_wakeup hr ho hs⟩

/-- Explicit mutated negative control modeling removal of the `CL_TOP < CL_SPLIT` clause from
    `rt_acr_peer_runnext_locked` (`src/xa_acr_runtime_core.aln:2159-2160`): departing probers
    (`napperLeaveWithoutClScan`) and `ran == 0` pass-on dispatchers (`idleDispatchWithoutClScan`)
    observe no peer work on the public Chase-Lev deque and fail to signal sleeping peers. -/
inductive MutNapperNoClScanStep : NapperDekState → NapperDekState → Prop where
  | normal {s s' : NapperDekState} : NapperDekStep s s' → MutNapperNoClScanStep s s'
  | napperLeaveWithoutClScan (s : NapperDekState) (hn : 0 < s.extraNappers) :
      MutNapperNoClScanStep s { s with extraNappers := s.extraNappers - 1 }
  | idleDispatchWithoutClScan (s : NapperDekState) (hsig : s.wakeSignaled = true) :
      MutNapperNoClScanStep s { s with wakeSignaled := false }

inductive MutNapperNoClScanReach : NapperDekState → Prop where
  | init {s : NapperDekState} : NapperDekInit s → MutNapperNoClScanReach s
  | step {s s' : NapperDekState} :
      MutNapperNoClScanReach s → MutNapperNoClScanStep s s' → MutNapperNoClScanReach s'

/-- Negative control 1 (`napperLeaveWithoutClScan`): removing the `CL_TOP < CL_SPLIT` clause
    from `rt_acr_peer_runnext_locked` strands a sleeping peer (`sleeperPC = .sleeping`,
    `nappers = 0`, `wakeSignaled = false`) behind a published Chase-Lev item (`top < split`). -/
theorem mut_napper_leave_without_cl_scan_strands_sleeper :
    ∃ s, MutNapperNoClScanReach s ∧ s.top < s.split ∧ s.ownerPC = .done ∧
      s.sleeperPC = .sleeping ∧ s.nappers = 0 ∧ s.wakeSignaled = false := by
  let s0 : NapperDekState := ⟨0, 0, 0, 1, 0, .idle, .active, false⟩
  have h0 : MutNapperNoClScanReach s0 :=
    MutNapperNoClScanReach.init ⟨rfl, Nat.le_refl 0, rfl, Or.inl rfl, rfl⟩
  have h1 : MutNapperNoClScanReach ⟨0, 0, 0, 1, 0, .idle, .enteringSleep, false⟩ :=
    MutNapperNoClScanReach.step h0 (MutNapperNoClScanStep.normal (NapperDekStep.sleeperActiveRegister s0 rfl))
  have h2 : MutNapperNoClScanReach ⟨0, 0, 0, 1, 0, .idle, .probed 0, false⟩ :=
    MutNapperNoClScanReach.step h1 (MutNapperNoClScanStep.normal (NapperDekStep.sleeperProbeCl _ rfl))
  have h3 : MutNapperNoClScanReach ⟨0, 0, 0, 1, 0, .idle, .sleeping, false⟩ :=
    MutNapperNoClScanReach.step h2 (MutNapperNoClScanStep.normal (NapperDekStep.sleeperCommitSleep _ rfl))
  have h4 : MutNapperNoClScanReach ⟨0, 1, 1, 1, 0, .published, .sleeping, false⟩ :=
    MutNapperNoClScanReach.step h3 (MutNapperNoClScanStep.normal (NapperDekStep.ownerPushAndPublish _ rfl))
  have h5 : MutNapperNoClScanReach ⟨0, 1, 1, 1, 0, .readNappers 1, .sleeping, false⟩ :=
    MutNapperNoClScanReach.step h4 (MutNapperNoClScanStep.normal (NapperDekStep.ownerReadNappers _ rfl))
  have h6 : MutNapperNoClScanReach ⟨0, 1, 1, 1, 0, .done, .sleeping, false⟩ :=
    MutNapperNoClScanReach.step h5 (MutNapperNoClScanStep.normal (NapperDekStep.ownerReadSleepers _ 1 rfl))
  have h7 : MutNapperNoClScanReach ⟨0, 1, 1, 0, 0, .done, .sleeping, false⟩ :=
    MutNapperNoClScanReach.step h6 (MutNapperNoClScanStep.napperLeaveWithoutClScan _ (by decide))
  exact ⟨_, h7, by decide, rfl, rfl, rfl, rfl⟩

/-- Negative control 2 (`idleDispatchWithoutClScan`): omitting `CL_TOP < CL_SPLIT` on the
    non-probing `ran == 0` pass-on path allows a woken peer running its own timer/I/O actor to
    consume the rescue wake and strand a remaining sleeping peer behind a published Chase-Lev item. -/
theorem mut_idle_passon_without_cl_scan_strands_sleeper :
    ∃ s, MutNapperNoClScanReach s ∧ s.top < s.split ∧ s.ownerPC = .done ∧
      s.sleeperPC = .sleeping ∧ s.nappers = 0 ∧ s.wakeSignaled = false := by
  let s0 : NapperDekState := ⟨0, 0, 0, 0, 0, .idle, .active, false⟩
  have h0 : MutNapperNoClScanReach s0 :=
    MutNapperNoClScanReach.init ⟨rfl, Nat.le_refl 0, rfl, Or.inl rfl, rfl⟩
  have h1 : MutNapperNoClScanReach ⟨0, 0, 0, 0, 0, .idle, .enteringSleep, false⟩ :=
    MutNapperNoClScanReach.step h0 (MutNapperNoClScanStep.normal (NapperDekStep.sleeperActiveRegister s0 rfl))
  have h2 : MutNapperNoClScanReach ⟨0, 0, 0, 0, 0, .idle, .probed 0, false⟩ :=
    MutNapperNoClScanReach.step h1 (MutNapperNoClScanStep.normal (NapperDekStep.sleeperProbeCl _ rfl))
  have h3 : MutNapperNoClScanReach ⟨0, 0, 0, 0, 0, .idle, .sleeping, false⟩ :=
    MutNapperNoClScanReach.step h2 (MutNapperNoClScanStep.normal (NapperDekStep.sleeperCommitSleep _ rfl))
  have h4 : MutNapperNoClScanReach ⟨0, 1, 1, 0, 0, .published, .sleeping, false⟩ :=
    MutNapperNoClScanReach.step h3 (MutNapperNoClScanStep.normal (NapperDekStep.ownerPushAndPublish _ rfl))
  have h5 : MutNapperNoClScanReach ⟨0, 1, 1, 0, 0, .readNappers 0, .sleeping, false⟩ :=
    MutNapperNoClScanReach.step h4 (MutNapperNoClScanStep.normal (NapperDekStep.ownerReadNappers _ rfl))
  have h6 : MutNapperNoClScanReach ⟨0, 1, 1, 0, 0, .done, .sleeping, true⟩ :=
    MutNapperNoClScanReach.step h5 (MutNapperNoClScanStep.normal (NapperDekStep.ownerReadSleepers _ 0 rfl))
  have h7 : MutNapperNoClScanReach ⟨0, 1, 1, 0, 0, .done, .sleeping, false⟩ :=
    MutNapperNoClScanReach.step h6 (MutNapperNoClScanStep.idleDispatchWithoutClScan _ rfl)
  exact ⟨_, h7, by decide, rfl, rfl, rfl, rfl⟩

/-- Executable operation tags for `decide`-checked concrete traces of both the live protocol
    (`withClScan = true`) and the mutated negative control (`withClScan = false`). -/
inductive NapperOp where
  | opPushPub
  | opPubPend
  | opOwnerReadNappers
  | opOwnerReadSleepers
  | opActiveReg
  | opNapperIncSl
  | opNapperDecNap
  | opProbeCl
  | opCommitSleep
  | opAbortWatch
  | opTrackedNapperRun
  | opWake
  | opNapperJoin
  | opNapperRun
  | opIdlePassOn
  | opNapperSleep
  | opExtraSlJoin
  | opExtraSlLeave
  deriving DecidableEq, Repr

/-- Computable single-step interpreter for `NapperDekStep` (`withClScan = true`) and
    `MutNapperNoClScanStep` (`withClScan = false`). -/
def execNapperOp (withClScan : Bool) (s : NapperDekState) : NapperOp → Option NapperDekState
  | .opPushPub =>
    if s.ownerPC = .idle then
      Option.some { s with bot := s.bot + 1, split := s.bot + 1, ownerPC := .published }
    else Option.none
  | .opPubPend =>
    if s.ownerPC = .idle ∧ s.split < s.bot then
      Option.some { s with split := s.bot, ownerPC := .published }
    else Option.none
  | .opOwnerReadNappers =>
    if s.ownerPC = .published then
      Option.some { s with ownerPC := .readNappers s.nappers }
    else Option.none
  | .opOwnerReadSleepers =>
    match s.ownerPC with
    | .readNappers n =>
      Option.some { s with
        ownerPC := .done
        wakeSignaled := s.wakeSignaled || (decide (n = 0) && decide (0 < s.sleepers)) }
    | _ => Option.none
  | .opActiveReg =>
    if s.sleeperPC = .active then
      Option.some { s with sleeperPC := .enteringSleep }
    else Option.none
  | .opNapperIncSl =>
    if s.sleeperPC = .napping then
      Option.some { s with sleeperPC := .nappingAndSleeper }
    else Option.none
  | .opNapperDecNap =>
    if s.sleeperPC = .nappingAndSleeper then
      Option.some { s with sleeperPC := .enteringSleep }
    else Option.none
  | .opProbeCl =>
    if s.sleeperPC = .enteringSleep then
      Option.some { s with sleeperPC := .probed (s.split - s.top) }
    else Option.none
  | .opCommitSleep =>
    if s.sleeperPC = .probed 0 then
      Option.some { s with sleeperPC := .sleeping }
    else Option.none
  | .opAbortWatch =>
    match s.sleeperPC with
    | .probed (_ + 1) => Option.some { s with sleeperPC := .napping }
    | _ => Option.none
  | .opTrackedNapperRun =>
    if s.sleeperPC = .napping then
      Option.some { s with
        sleeperPC := .awake
        wakeSignaled := s.wakeSignaled ||
          (decide (s.nappers = 1) && decide (0 < s.sleepers) && decide (s.top < s.split)) }
    else Option.none
  | .opWake =>
    if s.sleeperPC = .sleeping ∧ s.wakeSignaled = true then
      Option.some { s with sleeperPC := .awake }
    else Option.none
  | .opNapperJoin =>
    Option.some { s with extraNappers := s.extraNappers + 1 }
  | .opNapperRun =>
    if 0 < s.extraNappers then
      if withClScan then
        Option.some { s with
          extraNappers := s.extraNappers - 1
          wakeSignaled := s.wakeSignaled ||
            (decide (s.nappers = 1) && decide (0 < s.sleepers) && decide (s.top < s.split)) }
      else
        Option.some { s with extraNappers := s.extraNappers - 1 }
    else Option.none
  | .opIdlePassOn =>
    if s.wakeSignaled = true then
      if withClScan then
        Option.some { s with
          wakeSignaled :=
            decide (s.nappers = 0) && decide (0 < s.sleepers) && decide (s.top < s.split) }
      else
        Option.some { s with wakeSignaled := false }
    else Option.none
  | .opNapperSleep =>
    if 0 < s.extraNappers ∧ s.top = s.split then
      Option.some { s with extraNappers := s.extraNappers - 1, extraSleepers := s.extraSleepers + 1 }
    else Option.none
  | .opExtraSlJoin =>
    Option.some { s with extraSleepers := s.extraSleepers + 1 }
  | .opExtraSlLeave =>
    if 0 < s.extraSleepers then
      Option.some { s with extraSleepers := s.extraSleepers - 1 }
    else Option.none

/-- Multi-step trace evaluator for concrete `decide` witnesses. -/
def execNapperTrace (withClScan : Bool) : NapperDekState → List NapperOp → Option NapperDekState
  | s, [] => Option.some s
  | s, op :: ops =>
    match execNapperOp withClScan s op with
    | Option.none => Option.none
    | Option.some s' => execNapperTrace withClScan s' ops

private theorem nd_ite {c : Prop} {d : Decidable c} {t s' : NapperDekState} {P : NapperDekState -> Prop}
    (h : @ite _ c d (Option.some t) Option.none = Option.some s') (hp : c -> P t) : P s' := by
  cases d with
  | isFalse _ => have h' : Option.none = Option.some s' := h; cases h'
  | isTrue hc => cases Option.some.inj h; exact hp hc

theorem execNapperOp_true_sound {s s' : NapperDekState} {op : NapperOp}
    (h : execNapperOp true s op = Option.some s') : NapperDekStep s s' := by
  cases op with
  | opPushPub => exact nd_ite h (NapperDekStep.ownerPushAndPublish s)
  | opPubPend => exact nd_ite h (fun hc => NapperDekStep.ownerPublishPending s hc.1 hc.2)
  | opOwnerReadNappers => exact nd_ite h (NapperDekStep.ownerReadNappers s)
  | opOwnerReadSleepers =>
    simp only [execNapperOp] at h
    cases ho : s.ownerPC <;> simp [ho] at h
    subst h; exact NapperDekStep.ownerReadSleepers s _ ho
  | opActiveReg => exact nd_ite h (NapperDekStep.sleeperActiveRegister s)
  | opNapperIncSl => exact nd_ite h (NapperDekStep.sleeperNapperIncSleepers s)
  | opNapperDecNap => exact nd_ite h (NapperDekStep.sleeperNapperDecNappers s)
  | opProbeCl => exact nd_ite h (NapperDekStep.sleeperProbeCl s)
  | opCommitSleep => exact nd_ite h (NapperDekStep.sleeperCommitSleep s)
  | opAbortWatch =>
    simp only [execNapperOp] at h
    cases hs : s.sleeperPC with
    | probed m =>
      cases m with
      | zero => simp [hs] at h
      | succ k => simp [hs] at h; subst h; exact NapperDekStep.sleeperAbortToWatch s k hs
    | _ => simp [hs] at h
  | opTrackedNapperRun => exact nd_ite h (NapperDekStep.sleeperNapperLeaveToRun s)
  | opWake => exact nd_ite h (fun hc => NapperDekStep.sleeperWake s hc.1 hc.2)
  | opNapperJoin => cases Option.some.inj h; exact NapperDekStep.napperJoin s
  | opNapperRun => exact nd_ite h (NapperDekStep.napperLeaveToRun s)
  | opIdlePassOn => exact nd_ite h (NapperDekStep.idleDispatchPassOn s)
  | opNapperSleep => exact nd_ite h (fun hc => NapperDekStep.napperLeaveToSleep s hc.1 hc.2)
  | opExtraSlJoin => cases Option.some.inj h; exact NapperDekStep.extraSleeperJoin s
  | opExtraSlLeave => exact nd_ite h (NapperDekStep.extraSleeperLeave s)

theorem execNapperOp_false_sound {s s' : NapperDekState} {op : NapperOp}
    (h : execNapperOp false s op = Option.some s') : MutNapperNoClScanStep s s' := by
  have e : op = .opNapperRun \/ op = .opIdlePassOn \/ execNapperOp false s op = execNapperOp true s op := by
    cases op <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
  rcases e with e | e | e
  . subst e; exact nd_ite h (MutNapperNoClScanStep.napperLeaveWithoutClScan s)
  . subst e; exact nd_ite h (MutNapperNoClScanStep.idleDispatchWithoutClScan s)
  . rw [e] at h; exact MutNapperNoClScanStep.normal (execNapperOp_true_sound h)

theorem execNapperTrace_true_sound {s s' : NapperDekState} {ops : List NapperOp}
    (hr : NapperDekReach s) (h : execNapperTrace true s ops = Option.some s') :
    NapperDekReach s' := by
  induction ops generalizing s with
  | nil =>
    simp only [execNapperTrace] at h; injection h with hs; subst hs; exact hr
  | cons op rest ih =>
    simp only [execNapperTrace] at h
    cases hop : execNapperOp true s op with
    | none => simp [hop] at h
    | some sm =>
      simp [hop] at h
      exact ih (NapperDekReach.step hr (execNapperOp_true_sound hop)) h

theorem execNapperTrace_false_sound {s s' : NapperDekState} {ops : List NapperOp}
    (hr : MutNapperNoClScanReach s) (h : execNapperTrace false s ops = Option.some s') :
    MutNapperNoClScanReach s' := by
  induction ops generalizing s with
  | nil =>
    simp only [execNapperTrace] at h; injection h with hs; subst hs; exact hr
  | cons op rest ih =>
    simp only [execNapperTrace] at h
    cases hop : execNapperOp false s op with
    | none => simp [hop] at h
    | some sm =>
      simp [hop] at h
      exact ih (MutNapperNoClScanReach.step hr (execNapperOp_false_sound hop)) h

/-- Concrete `decide` non-vacuity witness for the live napper-gated protocol:
    (1) owner suppresses signal while `nappers = 1`, (2) last napper leaves via `napperLeaveToRun`
    and rescues via `CL_TOP < CL_SPLIT`, (3) an idle peer consumes the wake via `idleDispatchPassOn`
    (`ran == 0 && probing == 0`) and passes it on, and (4) the tracked sleeper wakes to `.awake`. -/
theorem wit_napper_dekker_live_rescue_decide :
    execNapperTrace true ⟨0, 0, 0, 1, 0, .idle, .active, false⟩
      [.opActiveReg, .opProbeCl, .opCommitSleep,
       .opPushPub, .opOwnerReadNappers, .opOwnerReadSleepers,
       .opNapperRun, .opIdlePassOn, .opWake] =
      Option.some ⟨0, 1, 1, 0, 0, .done, .awake, true⟩ := by
  decide

/-- Concrete `decide` non-vacuity witness for the split two-RMW napper-to-sleep path:
    tracked prober executes `xadd(sleepers, +1)` (`.nappingAndSleeper`), owner publishes and
    reads `nappers = 1`, prober executes `xadd(nappers, -1)`, probes `CL_SPLIT - CL_TOP = 1`,
    and aborts unbounded sleep back to `.napping`. -/
theorem wit_napper_dekker_two_rmw_abort_decide :
    execNapperTrace true ⟨0, 0, 0, 0, 0, .idle, .napping, false⟩
      [.opNapperIncSl, .opPushPub, .opOwnerReadNappers, .opOwnerReadSleepers,
       .opNapperDecNap, .opProbeCl, .opAbortWatch] =
      Option.some ⟨0, 1, 1, 0, 0, .done, .napping, false⟩ := by
  decide

/-- Concrete `decide` non-vacuity witness for `napperLeaveToSleep` followed by zero-napper
    direct signal from the owner (`nappers = 0 ∧ sleepers > 0 -> wakeSignaled = true`). -/
theorem wit_napper_dekker_leave_to_sleep_and_direct_signal_decide :
    execNapperTrace true ⟨0, 0, 0, 1, 0, .idle, .active, false⟩
      [.opNapperSleep, .opActiveReg, .opProbeCl, .opCommitSleep,
       .opPushPub, .opOwnerReadNappers, .opOwnerReadSleepers] =
      Option.some ⟨0, 1, 1, 0, 1, .done, .sleeping, true⟩ := by
  decide

/-- Concrete `decide` side-by-side witness comparing the exact same 7-step trace under
    `withClScan = true` (live protocol: sleeper rescued with `wakeSignaled = true`) vs
    `withClScan = false` (mutated `napperLeaveWithoutClScan`: sleeper stranded with
    `top < split ∧ nappers = 0 ∧ sleeperPC = .sleeping ∧ wakeSignaled = false`). -/
theorem wit_mut_napper_no_cl_scan_decide :
    let s0 : NapperDekState := ⟨0, 0, 0, 1, 0, .idle, .active, false⟩
    let ops : List NapperOp :=
      [.opActiveReg, .opProbeCl, .opCommitSleep,
       .opPushPub, .opOwnerReadNappers, .opOwnerReadSleepers, .opNapperRun]
    execNapperTrace true s0 ops = Option.some ⟨0, 1, 1, 0, 0, .done, .sleeping, true⟩ ∧
    execNapperTrace false s0 ops = Option.some ⟨0, 1, 1, 0, 0, .done, .sleeping, false⟩ := by
  decide

/-- End-to-end non-vacuity theorem lifting the concrete `decide` witnesses directly into
    `NapperDekReach` (covering prober-suppressed publish, departing-prober rescue,
    `ran == 0` pass-on, two-RMW sleep abort, and `napperLeaveToSleep` + direct signal). -/
theorem napper_dekker_all_paths_reachable :
    (∃ s1, NapperDekReach s1 ∧ s1.ownerPC = .done ∧ s1.sleeperPC = .sleeping ∧
      s1.nappers = 1 ∧ s1.wakeSignaled = false) ∧
    (∃ s2, NapperDekReach s2 ∧ s2.ownerPC = .done ∧ s2.sleeperPC = .sleeping ∧
      s2.nappers = 0 ∧ s2.wakeSignaled = true) ∧
    (∃ s3, NapperDekReach s3 ∧ s3.ownerPC = .done ∧ s3.sleeperPC = .awake ∧
      s3.nappers = 0 ∧ s3.wakeSignaled = true) ∧
    (∃ s4, NapperDekReach s4 ∧ s4.ownerPC = .done ∧ s4.sleeperPC = .napping ∧
      s4.nappers = 1 ∧ s4.wakeSignaled = false) := by
  let s0a : NapperDekState := ⟨0, 0, 0, 1, 0, .idle, .active, false⟩
  have h0a : NapperDekReach s0a := NapperDekReach.init ⟨rfl, Nat.le_refl 0, rfl, Or.inl rfl, rfl⟩
  let s0n : NapperDekState := ⟨0, 0, 0, 0, 0, .idle, .napping, false⟩
  have h0n : NapperDekReach s0n := NapperDekReach.init ⟨rfl, Nat.le_refl 0, rfl, Or.inr rfl, rfl⟩
  have hr1 : NapperDekReach ⟨0, 1, 1, 1, 0, .done, .sleeping, false⟩ :=
    execNapperTrace_true_sound h0a (ops := [.opActiveReg, .opProbeCl, .opCommitSleep,
      .opPushPub, .opOwnerReadNappers, .opOwnerReadSleepers]) (by decide)
  have hr2 : NapperDekReach ⟨0, 1, 1, 0, 0, .done, .sleeping, true⟩ :=
    execNapperTrace_true_sound h0a (ops := [.opActiveReg, .opProbeCl, .opCommitSleep,
      .opPushPub, .opOwnerReadNappers, .opOwnerReadSleepers, .opNapperRun]) (by decide)
  have hr3 : NapperDekReach ⟨0, 1, 1, 0, 0, .done, .awake, true⟩ :=
    execNapperTrace_true_sound h0a wit_napper_dekker_live_rescue_decide
  have hr4 : NapperDekReach ⟨0, 1, 1, 0, 0, .done, .napping, false⟩ :=
    execNapperTrace_true_sound h0n wit_napper_dekker_two_rmw_abort_decide
  exact ⟨⟨_, hr1, rfl, rfl, rfl, rfl⟩, ⟨_, hr2, rfl, rfl, rfl, rfl⟩,
         ⟨_, hr3, rfl, rfl, rfl, rfl⟩, ⟨_, hr4, rfl, rfl, rfl, rfl⟩⟩

-- ============================================================================
-- Section 6: Mutated-Transition Negative Controls & Execution Witness
-- ============================================================================

/-- Mutated thief transition 1: steals 2 elements with a single `cas(CL_TOP, t, t + 2)`
    using snapshot `(tSnap, sSnap)` (`tSnap + 2 <= sSnap`), without re-checking `CL_SPLIT`
    after owner reclaimed `tSnap + 1`. -/
inductive MutBatchCas2Step : SysState → SysState → Prop where
  | stealTwo (sys : SysState) (pre post : List ThiefSnap) (th : ThiefSnap)
      (hmem : sys.thieves = pre ++ th :: post)
      (hcas : th.tSnap = sys.cl.top)
      (htwo : th.tSnap + 2 ≤ th.sSnap) :
      MutBatchCas2Step sys
        { cl := { sys.cl with
            top := sys.cl.top + 2
            popped := sys.cl.buf ((th.tSnap + 1) % clCap) ::
                      sys.cl.buf (th.tSnap % clCap) :: sys.cl.popped
            absQ := sys.cl.absQ.tail.tail }
          thieves := pre ++ post }

/-- Negative control 1: from a `Reachable` state (`top = 0, split = 1, bot = 1` after owner
    reclaimed `3, 2, 1` while a thief held snapshot `(0, 4)`), one `MutBatchCas2Step` duplicates
    element `1` in `popped`, breaking `listNodup`. -/
theorem mut_batch_cas2_breaks_nodup :
    ∃ s sBad : SysState, Reachable s ∧ MutBatchCas2Step s sBad ∧ ¬ listNodup sBad.cl.popped := by
  let s1 : SysState :=
    { initSys with cl := { initSys.cl with
        split := 1, bot := 1, buf := bufWrite initSys.cl.buf 0 0, nextId := 1, absQ := [0] } }
  let s2 : SysState :=
    { s1 with cl := { s1.cl with
        split := 2, bot := 2, buf := bufWrite s1.cl.buf 1 1, nextId := 2, absQ := [0, 1] } }
  let s3 : SysState :=
    { s2 with cl := { s2.cl with
        split := 3, bot := 3, buf := bufWrite s2.cl.buf 2 2, nextId := 3, absQ := [0, 1, 2] } }
  let s4 : SysState :=
    { s3 with cl := { s3.cl with
        split := 4, bot := 4, buf := bufWrite s3.cl.buf 3 3, nextId := 4, absQ := [0, 1, 2, 3] } }
  let s5 : SysState := { s4 with thieves := [⟨0, 4⟩] }
  let s6 : SysState :=
    { s5 with cl := { s5.cl with
        split := 1, bot := 3, cachedTop := 0,
        popped := s5.cl.buf (3 % clCap) :: s5.cl.popped, absQ := s5.cl.absQ.dropLast } }
  let s7 : SysState :=
    { s6 with cl := { s6.cl with
        bot := 2, popped := s6.cl.buf (2 % clCap) :: s6.cl.popped, absQ := s6.cl.absQ.dropLast } }
  let s8 : SysState :=
    { s7 with cl := { s7.cl with
        bot := 1, popped := s7.cl.buf (1 % clCap) :: s7.cl.popped, absQ := s7.cl.absQ.dropLast } }
  let sBad : SysState :=
    { cl := { s8.cl with
        top := 2,
        popped := s8.cl.buf (1 % clCap) :: s8.cl.buf (0 % clCap) :: s8.cl.popped,
        absQ := s8.cl.absQ.tail.tail }
      thieves := [] }
  have hr1 : Reachable s1 := Reachable.step Reachable.init (CLStep.ownerPush initSys 1 (by decide) (by decide) (by decide))
  have hr2 : Reachable s2 := Reachable.step hr1 (CLStep.ownerPush s1 2 (by decide) (by decide) (by decide))
  have hr3 : Reachable s3 := Reachable.step hr2 (CLStep.ownerPush s2 3 (by decide) (by decide) (by decide))
  have hr4 : Reachable s4 := Reachable.step hr3 (CLStep.ownerPush s3 4 (by decide) (by decide) (by decide))
  have hr5 : Reachable s5 := Reachable.step hr4 (CLStep.thiefSnapshot s4 (by decide))
  have hr6 : Reachable s6 := Reachable.step hr5 (CLStep.ownerReclaimCase2 s5 0 rfl (by decide) (by decide))
  have hr7 : Reachable s7 := Reachable.step hr6 (CLStep.ownerPopPrivate s6 (by decide))
  have hr8 : Reachable s8 := Reachable.step hr7 (CLStep.ownerPopPrivate s7 (by decide))
  have hmut : MutBatchCas2Step s8 sBad := MutBatchCas2Step.stealTwo s8 [] [] ⟨0, 4⟩ rfl rfl (by decide)
  refine ⟨s8, sBad, hr8, hmut, ?_⟩
  have hpop : sBad.cl.popped = [1, 0, 1, 2, 3] := by decide
  rw [hpop]
  intro hnd
  exact hnd.1 (List.Mem.tail _ (List.Mem.head _))

/-- Mutated owner reclaim transition 2: omits the Dekker fence / last-element CAS and pops
    `split - 1 = top` without advancing `CL_TOP`, leaving a concurrent thief free to win
    `cas(CL_TOP, top, top + 1)` on the exact same slot. -/
inductive MutNoFenceReclaimStep : SysState → SysState → Prop where
  | popLastNoCas (sys : SysState)
      (hpriv_empty : sys.cl.bot = sys.cl.split)
      (hlast : sys.cl.top + 1 = sys.cl.split) :
      MutNoFenceReclaimStep sys
        { sys with
          cl := { sys.cl with
            bot := sys.cl.split - 1
            popped := sys.cl.buf ((sys.cl.split - 1) % clCap) :: sys.cl.popped
            absQ := sys.cl.absQ.dropLast } }

/-- Negative control 2: from a `Reachable` 1-element state with an in-flight thief snapshot `(0, 1)`,
    one `MutNoFenceReclaimStep` followed by a legal `CLStep.thiefStealWin` yields `popped = [0, 0]`,
    breaking `listNodup`. -/
theorem mut_no_fence_breaks_nodup :
    ∃ s sMid sBad : SysState,
      Reachable s ∧ MutNoFenceReclaimStep s sMid ∧ CLStep sMid sBad ∧ ¬ listNodup sBad.cl.popped := by
  let s1 : SysState :=
    { initSys with cl := { initSys.cl with
        split := 1, bot := 1, buf := bufWrite initSys.cl.buf 0 0, nextId := 1, absQ := [0] } }
  let s2 : SysState := { s1 with thieves := [⟨0, 1⟩] }
  let sMid : SysState :=
    { s2 with cl := { s2.cl with
        bot := 0, popped := [s2.cl.buf (0 % clCap)], absQ := s2.cl.absQ.dropLast } }
  let sBad : SysState :=
    { cl := { sMid.cl with
        top := 1, popped := sMid.cl.buf (0 % clCap) :: sMid.cl.popped, absQ := sMid.cl.absQ.tail }
      thieves := [] }
  have hr1 : Reachable s1 := Reachable.step Reachable.init (CLStep.ownerPush initSys 1 (by decide) (by decide) (by decide))
  have hr2 : Reachable s2 := Reachable.step hr1 (CLStep.thiefSnapshot s1 (by decide))
  have hmut : MutNoFenceReclaimStep s2 sMid := MutNoFenceReclaimStep.popLastNoCas s2 rfl rfl
  have hsteal : CLStep sMid sBad := CLStep.thiefStealWin sMid [] [] ⟨0, 1⟩ rfl rfl
  refine ⟨s2, sMid, sBad, hr2, hmut, hsteal, ?_⟩
  have hpop : sBad.cl.popped = [0, 0] := by decide
  rw [hpop]
  intro hnd
  exact hnd.1 (List.Mem.head _)

/-- Mutated push transition 3: when the ring buffer is full (`bot - top = 256`), drops the
    fresh actor token `nextId` instead of spilling it to the locked overflow FIFO `ovf`. -/
inductive MutDropOnFullStep : SysState → SysState → Prop where
  | dropFull (sys : SysState) (hfull : sys.cl.bot - sys.cl.top = clCap) :
      MutDropOnFullStep sys { sys with cl := { sys.cl with nextId := sys.cl.nextId + 1 } }

private theorem reach_push_n :
    ∀ n, n ≤ clCap → ∃ s : SysState, Reachable s ∧ s.cl.top = 0 ∧ s.cl.bot = n := by
  intro n
  induction n with
  | zero =>
    intro _
    exact ⟨initSys, Reachable.init, rfl, rfl⟩
  | succ k ih =>
    intro hle
    obtain ⟨s, hr, ht, hb⟩ := ih (by omega)
    have hinv := reachable_inv hr
    have hroom : s.cl.bot - s.cl.top < clCap := by omega
    have hsp_lo : s.cl.split ≤ s.cl.bot + 1 := by have := hinv.split_le_bot; omega
    let s' : SysState :=
      { s with cl := { s.cl with
          split := s.cl.bot + 1, bot := s.cl.bot + 1,
          buf := bufWrite s.cl.buf (s.cl.bot % clCap) s.cl.nextId,
          nextId := s.cl.nextId + 1, absQ := s.cl.absQ ++ [s.cl.nextId] } }
    exact ⟨s', Reachable.step hr (CLStep.ownerPush s (s.cl.bot + 1) hroom hsp_lo (Nat.le_refl _)), ht, by dsimp [s']; omega⟩

/-- Negative control 3 (universal): from ANY `Reachable` full state, applying `MutDropOnFullStep`
    breaks total element conservation. -/
theorem mut_no_overflow_breaks_conservation {s sBad : SysState}
    (hr : Reachable s) (hmut : MutDropOnFullStep s sBad) :
    sBad.cl.popped.length + (sBad.cl.bot - sBad.cl.top) + sBad.cl.ovf.length ≠ sBad.cl.nextId := by
  have hc := reachable_total_conserved hr
  cases hmut with
  | dropFull => dsimp only; omega

/-- Non-vacuity witness for negative control 3: a full 256-slot state is `Reachable`, and
    applying `MutDropOnFullStep` to it breaks conservation. -/
theorem mut_drop_full_reachable :
    ∃ s sBad : SysState,
      Reachable s ∧ MutDropOnFullStep s sBad ∧
      sBad.cl.popped.length + (sBad.cl.bot - sBad.cl.top) + sBad.cl.ovf.length ≠ sBad.cl.nextId := by
  obtain ⟨s, hr, ht, hb⟩ := reach_push_n clCap (Nat.le_refl _)
  have hfull : s.cl.bot - s.cl.top = clCap := by omega
  let sBad : SysState := { s with cl := { s.cl with nextId := s.cl.nextId + 1 } }
  have hmut : MutDropOnFullStep s sBad := MutDropOnFullStep.dropFull s hfull
  exact ⟨s, sBad, hr, hmut, mut_no_overflow_breaks_conservation hr hmut⟩

/-- Concrete kernel-checked execution witness: push 3 elements (`0, 1, 2`), publish split `2`,
    owner pops private `2` (zero fence), thief snapshots `(0, 2)`, owner reclaims `1` via
    Case 2 leaving `0` public, thief wins `cas(0, 1)` stealing `0`, leaving empty deque with
    `popped = [0, 1, 2]` (0 duplicates, 0 lost elements). -/
theorem trace_split_steal_reclaim_exact :
    ∃ s : SysState,
      Reachable s ∧
      s.cl.top = 1 ∧ s.cl.bot = 1 ∧
      s.cl.popped = [0, 1, 2] ∧
      listNodup s.cl.popped ∧
      s.cl.popped.length + (s.cl.bot - s.cl.top) + s.cl.ovf.length = s.cl.nextId := by
  let s1 : SysState :=
    { initSys with
      cl := { initSys.cl with
        split := 0, bot := 1, buf := bufWrite initSys.cl.buf 0 0, nextId := 1, absQ := [0] } }
  let s2 : SysState :=
    { s1 with
      cl := { s1.cl with
        split := 0, bot := 2, buf := bufWrite s1.cl.buf 1 1, nextId := 2, absQ := [0, 1] } }
  let s3 : SysState :=
    { s2 with
      cl := { s2.cl with
        split := 2, bot := 3, buf := bufWrite s2.cl.buf 2 2, nextId := 3, absQ := [0, 1, 2] } }
  let s4 : SysState :=
    { s3 with
      cl := { s3.cl with
        bot := 2, popped := [s3.cl.buf (2 % clCap)], absQ := s3.cl.absQ.dropLast } }
  let s5 : SysState :=
    { s4 with thieves := [⟨0, 2⟩] }
  let s6 : SysState :=
    { s5 with
      cl := { s5.cl with
        split := 1, bot := 1, cachedTop := 0,
        popped := s5.cl.buf (1 % clCap) :: s5.cl.popped,
        absQ := s5.cl.absQ.dropLast } }
  let s7 : SysState :=
    { cl := { s6.cl with
        top := 1, popped := s6.cl.buf (0 % clCap) :: s6.cl.popped, absQ := s6.cl.absQ.tail }
      thieves := [] }
  have hr1 : Reachable s1 := Reachable.step Reachable.init (CLStep.ownerPush initSys 0 (by decide) (by decide) (by decide))
  have hr2 : Reachable s2 := Reachable.step hr1 (CLStep.ownerPush s1 0 (by decide) (by decide) (by decide))
  have hr3 : Reachable s3 := Reachable.step hr2 (CLStep.ownerPush s2 2 (by decide) (by decide) (by decide))
  have hr4 : Reachable s4 := Reachable.step hr3 (CLStep.ownerPopPrivate s3 (by decide))
  have hr5 : Reachable s5 := Reachable.step hr4 (CLStep.thiefSnapshot s4 (by decide))
  have hr6 : Reachable s6 := Reachable.step hr5 (CLStep.ownerReclaimCase2 s5 0 rfl (by decide) (by decide))
  have hr7 : Reachable s7 := Reachable.step hr6 (CLStep.thiefStealWin s6 [] [] ⟨0, 2⟩ rfl rfl)
  refine ⟨s7, hr7, rfl, rfl, ?_, reachable_no_dup hr7, reachable_total_conserved hr7⟩
  decide

end ChaseLevDequeSafety

-- 100% public theorem `#print axioms` audit
#print axioms ChaseLevDequeSafety.clCap_pos
#print axioms ChaseLevDequeSafety.clMask_eq
#print axioms ChaseLevDequeSafety.layout_cacheline_aligned
#print axioms ChaseLevDequeSafety.layout_distinct_cachelines
#print axioms ChaseLevDequeSafety.layout_in_bounds
#print axioms ChaseLevDequeSafety.buf_slot_in_bounds
#print axioms ChaseLevDequeSafety.buf_slot_distinct
#print axioms ChaseLevDequeSafety.bufWrite_eq
#print axioms ChaseLevDequeSafety.bufWrite_ne
#print axioms ChaseLevDequeSafety.listNodup_cons
#print axioms ChaseLevDequeSafety.listNodup_append_singleton
#print axioms ChaseLevDequeSafety.ringSlice_length
#print axioms ChaseLevDequeSafety.ringSlice_congr
#print axioms ChaseLevDequeSafety.ringSlice_append_one
#print axioms ChaseLevDequeSafety.ringSlice_cons_head
#print axioms ChaseLevDequeSafety.ringSlice_snoc_tail
#print axioms ChaseLevDequeSafety.initSys_inv
#print axioms ChaseLevDequeSafety.step_preserves_inv
#print axioms ChaseLevDequeSafety.reachable_inv
#print axioms ChaseLevDequeSafety.reachable_no_dup
#print axioms ChaseLevDequeSafety.reachable_total_conserved
#print axioms ChaseLevDequeSafety.reachable_cap_bound
#print axioms ChaseLevDequeSafety.reachable_linearizable
#print axioms ChaseLevDequeSafety.reachable_live_inj
#print axioms ChaseLevDequeSafety.cachedTop_empty_sound
#print axioms ChaseLevDequeSafety.thief_win_valid
#print axioms ChaseLevDequeSafety.reachable_pop_disjoint_all
#print axioms ChaseLevDequeSafety.dek_init_inv
#print axioms ChaseLevDequeSafety.dek_step_preserves_inv
#print axioms ChaseLevDequeSafety.dek_reachable_inv
#print axioms ChaseLevDequeSafety.dekker_no_lost_wakeup
#print axioms ChaseLevDequeSafety.dekker_both_outcomes_reachable
#print axioms ChaseLevDequeSafety.dekker_no_fence_loses_wakeup
#print axioms ChaseLevDequeSafety.napper_dek_init_inv
#print axioms ChaseLevDequeSafety.napper_dek_step_preserves_inv
#print axioms ChaseLevDequeSafety.napper_dek_reachable_inv
#print axioms ChaseLevDequeSafety.napper_dekker_no_lost_wakeup
#print axioms ChaseLevDequeSafety.napper_dekker_zero_nappers_must_signal
#print axioms ChaseLevDequeSafety.napper_dekker_published_work_covered
#print axioms ChaseLevDequeSafety.mut_napper_leave_without_cl_scan_strands_sleeper
#print axioms ChaseLevDequeSafety.mut_idle_passon_without_cl_scan_strands_sleeper
#print axioms ChaseLevDequeSafety.execNapperOp_true_sound
#print axioms ChaseLevDequeSafety.execNapperOp_false_sound
#print axioms ChaseLevDequeSafety.execNapperTrace_true_sound
#print axioms ChaseLevDequeSafety.execNapperTrace_false_sound
#print axioms ChaseLevDequeSafety.wit_napper_dekker_live_rescue_decide
#print axioms ChaseLevDequeSafety.wit_napper_dekker_two_rmw_abort_decide
#print axioms ChaseLevDequeSafety.wit_napper_dekker_leave_to_sleep_and_direct_signal_decide
#print axioms ChaseLevDequeSafety.wit_mut_napper_no_cl_scan_decide
#print axioms ChaseLevDequeSafety.napper_dekker_all_paths_reachable
#print axioms ChaseLevDequeSafety.mut_batch_cas2_breaks_nodup
#print axioms ChaseLevDequeSafety.mut_no_fence_breaks_nodup
#print axioms ChaseLevDequeSafety.mut_no_overflow_breaks_conservation
#print axioms ChaseLevDequeSafety.mut_drop_full_reachable
#print axioms ChaseLevDequeSafety.trace_split_steal_reclaim_exact
