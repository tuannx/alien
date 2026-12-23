-- @alien-proof: pinned-model
-- @alien-pins: bench/verify/os/AlienOSModel.pins
-- @alien-diff-harness: tests/run_os_formal_test.aln
/-
  AlienOSModel.lean -- Layer-0 AlienOS Microkernel Formal Model (Init-only Lean 4)

  Pure Lean 4 `Init` specification (zero Mathlib, zero external imports, zero `sorry`,
  zero custom axioms) mirroring the Layer-0 kernel primitives in:
    - `tests/alien_s_os_selftest.aln` (Typed Alien-S bitmap frame allocator, 64-bit PTE codec,
      ObjectTable/CapSlot capability attenuation and O(1) epoch revocation, power-of-2 IPC ring)
    - `lib/os/ref.aln`, `lib/os/ref_ipc.aln`, `lib/os/ref_life.aln`,
      `lib/os/sys.aln` (8-bit rights mask, linear frame transfer with ERR_MOVED tombstones,
      domain crash/kill cleanup and isolation)

  Subsystems modeled here and proved across modular files:
    1. 64-bit capability word codec (`cap_pack`, `cap_check`, `cap_derive`, `cap_revoke_epoch`,
       `cap_revoke_slot`) and canonical 64-bit PTE codec (`pte_pack`, `pte_pack_wx`, `pte_phys`,
       `pte_canonical`, `pte_check_hw`, W^X + MOVED)
    2. Physical frame bitmap allocator (`FrameBitmap`, `frame_alloc`, `frame_free`, `free_count`)
       plus multi-word `Array (BitVec 64)` bit-level allocator (`word_bitmap_alloc`,
       `word_bitmap_free`, `WordBitmapRefines`)
    3. SPSC bounded power-of-2 IPC ring buffer (`SpscRing`, `ipc_push`, `ipc_pop`, `ring_to_list`,
       `pow < 64` for 64-bit wrapping-counter refinement)
    4. Zero-copy ownership page-transfer state machine (`PageState`, `map_page`, `move_page`,
       voluntary `unmap_page`, `revoke_domain`, `domain_can_access`, `access_page`)
    5. Capability-mediated multi-domain microkernel transition system (`OSState`, `OSAction`,
       `OSStep`, `TraceEvent`, `ReachableTrace`, `Reachable`, `HasAuth`, `OSInvariant`)
-/

namespace AlienOS

/-! ## 1. Core Identifiers, Rights Constants & 64-bit Capability Codec -/

abbrev DomId   := Nat
abbrev SlotId  := Nat
abbrev FrameId := Nat
abbrev ChanId  := Nat

abbrev ObjId   := BitVec 24
abbrev Rights  := BitVec 8
abbrev Epoch   := BitVec 31
abbrev CapWord := BitVec 64
abbrev PteWord := BitVec 64
abbrev Pfn     := BitVec 40

/-- Canonical 8-bit capability right bitmasks pinned to `lib/os/sys.aln` (`os-right-*`) via `AlienOSModel.pins`. -/
def RIGHT_R_NAT : Nat := 1
def RIGHT_W_NAT : Nat := 2
def RIGHT_X_NAT : Nat := 4
def RIGHT_S_NAT : Nat := 8
def RIGHT_V_NAT : Nat := 16
def RIGHT_G_NAT : Nat := 32
def RIGHT_K_NAT : Nat := 64
def RIGHT_I_NAT : Nat := 128

/-- Read right (bit 0), matching `os-right-r` in `lib/os/sys.aln`. -/
def RIGHT_R : Rights := BitVec.ofNat 8 RIGHT_R_NAT
/-- Write right (bit 1), matching `os-right-w`. -/
def RIGHT_W : Rights := BitVec.ofNat 8 RIGHT_W_NAT
/-- Execute right (bit 2), matching `os-right-x`. -/
def RIGHT_X : Rights := BitVec.ofNat 8 RIGHT_X_NAT
/-- IPC send right (bit 3), matching `os-right-s`. -/
def RIGHT_S : Rights := BitVec.ofNat 8 RIGHT_S_NAT
/-- IPC receive right (bit 4), matching `os-right-v`. -/
def RIGHT_V : Rights := BitVec.ofNat 8 RIGHT_V_NAT
/-- Grant / derive right (bit 5), matching `os-right-g`. -/
def RIGHT_G : Rights := BitVec.ofNat 8 RIGHT_G_NAT
/-- Revoke-object / kill-domain right (bit 6), matching `os-right-k`. -/
def RIGHT_K : Rights := BitVec.ofNat 8 RIGHT_K_NAT
/-- Interrupt right (bit 7), matching `os-right-i`. -/
def RIGHT_I : Rights := BitVec.ofNat 8 RIGHT_I_NAT

/-- Bitfield masks partitioning a 64-bit capability word:
    bits 0..7 = rights (8b), bits 8..31 = obj_id (24b),
    bits 32..62 = epoch (31b), bit 63 = active (1b). -/
def CAP_MASK_RIGHTS : CapWord := 0x00000000000000FF#64
def CAP_MASK_OBJID  : CapWord := 0x00000000FFFFFF00#64
def CAP_MASK_EPOCH  : CapWord := 0x7FFFFFFF00000000#64
def CAP_MASK_ACTIVE : CapWord := 0x8000000000000000#64

/-- Pack `(obj_id, rights, epoch, active)` into one 64-bit capability word. -/
def cap_pack (obj_id : ObjId) (rights : Rights) (epoch : Epoch) (active : Bool) : CapWord :=
  (BitVec.setWidth 64 rights)
    ||| ((BitVec.setWidth 64 obj_id) <<< 8)
    ||| ((BitVec.setWidth 64 epoch) <<< 32)
    ||| (if active then CAP_MASK_ACTIVE else 0#64)

/-- Extract the 8-bit rights bitmask (bits 0..7). -/
def cap_rights (w : CapWord) : Rights := BitVec.setWidth 8 w

/-- Extract the 24-bit object identifier (bits 8..31). -/
def cap_obj_id (w : CapWord) : ObjId := BitVec.setWidth 24 (w >>> 8)

/-- Extract the 31-bit revocation epoch (bits 32..62). -/
def cap_epoch (w : CapWord) : Epoch := BitVec.setWidth 31 (w >>> 32)

/-- Extract the active flag (bit 63). -/
def cap_active (w : CapWord) : Bool := w.getLsbD 63

/-- Maximum 31-bit epoch (`2^31 - 1`); reaching it retires the object fail-closed (no ABA wrap). -/
def maxEpoch : Epoch := BitVec.allOnes 31

/-- Kernel object kind governing capability mediation across channels and domains. -/
inductive ObjKind where
  | generic
  | channel (chan : ChanId)
  | domain  (dom : DomId)
  deriving DecidableEq

/-- Authoritative kernel object table entry mirroring `ObjEntry` in `tests/alien_s_os_selftest.aln`. -/
structure ObjRecord where
  obj_epoch      : Epoch
  retired        : Bool
  creator        : DomId
  creator_rights : Rights
  kind           : ObjKind
  deriving DecidableEq

/-- Kernel object table indexed by 24-bit `ObjId`. -/
abbrev ObjTable := ObjId → ObjRecord

/-- Uninitialized object slot (`obj_epoch = 0`). -/
def emptyObjRecord : ObjRecord :=
  { obj_epoch := 0#31, retired := false, creator := 0, creator_rights := 0#8, kind := .generic }

/-- Empty kernel object table. -/
def emptyObjTable : ObjTable := fun _ => emptyObjRecord

/-- True iff `oid` has been initialized and has not been permanently retired. -/
def obj_is_live (objs : ObjTable) (oid : ObjId) : Bool :=
  !(objs oid).retired && ((objs oid).obj_epoch != 0#31)

/-- Validate a packed 64-bit capability against `objs` and required rights bitmask `req`. -/
def cap_check (objs : ObjTable) (w : CapWord) (req : Rights) : Bool :=
  let oid := cap_obj_id w
  let r := objs oid
  cap_active w
    && !r.retired
    && (r.obj_epoch != 0#31)
    && (cap_epoch w == r.obj_epoch)
    && ((cap_rights w &&& req) == req)

/-- Derive an attenuated capability word from `parent` (requires valid `parent` with `RIGHT_G`). -/
def cap_derive (objs : ObjTable) (parent : CapWord) (mask : Rights) : Option CapWord :=
  if cap_check objs parent RIGHT_G then
    some (cap_pack (cap_obj_id parent) (cap_rights parent &&& mask) (cap_epoch parent) true)
  else
    none

/-- O(1) per-object epoch revocation: increments `obj_epoch`, retiring permanently on saturation. -/
def cap_revoke_epoch (objs : ObjTable) (oid : ObjId) : ObjTable :=
  fun k =>
    if k == oid then
      let r := objs k
      if r.retired || (r.obj_epoch == maxEpoch) then
        { r with retired := true }
      else
        { r with obj_epoch := r.obj_epoch + 1#31 }
    else
      objs k

/-- O(1) single-slot revocation clearing bit 63 (`active = false`). -/
def cap_revoke_slot (w : CapWord) : CapWord :=
  w &&& ~~~CAP_MASK_ACTIVE

/-! ## 2. 64-bit Page Table Entry (PTE) Codec with Canonicality, W^X & `MOVED` Tombstone -/

/-- Hardware + OS PTE bit masks matching `pte_encode`/`pte_phys`/`pte_check` in
    `tests/alien_s_os_selftest.aln` (`PTE_MASK_PHYS = 4503599627366400 = 0x000FFFFFFFFFF000`). -/
def PTE_BIT_PRESENT : PteWord := 0x0000000000000001#64
def PTE_BIT_WRITE   : PteWord := 0x0000000000000002#64
def PTE_BIT_USER    : PteWord := 0x0000000000000004#64
def PTE_BIT_MOVED   : PteWord := 0x0000000000000200#64
def PTE_MASK_PHYS   : PteWord := 0x000FFFFFFFFFF000#64
def PTE_BIT_NX      : PteWord := 0x8000000000000000#64

/-- Union of all modeled hardware and OS PTE bitfields (bits 0, 1, 2, 9, 12..51, 63). -/
def PTE_USED_MASK : PteWord :=
  PTE_BIT_PRESENT ||| PTE_BIT_WRITE ||| PTE_BIT_USER ||| PTE_BIT_MOVED
    ||| PTE_MASK_PHYS ||| PTE_BIT_NX

/-- Pack a 40-bit 4 KiB PFN and permission/tombstone flags into a 64-bit PTE word. -/
def pte_pack (pfn : Pfn) (present writable user moved nx : Bool) : PteWord :=
  ((BitVec.setWidth 64 pfn) <<< 12)
    ||| (if present  then PTE_BIT_PRESENT else 0#64)
    ||| (if writable then PTE_BIT_WRITE   else 0#64)
    ||| (if user     then PTE_BIT_USER    else 0#64)
    ||| (if moved    then PTE_BIT_MOVED   else 0#64)
    ||| (if nx       then PTE_BIT_NX      else 0#64)

/-- Extract the 40-bit physical frame number (bits 12..51). -/
def pte_pfn (w : PteWord) : Pfn := BitVec.setWidth 40 (w >>> 12)

/-- Extract the 4 KiB-aligned 52-bit physical address (bits 12..51), matching `pte_phys`. -/
def pte_phys (w : PteWord) : PteWord := w &&& PTE_MASK_PHYS

/-- Extract the present bit (bit 0). -/
def pte_present (w : PteWord) : Bool := w.getLsbD 0

/-- Extract the writable bit (bit 1). -/
def pte_writable (w : PteWord) : Bool := w.getLsbD 1

/-- Extract the user-accessible bit (bit 2). -/
def pte_user (w : PteWord) : Bool := w.getLsbD 2

/-- Extract the OS `MOVED` tombstone bit (bit 9, hardware AVL bit). -/
def pte_moved (w : PteWord) : Bool := w.getLsbD 9

/-- Extract the No-Execute bit (bit 63). -/
def pte_nx (w : PteWord) : Bool := w.getLsbD 63

/-- Canonical PTE predicate at the kernel PTE-write boundary: all reserved/unmodeled bits
    (including hugepage PS bit 7 and hardware-updated A/D bits 5..6, which are cleared when the
    kernel writes a PTE via `pte_pack`/`pte_pack_wx`/`pte_mk_moved`/`pteEntryToWord`) are 0. -/
def pte_canonical (w : PteWord) : Bool :=
  (w &&& ~~~PTE_USED_MASK) == 0#64

/-- W^X policy predicate: a PTE is never simultaneously writable and executable (`!nx`). -/
def pte_wx_safe (w : PteWord) : Bool := !(pte_writable w && !pte_nx w)

/-- Tombstone policy predicate: a `MOVED` tombstone PTE is never hardware-present. -/
def pte_tombstone_safe (w : PteWord) : Bool := !(pte_moved w && pte_present w)

/-- Fail-closed W^X and tombstone-safe PTE constructor. -/
def pte_pack_wx (pfn : Pfn) (present writable user moved nx : Bool) : Option PteWord :=
  if (writable && !nx) || (moved && present) then
    none
  else
    some (pte_pack pfn present writable user moved nx)

/-- Canonical `MOVED` tombstone PTE installed on the sender after `move_page`. -/
def pte_mk_moved (pfn : Pfn) : PteWord :=
  pte_pack pfn false false false true true

/-- Hardware PTE R/W/X permission check for requested write and execute access modes
    (ring-3 U/S bit 2 isolation is tracked separately via `pte_user`):
    - read-only (`want_write = false, want_exec = false`) requires `present`
    - write (`want_write = true`) additionally requires `writable`
    - execute (`want_exec = true`) additionally requires `!nx` -/
def pte_check_hw (w : PteWord) (want_write want_exec : Bool) : Bool :=
  pte_present w
    && (!want_write || pte_writable w)
    && (!want_exec || !pte_nx w)

/-! ## 3. Physical Frame Bitmap Allocator & Multi-Word `BitVec 64` Refinement -/

/-- Bounded physical frame bitmap tracking total frames, per-frame allocation bits, and free count. -/
structure FrameBitmap where
  total_frames : Nat
  bits         : FrameId → Bool
  free_cnt     : Nat

/-- Initial all-free physical frame bitmap of `n` frames. -/
def emptyBitmap (n : Nat) : FrameBitmap :=
  { total_frames := n, bits := fun _ => false, free_cnt := n }

/-- True iff `fid` is in range and marked allocated. -/
def frame_is_allocated (bm : FrameBitmap) (fid : FrameId) : Bool :=
  decide (fid < bm.total_frames) && bm.bits fid

/-- Count indices `i < n` where `f i = true`. -/
def countRange (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => countRange f n + if f n then 1 else 0

/-- Exact number of allocated frames in `[0, bm.total_frames)`. -/
def allocated_count (bm : FrameBitmap) : Nat :=
  countRange bm.bits bm.total_frames

/-- Exact number of free frames in `[0, bm.total_frames)`. -/
def free_count (bm : FrameBitmap) : Nat :=
  countRange (fun i => !bm.bits i) bm.total_frames

/-- Linear scan for the lowest index `idx + k` (`k < rem`) with `f (idx + k) = false`. -/
def findFreeAux (f : Nat → Bool) (idx : Nat) : Nat → Option Nat
  | 0 => none
  | rem + 1 =>
    if !f idx then some idx
    else findFreeAux f (idx + 1) rem

/-- Find the lowest free frame index in `[0, bm.total_frames)`. -/
def find_free (bm : FrameBitmap) : Option FrameId :=
  findFreeAux bm.bits 0 bm.total_frames

/-- Allocate the lowest free physical frame; returns `none` iff no frame is free. -/
def frame_alloc (bm : FrameBitmap) : Option (FrameId × FrameBitmap) :=
  match find_free bm with
  | none => none
  | some fid =>
    some (fid, {
      total_frames := bm.total_frames
      bits := fun i => if i == fid then true else bm.bits i
      free_cnt := bm.free_cnt - 1
    })

/-- Free an allocated physical frame; rejects out-of-range or already-free frames (no double free). -/
def frame_free (bm : FrameBitmap) (fid : FrameId) : Option FrameBitmap :=
  if frame_is_allocated bm fid then
    some {
      total_frames := bm.total_frames
      bits := fun i => if i == fid then false else bm.bits i
      free_cnt := bm.free_cnt + 1
    }
  else
    none

/-- Inductive structural invariant on `FrameBitmap`. -/
def FrameBitmapInv (bm : FrameBitmap) : Prop :=
  (∀ i, bm.total_frames ≤ i → bm.bits i = false) ∧ bm.free_cnt = free_count bm

/-- 64-bit word trailing-zero scan mirroring `(ctz (bit-not w))` in `phys_alloc_frame`. -/
def wordCtzAux (w : BitVec 64) (i : Nat) : Nat → Nat
  | 0 => 64
  | rem + 1 => if w.getLsbD i then i else wordCtzAux w (i + 1) rem

/-- Count trailing zero bits of a 64-bit word (`64` when `w = 0`). -/
def word_ctz64 (w : BitVec 64) : Nat := wordCtzAux w 0 64

/-- Set bit `b` in a 64-bit bitmap word (`bit-or w (shl 1 bit)`). -/
def word_set_bit (w : BitVec 64) (b : Nat) : BitVec 64 :=
  w ||| (1#64 <<< b)

/-- Clear bit `b` in a 64-bit bitmap word (`bit-and w (bit-not (shl 1 bit))`). -/
def word_clear_bit (w : BitVec 64) (b : Nat) : BitVec 64 :=
  w &&& ~~~(1#64 <<< b)

/-- Construct the initial 64-bit bitmap word at index `wi` for `total_frames` frames:
    in-range bits are `0` (free); out-of-range tail padding bits (`wi * 64 + b >= total_frames`)
    are `1` so `ctz64 (~~~w)` never selects an out-of-range frame. -/
def emptyBitmapWord (total_frames wi : Nat) : BitVec 64 :=
  if (wi + 1) * 64 ≤ total_frames then
    0#64
  else if total_frames ≤ wi * 64 then
    BitVec.allOnes 64
  else
    BitVec.allOnes 64 <<< (total_frames - wi * 64)

/-- Concrete multi-word 64-bit physical bitmap array initialized for `total_frames` frames. -/
def emptyWordBitmap (total_frames : Nat) : Array (BitVec 64) :=
  Array.ofFn (n := (total_frames + 63) / 64) fun wi => emptyBitmapWord total_frames wi.val

/-- Multi-word 64-bit bitmap refinement relation matching `phys_alloc_frame` / `phys_free_frame`
    in `tests/alien_s_os_selftest.aln`:
    - `words.size = (bm.total_frames + 63) / 64`
    - For every valid word `wi` and bit `b < 64`, bit `b` equals `bm.bits (wi * 64 + b)` when
      in range, and equals `true` (occupied sentinel) for tail padding bits `>= bm.total_frames`. -/
def WordBitmapRefines (words : Array (BitVec 64)) (bm : FrameBitmap) : Prop :=
  words.size = (bm.total_frames + 63) / 64 ∧
  ∀ (wi : Nat) (hwi : wi < words.size) (b : Nat), b < 64 →
    (words[wi]).getLsbD b = if wi * 64 + b < bm.total_frames then bm.bits (wi * 64 + b) else true

/-- Scan `rem` 64-bit bitmap words starting at `wi` for the lowest word with a zero bit,
    mirroring `phys_alloc_frame` in `tests/alien_s_os_selftest.aln`. -/
def wordBitmapAllocAux (words : Array (BitVec 64)) (wi : Nat) : Nat →
    Option (FrameId × Array (BitVec 64))
  | 0 => none
  | rem + 1 =>
    if hwi : wi < words.size then
      let w := words[wi]
      if w == BitVec.allOnes 64 then
        wordBitmapAllocAux words (wi + 1) rem
      else
        let b := word_ctz64 (~~~w)
        some (wi * 64 + b, words.set wi (word_set_bit w b) hwi)
    else
      none

/-- Multi-word 64-bit physical frame allocator. -/
def word_bitmap_alloc (words : Array (BitVec 64)) : Option (FrameId × Array (BitVec 64)) :=
  wordBitmapAllocAux words 0 words.size

/-- Multi-word 64-bit physical frame deallocator mirroring `phys_free_frame`. -/
def word_bitmap_free (words : Array (BitVec 64)) (total_frames : Nat) (fid : FrameId) :
    Option (Array (BitVec 64)) :=
  if fid < total_frames then
    let wi := fid / 64
    let b := fid % 64
    if hwi : wi < words.size then
      let w := words[wi]
      if w.getLsbD b then
        some (words.set wi (word_clear_bit w b) hwi)
      else
        none
    else
      none
  else
    none

/-! ## 4. SPSC Bounded Power-of-2 IPC Ring Buffer -/

/-- IPC transfer descriptor mirroring `IpcDesc` in `tests/alien_s_os_selftest.aln`. -/
structure IpcDesc where
  frame_id : FrameId
  src_dom  : DomId
  dst_dom  : DomId
  cap_slot : SlotId
  byte_len : Nat
  deriving DecidableEq

/-- Zero-initialized IPC descriptor placeholder. -/
def defaultIpcDesc : IpcDesc :=
  { frame_id := 0, src_dom := 0, dst_dom := 0, cap_slot := 0, byte_len := 0 }

/-- Single-producer single-consumer power-of-2 bounded ring buffer mirroring
    `IpcRingHdr` + `ipc_ring_push` + `ipc_ring_pop` in `tests/alien_s_os_selftest.aln`. -/
structure SpscRing (α : Type) where
  pow   : Nat
  head  : Nat
  tail  : Nat
  slots : Nat → α

/-- Power-of-2 capacity `2 ^ pow` (always `≥ 1`). -/
def SpscRing.capacity {α : Type} (r : SpscRing α) : Nat := 2 ^ r.pow

/-- Power-of-2 wrap mask `capacity - 1`. -/
def SpscRing.mask {α : Type} (r : SpscRing α) : Nat := r.capacity - 1

/-- Number of live queued entries. -/
def SpscRing.used {α : Type} (r : SpscRing α) : Nat := r.tail - r.head

/-- Empty ring of capacity `2 ^ pow`. -/
def emptyRing {α : Type} (pow : Nat) (dflt : α) : SpscRing α :=
  { pow := pow, head := 0, tail := 0, slots := fun _ => dflt }

/-- Enqueue `item` if the ring is not full; returns `none` when full without modifying slots. -/
def ipc_push {α : Type} (r : SpscRing α) (item : α) : Option (SpscRing α) :=
  if r.tail - r.head ≥ r.capacity then
    none
  else
    let idx := r.tail &&& r.mask
    some {
      pow := r.pow
      head := r.head
      tail := r.tail + 1
      slots := fun i => if i == idx then item else r.slots i
    }

/-- Dequeue the oldest item in FIFO order; returns `none` when empty. -/
def ipc_pop {α : Type} (r : SpscRing α) : Option (α × SpscRing α) :=
  if r.head == r.tail then
    none
  else
    let idx := r.head &&& r.mask
    some (r.slots idx, {
      pow := r.pow
      head := r.head + 1
      tail := r.tail
      slots := r.slots
    })

/-- Extract `n` consecutive logical ring elements starting at `start` using bitmask indexing. -/
def ringToListAux {α : Type} (slots : Nat → α) (mask : Nat) (start : Nat) : Nat → List α
  | 0 => []
  | n + 1 => slots (start &&& mask) :: ringToListAux slots mask (start + 1) n

/-- Abstract mathematical FIFO queue represented by `r`. -/
def ring_to_list {α : Type} (r : SpscRing α) : List α :=
  ringToListAux r.slots r.mask r.head (r.tail - r.head)

/-- Boundedness, ordering, and 64-bit counter width invariant (`pow < 64`) for `SpscRing`. -/
def RingInv {α : Type} (r : SpscRing α) : Prop :=
  r.pow < 64 ∧ r.head ≤ r.tail ∧ r.tail - r.head ≤ r.capacity

/-! ## 5. Zero-Copy Ownership Page-Transfer State Machine -/

/-- Abstract per-domain PTE state for a physical frame. -/
inductive PteEntry where
  | unmapped
  | mapped (writable : Bool) (exec : Bool)
  | moved
  deriving DecidableEq

/-- Authoritative single-owner frame ownership state. -/
inductive FrameOwner where
  | free
  | owned (dom : DomId)
  deriving DecidableEq

/-- Deterministic MMU/fault-handler outcome of accessing a frame. -/
inductive PageAccessResult where
  | ok
  | errMoved
  | errUnmapped
  | errPerm
  | errFaulted
  deriving DecidableEq

/-- Hardware 64-bit PTE word encoding corresponding to an abstract `PteEntry`. -/
def pteEntryToWord (pfn : Pfn) (user : Bool) : PteEntry → PteWord
  | .unmapped      => pte_pack 0#40 false false false false true
  | .mapped w exec => pte_pack pfn true w user false (!exec)
  | .moved         => pte_mk_moved pfn

/-- Page ownership and per-domain PTE state. -/
structure PageState where
  total_frames : Nat
  dom_live     : DomId → Bool
  owner        : FrameId → FrameOwner
  ptes         : DomId → FrameId → PteEntry

/-- Initial page state with all `n` frames free and all PTEs unmapped. -/
def initPageState (n : Nat) (live : DomId → Bool) : PageState :=
  { total_frames := n
    dom_live := live
    owner := fun _ => .free
    ptes := fun _ _ => .unmapped }

/-- True iff domain `d` is live and holds an active mapping to physical frame `p`. -/
def domain_can_access (s : PageState) (d : DomId) (p : FrameId) : Bool :=
  s.dom_live d && match s.ptes d p with | .mapped _ _ => true | _ => false

/-- True iff domain `d` is live and holds a writable mapping to physical frame `p`. -/
def domain_can_write (s : PageState) (d : DomId) (p : FrameId) : Bool :=
  s.dom_live d && match s.ptes d p with | .mapped true _ => true | _ => false

/-- Deterministic access outcome for domain `d` reading (`is_write = false`) or writing
    (`is_write = true`) physical frame `p`; a `MOVED` tombstone always produces `.errMoved`,
    while a voluntarily unmapped frame produces `.errUnmapped`. -/
def access_page (s : PageState) (d : DomId) (p : FrameId) (is_write : Bool) : PageAccessResult :=
  if !s.dom_live d then .errFaulted
  else match s.ptes d p with
    | .moved => .errMoved
    | .unmapped => .errUnmapped
    | .mapped w _ => if is_write && !w then .errPerm else .ok

/-- Map a free frame `p` exclusively into live domain `d` under W^X enforcement. -/
def map_page (s : PageState) (d : DomId) (p : FrameId) (writable exec : Bool) : Option PageState :=
  if s.dom_live d && decide (p < s.total_frames) && (s.owner p == .free) && !(writable && exec) then
    some {
      s with
      owner := fun f => if f == p then .owned d else s.owner f
      ptes := fun d' f => if d' == d && f == p then .mapped writable exec else s.ptes d' f
    }
  else
    none

/-- Zero-copy linear ownership transfer (`!T` page move) from `src` to `dst`:
    atomically replaces `src`'s PTE with the `MOVED` tombstone and transfers exclusive
    ownership and mapping to `dst`. -/
def move_page (s : PageState) (src dst : DomId) (p : FrameId) : Option PageState :=
  if (src != dst) && s.dom_live src && s.dom_live dst && decide (p < s.total_frames)
      && (s.owner p == .owned src) then
    match s.ptes src p with
    | .mapped w x =>
      some {
        s with
        owner := fun f => if f == p then .owned dst else s.owner f
        ptes := fun d' f =>
          if f == p then
            if d' == src then .moved
            else if d' == dst then .mapped w x
            else s.ptes d' f
          else s.ptes d' f
      }
    | _ => none
  else
    none

/-- Voluntarily unmap a frame owned by `d`, clearing `d`'s PTE to `.unmapped` (reserving
    `.moved` / `ERR_MOVED` strictly for `move_page` linear ownership transfer) and releasing
    frame ownership. -/
def unmap_page (s : PageState) (d : DomId) (p : FrameId) : Option PageState :=
  if s.dom_live d && decide (p < s.total_frames) && (s.owner p == .owned d) then
    some {
      s with
      owner := fun f => if f == p then .free else s.owner f
      ptes := fun d' f => if d' == d && f == p then .unmapped else s.ptes d' f
    }
  else
    none

/-- Revoke/kill domain `d`: marks `d` dead, clears all its PTEs, and releases all frames it owned. -/
def revoke_domain (s : PageState) (d : DomId) : PageState :=
  {
    s with
    dom_live := fun d' => if d' == d then false else s.dom_live d'
    owner := fun f => if s.owner f == .owned d then .free else s.owner f
    ptes := fun d' f => if d' == d then .unmapped else s.ptes d' f
  }

/-- Inductive ownership exclusivity and W^X invariant for `PageState`. -/
def PageInv (s : PageState) : Prop :=
  (∀ f, s.total_frames ≤ f → s.owner f = .free) ∧
  (∀ d f w x, s.ptes d f = .mapped w x →
    s.dom_live d = true ∧ s.owner f = .owned d ∧ !(w && x) = true) ∧
  (∀ f d, s.owner f = .owned d →
    s.dom_live d = true ∧ f < s.total_frames ∧ ∃ w x, s.ptes d f = .mapped w x)

/-! ## 6. Capability-Mediated Multi-Domain Microkernel Transition System -/

/-- Per-domain capability slot table storing packed 64-bit capability words. -/
abbrev CapTable := DomId → SlotId → CapWord

/-- Empty capability table (all slots zeroed / inactive). -/
def emptyCapTable : CapTable := fun _ _ => 0#64

/-- Reclaim every frame owned by domain `d` in `[0, n)` back into the physical bitmap allocator. -/
def reclaimFramesAux (bm : FrameBitmap) (owner : FrameId → FrameOwner) (d : DomId) :
    Nat → FrameBitmap
  | 0 => bm
  | n + 1 =>
    let bm1 := reclaimFramesAux bm owner d n
    if owner n == .owned d then
      match frame_free bm1 n with
      | some bm2 => bm2
      | none => bm1
    else
      bm1

/-- Reclaim all physical frames owned by domain `d` back into `bm`. -/
def reclaim_domain_frames (bm : FrameBitmap) (owner : FrameId → FrameOwner) (d : DomId) :
    FrameBitmap :=
  reclaimFramesAux bm owner d bm.total_frames

/-- Unified Layer-0 microkernel state combining domains, objects, unique channel bindings,
    capabilities, physical frame bitmap, zero-copy page tables, and bounded IPC rings. -/
structure OSState where
  dom_live   : DomId → Bool
  dom_gen    : DomId → Nat
  objs       : ObjTable
  chan_bound : ChanId → Option ObjId
  caps       : CapTable
  frames     : FrameBitmap
  pages      : PageState
  rings      : ChanId → SpscRing IpcDesc

/-- Initial booted Layer-0 microkernel state: live boot domains have generation `1`,
    unallocated domain slots have generation `0` (available for `spawnDomain`),
    and no channels are bound yet. -/
def initOSState (nFrames ringPow : Nat) (initLive : DomId → Bool) : OSState :=
  {
    dom_live   := initLive
    dom_gen    := fun d => if initLive d then 1 else 0
    objs       := emptyObjTable
    chan_bound := fun _ => none
    caps       := emptyCapTable
    frames     := emptyBitmap nFrames
    pages      := initPageState nFrames initLive
    rings      := fun _ => emptyRing ringPow defaultIpcDesc
  }

/-- True iff domain `d` is live and holds a valid capability in `slot` with rights `req`. -/
def dom_cap_valid (s : OSState) (d : DomId) (slot : SlotId) (req : Rights) : Bool :=
  s.dom_live d && cap_check s.objs (s.caps d slot) req

/-- Update a single capability slot `(d, slot)` in `CapTable`. -/
def capTableSet (tbl : CapTable) (d : DomId) (slot : SlotId) (w : CapWord) : CapTable :=
  fun d' s' => if d' == d && s' == slot then w else tbl d' s'

/-- Clear every capability slot belonging to domain `d`. -/
def capTableClearDom (tbl : CapTable) (d : DomId) : CapTable :=
  fun d' s' => if d' == d then 0#64 else tbl d' s'

/-- Kernel syscall / transition actions issued by an acting domain (14 distinct actions).
    Every cross-domain interaction (`capGrant`, `capSend`, `movePage`, `ipcPush`,
    `ipcPop`, `killDomain`) is explicitly capability-mediated, and channel/domain object
    kinds are minted solely through `createChannel` and `spawnDomain` (unforgeable). -/
inductive OSAction where
  | createObj     (oid : ObjId) (kind : ObjKind) (slot : SlotId) (rights : Rights)
  | createChannel (chan : ChanId) (oid : ObjId) (slot : SlotId) (rights : Rights)
  | spawnDomain   (child : DomId) (ctrl_oid : ObjId) (ctrl_slot : SlotId) (ctrl_rights : Rights)
  | capDerive     (src_slot dst_slot : SlotId) (mask : Rights)
  | capGrant      (dom_slot src_slot dst_slot : SlotId) (dst : DomId) (mask : Rights)
  | capSend       (chan_slot cap_slot dst_chan_slot dst_slot : SlotId)
                  (dst : DomId) (mask : Rights)
  | capRevokeSlot (slot : SlotId)
  | capRevokeObj  (slot : SlotId)
  | allocMapPage  (writable exec : Bool)
  | unmapFreePage (fid : FrameId)
  | movePage      (chan_slot dst_chan_slot : SlotId) (dst : DomId) (fid : FrameId)
  | ipcPush       (chan_slot : SlotId) (chan : ChanId) (desc : IpcDesc)
  | ipcPop        (chan_slot : SlotId) (chan : ChanId)
  | killDomain    (ctrl_slot : SlotId) (target : DomId)
  deriving DecidableEq

/-- Small-step transition relation `OSStep s actor act s'` for the Layer-0 microkernel.
    - Every transition requires `s.dom_live actor = true`: faulted/killed domains cannot step.
    - Every capability-writing step (`createObj`, `createChannel`, `spawnDomain`, `capDerive`,
      `capGrant`, `capSend`) requires an empty destination slot (`cap_active = false`).
    - `.domain` objects are minted exclusively by `spawnDomain`, and `.channel` objects are
      minted exclusively by `createChannel` with unique 1-to-1 `chan_bound` registration.
    - Cross-domain actions (`capGrant`, `capSend`, `movePage`, `ipcPush`, `ipcPop`,
      `killDomain`) require valid capabilities matching the target domain or bound channel. -/
inductive OSStep : OSState → DomId → OSAction → OSState → Prop where
  | createObj {s : OSState} {actor : DomId} {oid : ObjId} {kind : ObjKind}
      {slot : SlotId} {rights : Rights}
      (hlive : s.dom_live actor = true)
      (hkind : kind = .generic)
      (hfresh : (s.objs oid).obj_epoch = 0#31 ∧ (s.objs oid).retired = false)
      (hempty : cap_active (s.caps actor slot) = false) :
      OSStep s actor (.createObj oid kind slot rights)
        { s with
          objs := fun k =>
            if k == oid then
              { obj_epoch := 1#31, retired := false, creator := actor,
                creator_rights := rights, kind := kind }
            else s.objs k
          caps := capTableSet s.caps actor slot (cap_pack oid rights 1#31 true) }
  | createChannel {s : OSState} {actor : DomId} {chan : ChanId} {oid : ObjId}
      {slot : SlotId} {rights : Rights}
      (hlive : s.dom_live actor = true)
      (hunbound : s.chan_bound chan = none)
      (hfresh : (s.objs oid).obj_epoch = 0#31 ∧ (s.objs oid).retired = false)
      (hempty : cap_active (s.caps actor slot) = false) :
      OSStep s actor (.createChannel chan oid slot rights)
        { s with
          objs := fun k =>
            if k == oid then
              { obj_epoch := 1#31, retired := false, creator := actor,
                creator_rights := rights, kind := .channel chan }
            else s.objs k
          chan_bound := fun c => if c == chan then some oid else s.chan_bound c
          caps := capTableSet s.caps actor slot (cap_pack oid rights 1#31 true) }
  | spawnDomain {s : OSState} {actor child : DomId} {ctrl_oid : ObjId}
      {ctrl_slot : SlotId} {ctrl_rights : Rights}
      (hlive : s.dom_live actor = true)
      (hunused : s.dom_live child = false ∧ s.dom_gen child = 0)
      (hfresh : (s.objs ctrl_oid).obj_epoch = 0#31 ∧ (s.objs ctrl_oid).retired = false)
      (hempty : cap_active (s.caps actor ctrl_slot) = false) :
      OSStep s actor (.spawnDomain child ctrl_oid ctrl_slot ctrl_rights)
        { s with
          dom_live := fun d => if d == child then true else s.dom_live d
          dom_gen  := fun d => if d == child then 1 else s.dom_gen d
          objs := fun k =>
            if k == ctrl_oid then
              { obj_epoch := 1#31, retired := false, creator := actor,
                creator_rights := ctrl_rights, kind := .domain child }
            else s.objs k
          caps := capTableSet s.caps actor ctrl_slot (cap_pack ctrl_oid ctrl_rights 1#31 true)
          pages := { s.pages with
            dom_live := fun d => if d == child then true else s.pages.dom_live d } }
  | capDerive {s : OSState} {actor : DomId} {src_slot dst_slot : SlotId} {mask : Rights}
      {child : CapWord}
      (hlive : s.dom_live actor = true)
      (hempty : cap_active (s.caps actor dst_slot) = false)
      (hder : cap_derive s.objs (s.caps actor src_slot) mask = some child) :
      OSStep s actor (.capDerive src_slot dst_slot mask)
        { s with caps := capTableSet s.caps actor dst_slot child }
  | capGrant {s : OSState} {actor dst : DomId} {dom_slot src_slot dst_slot : SlotId}
      {mask : Rights} {child : CapWord}
      (hlive : s.dom_live actor = true)
      (hdst : s.dom_live dst = true)
      (hdom : cap_check s.objs (s.caps actor dom_slot) RIGHT_G = true)
      (hdom_kind : (s.objs (cap_obj_id (s.caps actor dom_slot))).kind = .domain dst)
      (hempty : cap_active (s.caps dst dst_slot) = false)
      (hder : cap_derive s.objs (s.caps actor src_slot) mask = some child) :
      OSStep s actor (.capGrant dom_slot src_slot dst_slot dst mask)
        { s with caps := capTableSet s.caps dst dst_slot child }
  | capSend {s : OSState} {actor dst : DomId} {chan_slot cap_slot dst_chan_slot dst_slot : SlotId}
      {mask : Rights} {child : CapWord}
      (hlive : s.dom_live actor = true)
      (hdst : s.dom_live dst = true)
      (hsend : cap_check s.objs (s.caps actor chan_slot) RIGHT_S = true)
      (hrecv : cap_check s.objs (s.caps dst dst_chan_slot) RIGHT_V = true)
      (hchan : cap_obj_id (s.caps actor chan_slot) = cap_obj_id (s.caps dst dst_chan_slot))
      (hchan_kind : ∃ c, (s.objs (cap_obj_id (s.caps actor chan_slot))).kind = .channel c)
      (hempty : cap_active (s.caps dst dst_slot) = false)
      (hder : cap_derive s.objs (s.caps actor cap_slot) mask = some child) :
      OSStep s actor (.capSend chan_slot cap_slot dst_chan_slot dst_slot dst mask)
        { s with caps := capTableSet s.caps dst dst_slot child }
  | capRevokeSlot {s : OSState} {actor : DomId} {slot : SlotId}
      (hlive : s.dom_live actor = true) :
      OSStep s actor (.capRevokeSlot slot)
        { s with caps := capTableSet s.caps actor slot (cap_revoke_slot (s.caps actor slot)) }
  | capRevokeObj {s : OSState} {actor : DomId} {slot : SlotId}
      (hlive : s.dom_live actor = true)
      (hchk : cap_check s.objs (s.caps actor slot) RIGHT_K = true) :
      OSStep s actor (.capRevokeObj slot)
        { s with objs := cap_revoke_epoch s.objs (cap_obj_id (s.caps actor slot)) }
  | allocMapPage {s : OSState} {actor : DomId} {writable exec : Bool}
      {fid : FrameId} {bm' : FrameBitmap} {pg' : PageState}
      (hlive : s.dom_live actor = true)
      (halloc : frame_alloc s.frames = some (fid, bm'))
      (hmap : map_page s.pages actor fid writable exec = some pg') :
      OSStep s actor (.allocMapPage writable exec)
        { s with frames := bm', pages := pg' }
  | unmapFreePage {s : OSState} {actor : DomId} {fid : FrameId}
      {bm' : FrameBitmap} {pg' : PageState}
      (hlive : s.dom_live actor = true)
      (hunmap : unmap_page s.pages actor fid = some pg')
      (hfree : frame_free s.frames fid = some bm') :
      OSStep s actor (.unmapFreePage fid)
        { s with frames := bm', pages := pg' }
  | movePage {s : OSState} {actor dst : DomId} {chan_slot dst_chan_slot : SlotId}
      {fid : FrameId} {pg' : PageState}
      (hlive : s.dom_live actor = true)
      (hsend : cap_check s.objs (s.caps actor chan_slot) RIGHT_S = true)
      (hrecv : cap_check s.objs (s.caps dst dst_chan_slot) RIGHT_V = true)
      (hchan : cap_obj_id (s.caps actor chan_slot) = cap_obj_id (s.caps dst dst_chan_slot))
      (hchan_kind : ∃ c, (s.objs (cap_obj_id (s.caps actor chan_slot))).kind = .channel c)
      (hmove : move_page s.pages actor dst fid = some pg') :
      OSStep s actor (.movePage chan_slot dst_chan_slot dst fid)
        { s with pages := pg' }
  | ipcPush {s : OSState} {actor : DomId} {chan_slot : SlotId} {chan : ChanId} {desc : IpcDesc}
      {r' : SpscRing IpcDesc}
      (hlive : s.dom_live actor = true)
      (hsend : cap_check s.objs (s.caps actor chan_slot) RIGHT_S = true)
      (hbound : s.chan_bound chan = some (cap_obj_id (s.caps actor chan_slot)))
      (hchan_kind : (s.objs (cap_obj_id (s.caps actor chan_slot))).kind = .channel chan)
      (hpush : ipc_push (s.rings chan) desc = some r') :
      OSStep s actor (.ipcPush chan_slot chan desc)
        { s with rings := fun c => if c == chan then r' else s.rings c }
  | ipcPop {s : OSState} {actor : DomId} {chan_slot : SlotId} {chan : ChanId}
      {item : IpcDesc} {r' : SpscRing IpcDesc}
      (hlive : s.dom_live actor = true)
      (hrecv : cap_check s.objs (s.caps actor chan_slot) RIGHT_V = true)
      (hbound : s.chan_bound chan = some (cap_obj_id (s.caps actor chan_slot)))
      (hchan_kind : (s.objs (cap_obj_id (s.caps actor chan_slot))).kind = .channel chan)
      (hpop : ipc_pop (s.rings chan) = some (item, r')) :
      OSStep s actor (.ipcPop chan_slot chan)
        { s with rings := fun c => if c == chan then r' else s.rings c }
  | killDomain {s : OSState} {actor target : DomId} {ctrl_slot : SlotId}
      (hlive : s.dom_live actor = true)
      (hne : target ≠ actor)
      (hchk : cap_check s.objs (s.caps actor ctrl_slot) RIGHT_K = true)
      (hdom_kind : (s.objs (cap_obj_id (s.caps actor ctrl_slot))).kind = .domain target) :
      OSStep s actor (.killDomain ctrl_slot target)
        { s with
          dom_live := fun d => if d == target then false else s.dom_live d
          dom_gen  := fun d => if d == target then s.dom_gen d + 1 else s.dom_gen d
          caps     := capTableClearDom s.caps target
          frames   := reclaim_domain_frames s.frames s.pages.owner target
          pages    := revoke_domain s.pages target }

/-- Exact provenance event emitted on every succeeded `OSStep`, binding capability creation
    and delegation steps to the exact pre-state `ObjId` of the transferred capability. -/
inductive TraceEvent where
  | createObj     (actor : DomId) (oid : ObjId) (kind : ObjKind) (slot : SlotId) (rights : Rights)
  | createChannel (actor : DomId) (chan : ChanId) (oid : ObjId) (slot : SlotId) (rights : Rights)
  | spawnDomain   (actor child : DomId) (ctrl_oid : ObjId) (slot : SlotId) (rights : Rights)
  | capDerive     (actor : DomId) (oid : ObjId) (src_slot dst_slot : SlotId) (mask : Rights)
  | capGrant      (actor dst : DomId) (oid : ObjId) (dom_slot src_slot dst_slot : SlotId) (mask : Rights)
  | capSend       (actor dst : DomId) (chan_oid oid : ObjId)
                  (chan_slot cap_slot dst_chan_slot dst_slot : SlotId) (mask : Rights)
  | other         (actor : DomId) (act : OSAction)
  deriving DecidableEq

/-- Extract the exact `TraceEvent` corresponding to `(actor, act)` executed in pre-state `s`. -/
def stepEvent (s : OSState) (actor : DomId) : OSAction → TraceEvent
  | .createObj oid kind slot rights =>
      .createObj actor oid kind slot rights
  | .createChannel chan oid slot rights =>
      .createChannel actor chan oid slot rights
  | .spawnDomain child ctrl_oid ctrl_slot ctrl_rights =>
      .spawnDomain actor child ctrl_oid ctrl_slot ctrl_rights
  | .capDerive src_slot dst_slot mask =>
      .capDerive actor (cap_obj_id (s.caps actor src_slot)) src_slot dst_slot mask
  | .capGrant dom_slot src_slot dst_slot dst mask =>
      .capGrant actor dst (cap_obj_id (s.caps actor src_slot)) dom_slot src_slot dst_slot mask
  | .capSend chan_slot cap_slot dst_chan_slot dst_slot dst mask =>
      .capSend actor dst (cap_obj_id (s.caps actor chan_slot)) (cap_obj_id (s.caps actor cap_slot))
        chan_slot cap_slot dst_chan_slot dst_slot mask
  | act => .other actor act

/-- Execution trace recording every succeeded `TraceEvent` from an initial state. -/
abbrev Trace := List TraceEvent

/-- Reflexive-transitive closure of `OSStep` recording exact `stepEvent` provenance. -/
inductive ReachableTrace : OSState → Trace → OSState → Prop where
  | refl (s : OSState) : ReachableTrace s [] s
  | step {s0 s1 s2 : OSState} {tr : Trace} {actor : DomId} {act : OSAction}
      (hreach : ReachableTrace s0 tr s1)
      (hstep : OSStep s1 actor act s2) :
      ReachableTrace s0 (tr ++ [stepEvent s1 actor act]) s2

/-- State reachability under `OSStep`. -/
def Reachable (s0 s : OSState) : Prop :=
  ∃ tr, ReachableTrace s0 tr s

/-- Tight trace-level provenance relation: `HasAuth oid tr d r` holds iff domain `d` obtained
    at least rights `r` on object `oid` in trace `tr` strictly via creating `oid` (`createObj`,
    `createChannel`, or `spawnDomain`) or via a chain of `GRANT`-authorized
    `capDerive` / `capGrant` / `capSend` steps targeting that exact `oid`. -/
inductive HasAuth (oid : ObjId) : Trace → DomId → Rights → Prop where
  | create {tr : Trace} {d : DomId} {kind : ObjKind} {slot : SlotId} {r0 : Rights} :
      HasAuth oid (tr ++ [.createObj d oid kind slot r0]) d r0
  | createChan {tr : Trace} {d : DomId} {chan : ChanId} {slot : SlotId} {r0 : Rights} :
      HasAuth oid (tr ++ [.createChannel d chan oid slot r0]) d r0
  | spawn {tr : Trace} {d child : DomId} {slot : SlotId} {r0 : Rights} :
      HasAuth oid (tr ++ [.spawnDomain d child oid slot r0]) d r0
  | derive {tr : Trace} {d : DomId} {ss ds : SlotId} {r_src mask : Rights}
      (hsrc : HasAuth oid tr d r_src)
      (hgrant : (r_src &&& RIGHT_G) = RIGHT_G) :
      HasAuth oid (tr ++ [.capDerive d oid ss ds mask]) d (r_src &&& mask)
  | grant {tr : Trace} {src dst : DomId} {doms ss ds : SlotId} {r_src mask : Rights}
      (hsrc : HasAuth oid tr src r_src)
      (hgrant : (r_src &&& RIGHT_G) = RIGHT_G) :
      HasAuth oid (tr ++ [.capGrant src dst oid doms ss ds mask]) dst (r_src &&& mask)
  | send {tr : Trace} {src dst : DomId} {chan_oid : ObjId} {cs caps dcs ds : SlotId}
      {r_src mask : Rights}
      (hsrc : HasAuth oid tr src r_src)
      (hgrant : (r_src &&& RIGHT_G) = RIGHT_G) :
      HasAuth oid (tr ++ [.capSend src dst chan_oid oid cs caps dcs ds mask]) dst (r_src &&& mask)
  | weaken {tr : Trace} {d : DomId} {r1 r2 : Rights}
      (h : HasAuth oid tr d r1)
      (hsub : (r2 &&& ~~~r1) = 0#8) :
      HasAuth oid tr d r2
  | lift {tr : Trace} {d : DomId} {r : Rights} {ev : TraceEvent}
      (h : HasAuth oid tr d r) :
      HasAuth oid (tr ++ [ev]) d r

/-- Partition boundary isolation predicate for a domain set `S`:
    1. Every domain in `S` is already allocated (not an unspawned `dom_gen = 0` slot)
    2. No live domain outside `S` holds any valid `.domain d` capability for any `d ∈ S`
    3. Bidirectional `ChanId` isolation: if any live domain `d ∈ S` holds ANY valid capability
       for `.channel c`, then NO live domain `a ∉ S` holds ANY valid capability for `.channel c`
       (neither `RIGHT_S` nor `RIGHT_V`, nor any other right bit) -/
def NoCrossBoundaryAuthority (s : OSState) (S : DomId → Prop) : Prop :=
  (∀ d, S d → s.dom_gen d ≠ 0) ∧
  (∀ a slot d req, ¬ S a → S d → s.dom_live a = true →
    cap_check s.objs (s.caps a slot) req = true →
    (s.objs (cap_obj_id (s.caps a slot))).kind ≠ .domain d) ∧
  (∀ a sa d sd c reqA reqD, ¬ S a → S d → s.dom_live a = true → s.dom_live d = true →
    cap_check s.objs (s.caps a sa) reqA = true →
    cap_check s.objs (s.caps d sd) reqD = true →
    (s.objs (cap_obj_id (s.caps a sa))).kind = .channel c →
    (s.objs (cap_obj_id (s.caps d sd))).kind ≠ .channel c)

/-- Unique 1-to-1 channel binding invariant: every bound `ChanId` maps to an initialized/retired
    `.channel c` object, and conversely every initialized/retired `.channel c` object is the unique
    object registered in `chan_bound c` (ruling out forged duplicate `.channel` objects). -/
def ChanBoundInv (s : OSState) : Prop :=
  (∀ c oid, s.chan_bound c = some oid →
    (s.objs oid).kind = .channel c ∧
    ((s.objs oid).obj_epoch ≠ 0#31 ∨ (s.objs oid).retired = true)) ∧
  (∀ oid c, ((s.objs oid).obj_epoch ≠ 0#31 ∨ (s.objs oid).retired = true) →
    (s.objs oid).kind = .channel c → s.chan_bound c = some oid)

/-- Master Layer-0 microkernel state invariant preserved across all 14 `OSStep` transitions:
    1. Domain liveness coherence between `OSState` and `PageState`
    2. Frame-table total size coherence between `PageState` and `FrameBitmap`
    3. Dead domains hold zero active capabilities
    4. Every active capability has rights bounded by `creator_rights`, points to an initialized
       or retired object, and never carries a future epoch (`cap_epoch <= obj_epoch`, ruling out
       future-epoch resurrection across O(1) epoch revocation)
    5. Physical frame bitmap invariant (`allocated_count + free_cnt = total_frames`)
    6. Zero-copy page ownership exclusivity and W^X invariant (`PageInv`)
    7. Exact synchronization between physical frame bitmap and page ownership table
    8. Bounded power-of-2 ring invariant (`pow < 64`) on every IPC channel
    9. Unique 1-to-1 channel binding invariant (`ChanBoundInv`) -/
def OSInvariant (s : OSState) : Prop :=
  (s.pages.dom_live = s.dom_live) ∧
  (s.pages.total_frames = s.frames.total_frames) ∧
  (∀ d slot, s.dom_live d = false → cap_active (s.caps d slot) = false) ∧
  (∀ d slot, cap_active (s.caps d slot) = true →
    let oid := cap_obj_id (s.caps d slot)
    ((cap_rights (s.caps d slot) &&& ~~~(s.objs oid).creator_rights) = 0#8) ∧
    ((s.objs oid).obj_epoch ≠ 0#31 ∨ (s.objs oid).retired = true) ∧
    ((cap_epoch (s.caps d slot)).toNat ≤ (s.objs oid).obj_epoch.toNat)) ∧
  FrameBitmapInv s.frames ∧
  PageInv s.pages ∧
  (∀ f, s.frames.bits f = decide (s.pages.owner f ≠ .free)) ∧
  (∀ c, RingInv (s.rings c)) ∧
  ChanBoundInv s

end AlienOS

namespace AlienOS

/- Reference SDK slot projection only (`os_ref`, `os_ref_index`, `os_ref_ipc`, `os_ref_life`, `os_sys`).
   This is separate from the packed 31-bit object epoch and from `OSStep`.
   Natural numbers represent validated exact counters; missing `slot_retired` is false.
   Numeric ids represent canonical `c<n>` within one boot. External principal, rights,
   object/ancestor, scope, table-room, transfer existence/ownership, effect/sequence
   room and reservation-pin checks are assumed by a
   succeeding projected operation. Slot checks below are necessary local gates,
   not sufficient authorization for a complete handler, and do not verify binaries.
   No transition permits arbitrary slot overwrite or resetting `next_cap`.
   IPC commit's temporary reactivation is a check view, never a stored slot update. -/

/-- Exact JSON/JavaScript-safe SDK counter ceiling in `os-ctr-max`, not `maxEpoch`. -/
def refSlotEpochMax : Nat := 4503599627370495

/-- `os-ctr-next` on validated non-negative counters; `none` represents its -1 sentinel. -/
def refSlotEpochNext (epoch : Nat) : Option Nat :=
  if epoch < refSlotEpochMax then some (epoch + 1) else none

/-- Only the reference slot fields affecting local revocation and reservation checks. -/
structure RefSlot where
  epoch : Nat
  active : Bool
  retired : Bool
  oneshot : Bool
  deriving DecidableEq

/-- Shared deactivation update of `revoke-slot` and the one-shot branch of `ref-consume`. -/
def refSlotDeactivate (c : RefSlot) : RefSlot :=
  match refSlotEpochNext c.epoch with
  | none => { c with active := false, retired := true }
  | some ne => { c with active := false, epoch := ne }

/-- Necessary local gate of `slot-live-err`, before owner/object/ancestor checks. -/
def refSlotLive (c : RefSlot) : Bool := c.active && !c.retired

/-- Necessary one-shot scope gate: exhausted slots fail before a successful use. -/
def refSlotUseAllowed (c : RefSlot) : Bool :=
  refSlotLive c && (!c.oneshot || (refSlotEpochNext c.epoch).isSome)

/-- Local `commit-err` gate; matching one-shot reservations may use an inactive slot. -/
def refSlotCommitAllowed (c : RefSlot) (savedEpoch : Nat) : Bool :=
  !c.retired && (c.active || (c.oneshot && decide (c.epoch = savedEpoch)))

/-- A single-boot authoritative slot table and monotonically issued numeric `next_cap`. -/
structure RefSlotState where
  slots : Nat → Option RefSlot
  nextCap : Nat

/-- Update one existing id or remove it; only the operational constructors call this. -/
def refSlotPut (s : RefSlotState) (id : Nat) (c : Option RefSlot) : RefSlotState :=
  { s with slots := fun k => if k = id then c else s.slots k }

/-- Ordinary token lookup; an evicted id fails just like an inactive or retired record. -/
def refSlotTokenAccepted (s : RefSlotState) (id : Nat) : Bool :=
  match s.slots id with
  | none => false
  | some c => refSlotLive c

/-- Reservation epoch lookup using `commit-err`'s local view, without persisting reactivation. -/
def refSlotReservationAccepted (s : RefSlotState) (id savedEpoch : Nat) : Bool :=
  match s.slots id with
  | none => false
  | some c => refSlotCommitAllowed c savedEpoch

/-- Events record projected operations. Commit records its local slot gate, not delivery. -/
inductive RefSlotEvent where
  | revoke (id : Nat)
  | use (id : Nat)
  | evict (id : Nat)
  | mint (id : Nat)
  | commit (id savedEpoch : Nat) (passesLocalGate : Bool)
  deriving DecidableEq

/-- Operational slot projection: authorized revocation can act on a stale slot; one-shot use
    obeys the scope ceiling. Eviction is an internal mint suboperation and admits any found
    record here: full validity and reservation pinning are external, and a record that
    passes `refSlotLive` can still be stale due to an owner, object or ancestor change.
    Minting consumes only a fresh monotonic ID. Commit checks the local slot gate without
    deciding delivery; reservation creation/deletion is external. A projected trace need
    not satisfy all external guards. Operations that leave the projection unchanged stutter. -/
inductive RefSlotStep : RefSlotState → RefSlotEvent → RefSlotState → Prop where
  | revoke {s : RefSlotState} {id : Nat} {c : RefSlot}
      (found : s.slots id = some c) :
      RefSlotStep s (.revoke id) (refSlotPut s id (some (refSlotDeactivate c)))
  | use {s : RefSlotState} {id : Nat} {c : RefSlot}
      (found : s.slots id = some c) (allowed : refSlotUseAllowed c = true) :
      RefSlotStep s (.use id)
        (if c.oneshot then refSlotPut s id (some (refSlotDeactivate c)) else s)
  | evict {s : RefSlotState} {id : Nat} {c : RefSlot}
      (found : s.slots id = some c) :
      RefSlotStep s (.evict id) (refSlotPut s id none)
  | mint {s : RefSlotState} (oneshot : Bool)
      (room : s.nextCap < refSlotEpochMax) (fresh : s.slots s.nextCap = none) :
      RefSlotStep s (.mint s.nextCap)
        { slots := (refSlotPut s s.nextCap
            (some { epoch := 1, active := true, retired := false, oneshot := oneshot })).slots,
          nextCap := s.nextCap + 1 }
  | commit (s : RefSlotState) (id savedEpoch : Nat) :
      RefSlotStep s (.commit id savedEpoch (refSlotReservationAccepted s id savedEpoch)) s

/-- Non-arbitrary finite operational trace, preserving exact projected event provenance. -/
inductive RefSlotTrace : RefSlotState → List RefSlotEvent → RefSlotState → Prop where
  | refl (s : RefSlotState) : RefSlotTrace s [] s
  | step {s0 s1 s2 : RefSlotState} {events : List RefSlotEvent} {event : RefSlotEvent}
      (prior : RefSlotTrace s0 events s1) (op : RefSlotStep s1 event s2) :
      RefSlotTrace s0 (events ++ [event]) s2

/-- A previously issued retired id stays saturated and inactive, or is absent after eviction.
    `id < nextCap` remembers issuance even after deletion and excludes ABA by later minting. -/
def RefSlotRetiredAt (s : RefSlotState) (id : Nat) : Prop :=
  id < s.nextCap ∧ ∀ c, s.slots id = some c →
    c.epoch = refSlotEpochMax ∧ c.retired = true ∧ c.active = false

end AlienOS
-- BEGIN ALIENOSMODEL PINNED FOOTER
-- END ALIENOSMODEL PINNED FOOTER
