/- Pure-ACR Wave 8D-1: Formal verification of QUIC AVL SentTree / RFC 9002 loss recovery
   and congestion control (`lib/acr_quic.aln`) and HTTP/2 RFC 9113 flow-control windows,
   server stream lifecycle, and RFC 7541 HPACK dynamic table eviction (`lib/acr_h2.aln`).
   Dependency-free Lean 4 (Init core only, no Lake, no Mathlib).

   What is proved (0 sorry, 0 axiom, 0 admit, 0 native_decide, 0 unsafe, 0 partial):
   1. `QuicSentTree` (QUIC AVL SentTree & RFC 9002 loss recovery / congestion control,
      `lib/acr_quic.aln:640-675, 796-804, 1275-1565, 2044-2098`):
      - Faithful inductive AVL tree `SentTree` storing `(pn, sentBytes, sentTime, ackEliciting)`
        with cached `height`, `size`, and `tmax` (latest send time, `-1` on empty tip, matching
        `SnNode` in `lib/acr_quic.aln:653` and `sn-tmax` at `:1284`), plus `rotL`, `rotR`,
        `rebalance`, `insert`, `deleteMin`, `delete`, `snRangeDesc`, `snAll`, `ackedPackets`
        (both descending-range fast path and full-scan fallback), and `lostPackets`.
      - Exact lookup semantics across `insert` and `delete` (`lookup_insert`, `lookup_delete`).
      - Exactness (soundness, completeness, duplicate-freeness) of `snAll`, `snRangeDesc`,
        `ackedPackets`, and `lostPackets`, plus exact post-deletion lookup characterization
        for ACK processing and loss detection (`ackPackets_lookup_iff`, `detectLost_lookup_iff`).
      - BST ordering, AVL balance, exact cached `height`/`size`/`tmax` metadata (`tmax_spec`),
        and logarithmic height bound (`fib (t.height + 2) <= t.size + 1` and
        `2 ^ (t.height / 2) <= t.size + 1`).
      - Three-space (`initial`, `handshake`, `app`) congestion transition system with a separate
        shared `bif : Int` counter updated with the real `max 0 (bif - sz)` clamp across
        `sendPacket`, `ackSpace` (including rejection of ACKs with `largest >= nextPn`, error 10),
        `declareLoss`, `probeSpace`, `triggerPto`, and `discardSpace`: proves
        `bif = totalExactBytes` (zero drift across all 3 spaces, clamp never hides underflow),
        `cwnd >= MIN_CWND (2400)`, and the real send-gate bound `bif' <= cwnd + 100` for
        non-probe sends (`probes = 0`, gate `bif + 1200 <= cwnd`, `pktBytes <= 1300`), with a
        non-vacuity witness exercising multi-space sends, a 1250-byte send reaching `cwnd + 50`,
        PTO probe bypass, ACK range, duplicate ACK, loss declaration, space discard, and
        unsent-PN ACK rejection.
   2. `H2Safety` (HTTP/2 RFC 9113 flow control, server stream lifecycle, and RFC 7541 HPACK
      dynamic table, `lib/acr_h2.aln:983-1035, 1225, 1678-1840, 1985-2365`):
      - `FlowControl`: models `writer-peer-settings`, `writer-window-update`, `drain-pending-pass`,
        and `writer-drop-stream` (`closeStream`), including connection/stream overflow handling
        (`GOAWAY(FLOW_CONTROL_ERROR)` on connection or `SETTINGS_INITIAL_WINDOW_SIZE` overflow,
        `RST_STREAM(FLOW_CONTROL_ERROR)` on stream overflow), exact credit conservation
        `totalSent + window = totalWinGranted`, step-level proof of check-then-GOAWAY for
        `SETTINGS_INITIAL_WINDOW_SIZE`, and a non-vacuity witness.
      - `SrvStream`: faithful model of `H2SrvState`'s `streams` map, `active` bitmask (bit 1 =
        writer open, bit 2 = handler running), `lastSid`, and `srv-idle-p` across `HEADERS`
        (new & trailers), `DATA`, `RST_STREAM`, `WINDOW_UPDATE`, `PUSH_PROMISE` (rejected),
        `PRIORITY` (ignored), `writerEv`, and `handlerDone`: proves monotonic odd client stream
        IDs (`NoDup openedHistory`, zero even push IDs), active-bit consistency, non-reopening
        of dropped streams, idle/closed frame error classification, and a non-vacuity witness.
      - `HpackTable`: RFC 7541 §4.4 dynamic table over raw octet lists (`List UInt8`, exact
        octet length `name.length + val.length + 32`), explicit `protoMax` bound matching
        `hpackctx-proto-max-size` (`lib/acr_h2.aln:1225`), rejection of dynamic table size
        updates exceeding `protoMax`, `setProtoMax`, FIFO tail eviction (`evictToFit`),
        `tableBytes = exactTableBytes entries /\ tableBytes <= maxSize <= protoMax` across all
        reachable states, and a non-vacuity witness.

   Model assumptions (honest scope): packet numbers, byte counts, and timestamps in `QuicSentTree`
   are modeled as unbounded `Nat` (64-bit fixnum wraparound is not modeled); `FlowControl` models
   stream send windows as `Int` (matching RFC 9113 §6.9.2 negative windows after
   `SETTINGS_INITIAL_WINDOW_SIZE` shrinkage) with explicit `MAX_WINDOW = 2^31 - 1` caps; this is
   a hand-written abstraction of `lib/acr_quic.aln` and `lib/acr_h2.aln`, not a mechanically
   extracted refinement proof of the Alien compiler or runtime. -/
namespace QuicH2Safety

/-! =========================================================================
    PART 1: QUIC AVL SentTree & RFC 9002 Loss Recovery / Congestion Control
    ========================================================================= -/
namespace QuicSentTree

/-- One in-flight QUIC packet tracked in the packet-number-space SentTree
    (`QSent` in `lib/acr_quic.aln:641`). -/
structure SentPacket where
  pn : Nat
  sentBytes : Nat
  sentTime : Nat
  ackEliciting : Bool
  deriving DecidableEq, Repr

/-- AVL tree of in-flight packets ordered by packet number `pn`, caching subtree
    `height`, `size` (packet count), and `tmax` (latest send time, `-1` on empty tip;
    matches `SnNode` in `lib/acr_quic.aln:653`). -/
inductive SentTree where
  | tip
  | node (l : SentTree) (p : SentPacket) (r : SentTree) (h : Nat) (sz : Nat) (tmax : Int)
  deriving DecidableEq, Repr

/-- Cached height of a `SentTree` (`sn-height`, `lib/acr_quic.aln:1276`). -/
def SentTree.height : SentTree → Nat
  | .tip => 0
  | .node _ _ _ h _ _ => h

/-- Cached packet count of a `SentTree` (`sn-count`, `lib/acr_quic.aln:1280`). -/
def SentTree.size : SentTree → Nat
  | .tip => 0
  | .node _ _ _ _ sz _ => sz

/-- Cached latest send time of a `SentTree`, `-1` when empty (`sn-tmax`, `lib/acr_quic.aln:1284`). -/
def SentTree.tmax : SentTree → Int
  | .tip => -1
  | .node _ _ _ _ _ tm => tm

/-- Smart node constructor computing cached height, size, and latest send time
    (`sn-node`, `lib/acr_quic.aln:1288`). -/
def mkNode (l : SentTree) (p : SentPacket) (r : SentTree) : SentTree :=
  .node l p r
    (1 + max l.height r.height)
    (1 + l.size + r.size)
    (max (p.sentTime : Int) (max l.tmax r.tmax))

/-- Exact recursive height (ground truth, independent of cached field). -/
def exactHeight : SentTree → Nat
  | .tip => 0
  | .node l _ r _ _ _ => 1 + max (exactHeight l) (exactHeight r)

/-- Exact recursive packet count (ground truth, independent of cached field). -/
def exactSize : SentTree → Nat
  | .tip => 0
  | .node l _ r _ _ _ => 1 + exactSize l + exactSize r

/-- Exact recursive latest send time (`-1` when empty). -/
def exactTmax : SentTree → Int
  | .tip => -1
  | .node l p r _ _ _ => max (p.sentTime : Int) (max (exactTmax l) (exactTmax r))

/-- Exact recursive sum of `sentBytes` across all nodes in the tree
    (ground truth for `sent-bytes (sn-all sent nil) 0`, `lib/acr_quic.aln:792`). -/
def exactBytes : SentTree → Nat
  | .tip => 0
  | .node l p r _ _ _ => p.sentBytes + exactBytes l + exactBytes r

/-- Predicate holding of every packet number stored in a `SentTree`. -/
def AllKeys (P : Nat → Prop) : SentTree → Prop
  | .tip => True
  | .node l p r _ _ _ => P p.pn ∧ AllKeys P l ∧ AllKeys P r

/-- Strict binary search tree ordering invariant on packet numbers. -/
def BST : SentTree → Prop
  | .tip => True
  | .node l p r _ _ _ =>
      AllKeys (fun k => k < p.pn) l ∧
      AllKeys (fun k => p.pn < k) r ∧
      BST l ∧ BST r

/-- Metadata exactness invariant: every node caches exact height, size, and `tmax`. -/
def MetaValid : SentTree → Prop
  | .tip => True
  | .node l p r h sz tm =>
      h = 1 + max l.height r.height ∧
      sz = 1 + l.size + r.size ∧
      tm = max (p.sentTime : Int) (max l.tmax r.tmax) ∧
      MetaValid l ∧ MetaValid r

/-- AVL balance invariant: subtree heights differ by at most 1 at every node. -/
def Balanced : SentTree → Prop
  | .tip => True
  | .node l _ r _ _ _ =>
      l.height ≤ r.height + 1 ∧
      r.height ≤ l.height + 1 ∧
      Balanced l ∧ Balanced r

/-- Combined AVL invariant: strict BST + exact cached metadata + AVL height balance. -/
def AVL (t : SentTree) : Prop :=
  BST t ∧ MetaValid t ∧ Balanced t

/-! ### Rotations, Rebalance, Lookup, Insert, DeleteMin, Delete -/

/-- Right rotation on a left-heavy node. -/
def rotR (l : SentTree) (p : SentPacket) (r : SentTree) : SentTree :=
  match l with
  | .node ll lp lr _ _ _ => mkNode ll lp (mkNode lr p r)
  | .tip => mkNode l p r

/-- Left rotation on a right-heavy node. -/
def rotL (l : SentTree) (p : SentPacket) (r : SentTree) : SentTree :=
  match r with
  | .node rl rp rr _ _ _ => mkNode (mkNode l p rl) rp rr
  | .tip => mkNode l p r

/-- Restore AVL balance over subtrees whose heights differ by at most 2
    (`sn-balance`, `lib/acr_quic.aln:1292-1315`). -/
def rebalance (l : SentTree) (p : SentPacket) (r : SentTree) : SentTree :=
  if l.height > r.height + 1 then
    match l with
    | .node ll lp lr _ _ _ =>
      if ll.height ≥ lr.height then
        rotR l p r
      else
        match lr with
        | .node ml mp mr _ _ _ => mkNode (mkNode ll lp ml) mp (mkNode mr p r)
        | .tip => mkNode l p r
    | .tip => mkNode l p r
  else if r.height > l.height + 1 then
    match r with
    | .node rl rp rr _ _ _ =>
      if rr.height ≥ rl.height then
        rotL l p r
      else
        match rl with
        | .node ml mp mr _ _ _ => mkNode (mkNode l p ml) mp (mkNode mr rp rr)
        | .tip => mkNode l p r
    | .tip => mkNode l p r
  else
    mkNode l p r

/-- BST lookup by packet number (`sn-get`, `lib/acr_quic.aln:1328`). -/
def lookup : SentTree → Nat → Option SentPacket
  | .tip, _ => none
  | .node l q r _ _ _, pn =>
    if pn < q.pn then lookup l pn
    else if q.pn < pn then lookup r pn
    else some q

/-- Insert packet `p`, replacing any existing entry with the same packet number
    (`sn-put`, `lib/acr_quic.aln:1318`). -/
def insert : SentTree → SentPacket → SentTree
  | .tip, p => mkNode .tip p .tip
  | .node l q r _ _ _, p =>
    if p.pn < q.pn then rebalance (insert l p) q r
    else if q.pn < p.pn then rebalance l q (insert r p)
    else mkNode l p r

/-- Extract the minimum-packet-number entry and the remaining balanced tree
    (total structural combination of `sn-min` and `sn-drop-min`, `lib/acr_quic.aln:1338-1347`). -/
def deleteMin : SentTree → SentPacket → SentTree → SentPacket × SentTree
  | .tip, p, r => (p, r)
  | .node ll lp lr _ _ _, p, r =>
    let (m, l') := deleteMin ll lp lr
    (m, rebalance l' p r)

/-- Delete packet number `pn` from the tree, leaving the tree unchanged when absent
    (`sn-del`, `lib/acr_quic.aln:1350-1358`). -/
def delete : SentTree → Nat → SentTree
  | .tip, _ => .tip
  | .node l q r _ _ _, pn =>
    if pn < q.pn then rebalance (delete l pn) q r
    else if q.pn < pn then rebalance l q (delete r pn)
    else
      match r with
      | .tip => l
      | .node rl rp rr _ _ _ =>
        let (m, r') := deleteMin rl rp rr
        rebalance l m r'

/-! ### Range Queries, Full Scan, ACK Range Processing & Loss Detection -/

/-- Collect packets in `[lo, hi]` in descending packet-number order, prepended to `acc`
    (`sn-range-desc`, `lib/acr_quic.aln:1362`). -/
def snRangeDescAcc (t : SentTree) (lo hi : Nat) (acc : List SentPacket) : List SentPacket :=
  match t with
  | .tip => acc
  | .node l q r _ _ _ =>
    let acc1 := if q.pn > lo then snRangeDescAcc l lo hi acc else acc
    let acc2 := if lo ≤ q.pn ∧ q.pn ≤ hi then q :: acc1 else acc1
    if q.pn < hi then snRangeDescAcc r lo hi acc2 else acc2

/-- Collect packets in `[lo, hi]` in descending packet-number order. -/
def snRangeDesc (t : SentTree) (lo hi : Nat) : List SentPacket :=
  snRangeDescAcc t lo hi []

/-- Collect every in-flight packet in descending packet-number order, prepended to `acc`
    (`sn-all`, `lib/acr_quic.aln:1371`). -/
def snAllAcc : SentTree → List SentPacket → List SentPacket
  | .tip, acc => acc
  | .node l q r _ _ _, acc => snAllAcc r (q :: snAllAcc l acc)

/-- Every in-flight packet in descending packet-number order. -/
def snAll (t : SentTree) : List SentPacket :=
  snAllAcc t []

/-- True when `pn` falls inside some `(hi, lo)` range in `rs`. -/
def inRanges : List (Nat × Nat) → Nat → Bool
  | [], _ => false
  | (hi, lo) :: rest, pn => (decide (lo ≤ pn ∧ pn ≤ hi)) || inRanges rest pn

/-- Check whether `rs` is a list of non-empty strictly descending disjoint `(hi, lo)` ranges
    (`ranges-desc-loop`, `lib/acr_quic.aln:1453`). -/
def rangesDescLoop : List (Nat × Nat) → Nat × Nat → Bool
  | [], prev => decide (prev.2 ≤ prev.1)
  | r :: rs, prev =>
    if prev.2 > prev.1 then false
    else if r.1 ≥ prev.2 then false
    else rangesDescLoop rs r

/-- True when every range in `rs` is non-empty and lies strictly below the preceding range
    (`ranges-descending`, `lib/acr_quic.aln:1449`). -/
def rangesDescending : List (Nat × Nat) → Bool
  | [] => true
  | r :: rs => rangesDescLoop rs r

/-- Range-query loop over ascending disjoint ranges (`acked-ranges-loop`, `lib/acr_quic.aln:1465`). -/
def ackedRangesLoop (t : SentTree) : List (Nat × Nat) → List SentPacket → List SentPacket
  | [], acc => acc
  | (hi, lo) :: rest, acc => ackedRangesLoop t rest (snRangeDescAcc t lo hi acc)

/-- Full-scan fallback for non-descending range lists (`acked-scan`, `lib/acr_quic.aln:1460`). -/
def ackedScan : List SentPacket → List (Nat × Nat) → List SentPacket → List SentPacket
  | [], _, acc => acc
  | p :: ps, rs, acc => ackedScan ps rs (if inRanges rs p.pn then p :: acc else acc)

/-- In-flight packets covered by ACK ranges `rs` (`acked-packets`, `lib/acr_quic.aln:1471`):
    uses O(log n + k) `snRangeDescAcc` when `rangesDescending rs`, else `ackedScan`. -/
def ackedPackets (t : SentTree) (rs : List (Nat × Nat)) : List SentPacket :=
  if rangesDescending rs then
    ackedRangesLoop t rs.reverse []
  else
    ackedScan (snAll t).reverse rs []

/-- Packets below `largestAcked` crossing packet threshold (`>= 3`) or time threshold
    (`sentTime <= cutoff`) (`lost-packets` over `below-largest-acked`, `lib/acr_quic.aln:1479, 1502`). -/
def lostPackets (t : SentTree) (largestAcked cutoff : Nat) : List SentPacket :=
  if largestAcked = 0 then []
  else (snRangeDesc t 0 (largestAcked - 1)).filter
         (fun p => decide (p.pn + 3 ≤ largestAcked ∨ p.sentTime ≤ cutoff))

/-- Delete a list of packets by packet number sequentially. -/
def deletePackets : SentTree → List SentPacket → SentTree
  | t, [] => t
  | t, p :: ps => deletePackets (delete t p.pn) ps

/-- Duplicate-free packet-number predicate on a list of packets. -/
def NoDupPns : List SentPacket → Prop
  | [] => True
  | p :: ps => (∀ q ∈ ps, q.pn ≠ p.pn) ∧ NoDupPns ps

/-! ### Helper Lemmas on `AllKeys`, `mkNode`, Metadata Exactness & `tmax` -/

private theorem allKeys_imp {P Q : Nat → Prop} {t : SentTree}
    (h : ∀ k, P k → Q k) (ht : AllKeys P t) : AllKeys Q t := by
  induction t with
  | tip => trivial
  | node l p r _ _ _ ihl ihr =>
    exact ⟨h p.pn ht.1, ihl ht.2.1, ihr ht.2.2⟩

@[simp] private theorem height_tip : SentTree.tip.height = 0 := rfl
@[simp] private theorem height_node (l p r h sz tm) : (SentTree.node l p r h sz tm).height = h := rfl
@[simp] private theorem size_tip : SentTree.tip.size = 0 := rfl
@[simp] private theorem size_node (l p r h sz tm) : (SentTree.node l p r h sz tm).size = sz := rfl
@[simp] private theorem tmax_tip : SentTree.tip.tmax = -1 := rfl
@[simp] private theorem tmax_node (l p r h sz tm) : (SentTree.node l p r h sz tm).tmax = tm := rfl
@[simp] private theorem height_mkNode (l p r) : (mkNode l p r).height = 1 + max l.height r.height := rfl
@[simp] private theorem size_mkNode (l p r) : (mkNode l p r).size = 1 + l.size + r.size := rfl
@[simp] private theorem tmax_mkNode (l p r) :
    (mkNode l p r).tmax = max (p.sentTime : Int) (max l.tmax r.tmax) := rfl
@[simp] private theorem exactBytes_mkNode (l p r) :
    exactBytes (mkNode l p r) = p.sentBytes + exactBytes l + exactBytes r := rfl

private theorem mkNode_metaValid {l r : SentTree} (p : SentPacket)
    (hl : MetaValid l) (hr : MetaValid r) : MetaValid (mkNode l p r) :=
  ⟨rfl, rfl, rfl, hl, hr⟩

private theorem mkNode_allKeys {P : Nat → Prop} {l r : SentTree} {p : SentPacket}
    (hp : P p.pn) (hl : AllKeys P l) (hr : AllKeys P r) : AllKeys P (mkNode l p r) :=
  ⟨hp, hl, hr⟩

private theorem mkNode_bst {l r : SentTree} {p : SentPacket}
    (hkl : AllKeys (· < p.pn) l) (hkr : AllKeys (p.pn < ·) r)
    (hbl : BST l) (hbr : BST r) : BST (mkNode l p r) :=
  ⟨hkl, hkr, hbl, hbr⟩

/-- Cached height, size, and `tmax` equal the exact recursive definitions whenever `MetaValid`. -/
theorem metaValid_exact {t : SentTree} (hm : MetaValid t) :
    t.height = exactHeight t ∧ t.size = exactSize t ∧ t.tmax = exactTmax t := by
  induction t with
  | tip => exact ⟨rfl, rfl, rfl⟩
  | node l p r h sz tm ihl ihr =>
    rcases hm with ⟨hh, hsz, htm, hml, hmr⟩
    obtain ⟨hl1, hl2, hl3⟩ := ihl hml
    obtain ⟨hr1, hr2, hr3⟩ := ihr hmr
    exact ⟨by simp [exactHeight, hh, hl1, hr1],
           by simp [exactSize, hsz, hl2, hr2],
           by simp [exactTmax, htm, hl3, hr3]⟩

private theorem lookup_of_allKeys {P : Nat → Prop} {t : SentTree} {pn : Nat} {p : SentPacket}
    (hak : AllKeys P t) (hfind : lookup t pn = some p) : P p.pn ∧ p.pn = pn := by
  induction t with
  | tip => simp [lookup] at hfind
  | node l q r _ _ _ ihl ihr =>
    unfold lookup at hfind; split at hfind
    · exact ihl hak.2.1 hfind
    · split at hfind
      · exact ihr hak.2.2 hfind
      . rename_i h1 h2; have hqp : q = p := Option.some.inj hfind; subst hqp
        exact ⟨hak.1, by omega⟩

private theorem lookup_none_of_allKeys_lt {t : SentTree} {x k : Nat}
    (hak : AllKeys (· < x) t) (hle : x ≤ k) : lookup t k = none := by
  cases h : lookup t k with
  | none => rfl
  | some p =>
    obtain ⟨hlt, heq⟩ := lookup_of_allKeys hak h
    omega

private theorem lookup_none_of_allKeys_gt {t : SentTree} {x k : Nat}
    (hak : AllKeys (x < ·) t) (hle : k ≤ x) : lookup t k = none := by
  cases h : lookup t k with
  | none => rfl
  | some p =>
    obtain ⟨hgt, heq⟩ := lookup_of_allKeys hak h
    omega

/-- Correctness of cached `tmax` (used by `pto-deadline`, `lib/acr_quic.aln:1540`):
    every in-flight packet has `sentTime <= t.tmax`, empty tree has `tmax = -1`, and every
    non-empty `BST` contains a packet achieving `sentTime = t.tmax`. -/
theorem tmax_spec {t : SentTree} (hb : BST t) (hm : MetaValid t) :
    (∀ pn p, lookup t pn = some p → (p.sentTime : Int) ≤ t.tmax) ∧
    (t ≠ .tip → ∃ p, lookup t p.pn = some p ∧ (p.sentTime : Int) = t.tmax) := by
  induction t with
  | tip => simp [lookup]
  | node l q r h sz tm ihl ihr =>
    rcases hb with ⟨hkl, hkr, hbl, hbr⟩
    rcases hm with ⟨_, _, htm, hml, hmr⟩
    obtain ⟨hl_le, hl_ex⟩ := ihl hbl hml
    obtain ⟨hr_le, hr_ex⟩ := ihr hbr hmr
    constructor
    . intro pn p hfind; unfold lookup at hfind; split at hfind
      · have := hl_le pn p hfind; simp only [tmax_node, htm]; omega
      · split at hfind
        · have := hr_le pn p hfind; simp only [tmax_node, htm]; omega
        . have hqp : q = p := Option.some.inj hfind; subst hqp; simp only [tmax_node, htm]; omega
    . intro _; simp only [tmax_node, htm]; by_cases hq : max l.tmax r.tmax <= (q.sentTime : Int)
      . grind [lookup]
      · by_cases hlr : r.tmax ≤ l.tmax
        · cases l with
          | tip => simp_all [lookup] <;> omega
          | node ll lp lr lh lsz ltm =>
            obtain ⟨p, hlp, hptm⟩ := hl_ex (by intro hc; cases hc)
            obtain ⟨hlt, _⟩ := lookup_of_allKeys hkl hlp
            grind [lookup]
        · cases r with
          | tip => simp_all [lookup] <;> omega
          | node rl rp rr rh rsz rtm =>
            obtain ⟨p, hrp, hptm⟩ := hr_ex (by intro hc; cases hc)
            obtain ⟨hgt, _⟩ := lookup_of_allKeys hkr hrp
            grind [lookup]

/-! ### Rotation & Rebalance Invariants (Metadata, Size, tmax, ExactBytes, Lookup, BST, Balance) -/

/-- Right rotation preserves `MetaValid`, `size`, `tmax`, and `exactBytes`. -/
theorem rotR_meta {l r : SentTree} (p : SentPacket)
    (hl : MetaValid l) (hr : MetaValid r) :
    MetaValid (rotR l p r) ∧
    (rotR l p r).size = 1 + l.size + r.size ∧
    (rotR l p r).tmax = max (p.sentTime : Int) (max l.tmax r.tmax) ∧
    exactBytes (rotR l p r) = p.sentBytes + exactBytes l + exactBytes r := by
  cases l with
  | tip => trivial
  | node ll lp lr lh lsz ltm =>
    rcases hl with ⟨_, hlsz, hltm, hmll, hmlr⟩
    refine ⟨mkNode_metaValid lp hmll (mkNode_metaValid p hmlr hr), ?_, ?_, ?_⟩
    all_goals simp_all [exactBytes, rotR] <;> omega

/-- Left rotation preserves `MetaValid`, `size`, `tmax`, and `exactBytes`. -/
theorem rotL_meta {l r : SentTree} (p : SentPacket)
    (hl : MetaValid l) (hr : MetaValid r) :
    MetaValid (rotL l p r) ∧
    (rotL l p r).size = 1 + l.size + r.size ∧
    (rotL l p r).tmax = max (p.sentTime : Int) (max l.tmax r.tmax) ∧
    exactBytes (rotL l p r) = p.sentBytes + exactBytes l + exactBytes r := by
  cases r with
  | tip => trivial
  | node rl rp rr rh rsz rtm =>
    rcases hr with ⟨_, hrsz, hrtm, hmrl, hmrr⟩
    refine ⟨mkNode_metaValid rp (mkNode_metaValid p hl hmrl) hmrr, ?_, ?_, ?_⟩
    all_goals simp_all [exactBytes, rotL] <;> omega

private theorem rotR_exactBytes (l : SentTree) (p : SentPacket) (r : SentTree) :
    exactBytes (rotR l p r) = p.sentBytes + exactBytes l + exactBytes r := by
  cases l with
  | tip => rfl
  | node ll lp lr _ _ _ => simp [rotR, exactBytes]; omega

private theorem rotL_exactBytes (l : SentTree) (p : SentPacket) (r : SentTree) :
    exactBytes (rotL l p r) = p.sentBytes + exactBytes l + exactBytes r := by
  cases r with
  | tip => rfl
  | node rl rp rr _ _ _ => simp [rotL, exactBytes]; omega

private theorem rebalance_exactBytes (l : SentTree) (p : SentPacket) (r : SentTree) :
    exactBytes (rebalance l p r) = p.sentBytes + exactBytes l + exactBytes r := by
  unfold rebalance; split
  · cases l with
    | tip => rfl
    | node ll lp lr _ _ _ =>
      dsimp only; split
      · exact rotR_exactBytes _ p r
      · cases lr with
        | tip => rfl
        | node ml mp mr _ _ _ => simp [exactBytes]; omega
  · split
    · cases r with
      | tip => rfl
      | node rl rp rr _ _ _ =>
        dsimp only; split
        · exact rotL_exactBytes l p _
        · cases rl with
          | tip => rfl
          | node ml mp mr _ _ _ => simp [exactBytes]; omega
    · rfl

/-- Right rotation preserves `BST`. -/
theorem rotR_bst {l r : SentTree} {p : SentPacket}
    (hkl : AllKeys (· < p.pn) l) (hkr : AllKeys (p.pn < ·) r)
    (hbl : BST l) (hbr : BST r) : BST (rotR l p r) := by
  cases l with
  | tip => exact mkNode_bst hkl hkr hbl hbr
  | node ll lp lr _ _ _ =>
    rcases hkl with ⟨hlp, _, hklr⟩
    rcases hbl with ⟨hkll, hklr', hbll, hblr⟩
    exact mkNode_bst hkll
      (mkNode_allKeys hlp hklr' (allKeys_imp (fun _ hk => Nat.lt_trans hlp hk) hkr))
      hbll (mkNode_bst hklr hkr hblr hbr)

/-- Left rotation preserves `BST`. -/
theorem rotL_bst {l r : SentTree} {p : SentPacket}
    (hkl : AllKeys (· < p.pn) l) (hkr : AllKeys (p.pn < ·) r)
    (hbl : BST l) (hbr : BST r) : BST (rotL l p r) := by
  cases r with
  | tip => exact mkNode_bst hkl hkr hbl hbr
  | node rl rp rr _ _ _ =>
    rcases hkr with ⟨hrp, hkrl, _⟩
    rcases hbr with ⟨hkrl', hkrr, hbrl, hbrr⟩
    exact mkNode_bst
      (mkNode_allKeys hrp (allKeys_imp (fun _ hk => Nat.lt_trans hk hrp) hkl) hkrl')
      hkrr (mkNode_bst hkl hkrl hbl hbrl) hbrr

private theorem rotR_allKeys {P : Nat → Prop} {l r : SentTree} {p : SentPacket}
    (hp : P p.pn) (hl : AllKeys P l) (hr : AllKeys P r) : AllKeys P (rotR l p r) := by
  cases l with
  | tip => exact mkNode_allKeys hp hl hr
  | node ll lp lr _ _ _ =>
    exact mkNode_allKeys hl.1 hl.2.1 (mkNode_allKeys hp hl.2.2 hr)

private theorem rotL_allKeys {P : Nat → Prop} {l r : SentTree} {p : SentPacket}
    (hp : P p.pn) (hl : AllKeys P l) (hr : AllKeys P r) : AllKeys P (rotL l p r) := by
  cases r with
  | tip => exact mkNode_allKeys hp hl hr
  | node rl rp rr _ _ _ =>
    exact mkNode_allKeys hr.1 (mkNode_allKeys hp hl hr.2.1) hr.2.2

private theorem max_assoc_int (a b c : Int) : max (max a b) c = max a (max b c) := by omega
private theorem max_comm_int (a b : Int) : max a b = max b a := by omega
private theorem max_left_comm_int (a b c : Int) : max a (max b c) = max b (max a c) := by omega

private theorem tmax_double_rotL (a b c d e f g : Int) :
    max d (max (max b (max a c)) (max f (max e g))) =
      max f (max (max b (max a (max d (max c e)))) g) := by grind

private theorem tmax_double_rotR (a b c d e f g : Int) :
    max d (max (max b (max a c)) (max f (max e g))) =
      max b (max a (max f (max (max d (max c e)) g))) := by grind

/-- `rebalance` preserves `MetaValid`, exact `size`, exact `tmax`, and `exactBytes`. -/
theorem rebalance_meta {l r : SentTree} (p : SentPacket)
    (hl : MetaValid l) (hr : MetaValid r) :
    MetaValid (rebalance l p r) ∧
    (rebalance l p r).size = 1 + l.size + r.size ∧
    (rebalance l p r).tmax = max (p.sentTime : Int) (max l.tmax r.tmax) ∧
    exactBytes (rebalance l p r) = p.sentBytes + exactBytes l + exactBytes r := by
  unfold rebalance; split
  · cases l with
    | tip => exact ⟨mkNode_metaValid p hl hr, rfl, rfl, rfl⟩
    | node ll lp lr lh lsz ltm =>
      dsimp only; split
      · exact rotR_meta p hl hr
      · rcases hl with ⟨hlh, hlsz, hltm, hmll, hmlr⟩
        cases lr with
        | tip => exact ⟨mkNode_metaValid p ⟨hlh, hlsz, hltm, hmll, hmlr⟩ hr, rfl, rfl, rfl⟩
        | node ml mp mr mh msz mtm =>
          rcases hmlr with ⟨_, hmsz, hmtm, hmml, hmmr⟩
          refine ⟨mkNode_metaValid mp (mkNode_metaValid lp hmll hmml) (mkNode_metaValid p hmmr hr), ?_, ?_, ?_⟩
          · simp [hlsz, hmsz]; omega
          · simp only [tmax_mkNode, tmax_node, hltm, hmtm]
            exact tmax_double_rotL ll.tmax lp.sentTime ml.tmax mp.sentTime mr.tmax p.sentTime r.tmax
          · simp [exactBytes]; omega
  · split
    · cases r with
      | tip => exact ⟨mkNode_metaValid p hl hr, rfl, rfl, rfl⟩
      | node rl rp rr rh rsz rtm =>
        dsimp only; split
        · exact rotL_meta p hl hr
        · rcases hr with ⟨hrh, hrsz, hrtm, hmrl, hmrr⟩
          cases rl with
          | tip => exact ⟨mkNode_metaValid p hl ⟨hrh, hrsz, hrtm, hmrl, hmrr⟩, rfl, rfl, rfl⟩
          | node ml mp mr mh msz mtm =>
            rcases hmrl with ⟨_, hmsz, hmtm, hmml, hmmr⟩
            refine ⟨mkNode_metaValid mp (mkNode_metaValid p hl hmml) (mkNode_metaValid rp hmmr hmrr), ?_, ?_, ?_⟩
            · simp [hrsz, hmsz]; omega
            · simp only [tmax_mkNode, tmax_node, hrtm, hmtm]
              exact tmax_double_rotR l.tmax p.sentTime ml.tmax mp.sentTime mr.tmax rp.sentTime rr.tmax
            · simp [exactBytes]; omega
    · exact ⟨mkNode_metaValid p hl hr, rfl, rfl, rfl⟩

private theorem rebalance_allKeys {P : Nat → Prop} {l r : SentTree} {p : SentPacket}
    (hp : P p.pn) (hl : AllKeys P l) (hr : AllKeys P r) : AllKeys P (rebalance l p r) := by
  unfold rebalance; split
  · cases l with
    | tip => exact mkNode_allKeys hp hl hr
    | node ll lp lr _ _ _ =>
      dsimp only; split
      · exact rotR_allKeys hp hl hr
      · cases lr with
        | tip => exact mkNode_allKeys hp hl hr
        | node ml mp mr _ _ _ =>
          exact mkNode_allKeys hl.2.2.1 (mkNode_allKeys hl.1 hl.2.1 hl.2.2.2.1)
            (mkNode_allKeys hp hl.2.2.2.2 hr)
  · split
    · cases r with
      | tip => exact mkNode_allKeys hp hl hr
      | node rl rp rr _ _ _ =>
        dsimp only; split
        · exact rotL_allKeys hp hl hr
        · cases rl with
          | tip => exact mkNode_allKeys hp hl hr
          | node ml mp mr _ _ _ =>
            exact mkNode_allKeys hr.2.1.1 (mkNode_allKeys hp hl hr.2.1.2.1)
              (mkNode_allKeys hr.1 hr.2.1.2.2 hr.2.2)
    · exact mkNode_allKeys hp hl hr

/-- `rebalance` preserves strict `BST` ordering across all 5 rotation cases. -/
theorem rebalance_bst {l r : SentTree} {p : SentPacket}
    (hkl : AllKeys (· < p.pn) l) (hkr : AllKeys (p.pn < ·) r)
    (hbl : BST l) (hbr : BST r) : BST (rebalance l p r) := by
  unfold rebalance; split
  · cases l with
    | tip => exact mkNode_bst hkl hkr hbl hbr
    | node ll lp lr _ _ _ =>
      dsimp only; split
      · exact rotR_bst hkl hkr hbl hbr
      · cases lr with
        | tip => exact mkNode_bst hkl hkr hbl hbr
        | node ml mp mr _ _ _ =>
          rcases hkl with ⟨hlp, _, hmp, _, hkmr⟩
          rcases hbl with ⟨hkll, ⟨hlmp, hkml, _⟩, hbll, hkml', hkmr', hbml, hbmr⟩
          exact mkNode_bst
            (mkNode_allKeys hlmp (allKeys_imp (fun _ hk => Nat.lt_trans hk hlmp) hkll) hkml')
            (mkNode_allKeys hmp hkmr' (allKeys_imp (fun _ hk => Nat.lt_trans hmp hk) hkr))
            (mkNode_bst hkll hkml hbll hbml)
            (mkNode_bst hkmr hkr hbmr hbr)
  · split
    · cases r with
      | tip => exact mkNode_bst hkl hkr hbl hbr
      | node rl rp rr _ _ _ =>
        dsimp only; split
        · exact rotL_bst hkl hkr hbl hbr
        · cases rl with
          | tip => exact mkNode_bst hkl hkr hbl hbr
          | node ml mp mr _ _ _ =>
            rcases hkr with ⟨hrp, ⟨hmp, hkml, _⟩, _⟩
            rcases hbr with ⟨⟨hmrp, _, hkmr⟩, hkrr, ⟨hkml', hkmr', hbml, hbmr⟩, hbrr⟩
            exact mkNode_bst
              (mkNode_allKeys hmp (allKeys_imp (fun _ hk => Nat.lt_trans hk hmp) hkl) hkml')
              (mkNode_allKeys hmrp hkmr' (allKeys_imp (fun _ hk => Nat.lt_trans hmrp hk) hkrr))
              (mkNode_bst hkl hkml hbl hbml)
              (mkNode_bst hkmr hkrr hbmr hbrr)
    · exact mkNode_bst hkl hkr hbl hbr

private theorem lookup_rotR {l r : SentTree} {p : SentPacket} {k : Nat}
    (hkl : AllKeys (· < p.pn) l) :
    lookup (rotR l p r) k = lookup (mkNode l p r) k := by
  cases l with
  | tip => rfl
  | node ll lp lr _ _ _ =>
    have hlp : lp.pn < p.pn := hkl.1
    simp only [rotR, mkNode, lookup] <;> grind

private theorem lookup_rotL {l r : SentTree} {p : SentPacket} {k : Nat}
    (hkr : AllKeys (p.pn < ·) r) :
    lookup (rotL l p r) k = lookup (mkNode l p r) k := by
  cases r with
  | tip => rfl
  | node rl rp rr _ _ _ =>
    have hrp : p.pn < rp.pn := hkr.1
    simp only [rotL, mkNode, lookup] <;> grind

private theorem lookup_rebalance {l r : SentTree} {p : SentPacket} {k : Nat}
    (hkl : AllKeys (· < p.pn) l) (hkr : AllKeys (p.pn < ·) r)
    (hbl : BST l) (hbr : BST r) :
    lookup (rebalance l p r) k = lookup (mkNode l p r) k := by
  unfold rebalance; split
  · cases l with
    | tip => rfl
    | node ll lp lr _ _ _ =>
      dsimp only; split
      · exact lookup_rotR hkl
      · cases lr with
        | tip => rfl
        | node ml mp mr _ _ _ =>
          have hmp : mp.pn < p.pn := hkl.2.2.1; have hlmp : lp.pn < mp.pn := hbl.2.1.1
          simp only [mkNode, lookup] <;> grind
  · split
    · cases r with
      | tip => rfl
      | node rl rp rr _ _ _ =>
        dsimp only; split
        · exact lookup_rotL hkr
        · cases rl with
          | tip => rfl
          | node ml mp mr _ _ _ =>
            have hmp : p.pn < mp.pn := hkr.2.1.1; have hmrp : mp.pn < rp.pn := hbr.1.1
            simp only [mkNode, lookup] <;> grind
    · rfl

/-- `rebalance` restores AVL balance whenever `l` and `r` are balanced with heights differing by at
    most 2, and yields tight height bounds. -/
theorem rebalance_balanced {l r : SentTree} (p : SentPacket)
    (hml : MetaValid l) (hmr : MetaValid r)
    (hbl : Balanced l) (hbr : Balanced r)
    (hdl : l.height ≤ r.height + 2) (hdr : r.height ≤ l.height + 2) :
    Balanced (rebalance l p r) ∧
    (l.height ≤ r.height + 1 → r.height ≤ l.height + 1 →
      (rebalance l p r).height = 1 + max l.height r.height) ∧
    max l.height r.height ≤ (rebalance l p r).height ∧
    (rebalance l p r).height ≤ max l.height r.height + 1 := by
  unfold rebalance; split
  · rename_i hgt
    cases l with
    | tip => simp at hgt
    | node ll lp lr lh lsz ltm =>
      dsimp only
      rcases hml with ⟨hlh, _, _, hmll, hmlr⟩
      rcases hbl with ⟨hll1, hlr1, hbll, hblr⟩
      simp only [height_node] at hgt hdl hdr; split
      . rename_i hge; dsimp only [rotR, mkNode, Balanced]
        refine ⟨⟨?_, ?_, hbll, ⟨?_, ?_, hblr, hbr⟩⟩, ?_, ?_, ?_⟩ <;> (try simp) <;> omega
      · rename_i hnge
        cases lr with
        | tip => simp at hnge
        | node ml mp mr mh msz mtm =>
          rcases hmlr with ⟨hmh, _, _, _, _⟩
          rcases hblr with ⟨hml1, hmr1, hbml, hbmr⟩
          simp only [height_node] at hll1 hlr1 hlh hnge
          refine ⟨⟨?_, ?_, ⟨?_, ?_, hbll, hbml⟩, ⟨?_, ?_, hbmr, hbr⟩⟩, ?_, ?_, ?_⟩ <;> (try simp) <;> omega
  . rename_i hngt; split
    · rename_i hgt2
      cases r with
      | tip => simp at hgt2
      | node rl rp rr rh rsz rtm =>
        dsimp only
        rcases hmr with ⟨hrh, _, _, hmrl, hmrr⟩
        rcases hbr with ⟨hrl1, hrr1, hbrl, hbrr⟩
        simp only [height_node] at hgt2 hdl hdr; split
        . rename_i hge; dsimp only [rotL, mkNode, Balanced]
          refine ⟨⟨?_, ?_, ⟨?_, ?_, hbl, hbrl⟩, hbrr⟩, ?_, ?_, ?_⟩ <;> (try simp) <;> omega
        · rename_i hnge
          cases rl with
          | tip => simp at hnge
          | node ml mp mr mh msz mtm =>
            rcases hmrl with ⟨hmh, _, _, _, _⟩
            rcases hbrl with ⟨hml1, hmr1, hbml, hbmr⟩
            simp only [height_node] at hrl1 hrr1 hrh hnge
            refine ⟨⟨?_, ?_, ⟨?_, ?_, hbl, hbml⟩, ⟨?_, ?_, hbmr, hbrr⟩⟩, ?_, ?_, ?_⟩ <;> (try simp) <;> omega
    · rename_i hngt2
      refine ⟨⟨?_, ?_, hbl, hbr⟩, ?_, ?_, ?_⟩ <;> (try simp) <;> omega

/-! ### Insert Invariants & Lookup Semantics -/

private theorem insert_allKeys {P : Nat → Prop} {t : SentTree} {p : SentPacket}
    (hp : P p.pn) (ht : AllKeys P t) : AllKeys P (insert t p) := by
  induction t with
  | tip => exact mkNode_allKeys hp trivial trivial
  | node l q r _ _ _ ihl ihr =>
    unfold insert; split
    · exact rebalance_allKeys ht.1 (ihl ht.2.1) ht.2.2
    · split
      · exact rebalance_allKeys ht.1 ht.2.1 (ihr ht.2.2)
      · exact mkNode_allKeys hp ht.2.1 ht.2.2

/-- `insert` preserves `MetaValid`. -/
theorem insert_metaValid {t : SentTree} (p : SentPacket) (hm : MetaValid t) :
    MetaValid (insert t p) := by
  induction t with
  | tip => exact mkNode_metaValid p trivial trivial
  | node l q r _ _ _ ihl ihr =>
    rcases hm with ⟨_, _, _, hml, hmr⟩
    unfold insert; split
    · exact (rebalance_meta q (ihl hml) hmr).1
    · split
      · exact (rebalance_meta q hml (ihr hmr)).1
      · exact mkNode_metaValid p hml hmr

/-- `insert` preserves strict `BST` ordering. -/
theorem insert_bst {t : SentTree} (p : SentPacket) (hb : BST t) : BST (insert t p) := by
  induction t with
  | tip => exact mkNode_bst trivial trivial trivial trivial
  | node l q r _ _ _ ihl ihr =>
    rcases hb with ⟨hkl, hkr, hbl, hbr⟩
    unfold insert; split
    . rename_i hlt; exact rebalance_bst (insert_allKeys hlt hkl) hkr (ihl hbl) hbr
    · split
      . rename_i _ hgt; exact rebalance_bst hkl (insert_allKeys hgt hkr) hbl (ihr hbr)
      · rename_i h1 h2
        have heq : p.pn = q.pn := by omega
        exact mkNode_bst (by simpa [heq] using hkl) (by simpa [heq] using hkr) hbl hbr

private theorem insert_balanced_height {t : SentTree} (p : SentPacket)
    (hm : MetaValid t) (hb : Balanced t) :
    Balanced (insert t p) ∧
    t.height ≤ (insert t p).height ∧
    (insert t p).height ≤ t.height + 1 := by
  induction t with
  | tip =>
    refine ⟨⟨by simp, by simp, trivial, trivial⟩,
            by simp [insert],
            by simp [insert]⟩
  | node l q r h sz tm ihl ihr =>
    rcases hm with ⟨hh, _, _, hml, hmr⟩
    rcases hb with ⟨hl1, hr1, hbl, hbr⟩
    unfold insert; split
    · obtain ⟨hbl', hlo, hhi⟩ := ihl hml hbl
      have hml' := insert_metaValid p hml
      obtain ⟨hbal, heq, hlo', hhi'⟩ := rebalance_balanced q hml' hmr hbl' hbr (by omega) (by omega)
      by_cases hdiff : (insert l p).height ≤ r.height + 1
      · have := heq hdiff (by omega)
        exact ⟨hbal, by simp [hh]; omega, by simp [hh]; omega⟩
      · exact ⟨hbal, by simp [hh]; omega, by simp [hh]; omega⟩
    · split
      · obtain ⟨hbr', hlo, hhi⟩ := ihr hmr hbr
        have hmr' := insert_metaValid p hmr
        obtain ⟨hbal, heq, hlo', hhi'⟩ := rebalance_balanced q hml hmr' hbl hbr' (by omega) (by omega)
        by_cases hdiff : (insert r p).height ≤ l.height + 1
        · have := heq (by omega) hdiff
          exact ⟨hbal, by simp [hh]; omega, by simp [hh]; omega⟩
        · exact ⟨hbal, by simp [hh]; omega, by simp [hh]; omega⟩
      · refine ⟨⟨hl1, hr1, hbl, hbr⟩, by simp [hh], by simp [hh]⟩

/-- `insert` preserves the full `AVL` invariant (BST + exact metadata + AVL balance). -/
theorem insert_avl {t : SentTree} (p : SentPacket) (h : AVL t) : AVL (insert t p) :=
  ⟨insert_bst p h.1, insert_metaValid p h.2.1, (insert_balanced_height p h.2.1 h.2.2).1⟩

/-- Exact lookup semantics of `insert`: looking up `p.pn` returns `some p`, and every other key
    is unchanged. -/
theorem lookup_insert {t : SentTree} (p : SentPacket) (k : Nat) (hb : BST t) :
    lookup (insert t p) k = if k = p.pn then some p else lookup t k := by
  induction t with
  | tip => grind [insert, lookup, mkNode]
  | node l q r _ _ _ ihl ihr =>
    rcases hb with ⟨hkl, hkr, hbl, hbr⟩
    unfold insert; split
    . rename_i hlt; rw [lookup_rebalance (insert_allKeys hlt hkl) hkr (insert_bst p hbl) hbr]
      simp only [mkNode, lookup] <;> grind
    . rename_i hnlt; split
      . rename_i hgt; rw [lookup_rebalance hkl (insert_allKeys hgt hkr) hbl (insert_bst p hbr)]
        simp only [mkNode, lookup] <;> grind
      · rename_i hngt
        have heq : p.pn = q.pn := by omega
        simp only [mkNode, lookup, heq] <;> grind

/-- Inserting a fresh packet number adds exactly `p.sentBytes` to `exactBytes`. -/
theorem insert_exactBytes_fresh {t : SentTree} {p : SentPacket}
    (hfresh : lookup t p.pn = none) :
    exactBytes (insert t p) = exactBytes t + p.sentBytes := by
  induction t with
  | tip => simp [insert, exactBytes]
  | node l q r _ _ _ ihl ihr =>
    unfold lookup at hfresh; unfold insert; split
    . rename_i hlt; simp only [hlt, reduceIte] at hfresh; rw [rebalance_exactBytes, ihl hfresh]
      simp only [exactBytes]; omega
    . rename_i hnlt; simp only [hnlt, reduceIte] at hfresh; split
      . rename_i hgt; simp only [hgt, reduceIte] at hfresh; rw [rebalance_exactBytes, ihr hfresh]
        simp only [exactBytes]; omega
      . grind

/-! ### DeleteMin & Delete Invariants & Exact Lookup Semantics -/

private theorem deleteMin_spec {l r : SentTree} (p : SentPacket)
    (hml : MetaValid l) (hmr : MetaValid r)
    (hbl : Balanced l) (hbr : Balanced r)
    (hl1 : l.height ≤ r.height + 1) (hr1 : r.height ≤ l.height + 1) :
    let (_, t') := deleteMin l p r
    MetaValid t' ∧
    Balanced t' ∧
    1 + max l.height r.height ≤ t'.height + 1 ∧
    t'.height ≤ 1 + max l.height r.height ∧
    t'.size + 1 = 1 + l.size + r.size := by
  induction l generalizing p r with
  | tip =>
    refine ⟨hmr, hbr, ?_, ?_, ?_⟩ <;> simp <;> omega
  | node ll lp lr lh lsz ltm ihll _ =>
    rcases hml with ⟨hlh, hlsz, _, hmll, hmlr⟩
    rcases hbl with ⟨hll1, hlr1, hbll, hblr⟩
    have ih := ihll lp hmll hmlr hbll hblr hll1 hlr1
    unfold deleteMin
    dsimp only at ih ⊢
    rcases ih with ⟨hml', hbl', hlo, hhi, hsz'⟩
    have hrm := rebalance_meta p hml' hmr
    simp only [height_node, size_node] at hl1 hr1 hlsz hlh ⊢
    obtain ⟨hbal, heq, hlo', hhi'⟩ := rebalance_balanced p hml' hmr hbl' hbr (by omega) (by omega)
    by_cases hdiff : r.height ≤ (deleteMin ll lp lr).2.height + 1
    · have := heq (by omega) hdiff
      refine ⟨hrm.1, hbal, ?_, ?_, ?_⟩ <;> omega
    · refine ⟨hrm.1, hbal, ?_, ?_, ?_⟩ <;> omega

private theorem deleteMin_exactBytes (l : SentTree) (p : SentPacket) (r : SentTree) :
    exactBytes (deleteMin l p r).2 + (deleteMin l p r).1.sentBytes =
      p.sentBytes + exactBytes l + exactBytes r := by
  induction l generalizing p r with
  | tip => simp [deleteMin, exactBytes]; omega
  | node ll lp lr _ _ _ ihll _ =>
    unfold deleteMin; rw [rebalance_exactBytes]
    simp only [exactBytes] <;> grind

private theorem deleteMin_allKeys {P : Nat → Prop} {l r : SentTree} {p : SentPacket}
    (hp : P p.pn) (hl : AllKeys P l) (hr : AllKeys P r) :
    P (deleteMin l p r).1.pn ∧ AllKeys P (deleteMin l p r).2 := by
  induction l generalizing p r with
  | tip => exact ⟨hp, hr⟩
  | node ll lp lr _ _ _ ihll _ =>
    have ih := ihll hl.1 hl.2.1 hl.2.2
    exact ⟨ih.1, rebalance_allKeys hp ih.2 hr⟩

private theorem deleteMin_bst {l r : SentTree} {p : SentPacket}
    (hkl : AllKeys (· < p.pn) l) (hkr : AllKeys (p.pn < ·) r)
    (hbl : BST l) (hbr : BST r) :
    BST (deleteMin l p r).2 ∧ AllKeys ((deleteMin l p r).1.pn < ·) (deleteMin l p r).2 := by
  induction l generalizing p r with
  | tip => exact ⟨hbr, hkr⟩
  | node ll lp lr _ _ _ ihll _ =>
    rcases hkl with ⟨hlp, hkll, hklr⟩
    rcases hbl with ⟨hkll', hklr', hbll, hblr⟩
    have ih := ihll hkll' hklr' hbll hblr
    have hak : (deleteMin ll lp lr).1.pn < p.pn ∧ AllKeys (· < p.pn) (deleteMin ll lp lr).2 :=
      deleteMin_allKeys (P := fun k => k < p.pn) hlp hkll hklr
    refine ⟨rebalance_bst hak.2 hkr ih.1 hbr, ?_⟩
    exact rebalance_allKeys hak.1 ih.2 (allKeys_imp (fun _ hk => Nat.lt_trans hak.1 hk) hkr)

private theorem lookup_deleteMin_min {l r : SentTree} {p : SentPacket}
    (hkl : AllKeys (· < p.pn) l) (hkr : AllKeys (p.pn < ·) r)
    (hbl : BST l) (hbr : BST r) :
    lookup (mkNode l p r) (deleteMin l p r).1.pn = some (deleteMin l p r).1 := by
  induction l generalizing p r with
  | tip => simp [deleteMin, mkNode, lookup]
  | node ll lp lr _ _ _ ihll _ =>
    rcases hkl with ⟨hlp, hkll, hklr⟩
    rcases hbl with ⟨hkll', hklr', hbll, hblr⟩
    have hlt : (deleteMin ll lp lr).1.pn < p.pn :=
      (deleteMin_allKeys (P := fun k => k < p.pn) hlp hkll hklr).1
    have ih := ihll hkll' hklr' hbll hblr; unfold deleteMin
    simp only [mkNode, lookup, hlt, reduceIte]; exact ih

private theorem lookup_deleteMin_rem {l r : SentTree} {p : SentPacket} {k : Nat}
    (hkl : AllKeys (· < p.pn) l) (hkr : AllKeys (p.pn < ·) r)
    (hbl : BST l) (hbr : BST r) :
    lookup (deleteMin l p r).2 k =
      if k = (deleteMin l p r).1.pn then none else lookup (mkNode l p r) k := by
  induction l generalizing p r with
  | tip =>
    simp only [deleteMin, mkNode, lookup]; by_cases hk : k = p.pn
    . subst hk; simp only [reduceIte]; exact lookup_none_of_allKeys_gt hkr (Nat.le_refl _)
    · by_cases hlt : k < p.pn
      · simp only [hk, ↓reduceIte, hlt]
        exact lookup_none_of_allKeys_gt hkr (by omega)
      . grind
  | node ll lp lr _ _ _ ihll _ =>
    rcases hkl with ⟨hlp, hkll, hklr⟩
    rcases hbl with ⟨hkll', hklr', hbll, hblr⟩
    have ih := ihll hkll' hklr' hbll hblr
    have hak : (deleteMin ll lp lr).1.pn < p.pn ∧ AllKeys (· < p.pn) (deleteMin ll lp lr).2 :=
      deleteMin_allKeys (P := fun k => k < p.pn) hlp hkll hklr
    have hbst' := (deleteMin_bst hkll' hklr' hbll hblr).1; unfold deleteMin
    rw [lookup_rebalance hak.2 hkr hbst' hbr]; simp only [mkNode, lookup]; by_cases hlt : k < p.pn
    . simp only [hlt, reduceIte]; exact ih
    · have hne : k ≠ (deleteMin ll lp lr).1.pn := by omega
      simp [hlt, hne]

private theorem delete_allKeys {P : Nat → Prop} {t : SentTree} (pn : Nat)
    (ht : AllKeys P t) : AllKeys P (delete t pn) := by
  induction t with
  | tip => trivial
  | node l q r _ _ _ ihl ihr =>
    unfold delete; split
    · exact rebalance_allKeys ht.1 (ihl ht.2.1) ht.2.2
    · split
      · exact rebalance_allKeys ht.1 ht.2.1 (ihr ht.2.2)
      · cases r with
        | tip => exact ht.2.1
        | node rl rp rr _ _ _ =>
          have hak := deleteMin_allKeys ht.2.2.1 ht.2.2.2.1 ht.2.2.2.2
          exact rebalance_allKeys hak.1 ht.2.1 hak.2

/-- `delete` preserves strict `BST` ordering. -/
theorem delete_bst {t : SentTree} (pn : Nat) (hb : BST t) : BST (delete t pn) := by
  induction t with
  | tip => trivial
  | node l q r _ _ _ ihl ihr =>
    rcases hb with ⟨hkl, hkr, hbl, hbr⟩
    unfold delete; split
    · exact rebalance_bst (delete_allKeys pn hkl) hkr (ihl hbl) hbr
    · split
      · exact rebalance_bst hkl (delete_allKeys pn hkr) hbl (ihr hbr)
      · cases r with
        | tip => exact hbl
        | node rl rp rr _ _ _ =>
          rcases hkr with ⟨hrp, hkrl, hkrr⟩
          rcases hbr with ⟨hkrl', hkrr', hbrl, hbrr⟩
          have hdm := deleteMin_bst hkrl' hkrr' hbrl hbrr
          have hak : q.pn < (deleteMin rl rp rr).1.pn ∧ AllKeys (q.pn < ·) (deleteMin rl rp rr).2 :=
            deleteMin_allKeys (P := fun k => q.pn < k) hrp hkrl hkrr
          exact rebalance_bst (allKeys_imp (fun _ hk => Nat.lt_trans hk hak.1) hkl) hdm.2 hbl hdm.1

private theorem delete_meta_balanced_height {t : SentTree} (pn : Nat)
    (hm : MetaValid t) (hb : Balanced t) :
    MetaValid (delete t pn) ∧
    Balanced (delete t pn) ∧
    t.height ≤ (delete t pn).height + 1 ∧
    (delete t pn).height ≤ t.height := by
  induction t with
  | tip => exact ⟨trivial, trivial, by simp [delete], by simp [delete]⟩
  | node l q r h sz tm ihl ihr =>
    rcases hm with ⟨hh, _, _, hml, hmr⟩
    rcases hb with ⟨hl1, hr1, hbl, hbr⟩
    unfold delete; split
    · obtain ⟨hml', hbl', hlo, hhi⟩ := ihl hml hbl
      have hrm1 := (rebalance_meta q hml' hmr).1
      obtain ⟨hbal, heq, hlo', hhi'⟩ := rebalance_balanced q hml' hmr hbl' hbr (by omega) (by omega)
      by_cases hdiff : r.height ≤ (delete l pn).height + 1
      · have := heq (by omega) hdiff
        exact ⟨hrm1, hbal, by simp [hh]; omega, by simp [hh]; omega⟩
      · exact ⟨hrm1, hbal, by simp [hh]; omega, by simp [hh]; omega⟩
    · split
      · obtain ⟨hmr', hbr', hlo, hhi⟩ := ihr hmr hbr
        have hrm1 := (rebalance_meta q hml hmr').1
        obtain ⟨hbal, heq, hlo', hhi'⟩ := rebalance_balanced q hml hmr' hbl hbr' (by omega) (by omega)
        by_cases hdiff : l.height ≤ (delete r pn).height + 1
        · have := heq hdiff (by omega)
          exact ⟨hrm1, hbal, by simp [hh]; omega, by simp [hh]; omega⟩
        · exact ⟨hrm1, hbal, by simp [hh]; omega, by simp [hh]; omega⟩
      · cases r with
        | tip =>
          simp only [height_tip, height_node] at hl1 hr1 hh ⊢
          exact ⟨hml, hbl, by omega, by omega⟩
        | node rl rp rr rh rsz rtm =>
          rcases hmr with ⟨hrh, _, _, hmrl, hmrr⟩
          rcases hbr with ⟨hrl1, hrr1, hbrl, hbrr⟩
          have hdm := deleteMin_spec rp hmrl hmrr hbrl hbrr hrl1 hrr1
          rcases hdm_eq : deleteMin rl rp rr with ⟨m, r'⟩
          rcases hdm with ⟨hmr', hbr', hlo, hhi, _⟩
          have hrm1 := (rebalance_meta m hml hmr').1
          simp only [height_node] at hl1 hr1 hrh hh ⊢
          obtain ⟨hbal, heq, hlo', hhi'⟩ :=
            rebalance_balanced m hml hmr' hbl hbr' (by omega) (by omega) <;> grind

/-- `delete` preserves `MetaValid` (assuming `Balanced`). -/
theorem delete_metaValid {t : SentTree} (pn : Nat) (hm : MetaValid t) (hb : Balanced t) :
    MetaValid (delete t pn) := by grind [delete_meta_balanced_height]

/-- `delete` preserves the full `AVL` invariant (BST + exact metadata + AVL balance). -/
theorem delete_avl {t : SentTree} (pn : Nat) (h : AVL t) : AVL (delete t pn) :=
  ⟨delete_bst pn h.1,
   (delete_meta_balanced_height pn h.2.1 h.2.2).1,
   (delete_meta_balanced_height pn h.2.1 h.2.2).2.1⟩

/-- Exact lookup semantics of `delete`: removes `pn` (`lookup (delete t pn) pn = none`) and
    leaves every other key `k != pn` strictly unchanged. -/
theorem lookup_delete {t : SentTree} (pn k : Nat) (hb : BST t) :
    lookup (delete t pn) k = if k = pn then none else lookup t k := by
  induction t with
  | tip =>
    by_cases h : k = pn <;> simp [delete, lookup, h]
  | node l q r _ _ _ ihl ihr =>
    rcases hb with ⟨hkl, hkr, hbl, hbr⟩
    unfold delete; split
    . rename_i hlt; rw [lookup_rebalance (delete_allKeys pn hkl) hkr (delete_bst pn hbl) hbr]
      simp only [mkNode, lookup] <;> grind
    . rename_i hnlt; split
      . rename_i hgt; rw [lookup_rebalance hkl (delete_allKeys pn hkr) hbl (delete_bst pn hbr)]
        simp only [mkNode, lookup] <;> grind
      · rename_i hngt
        have hqp : pn = q.pn := by omega
        subst hqp
        cases r with
        | tip =>
          simp only [lookup]; by_cases hk1 : k < q.pn
          . grind
          · by_cases hk2 : q.pn < k
            · have hne : k ≠ q.pn := by omega
              simp only [hk1, hk2, hne, ↓reduceIte]
              exact lookup_none_of_allKeys_lt hkl (by omega)
            · have heq : k = q.pn := by omega
              subst heq; simp only [reduceIte]; exact lookup_none_of_allKeys_lt hkl (Nat.le_refl _)
        | node rl rp rr _ _ _ =>
          rcases hkr with ⟨hrp, hkrl, hkrr⟩
          rcases hbr with ⟨hkrl', hkrr', hbrl, hbrr⟩
          have hdm := deleteMin_bst hkrl' hkrr' hbrl hbrr
          have hak : q.pn < (deleteMin rl rp rr).1.pn ∧ AllKeys (q.pn < ·) (deleteMin rl rp rr).2 :=
            deleteMin_allKeys (P := fun x => q.pn < x) hrp hkrl hkrr
          have hkl_m : AllKeys (· < (deleteMin rl rp rr).1.pn) l :=
            allKeys_imp (fun _ hx => Nat.lt_trans hx hak.1) hkl
          rw [lookup_rebalance hkl_m hdm.2 hbl hdm.1]; simp only [mkNode, lookup]
          by_cases hk1 : k < q.pn
          . grind
          · by_cases hk2 : q.pn < k
            · have hne : k ≠ q.pn := by omega
              simp only [hk1, hk2, hne, reduceIte]; by_cases hkm1 : k < (deleteMin rl rp rr).1.pn
              · simp only [hkm1, ↓reduceIte]
                have hnone_l : lookup l k = none := lookup_none_of_allKeys_lt hkl (by omega)
                have hnone_r : lookup (mkNode rl rp rr) k = none := by
                  have hrem := lookup_deleteMin_rem (k := k) hkrl' hkrr' hbrl hbrr
                  have hne_m : k ≠ (deleteMin rl rp rr).1.pn := by omega
                  simp only [hne_m, ↓reduceIte] at hrem
                  have hnone_rem : lookup (deleteMin rl rp rr).2 k = none :=
                    lookup_none_of_allKeys_gt hdm.2 (by omega)
                  rw [← hrem, hnone_rem]
                rw [hnone_l]; exact hnone_r.symm
              · by_cases hkm2 : (deleteMin rl rp rr).1.pn < k
                · simp only [hkm1, hkm2, ↓reduceIte]
                  have hrem := lookup_deleteMin_rem (k := k) hkrl' hkrr' hbrl hbrr
                  have hne_m : k ≠ (deleteMin rl rp rr).1.pn := by omega
                  simp only [hne_m, reduceIte] at hrem <;> trivial
                · have hkeq : k = (deleteMin rl rp rr).1.pn := by omega
                  subst hkeq; simp only [hkm1, reduceIte]
                  exact (lookup_deleteMin_min hkrl' hkrr' hbrl hbrr).symm
            · have hkeq : k = q.pn := by omega
              subst hkeq; have hlt_m : q.pn < (deleteMin rl rp rr).1.pn := hak.1
              simp only [hlt_m, reduceIte]; exact lookup_none_of_allKeys_lt hkl (Nat.le_refl _)

/-- Deleting a present packet `pn` subtracts `p.sentBytes` exactly from `exactBytes`. -/
theorem delete_exactBytes_present {t : SentTree} {pn : Nat} {p : SentPacket}
    (hfind : lookup t pn = some p) :
    exactBytes (delete t pn) + p.sentBytes = exactBytes t := by
  induction t with
  | tip => simp [lookup] at hfind
  | node l q r _ _ _ ihl ihr =>
    unfold lookup at hfind; unfold delete; split
    . rename_i hlt; simp only [hlt, reduceIte] at hfind; rw [rebalance_exactBytes]
      have ih := ihl hfind; simp only [exactBytes]; omega
    . rename_i hnlt; simp only [hnlt, reduceIte] at hfind; split
      . rename_i hgt; simp only [hgt, reduceIte] at hfind; rw [rebalance_exactBytes]
        have ih := ihr hfind; simp only [exactBytes]; omega
      . rename_i hngt; simp only [hngt, reduceIte] at hfind
        have hqp : q = p := Option.some.inj hfind; subst hqp
        cases r with
        | tip => simp [exactBytes]; omega
        | node rl rp rr _ _ _ =>
          rw [rebalance_exactBytes]; have hdm := deleteMin_exactBytes rl rp rr
          simp only [exactBytes] at hdm ⊢
          omega

/-- Deleting an absent packet `pn` (e.g. a duplicate ACK) leaves `exactBytes` unchanged. -/
theorem delete_exactBytes_absent {t : SentTree} {pn : Nat}
    (habs : lookup t pn = none) :
    exactBytes (delete t pn) = exactBytes t := by
  induction t with
  | tip => rfl
  | node l q r _ _ _ ihl ihr =>
    unfold lookup at habs; unfold delete; split
    . rename_i hlt; simp only [hlt, reduceIte] at habs
      rw [rebalance_exactBytes, ihl habs] <;> rfl
    . rename_i hnlt; simp only [hnlt, reduceIte] at habs; split
      . rename_i hgt; simp only [hgt, reduceIte] at habs
        rw [rebalance_exactBytes, ihr habs] <;> rfl
      . grind

/-! ### Exactness (Soundness, Completeness, NoDup) of `snAll`, `snRangeDesc`, `ackedPackets`, `lostPackets` -/

private theorem noDupPns_append {xs ys : List SentPacket}
    (hx : NoDupPns xs) (hy : NoDupPns ys)
    (hdisj : ∀ a ∈ xs, ∀ b ∈ ys, a.pn ≠ b.pn) :
    NoDupPns (xs ++ ys) := by
  induction xs with
  | nil => exact hy
  | cons a rest ih =>
    refine ⟨?_, ih hx.2 (fun x hx' b hb => hdisj x (List.mem_cons_of_mem a hx') b hb)⟩
    intro q hq
    rcases List.mem_append.mp hq with h1 | h2
    · exact hx.1 q h1
    · exact Ne.symm (hdisj a List.mem_cons_self q h2)

private theorem noDupPns_reverse {xs : List SentPacket} (h : NoDupPns xs) :
    NoDupPns xs.reverse := by
  induction xs with
  | nil => trivial
  | cons a rest ih =>
    simp only [List.reverse_cons]
    refine noDupPns_append (ih h.2) ⟨(by intro _ hc; cases hc), trivial⟩ ?_
    intro x hx b hb; simp only [List.mem_singleton] at hb; subst hb
    exact h.1 x (List.mem_reverse.mp hx)

private theorem noDupPns_filter {xs : List SentPacket} (f : SentPacket → Bool)
    (h : NoDupPns xs) : NoDupPns (xs.filter f) := by
  induction xs with
  | nil => trivial
  | cons a rest ih =>
    simp only [List.filter]
    cases f a with
    | false => exact ih h.2
    | true =>
      refine ⟨?_, ih h.2⟩
      intro q hq; exact h.1 q (List.mem_filter.mp hq).1

private theorem snAllAcc_append (t : SentTree) (acc : List SentPacket) :
    snAllAcc t acc = snAllAcc t [] ++ acc := by
  induction t generalizing acc with
  | tip => rfl
  | node l q r _ _ _ ihl ihr =>
    simp only [snAllAcc]; rw [ihr (q :: snAllAcc l acc), ihr (q :: snAllAcc l []), ihl acc]
    simp [List.append_assoc]

/-- Exactness and duplicate-freeness of `snAll` (`sn-all`, `lib/acr_quic.aln:1371`). -/
theorem snAll_exact {t : SentTree} (hb : BST t) :
    (∀ p, p ∈ snAll t ↔ lookup t p.pn = some p) ∧ NoDupPns (snAll t) := by
  induction t with
  | tip =>
    exact ⟨by intro p; simp [snAll, snAllAcc, lookup], trivial⟩
  | node l q r h sz tm ihl ihr =>
    rcases hb with ⟨hkl, hkr, hbl, hbr⟩
    obtain ⟨hl_mem, hl_nd⟩ := ihl hbl
    obtain ⟨hr_mem, hr_nd⟩ := ihr hbr
    have heq : snAll (.node l q r h sz tm) = snAll r ++ (q :: snAll l) := by
      show snAllAcc (.node l q r h sz tm) [] = snAllAcc r [] ++ (q :: snAllAcc l [])
      rw [snAllAcc, snAllAcc_append]
    constructor
    . intro p; rw [heq]; simp only [List.mem_append, List.mem_cons, hr_mem, hl_mem, lookup]
      constructor
      · intro h
        rcases h with hr | rfl | hl
        · obtain ⟨hgt, _⟩ := lookup_of_allKeys hkr hr
          grind
        · simp
        · obtain ⟨hlt, _⟩ := lookup_of_allKeys hkl hl
          simp [hlt, hl]
      . grind
    · rw [heq]
      refine noDupPns_append hr_nd ⟨?_, hl_nd⟩ ?_
      . intro a ha; have hfind := (hl_mem a).mp ha
        obtain ⟨hlt, _⟩ := lookup_of_allKeys hkl hfind
        omega
      . intro a ha b hb; have hfa := (hr_mem a).mp ha
        obtain ⟨hgta, _⟩ := lookup_of_allKeys hkr hfa
        rcases List.mem_cons.mp hb with rfl | hbl'
        · omega
        · have hfb := (hl_mem b).mp hbl'
          obtain ⟨hltb, _⟩ := lookup_of_allKeys hkl hfb
          omega

private theorem snRangeDescAcc_append (t : SentTree) (lo hi : Nat) (acc : List SentPacket) :
    snRangeDescAcc t lo hi acc = snRangeDescAcc t lo hi [] ++ acc := by
  induction t generalizing acc with
  | tip => rfl
  | node l q r _ _ _ ihl ihr =>
    rw [snRangeDescAcc, snRangeDescAcc]
    by_cases h1 : q.pn > lo <;> by_cases h2 : lo ≤ q.pn ∧ q.pn ≤ hi <;> by_cases h3 : q.pn < hi <;>
      simp only [h1, h2, h3, and_self, ↓reduceIte]
    · rw [ihl acc, ihr (q :: (snRangeDescAcc l lo hi [] ++ acc)), ihr (q :: snRangeDescAcc l lo hi [])]
      simp [List.append_assoc]
    · rw [ihl acc]; simp
    . grind
    · rw [ihl acc]
    · rw [ihr (q :: acc), ihr [q]]; simp [List.append_assoc]
    · rfl
    · rw [ihr acc]
    · rfl

/-- Exactness (soundness, completeness, duplicate-freeness) of `snRangeDesc`
    (`sn-range-desc`, `lib/acr_quic.aln:1362`): returns every in-flight packet with
    `lo <= p.pn <= hi` and nothing else, with no duplicate packet numbers. -/
theorem snRangeDesc_exact {t : SentTree} (lo hi : Nat) (hb : BST t) :
    (∀ p, p ∈ snRangeDesc t lo hi ↔ lookup t p.pn = some p ∧ lo ≤ p.pn ∧ p.pn ≤ hi) ∧
    NoDupPns (snRangeDesc t lo hi) := by
  induction t with
  | tip => simp [NoDupPns, lookup, snRangeDesc, snRangeDescAcc]
  | node l q r h sz tm ihl ihr =>
    rcases hb with ⟨hkl, hkr, hbl, hbr⟩
    obtain ⟨hl_mem, hl_nd⟩ := ihl hbl
    obtain ⟨hr_mem, hr_nd⟩ := ihr hbr
    have hdecomp : snRangeDesc (.node l q r h sz tm) lo hi =
        (if q.pn < hi then snRangeDesc r lo hi else []) ++
        (if lo ≤ q.pn ∧ q.pn ≤ hi then [q] else []) ++
        (if q.pn > lo then snRangeDesc l lo hi else []) := by
      show snRangeDescAcc (.node l q r h sz tm) lo hi [] = _
      rw [snRangeDescAcc]
      by_cases h1 : q.pn > lo <;> by_cases h2 : lo ≤ q.pn ∧ q.pn ≤ hi <;> by_cases h3 : q.pn < hi <;>
        simp only [h1, h2, h3, ↓reduceIte]
      all_goals (try rw [snRangeDescAcc_append r lo hi])
      all_goals simp [snRangeDesc, List.append_assoc]
    constructor
    . intro p; rw [hdecomp]; simp only [List.mem_append]; constructor
      · intro h
        rcases h with (hr | hmid) | hl
        · split at hr
          · obtain ⟨hfr, hlo, hhi⟩ := (hr_mem p).mp hr
            obtain ⟨hgt, _⟩ := lookup_of_allKeys hkr hfr
            have hnlt : ¬(p.pn < q.pn) := by omega
            exact ⟨by simp [lookup, hnlt, hgt, hfr], hlo, hhi⟩
          · cases hr
        · split at hmid
          . rename_i hq; simp only [List.mem_singleton] at hmid; subst hmid
            exact ⟨by simp [lookup], hq.1, hq.2⟩
          · cases hmid
        · split at hl
          · obtain ⟨hfl, hlo, hhi⟩ := (hl_mem p).mp hl
            obtain ⟨hlt, _⟩ := lookup_of_allKeys hkl hfl
            exact ⟨by simp [lookup, hlt, hfl], hlo, hhi⟩
          · cases hl
      · rintro ⟨hfind, hlo, hhi⟩
        unfold lookup at hfind <;> grind
    · rw [hdecomp]
      have hnd_r : NoDupPns (if q.pn < hi then snRangeDesc r lo hi else []) := by
        split; exact hr_nd; trivial
      have hnd_m : NoDupPns (if lo ≤ q.pn ∧ q.pn ≤ hi then [q] else []) := by
        split; exact ⟨(by intro _ hc; cases hc), trivial⟩; trivial
      have hnd_l : NoDupPns (if q.pn > lo then snRangeDesc l lo hi else []) := by
        split; exact hl_nd; trivial
      refine noDupPns_append (noDupPns_append hnd_r hnd_m ?_) hnd_l ?_
      . intro a ha b hb; split at ha
        · split at hb
          . simp only [List.mem_singleton] at hb; subst hb
            obtain ⟨hfa, _, _⟩ := (hr_mem a).mp ha
            obtain ⟨hgt, _⟩ := lookup_of_allKeys hkr hfa
            omega
          · cases hb
        · cases ha
      . intro a ha b hb; split at hb
        · obtain ⟨hfb, _, _⟩ := (hl_mem b).mp hb
          obtain ⟨hltb, _⟩ := lookup_of_allKeys hkl hfb
          rcases List.mem_append.mp ha with har | ham
          · split at har
            · obtain ⟨hfa, _, _⟩ := (hr_mem a).mp har
              obtain ⟨hgta, _⟩ := lookup_of_allKeys hkr hfa
              omega
            · cases har
          . grind
        · cases hb

private theorem inRanges_append (r1 r2 : List (Nat × Nat)) (pn : Nat) :
    inRanges (r1 ++ r2) pn = (inRanges r1 pn || inRanges r2 pn) := by
  induction r1 with
  | nil => simp [inRanges]
  | cons r rest ih =>
    simp [inRanges, ih, Bool.or_assoc]

private theorem inRanges_reverse (rs : List (Nat × Nat)) (pn : Nat) :
    inRanges rs.reverse pn = inRanges rs pn := by
  induction rs with
  | nil => rfl
  | cons r rest ih =>
    simp [inRanges_append, inRanges, ih, Bool.or_comm]

private theorem rangesDescLoop_upper {rs : List (Nat × Nat)} {prev : Nat × Nat}
    (h : rangesDescLoop rs prev = true) :
    prev.2 ≤ prev.1 ∧ ∀ r ∈ rs, r.2 ≤ r.1 ∧ r.1 < prev.2 := by
  induction rs generalizing prev with
  | nil => grind [rangesDescLoop]
  | cons r rest ih =>
    unfold rangesDescLoop at h <;> grind

private theorem rangesDescLoop_tail {rs : List (Nat × Nat)} {prev : Nat × Nat}
    (h : rangesDescLoop rs prev = true) : rangesDescending rs = true := by
  cases rs with
  | nil => rfl
  | cons r rest =>
    unfold rangesDescLoop at h; split at h
    · contradiction
    · split at h
      · contradiction
      · exact h

private theorem ackedRangesLoop_append (t : SentTree) (rs : List (Nat × Nat)) (acc : List SentPacket) :
    ackedRangesLoop t rs acc = ackedRangesLoop t rs [] ++ acc := by
  induction rs generalizing acc with
  | nil => rfl
  | cons r rest ih =>
    rcases r with ⟨hi, lo⟩
    simp only [ackedRangesLoop]
    rw [ih (snRangeDescAcc t lo hi acc), ih (snRangeDescAcc t lo hi []), snRangeDescAcc_append t lo hi acc]
    simp [List.append_assoc]

private theorem ackedRangesLoop_exact {t : SentTree} {rs : List (Nat × Nat)}
    (hb : BST t) (hdesc : rangesDescending rs = true) :
    (∀ p, p ∈ ackedRangesLoop t rs.reverse [] ↔ lookup t p.pn = some p ∧ inRanges rs p.pn = true) ∧
    NoDupPns (ackedRangesLoop t rs.reverse []) := by
  induction rs with
  | nil =>
    exact ⟨by intro p; simp [ackedRangesLoop, inRanges], trivial⟩
  | cons r rest ih =>
    rcases r with ⟨hi, lo⟩
    have hdesc_rest : rangesDescending rest = true := rangesDescLoop_tail hdesc
    have hbounds := rangesDescLoop_upper hdesc
    obtain ⟨ih_mem, ih_nd⟩ := ih hdesc_rest
    obtain ⟨hr_mem, hr_nd⟩ := snRangeDesc_exact lo hi hb
    have hstep : ackedRangesLoop t ((hi, lo) :: rest).reverse [] =
        snRangeDesc t lo hi ++ ackedRangesLoop t rest.reverse [] := by
      simp only [List.reverse_cons]
      have h1 : ∀ l1 l2 acc, ackedRangesLoop t (l1 ++ l2) acc =
          ackedRangesLoop t l2 (ackedRangesLoop t l1 acc) := by
        intro l1 l2
        induction l1 with
        | nil => intro acc; rfl
        | cons x xs ihx =>
          intro acc
          rcases x with ⟨xhi, xlo⟩
          exact ihx (snRangeDescAcc t xlo xhi acc)
      rw [h1 rest.reverse [(hi, lo)] []]
      simp only [ackedRangesLoop]
      rw [snRangeDescAcc_append] <;> rfl
    constructor
    . intro p; rw [hstep]
      simp only [List.mem_append, hr_mem, ih_mem, inRanges, Bool.or_eq_true, decide_eq_true_eq] <;> grind
    . rw [hstep]; refine noDupPns_append hr_nd ih_nd ?_; intro a ha b hb'
      obtain ⟨_, hlo, _⟩ := (hr_mem a).mp ha
      obtain ⟨_, hin⟩ := (ih_mem b).mp hb'
      have hlt : b.pn < lo := by
        have hlt_all := hbounds.2
        clear ha hb' ih ih_mem ih_nd hr_mem hr_nd hstep hdesc hdesc_rest hb hbounds
        induction rest with
        | nil => simp [inRanges] at hin
        | cons x xs ihx =>
          rcases x with ⟨xhi, xlo⟩
          simp only [inRanges, Bool.or_eq_true, decide_eq_true_eq] at hin
          rcases hin with ⟨_, hxhi⟩ | hrest
          . have := hlt_all (xhi, xlo) List.mem_cons_self; omega
          · exact ihx hrest (fun y hy => hlt_all y (List.mem_cons_of_mem _ hy))
      omega

private theorem ackedScan_spec (ps : List SentPacket) (rs : List (Nat × Nat)) (acc : List SentPacket) :
    ackedScan ps rs acc = (ps.filter (fun p => inRanges rs p.pn)).reverse ++ acc := by
  induction ps generalizing acc with
  | nil => simp [ackedScan]
  | cons p rest ih =>
    simp only [ackedScan, List.filter] <;> grind

/-- Exactness (soundness, completeness, duplicate-freeness) of `ackedPackets` across BOTH the
    `rangesDescending` fast path and the `ackedScan` fallback (`lib/acr_quic.aln:1471`). -/
theorem ackedPackets_exact {t : SentTree} (rs : List (Nat × Nat)) (hb : BST t) :
    (∀ p, p ∈ ackedPackets t rs ↔ lookup t p.pn = some p ∧ inRanges rs p.pn = true) ∧
    NoDupPns (ackedPackets t rs) := by
  unfold ackedPackets
  cases hdesc : rangesDescending rs with
  | true =>
    exact ackedRangesLoop_exact hb hdesc
  | false =>
    rw [ackedScan_spec, List.append_nil]
    obtain ⟨hall_mem, hall_nd⟩ := snAll_exact hb
    constructor
    . simp_all
    · exact noDupPns_reverse (noDupPns_filter _ (noDupPns_reverse hall_nd))

/-- Exactness (soundness, completeness, duplicate-freeness) of `lostPackets`
    (`lost-packets`, `lib/acr_quic.aln:1479, 1502`): returns every in-flight packet with
    `p.pn < largestAcked` crossing packet threshold (`>= 3`) or time threshold (`<= cutoff`). -/
theorem lostPackets_exact {t : SentTree} (la cutoff : Nat) (hb : BST t) :
    (∀ p, p ∈ lostPackets t la cutoff ↔
      lookup t p.pn = some p ∧ p.pn < la ∧ (p.pn + 3 ≤ la ∨ p.sentTime ≤ cutoff)) ∧
    NoDupPns (lostPackets t la cutoff) := by
  unfold lostPackets; split
  . rename_i hzero; subst hzero
    exact ⟨by intro p; simp, trivial⟩
  · rename_i hnz
    obtain ⟨hr_mem, hr_nd⟩ := snRangeDesc_exact 0 (la - 1) hb
    constructor
    . grind
    · exact noDupPns_filter _ hr_nd

/-- Deleting a list of packets preserves `AVL` and yields exact post-deletion lookup. -/
theorem deletePackets_avl_lookup {t : SentTree} (ps : List SentPacket) (h : AVL t) :
    AVL (deletePackets t ps) ∧
    (∀ k, lookup (deletePackets t ps) k =
      if (∃ p ∈ ps, p.pn = k) then none else lookup t k) := by
  induction ps generalizing t with
  | nil => grind [deletePackets]
  | cons p rest ih =>
    have h' := delete_avl p.pn h
    obtain ⟨havl', hlk'⟩ := ih h'
    refine ⟨havl', ?_⟩
    intro k; rw [deletePackets, hlk' k, lookup_delete p.pn k h.1]
    by_cases h1 : ∃ q ∈ rest, q.pn = k
    . simp_all
    · by_cases h2 : k = p.pn
      . simp_all
      · have h3 : ¬∃ q ∈ p :: rest, q.pn = k := by
          grind
        simp only [h1, h2, h3, ↓reduceIte]

private theorem lookup_pn_eq {t : SentTree} {k : Nat} {p : SentPacket}
    (h : lookup t k = some p) : p.pn = k := by
  induction t with
  | tip => simp [lookup] at h
  | node l q r _ _ _ ihl ihr => grind [lookup]

/-- Selective ACK range pruning removes EXACTLY the packets covered by `rs` and leaves every
    other in-flight packet intact (zero accidental acknowledgement of unacked packets). -/
theorem ackPackets_lookup_iff {t : SentTree} (rs : List (Nat × Nat)) (k : Nat) (h : AVL t) :
    lookup (deletePackets t (ackedPackets t rs)) k =
      if inRanges rs k = true then none else lookup t k := by
  have hdp := (deletePackets_avl_lookup (ackedPackets t rs) h).2 k
  obtain ⟨hmem, _⟩ := ackedPackets_exact rs h.1
  rw [hdp]; by_cases hin : inRanges rs k = true
  · simp only [hin, ↓reduceIte]
    cases hlk : lookup t k with
    | none => split <;> rfl
    | some p =>
      have hpk : p.pn = k := lookup_pn_eq hlk
      have hp_in : p ∈ ackedPackets t rs := (hmem p).mpr ⟨by simpa [hpk] using hlk, by simpa [hpk] using hin⟩
      have hex : ∃ q ∈ ackedPackets t rs, q.pn = k := ⟨p, hp_in, hpk⟩
      simp [hex]
  . grind

/-- RFC 9002 loss detection removes EXACTLY the in-flight packets with `pn < largestAcked`
    crossing packet threshold (`>= 3`) or time threshold (`<= cutoff`), and keeps every other
    in-flight packet intact. -/
theorem detectLost_lookup_iff {t : SentTree} (la cutoff k : Nat) (h : AVL t) :
    lookup (deletePackets t (lostPackets t la cutoff)) k =
      match lookup t k with
      | none => none
      | some p => if p.pn < la ∧ (p.pn + 3 ≤ la ∨ p.sentTime ≤ cutoff) then none else some p := by
  have hdp := (deletePackets_avl_lookup (lostPackets t la cutoff) h).2 k
  obtain ⟨hmem, _⟩ := lostPackets_exact la cutoff h.1
  rw [hdp]
  cases hlk : lookup t k with
  | none => simp
  | some p =>
    have hpk : p.pn = k := lookup_pn_eq hlk
    by_cases hcond : p.pn < la ∧ (p.pn + 3 ≤ la ∨ p.sentTime ≤ cutoff)
    · simp only [hcond]
      have hp_in : p ∈ lostPackets t la cutoff := (hmem p).mpr ⟨by simpa [hpk] using hlk, hcond.1, hcond.2⟩
      have hex : ∃ q ∈ lostPackets t la cutoff, q.pn = k := ⟨p, hp_in, hpk⟩
      simp [hex]
    . grind

/-! ### Logarithmic Height Bound (Wave 61 O(log n) Anti-DoS Guarantee) -/

/-- Standard Fibonacci sequence for the tight AVL minimum-size recurrence. -/
def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

private theorem fib_mono {a b : Nat} (h : a ≤ b) : fib a ≤ fib b := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
    cases m with
    | zero => simp [fib] at ih ⊢; omega
    | succ k => grind [fib]

private theorem fib_exp_lower (k : Nat) : 2 ^ k ≤ fib (2 * k + 2) := by
  induction k with
  | zero => simp [fib]
  | succ k ih => grind [fib]

/-- Tight Fibonacci lower bound on AVL tree size: `fib (t.height + 2) <= t.size + 1`. -/
theorem avl_fib_size_bound {t : SentTree} (hm : MetaValid t) (hb : Balanced t) :
    fib (t.height + 2) ≤ t.size + 1 := by
  induction t with
  | tip => simp [fib]
  | node l p r h sz tm ihl ihr =>
    rcases hm with ⟨hh, hsz, _, hml, hmr⟩
    rcases hb with ⟨hl1, hr1, hbl, hbr⟩
    simp only [height_node, size_node, hh, hsz] <;> grind [fib]

/-- Exponential size / logarithmic height bound: `2 ^ (t.height / 2) <= t.size + 1`,
    formally proving O(log n) lookup, insert, delete, and selective ACK range cost. -/
theorem avl_log_height_bound {t : SentTree} (h : AVL t) :
    2 ^ (t.height / 2) ≤ t.size + 1 := by
  have hfib := avl_fib_size_bound h.2.1 h.2.2; have hexp := fib_exp_lower (t.height / 2)
  have hmono : fib (2 * (t.height / 2) + 2) ≤ fib (t.height + 2) := fib_mono (by omega)
  omega

/-! ### Three-Space Congestion Control & Separate Clamped `bif` Accounting -/

/-- RFC 9002 minimum congestion window (`2 * max_datagram_size = 2400`, `lib/acr_quic.aln:1408`). -/
def MIN_CWND : Nat := 2400

/-- RFC 9002 maximum datagram size used by the send gate (`1200`, `lib/acr_quic.aln:1403, 2044`). -/
def MAX_DATAGRAM : Nat := 1200

/-- Largest protected packet built by `send-packet` (`max-pkt = 1300`, `lib/acr_quic.aln:2084`). -/
def MAX_PKT : Nat := 1300

/-- The three QUIC packet-number spaces (`sp0`, `sp1`, `sp2`, `lib/acr_quic.aln:683`). -/
inductive SpaceIdx where
  | initial
  | handshake
  | app
  deriving DecidableEq, Repr

/-- Per-space in-flight tracking (`QSpace`, `lib/acr_quic.aln:657`). -/
structure SpaceState where
  sent : SentTree
  nextPn : Nat
  largestAcked : Int
  deriving DecidableEq, Repr

/-- Connection congestion control state with a separate `bif : Int` counter shared across all
    3 packet-number spaces (`QCong` + `QConn`, `lib/acr_quic.aln:669, 683`). -/
structure CongState where
  sp0 : SpaceState
  sp1 : SpaceState
  sp2 : SpaceState
  cwnd : Nat
  ssthresh : Nat
  bytesInFlight : Int
  recoveryTime : Nat
  probes : Nat
  failed : Bool
  errCode : Nat
  deriving DecidableEq, Repr

/-- Read space `i` (`cspace`, `lib/acr_quic.aln`). -/
def CongState.getSpace (cs : CongState) : SpaceIdx → SpaceState
  | .initial => cs.sp0
  | .handshake => cs.sp1
  | .app => cs.sp2

/-- Update space `i` (`cset`, `lib/acr_quic.aln`). -/
def CongState.setSpace (cs : CongState) (i : SpaceIdx) (sp : SpaceState) : CongState :=
  match i with
  | .initial => { cs with sp0 := sp }
  | .handshake => { cs with sp1 := sp }
  | .app => { cs with sp2 := sp }

/-- Ground-truth total in-flight bytes summed across all 3 packet-number spaces. -/
def totalExactBytes (cs : CongState) : Nat :=
  exactBytes cs.sp0.sent + exactBytes cs.sp1.sent + exactBytes cs.sp2.sent

/-- Real send-side congestion gate (`next-packet`, `lib/acr_quic.aln:2044`):
    ack-eliciting sends are allowed when PTO probes are owed or `bytesInFlight + 1200 <= cwnd`. -/
def canSendReal (cs : CongState) : Prop :=
  cs.probes > 0 ∨ cs.bytesInFlight + (MAX_DATAGRAM : Int) ≤ (cs.cwnd : Int)

/-- NewReno ACK growth (`cc-on-ack`, `lib/acr_quic.aln:1398-1404`). -/
def cwndOnAck (cwnd ssthresh recoveryTime : Nat) (p : SentPacket) : Nat :=
  if p.sentTime ≤ recoveryTime then cwnd
  else if cwnd < ssthresh then cwnd + p.sentBytes
  else cwnd + max 1 ((MAX_DATAGRAM * p.sentBytes) / cwnd)

/-- NewReno loss halving clamped at `MIN_CWND` (`cc-on-loss`, `lib/acr_quic.aln:1406-1409`). -/
def cwndOnLoss (cwnd recoveryTime sentTime : Nat) : Nat :=
  if sentTime ≤ recoveryTime then cwnd
  else max MIN_CWND (cwnd / 2)

/-- Sequential ACK loop mirroring `ack-each` (`lib/acr_quic.aln:1441`) and `cc-on-ack` (`:1398`):
    deletes each packet from `t`, decrements `bytesInFlight` with the real `max 0 (b - size)` clamp,
    and grows `cwnd`. -/
def ackEachLoop (t : SentTree) (inFlight : Int) (cwnd ssthresh rec : Nat) :
    List SentPacket → SentTree × Int × Nat
  | [] => (t, inFlight, cwnd)
  | p :: ps =>
    let t' := delete t p.pn
    let inFlight' := max 0 (inFlight - (p.sentBytes : Int))
    let cwnd' := cwndOnAck cwnd ssthresh rec p
    ackEachLoop t' inFlight' cwnd' ssthresh rec ps

/-- Sequential loss loop mirroring `declare-lost` (`lib/acr_quic.aln:1487`):
    deletes each lost packet from `t`, decrements `bytesInFlight` with `max 0 (b - size)`,
    and tracks `latest` send time. -/
def declareLostLoop (t : SentTree) (inFlight : Int) (latest : Nat) :
    List SentPacket → SentTree × Int × Nat
  | [] => (t, inFlight, latest)
  | p :: ps =>
    let t' := delete t p.pn
    let inFlight' := max 0 (inFlight - (p.sentBytes : Int))
    declareLostLoop t' inFlight' (max latest p.sentTime) ps

/-- Probe one space by popping its lowest-numbered packet (`probe-space`, `lib/acr_quic.aln:1559`). -/
def probeSpaceStep (cs : CongState) (i : SpaceIdx) : CongState :=
  let sp := cs.getSpace i
  match sp.sent with
  | .tip => cs
  | .node l p r _ _ _ =>
    let (m, sent') := deleteMin l p r
    let cs1 := cs.setSpace i { sp with sent := sent' }
    { cs1 with bytesInFlight := max 0 (cs.bytesInFlight - (m.sentBytes : Int)) }

/-- Discard space `i` (`discard-space`, `lib/acr_quic.aln:796-804`): clears its `SentTree` and
    subtracts `freed = exactBytes sp.sent` with `max 0 (bytesInFlight - freed)`. -/
def discardSpaceStep (cs : CongState) (i : SpaceIdx) : CongState :=
  let sp := cs.getSpace i
  let freed := exactBytes sp.sent
  let cs1 := cs.setSpace i { sp with sent := .tip }
  { cs1 with bytesInFlight := max 0 (cs.bytesInFlight - (freed : Int)) }

/-- Initial 3-space congestion state (RFC 9002 `cwnd >= 2400`, empty trees, `bytesInFlight = 0`). -/
def CongInit (cs : CongState) : Prop :=
  MIN_CWND ≤ cs.cwnd ∧
  cs.bytesInFlight = 0 ∧
  cs.failed = false ∧
  cs.sp0 = { sent := .tip, nextPn := 0, largestAcked := -1 } ∧
  cs.sp1 = { sent := .tip, nextPn := 0, largestAcked := -1 } ∧
  cs.sp2 = { sent := .tip, nextPn := 0, largestAcked := -1 }

/-- Send one ack-eliciting packet in space `i` (`send-packet`, `lib/acr_quic.aln:2058-2077`). -/
def sendPacketStep (cs : CongState) (i : SpaceIdx) (sz tm : Nat) : CongState :=
  let sp := cs.getSpace i
  let p : SentPacket := { pn := sp.nextPn, sentBytes := sz, sentTime := tm, ackEliciting := true }
  let cs1 := cs.setSpace i { sp with sent := insert sp.sent p, nextPn := sp.nextPn + 1 }
  { cs1 with bytesInFlight := cs.bytesInFlight + (sz : Int), probes := cs.probes - 1 }

/-- Process a valid ACK range list in space `i` (`on-ack-ne`, `lib/acr_quic.aln:1513-1527`). -/
def ackSpaceStep (cs : CongState) (i : SpaceIdx) (largest lo : Nat) (rest : List (Nat × Nat)) :
    CongState :=
  let sp := cs.getSpace i
  let rs := (largest, lo) :: rest
  let acked := ackedPackets sp.sent rs
  let (sent', inFlight', cwnd') :=
    ackEachLoop sp.sent cs.bytesInFlight cs.cwnd cs.ssthresh cs.recoveryTime acked
  let la' := if acked.isEmpty then sp.largestAcked else max (largest : Int) sp.largestAcked
  let cs1 := cs.setSpace i { sp with sent := sent', largestAcked := la' }
  { cs1 with bytesInFlight := inFlight', cwnd := cwnd' }

/-- Run loss detection in space `i` (`detect-loss`, `lib/acr_quic.aln:1505-1509`). -/
def declareLossStep (cs : CongState) (i : SpaceIdx) (cutoff now : Nat) : CongState :=
  let sp := cs.getSpace i
  let la := sp.largestAcked.toNat
  let lost := lostPackets sp.sent la cutoff
  let (sent', inFlight', latest) := declareLostLoop sp.sent cs.bytesInFlight 0 lost
  let cwnd' := if lost.isEmpty then cs.cwnd else cwndOnLoss cs.cwnd cs.recoveryTime latest
  let ssthresh' := if lost.isEmpty ∨ latest ≤ cs.recoveryTime then cs.ssthresh else cwnd'
  let rec' := if lost.isEmpty ∨ latest ≤ cs.recoveryTime then cs.recoveryTime else now
  let cs1 := cs.setSpace i { sp with sent := sent' }
  { cs1 with bytesInFlight := inFlight', cwnd := cwnd', ssthresh := ssthresh', recoveryTime := rec' }

/-- PTO expiry (`on-pto`, `lib/acr_quic.aln:1568-1571`). -/
def triggerPtoStep (cs : CongState) : CongState :=
  let cs1 := probeSpaceStep (probeSpaceStep (probeSpaceStep cs .initial) .handshake) .app
  { cs1 with probes := 2 }

/-- Three-space QUIC congestion & loss recovery transition system modeling all 5 real `bif`
    update sites (`send-packet`, `ack-each`/`on-ack-ne`, `declare-lost`, `probe-space`/`on-pto`,
    and `discard-space`) plus error-10 rejection of ACKs above `next-pn`. -/
inductive CongStep : CongState → CongState → Prop where
  | sendPacket (cs : CongState) (i : SpaceIdx) (sz tm : Nat)
      (hopen : cs.failed = false)
      (hgate : canSendReal cs)
      (hsz : sz ≤ MAX_PKT) :
      CongStep cs (sendPacketStep cs i sz tm)
  | ackUnsentPn (cs : CongState) (i : SpaceIdx) (largest lo : Nat) (rest : List (Nat × Nat))
      (hopen : cs.failed = false)
      (hunsent : largest ≥ (cs.getSpace i).nextPn) :
      CongStep cs { cs with failed := true, errCode := 10 }
  | ackSpace (cs : CongState) (i : SpaceIdx) (largest lo : Nat) (rest : List (Nat × Nat))
      (hopen : cs.failed = false)
      (hsent : largest < (cs.getSpace i).nextPn) :
      CongStep cs (ackSpaceStep cs i largest lo rest)
  | declareLoss (cs : CongState) (i : SpaceIdx) (cutoff now : Nat)
      (hopen : cs.failed = false)
      (hla : (cs.getSpace i).largestAcked ≥ 0) :
      CongStep cs (declareLossStep cs i cutoff now)
  | triggerPto (cs : CongState)
      (hopen : cs.failed = false) :
      CongStep cs (triggerPtoStep cs)
  | discardSpace (cs : CongState) (i : SpaceIdx)
      (hopen : cs.failed = false) :
      CongStep cs (discardSpaceStep cs i)

inductive CongReachable : CongState → Prop where
  | init (cs : CongState) (h : CongInit cs) : CongReachable cs
  | step (cs cs' : CongState) (hr : CongReachable cs) (hs : CongStep cs cs') : CongReachable cs'

/-- Inductive 3-space invariant: AVL + `AllKeys (< nextPn)` in all 3 spaces, separate
    `bytesInFlight` equals exact byte sum across all 3 spaces (zero drift, clamp never hides
    underflow), and `cwnd >= MIN_CWND`. -/
structure CongInv (cs : CongState) : Prop where
  avl0 : AVL cs.sp0.sent
  avl1 : AVL cs.sp1.sent
  avl2 : AVL cs.sp2.sent
  keys0 : AllKeys (· < cs.sp0.nextPn) cs.sp0.sent
  keys1 : AllKeys (· < cs.sp1.nextPn) cs.sp1.sent
  keys2 : AllKeys (· < cs.sp2.nextPn) cs.sp2.sent
  bifExact : cs.bytesInFlight = (totalExactBytes cs : Int)
  cwndFloor : MIN_CWND ≤ cs.cwnd

private theorem cwndOnAck_ge {cwnd ssthresh rec : Nat} (p : SentPacket) (h : MIN_CWND ≤ cwnd) :
    MIN_CWND ≤ cwndOnAck cwnd ssthresh rec p := by
  grind [cwndOnAck]

private theorem cwndOnLoss_ge {cwnd rec st : Nat} (h : MIN_CWND ≤ cwnd) :
    MIN_CWND ≤ cwndOnLoss cwnd rec st := by
  grind [MIN_CWND, cwndOnLoss]

private theorem ackEachLoop_spec {t : SentTree} {inFlight : Int} {cwnd ssthresh rec extra nextPn : Nat}
    {ps : List SentPacket}
    (havl : AVL t)
    (hkeys : AllKeys (· < nextPn) t)
    (hnd : NoDupPns ps)
    (hmem : ∀ p ∈ ps, lookup t p.pn = some p)
    (hbif : inFlight = ((exactBytes t + extra : Nat) : Int))
    (hcw : MIN_CWND ≤ cwnd) :
    let (t', inFlight', cwnd') := ackEachLoop t inFlight cwnd ssthresh rec ps
    AVL t' ∧
    AllKeys (· < nextPn) t' ∧
    inFlight' = ((exactBytes t' + extra : Nat) : Int) ∧
    MIN_CWND ≤ cwnd' := by
  induction ps generalizing t inFlight cwnd with
  | nil => exact ⟨havl, hkeys, hbif, hcw⟩
  | cons p rest ih =>
    have hfind : lookup t p.pn = some p := hmem p List.mem_cons_self
    have hdel_bytes := delete_exactBytes_present hfind
    have havl' := delete_avl p.pn havl
    have hkeys' := delete_allKeys p.pn hkeys
    have hbif' : max 0 (inFlight - (p.sentBytes : Int)) = ((exactBytes (delete t p.pn) + extra : Nat) : Int) := by
      omega
    have hcw' : MIN_CWND ≤ cwndOnAck cwnd ssthresh rec p := cwndOnAck_ge p hcw
    have hmem' : ∀ q ∈ rest, lookup (delete t p.pn) q.pn = some q := by
      intro q hq
      rw [lookup_delete p.pn q.pn havl.1]
      have hne : q.pn ≠ p.pn := hnd.1 q hq
      simp [hne, hmem q (List.mem_cons_of_mem p hq)]
    exact ih havl' hkeys' hnd.2 hmem' hbif' hcw'

private theorem declareLostLoop_spec {t : SentTree} {inFlight : Int} {latest extra nextPn : Nat}
    {ps : List SentPacket}
    (havl : AVL t)
    (hkeys : AllKeys (· < nextPn) t)
    (hnd : NoDupPns ps)
    (hmem : ∀ p ∈ ps, lookup t p.pn = some p)
    (hbif : inFlight = ((exactBytes t + extra : Nat) : Int)) :
    let (t', inFlight', _) := declareLostLoop t inFlight latest ps
    AVL t' ∧
    AllKeys (· < nextPn) t' ∧
    inFlight' = ((exactBytes t' + extra : Nat) : Int) := by
  induction ps generalizing t inFlight latest with
  | nil => exact ⟨havl, hkeys, hbif⟩
  | cons p rest ih =>
    have hfind : lookup t p.pn = some p := hmem p List.mem_cons_self
    have hdel_bytes := delete_exactBytes_present hfind
    have havl' := delete_avl p.pn havl
    have hkeys' := delete_allKeys p.pn hkeys
    have hbif' : max 0 (inFlight - (p.sentBytes : Int)) = ((exactBytes (delete t p.pn) + extra : Nat) : Int) := by
      omega
    have hmem' : ∀ q ∈ rest, lookup (delete t p.pn) q.pn = some q := by
      intro q hq
      rw [lookup_delete p.pn q.pn havl.1]
      have hne : q.pn ≠ p.pn := hnd.1 q hq
      simp [hne, hmem q (List.mem_cons_of_mem p hq)]
    exact ih havl' hkeys' hnd.2 hmem' hbif'

/-- Helper: exact in-flight bytes of the two spaces other than `i`. -/
private def otherBytes (cs : CongState) : SpaceIdx -> Nat
  | .initial => exactBytes cs.sp1.sent + exactBytes cs.sp2.sent
  | .handshake => exactBytes cs.sp0.sent + exactBytes cs.sp2.sent
  | .app => exactBytes cs.sp0.sent + exactBytes cs.sp1.sent

/-- Helper: `CongInv` viewed through space `i`. -/
private theorem congInv_get {cs : CongState} (hi : CongInv cs) (i : SpaceIdx) :
    AVL (cs.getSpace i).sent /\ AllKeys (fun x => x < (cs.getSpace i).nextPn) (cs.getSpace i).sent /\
    cs.bytesInFlight = ((exactBytes (cs.getSpace i).sent + otherBytes cs i : Nat) : Int) := by
  have h := hi.bifExact; unfold totalExactBytes at h; cases i
  . exact .intro hi.avl0 (.intro hi.keys0 (by simp [CongState.getSpace, otherBytes]; omega))
  . exact .intro hi.avl1 (.intro hi.keys1 (by simp [CongState.getSpace, otherBytes]; omega))
  . exact .intro hi.avl2 (.intro hi.keys2 (by simp [CongState.getSpace, otherBytes]; omega))

/-- Helper: a step rewriting only space `i` to `sp` (plus counters) preserves `CongInv` given
    space-local AVL/keys facts and exact byte accounting against the untouched spaces. -/
private theorem congInv_of_space {cs cs' : CongState} (i : SpaceIdx) (sp : SpaceState) (hi : CongInv cs)
    (hsp : forall j, cs'.getSpace j = (cs.setSpace i sp).getSpace j)
    (havl : AVL sp.sent) (hk : AllKeys (fun x => x < sp.nextPn) sp.sent)
    (hbif : cs'.bytesInFlight = ((exactBytes sp.sent + otherBytes cs i : Nat) : Int))
    (hcw : MIN_CWND <= cs'.cwnd) : CongInv cs' := by
  have h0 := hsp .initial; have h1 := hsp .handshake; have h2 := hsp .app
  cases i <;> simp only [CongState.getSpace, CongState.setSpace, otherBytes] at h0 h1 h2 hbif
  . exact CongInv.mk (by rw [h0]; exact havl) (by rw [h1]; exact hi.avl1) (by rw [h2]; exact hi.avl2)
      (by rw [h0]; exact hk) (by rw [h1]; exact hi.keys1) (by rw [h2]; exact hi.keys2)
      (by simp [totalExactBytes, h0, h1, h2, hbif]; omega) hcw
  . exact CongInv.mk (by rw [h0]; exact hi.avl0) (by rw [h1]; exact havl) (by rw [h2]; exact hi.avl2)
      (by rw [h0]; exact hi.keys0) (by rw [h1]; exact hk) (by rw [h2]; exact hi.keys2)
      (by simp [totalExactBytes, h0, h1, h2, hbif]; omega) hcw
  . exact CongInv.mk (by rw [h0]; exact hi.avl0) (by rw [h1]; exact hi.avl1) (by rw [h2]; exact havl)
      (by rw [h0]; exact hi.keys0) (by rw [h1]; exact hi.keys1) (by rw [h2]; exact hk)
      (by simp [totalExactBytes, h0, h1, h2, hbif]; omega) hcw

private theorem probeSpaceStep_inv {cs : CongState} (i : SpaceIdx) (hi : CongInv cs) :
    CongInv (probeSpaceStep cs i) := by
  have hg := congInv_get hi i; unfold probeSpaceStep; dsimp only; split
  . exact hi
  rename_i l p r h sz tm hsp; have havl := hg.1; have hkeys := hg.2.1; rw [hsp] at havl hkeys
  have hdm := deleteMin_spec p havl.2.1.2.2.2.1 havl.2.1.2.2.2.2 havl.2.2.2.2.1 havl.2.2.2.2.2
    havl.2.2.1 havl.2.2.2.1
  have hdb := deleteMin_bst havl.1.1 havl.1.2.1 havl.1.2.2.1 havl.1.2.2.2
  have hdk := deleteMin_allKeys hkeys.1 hkeys.2.1 hkeys.2.2; have hby := deleteMin_exactBytes l p r
  have hb := hg.2.2; rw [hsp] at hb; simp only [exactBytes] at hb
  refine congInv_of_space i _ hi (fun j => by cases j <;> rfl) (.intro hdb.1 (.intro hdm.1 hdm.2.1)) hdk.2
    ?_ (by cases i <;> exact hi.cwndFloor) <;> grind

/-- Inductive invariant preservation across all 3-space QUIC send, ACK, unsent-ACK rejection,
    loss detection, PTO probe, and space-discard steps. -/
theorem cong_reachable_inv {cs : CongState} (hr : CongReachable cs) : CongInv cs := by
  induction hr with
  | init cs h =>
    rcases h with ⟨hcw, hbif, _, h0, h1, h2⟩
    refine ⟨by rw [h0]; exact ⟨trivial, trivial, trivial⟩,
            by rw [h1]; exact ⟨trivial, trivial, trivial⟩,
            by rw [h2]; exact ⟨trivial, trivial, trivial⟩,
            by rw [h0]; trivial,
            by rw [h1]; trivial,
            by rw [h2]; trivial,
            by unfold totalExactBytes; rw [h0, h1, h2]; simpa [exactBytes] using hbif,
            hcw⟩
  | step cs cs' _ hs ih =>
    have hcw : forall i (sp : SpaceState), MIN_CWND <= (cs.setSpace i sp).cwnd := fun i _ => by
      cases i <;> exact ih.cwndFloor
    cases hs with
    | sendPacket i sz tm hopen hgate hsz =>
      have hg := congInv_get ih i
      have hadd := insert_exactBytes_fresh (p := SentPacket.mk (cs.getSpace i).nextPn sz tm true)
        (lookup_none_of_allKeys_lt hg.2.1 (Nat.le_refl _))
      refine congInv_of_space i { cs.getSpace i with
        sent := insert (cs.getSpace i).sent (.mk (cs.getSpace i).nextPn sz tm true)
        nextPn := (cs.getSpace i).nextPn + 1 } ih (fun j => by cases j <;> rfl) (insert_avl _ hg.1)
        (insert_allKeys (by simp) (allKeys_imp (fun _ hk => Nat.lt_succ_of_lt hk) hg.2.1)) ?_ (hcw _ _)
      simp only [sendPacketStep] at hadd |- <;> grind
    | ackUnsentPn i largest lo rest hopen hunsent =>
      exact ⟨ih.avl0, ih.avl1, ih.avl2, ih.keys0, ih.keys1, ih.keys2, ih.bifExact, ih.cwndFloor⟩
    | ackSpace i largest lo rest hopen hsent =>
      have hg := congInv_get ih i; have hx := ackedPackets_exact ((largest, lo) :: rest) hg.1.1
      have hspec := ackEachLoop_spec (ssthresh := cs.ssthresh) (rec := cs.recoveryTime) hg.1 hg.2.1 hx.2
        (fun p hp => ((hx.1 p).mp hp).1) hg.2.2 ih.cwndFloor
      unfold ackSpaceStep; dsimp only; revert hspec
      cases ackEachLoop (cs.getSpace i).sent cs.bytesInFlight cs.cwnd cs.ssthresh cs.recoveryTime
        (ackedPackets (cs.getSpace i).sent ((largest, lo) :: rest)) with
      | mk t' r' =>
        intro hspec
        exact congInv_of_space i _ ih (fun j => by cases j <;> rfl) hspec.1 hspec.2.1 hspec.2.2.1 hspec.2.2.2
    | declareLoss i cutoff now hopen hla =>
      have hg := congInv_get ih i
      have hx := lostPackets_exact (cs.getSpace i).largestAcked.toNat cutoff hg.1.1
      have hspec := declareLostLoop_spec (latest := 0) hg.1 hg.2.1 hx.2 (fun p hp => ((hx.1 p).mp hp).1) hg.2.2
      unfold declareLossStep; dsimp only; revert hspec
      cases declareLostLoop (cs.getSpace i).sent cs.bytesInFlight 0
        (lostPackets (cs.getSpace i).sent (cs.getSpace i).largestAcked.toNat cutoff) with
      | mk t' r' =>
        intro hspec
        refine congInv_of_space i _ ih (fun j => by cases j <;> rfl) hspec.1 hspec.2.1 hspec.2.2 ?_
        split
        . exact ih.cwndFloor
        . exact cwndOnLoss_ge ih.cwndFloor
    | triggerPto hopen =>
      have h3 := probeSpaceStep_inv .app (probeSpaceStep_inv .handshake (probeSpaceStep_inv .initial ih))
      exact ⟨h3.avl0, h3.avl1, h3.avl2, h3.keys0, h3.keys1, h3.keys2, h3.bifExact, h3.cwndFloor⟩
    | discardSpace i hopen =>
      have hg := congInv_get ih i
      refine congInv_of_space i { cs.getSpace i with sent := .tip } ih (fun j => by cases j <;> rfl)
        (.intro trivial (.intro trivial trivial)) trivial ?_ (hcw _ _)
      simp [discardSpaceStep, exactBytes] <;> grind

/-- `cwnd >= MIN_CWND (2400)` holds in every reachable 3-space QUIC connection state. -/
theorem cwnd_ge_min_cwnd {cs : CongState} (hr : CongReachable cs) :
    MIN_CWND ≤ cs.cwnd :=
  (cong_reachable_inv hr).cwndFloor

/-- Exact zero-drift bytes-in-flight conservation across all 3 packet-number spaces:
    the separate clamped `bytesInFlight` counter always equals the exact sum of in-flight
    packet bytes across `sp0`, `sp1`, and `sp2`. -/
theorem bif_exact_conservation {cs : CongState} (hr : CongReachable cs) :
    cs.bytesInFlight = (totalExactBytes cs : Int) :=
  (cong_reachable_inv hr).bifExact

/-- Real send-gate congestion bound (`lib/acr_quic.aln:2044, 2084`): when no PTO probes are
    owed (`probes = 0`), a gated send (`bytesInFlight + 1200 <= cwnd`) of any packet up to
    `MAX_PKT = 1300` keeps `bytesInFlight' <= cwnd + 100`. (PTO probes bypass `cwnd`.) -/
theorem send_nonprobe_cwnd_bound {cs : CongState} {sz : Nat}
    (hnoProbe : cs.probes = 0) (hgate : canSendReal cs) (hsz : sz ≤ MAX_PKT) :
    cs.bytesInFlight + (sz : Int) ≤ (cs.cwnd : Int) + 100 := by
  simp_all [MAX_DATAGRAM, MAX_PKT, canSendReal] <;> omega

/-- An ACK whose largest acknowledged packet number is `>= nextPn` fails the connection with
    QUIC error 10 (`PROTOCOL_ERROR` / "ACK of unsent packet") without mutating `bytesInFlight`
    or any packet-number space (`on-ack-ne`, `lib/acr_quic.aln:1516`). -/
theorem ack_unsent_pn_rejected {cs : CongState} (i : SpaceIdx) (largest lo : Nat)
    (rest : List (Nat × Nat))
    (hr : CongReachable cs) (hopen : cs.failed = false)
    (hunsent : largest ≥ (cs.getSpace i).nextPn) :
    ∃ cs', CongStep cs cs' ∧ CongReachable cs' ∧
      cs'.failed = true ∧ cs'.errCode = 10 ∧
      cs'.bytesInFlight = (totalExactBytes cs : Int) ∧
      cs'.sp0 = cs.sp0 ∧ cs'.sp1 = cs.sp1 ∧ cs'.sp2 = cs.sp2 := by
  have hs : CongStep cs { cs with failed := true, errCode := 10 } :=
    CongStep.ackUnsentPn cs i largest lo rest hopen hunsent
  have hr' := CongReachable.step cs _ hr hs
  exact ⟨_, hs, hr', rfl, rfl, (cong_reachable_inv hr).bifExact, rfl, rfl, rfl⟩

/-- Non-vacuity witness for `CongReachable`: constructs a concrete reachable trace across
    multiple spaces exercising (1) a 1200-byte send on `initial`, (2) a 1250-byte send on
    `initial` reaching `bytesInFlight = 2450 = cwnd + 50` (proving the `+100` bound is tight),
    (3) a PTO probe bypassing `cwnd`, (4) selective ACK + duplicate ACK, (5) `discardSpace`,
    and (6) error-10 rejection of an unsent-PN ACK. -/
theorem cong_reachable_witness :
    ∃ cs_overshoot cs_final,
      CongReachable cs_overshoot ∧
      cs_overshoot.bytesInFlight = (cs_overshoot.cwnd : Int) + 50 ∧
      CongReachable cs_final ∧
      cs_final.failed = true ∧ cs_final.errCode = 10 ∧
      cs_final.bytesInFlight = (totalExactBytes cs_final : Int) := by
  let p0 : SentPacket := { pn := 0, sentBytes := 1200, sentTime := 10, ackEliciting := true }
  let p1 : SentPacket := { pn := 1, sentBytes := 1250, sentTime := 20, ackEliciting := true }
  let p2 : SentPacket := { pn := 0, sentBytes := 1200, sentTime := 30, ackEliciting := true }
  let s0 : CongState := {
    sp0 := { sent := .tip, nextPn := 0, largestAcked := -1 }
    sp1 := { sent := .tip, nextPn := 0, largestAcked := -1 }
    sp2 := { sent := .tip, nextPn := 0, largestAcked := -1 }
    cwnd := 2400, ssthresh := 10000, bytesInFlight := 0, recoveryTime := 0, probes := 0
    failed := false, errCode := 0 }
  let s1 : CongState := { s0 with
    sp0 := { sent := mkNode .tip p0 .tip, nextPn := 1, largestAcked := -1 }
    bytesInFlight := 1200 }
  let s2 : CongState := { s1 with
    sp0 := { sent := mkNode .tip p0 (mkNode .tip p1 .tip), nextPn := 2, largestAcked := -1 }
    bytesInFlight := 2450 }
  let s3 : CongState := { s2 with
    sp0 := { sent := mkNode .tip p1 .tip, nextPn := 2, largestAcked := -1 }
    bytesInFlight := 1250, probes := 2 }
  let s4 : CongState := { s3 with
    sp1 := { sent := mkNode .tip p2 .tip, nextPn := 1, largestAcked := -1 }
    bytesInFlight := 2450, probes := 1 }
  let s5 : CongState := { s4 with
    sp0 := { sent := .tip, nextPn := 2, largestAcked := 1 }
    bytesInFlight := 1200, cwnd := 3650 }
  let s8 : CongState := { s5 with failed := true, errCode := 10 }
  have hr0 : CongReachable s0 := CongReachable.init s0 ⟨by decide, rfl, rfl, rfl, rfl, rfl⟩
  have h1 : sendPacketStep s0 .initial 1200 10 = s1 := rfl
  have hr1 : CongReachable s1 := h1 ▸ CongReachable.step s0 _ hr0
    (CongStep.sendPacket s0 .initial 1200 10 rfl (Or.inr (by decide)) (by decide))
  have h2 : sendPacketStep s1 .initial 1250 20 = s2 := rfl
  have hr2 : CongReachable s2 := h2 ▸ CongReachable.step s1 _ hr1
    (CongStep.sendPacket s1 .initial 1250 20 rfl (Or.inr (by decide)) (by decide))
  have h3 : triggerPtoStep s2 = s3 := rfl
  have hr3 : CongReachable s3 := h3 ▸ CongReachable.step s2 _ hr2 (CongStep.triggerPto s2 rfl)
  have h4 : sendPacketStep s3 .handshake 1200 30 = s4 := rfl
  have hr4 : CongReachable s4 := h4 ▸ CongReachable.step s3 _ hr3
    (CongStep.sendPacket s3 .handshake 1200 30 rfl (Or.inl (by decide)) (by decide))
  have h5 : ackSpaceStep s4 .initial 1 1 [] = s5 := rfl
  have hr5 : CongReachable s5 := h5 ▸ CongReachable.step s4 _ hr4
    (CongStep.ackSpace s4 .initial 1 1 [] rfl (by decide))
  have h6 : ackSpaceStep s5 .initial 1 1 [] = s5 := rfl
  have hr6 : CongReachable s5 := h6 ▸ CongReachable.step s5 _ hr5
    (CongStep.ackSpace s5 .initial 1 1 [] rfl (by decide))
  have h7 : discardSpaceStep s5 .initial = s5 := rfl
  have hr7 : CongReachable s5 := h7 ▸ CongReachable.step s5 _ hr6
    (CongStep.discardSpace s5 .initial rfl)
  have hr8 : CongReachable s8 := CongReachable.step s5 s8 hr7
    (CongStep.ackUnsentPn s5 .handshake 5 5 [] rfl (by decide))
  exact ⟨s2, s8, hr2, by decide, hr8, rfl, rfl, (cong_reachable_inv hr8).bifExact⟩

end QuicSentTree

/-! =========================================================================
    PART 2: HTTP/2 RFC 9113 Flow Control, Server Stream Lifecycle & HPACK
    ========================================================================= -/
namespace H2Safety

/-! ### 2A. RFC 9113 Flow-Control Window Safety (`lib/acr_h2.aln:1678-1840`) -/
namespace FlowControl

/-- RFC 9113 §6.9.1 maximum flow-control window (`2^31 - 1 = 2147483647`). -/
def MAX_WINDOW : Nat := 2147483647

/-- RFC 9113 §7 `FLOW_CONTROL_ERROR` code (`0x3`). -/
def FLOW_CONTROL_ERROR : Nat := 3

/-- Pointwise map update helper. -/
def upd {α β : Type} [DecidableEq α] (f : α → β) (k : α) (v : β) : α → β :=
  fun x => if x = k then v else f x

/-- Connection and per-stream flow-control state mirroring `H2WState` (`lib/acr_h2.aln:1678-1826`)
    with ghost accounting of total bytes sent and total window credit granted. -/
structure FCState where
  connSendWin : Nat
  connRecvWin : Nat
  initSendWin : Nat
  streamSendWin : Nat → Option Int
  streamRecvWin : Nat → Option Nat
  connTotalSent : Nat
  connTotalWinGranted : Nat
  streamTotalSent : Nat → Nat
  streamTotalWinGranted : Nat → Int
  closed : Bool
  goawayCode : Option Nat

/-- Apply a `SETTINGS_INITIAL_WINDOW_SIZE` delta to all open stream send windows
    (`adjust-stream-wins`, `lib/acr_h2.aln:1678`). -/
def adjustAllStreamWins (sw : Nat → Option Int) (delta : Int) : Nat → Option Int :=
  fun sid => match sw sid with
    | none => none
    | some w => some (w + delta)

/-- Predicate stating that some open stream send window exceeds `MAX_WINDOW = 2^31 - 1`
    (`stream-wins-overflow-p`, `lib/acr_h2.aln:1686`). -/
def StreamWinsOverflow (sw : Nat → Option Int) : Prop :=
  ∃ sid w, sw sid = some w ∧ w > (MAX_WINDOW : Int)

/-- Initial HTTP/2 connection flow-control state (RFC 9113 default 65535 windows). -/
def FCInit (s : FCState) : Prop :=
  s.connSendWin ≤ MAX_WINDOW ∧
  s.connRecvWin ≤ MAX_WINDOW ∧
  s.initSendWin ≤ MAX_WINDOW ∧
  (∀ sid, s.streamSendWin sid = none) ∧
  (∀ sid, s.streamRecvWin sid = none) ∧
  s.connTotalSent = 0 ∧
  s.connTotalWinGranted = s.connSendWin ∧
  s.closed = false ∧
  s.goawayCode = none

/-- Flow-control transition system modeling stream open, stream close (`writer-drop-stream`),
    DATA send (`drain-pending-pass`), connection/stream `WINDOW_UPDATE` (including overflow
    handling in `writer-window-update`), and check-then-GOAWAY `SETTINGS_INITIAL_WINDOW_SIZE`
    (`writer-peer-settings`, `lib/acr_h2.aln:1816-1826`). -/
inductive FCStep : FCState → FCState → Prop where
  | openStream (s : FCState) (sid : Nat)
      (hopen : s.closed = false)
      (hnone : s.streamSendWin sid = none) :
      FCStep s { s with
        streamSendWin := upd s.streamSendWin sid (some (s.initSendWin : Int))
        streamRecvWin := upd s.streamRecvWin sid (some 65535)
        streamTotalSent := upd s.streamTotalSent sid 0
        streamTotalWinGranted := upd s.streamTotalWinGranted sid (s.initSendWin : Int) }
  | closeStream (s : FCState) (sid : Nat)
      (hopen : s.closed = false) :
      FCStep s { s with
        streamSendWin := upd s.streamSendWin sid none
        streamRecvWin := upd s.streamRecvWin sid none }
  | sendData (s : FCState) (sid len : Nat) (sw : Int) (fin : Bool)
      (hopen : s.closed = false)
      (hstreamOpen : s.streamSendWin sid = some sw)
      (hconn : len ≤ s.connSendWin)
      (hstream : (len : Int) ≤ sw) :
      FCStep s { s with
        connSendWin := s.connSendWin - len
        streamSendWin := upd s.streamSendWin sid (if fin then none else some (sw - (len : Int)))
        connTotalSent := s.connTotalSent + len
        streamTotalSent := upd s.streamTotalSent sid (s.streamTotalSent sid + len) }
  | connWindowUpdateOk (s : FCState) (inc : Nat)
      (hopen : s.closed = false)
      (hpos : inc > 0)
      (hnoOvf : s.connSendWin + inc ≤ MAX_WINDOW) :
      FCStep s { s with
        connSendWin := s.connSendWin + inc
        connTotalWinGranted := s.connTotalWinGranted + inc }
  | connWindowUpdateOverflow (s : FCState) (inc : Nat)
      (hopen : s.closed = false)
      (hpos : inc > 0)
      (hovf : s.connSendWin + inc > MAX_WINDOW) :
      FCStep s { s with
        streamSendWin := fun _ => none
        streamRecvWin := fun _ => none
        closed := true
        goawayCode := some FLOW_CONTROL_ERROR }
  | streamWindowUpdateOk (s : FCState) (sid inc : Nat) (sw : Int)
      (hopen : s.closed = false)
      (hstreamOpen : s.streamSendWin sid = some sw)
      (hpos : inc > 0)
      (hnoOvf : sw + (inc : Int) ≤ (MAX_WINDOW : Int)) :
      FCStep s { s with
        streamSendWin := upd s.streamSendWin sid (some (sw + (inc : Int)))
        streamTotalWinGranted := upd s.streamTotalWinGranted sid (s.streamTotalWinGranted sid + (inc : Int)) }
  | streamWindowUpdateOverflow (s : FCState) (sid inc : Nat) (sw : Int)
      (hopen : s.closed = false)
      (hstreamOpen : s.streamSendWin sid = some sw)
      (hpos : inc > 0)
      (hovf : sw + (inc : Int) > (MAX_WINDOW : Int)) :
      FCStep s { s with
        streamSendWin := upd s.streamSendWin sid none
        streamRecvWin := upd s.streamRecvWin sid none }
  | writerPeerSettingsOk (s : FCState) (newInit : Nat)
      (hopen : s.closed = false)
      (hbound : newInit ≤ MAX_WINDOW)
      (hnoOvf : ¬StreamWinsOverflow (adjustAllStreamWins s.streamSendWin ((newInit : Int) - (s.initSendWin : Int)))) :
      FCStep s { s with
        initSendWin := newInit
        streamSendWin := adjustAllStreamWins s.streamSendWin ((newInit : Int) - (s.initSendWin : Int))
        streamTotalWinGranted := fun sid => s.streamTotalWinGranted sid + ((newInit : Int) - (s.initSendWin : Int)) }
  | writerPeerSettingsOverflow (s : FCState) (newInit : Nat)
      (hopen : s.closed = false)
      (hbound : newInit ≤ MAX_WINDOW)
      (hovf : StreamWinsOverflow (adjustAllStreamWins s.streamSendWin ((newInit : Int) - (s.initSendWin : Int)))) :
      FCStep s { s with
        streamSendWin := fun _ => none
        streamRecvWin := fun _ => none
        closed := true
        goawayCode := some FLOW_CONTROL_ERROR }
  | recvData (s : FCState) (sid len rw : Nat)
      (hopen : s.closed = false)
      (hstreamOpen : s.streamRecvWin sid = some rw)
      (hconn : len ≤ s.connRecvWin)
      (hstream : len ≤ rw) :
      FCStep s { s with
        connRecvWin := s.connRecvWin - len
        streamRecvWin := upd s.streamRecvWin sid (some (rw - len)) }
  | connRecvWindowUpdate (s : FCState) (inc : Nat)
      (hopen : s.closed = false)
      (hpos : inc > 0)
      (hnoOvf : s.connRecvWin + inc ≤ MAX_WINDOW) :
      FCStep s { s with connRecvWin := s.connRecvWin + inc }

inductive FCReachable : FCState → Prop where
  | init (s : FCState) (h : FCInit s) : FCReachable s
  | step (s s' : FCState) (hr : FCReachable s) (hs : FCStep s s') : FCReachable s'

/-- Inductive flow-control safety and conservation invariant. -/
structure FCInv (s : FCState) : Prop where
  connBounded : s.connSendWin ≤ MAX_WINDOW
  connRecvBounded : s.connRecvWin ≤ MAX_WINDOW
  initBounded : s.initSendWin ≤ MAX_WINDOW
  streamBounded : ∀ sid sw, s.streamSendWin sid = some sw → sw ≤ (MAX_WINDOW : Int)
  streamRecvBounded : ∀ sid rw, s.streamRecvWin sid = some rw → rw ≤ MAX_WINDOW
  connConserved : s.connTotalSent + s.connSendWin = s.connTotalWinGranted
  streamConserved : ∀ sid sw, s.streamSendWin sid = some sw →
      (s.streamTotalSent sid : Int) + sw = s.streamTotalWinGranted sid
  closedDropsStreams : s.closed = true → ∀ sid, s.streamSendWin sid = none

/-- Inductive proof of flow-control bounds, fail-closed overflow handling, and exact credit
    conservation across all transitions. -/
theorem fc_reachable_inv {s : FCState} (hr : FCReachable s) : FCInv s := by
  induction hr with
  | init s h =>
    rcases h with ⟨hcw, hcrw, hiw, hsw, hsrw, hts, htg, hcl, _⟩
    refine ⟨hcw, hcrw, hiw, ?_, ?_, ?_, ?_, ?_⟩
    all_goals grind
  | step s s' _ hs ih =>
    have h1 := ih.connBounded; have h2 := ih.connRecvBounded; have h3 := ih.initBounded
    have h4 := ih.streamBounded; have h5 := ih.streamRecvBounded; have h6 := ih.connConserved
    have h7 := ih.streamConserved; have h8 := ih.closedDropsStreams
    cases hs <;> constructor <;> grind [upd, adjustAllStreamWins, StreamWinsOverflow, MAX_WINDOW]

/-- `DATA` frame send preserves non-negative connection and stream windows and exact conservation. -/
theorem sendData_nonneg_and_conserves {s : FCState} {sid len : Nat} {sw : Int}
    (hr : FCReachable s) (hopen : s.streamSendWin sid = some sw)
    (hconn : len ≤ s.connSendWin) (hstream : (len : Int) ≤ sw) :
    (0 : Int) ≤ sw - (len : Int) ∧
    (s.connTotalSent + len) + (s.connSendWin - len) = s.connTotalWinGranted ∧
    ((s.streamTotalSent sid + len : Nat) : Int) + (sw - (len : Int)) = s.streamTotalWinGranted sid := by
  have hi := fc_reachable_inv hr; have hc := hi.connConserved
  have hs := hi.streamConserved sid sw hopen; omega

/-- Step-level soundness of `writer-peer-settings` (`lib/acr_h2.aln:1816-1826`): applying
    `SETTINGS_INITIAL_WINDOW_SIZE = newInit <= MAX_WINDOW` to any reachable open connection
    takes a valid `FCStep` that EITHER fails closed with `GOAWAY(FLOW_CONTROL_ERROR)` and drops
    all open streams when any adjusted stream window exceeds `2^31 - 1`, OR succeeds keeping
    all open streams `<= MAX_WINDOW` while preserving exact per-stream window differences and
    credit conservation. -/
theorem settings_initial_window_step_sound {s : FCState} (newInit : Nat)
    (hr : FCReachable s) (hopen : s.closed = false) (hbound : newInit ≤ MAX_WINDOW) :
    ∃ s', FCStep s s' ∧ FCReachable s' ∧
      ((StreamWinsOverflow (adjustAllStreamWins s.streamSendWin ((newInit : Int) - (s.initSendWin : Int))) ∧
        s'.closed = true ∧ s'.goawayCode = some FLOW_CONTROL_ERROR ∧
        ∀ sid, s'.streamSendWin sid = none) ∨
       (¬StreamWinsOverflow (adjustAllStreamWins s.streamSendWin ((newInit : Int) - (s.initSendWin : Int))) ∧
        s'.closed = false ∧
        (∀ sid w, s'.streamSendWin sid = some w → w ≤ (MAX_WINDOW : Int)) ∧
        (∀ sid1 sid2 w1 w2, s.streamSendWin sid1 = some w1 → s.streamSendWin sid2 = some w2 →
          ∃ w1' w2', s'.streamSendWin sid1 = some w1' ∧ s'.streamSendWin sid2 = some w2' ∧
            w1' - w2' = w1 - w2))) := by
  by_cases hovf : StreamWinsOverflow (adjustAllStreamWins s.streamSendWin ((newInit : Int) - (s.initSendWin : Int)))
  · have hs := FCStep.writerPeerSettingsOverflow s newInit hopen hbound hovf
    have hr' := FCReachable.step s _ hr hs
    exact ⟨_, hs, hr', Or.inl ⟨hovf, rfl, rfl, fun _ => rfl⟩⟩
  · have hs := FCStep.writerPeerSettingsOk s newInit hopen hbound hovf
    have hr' := FCReachable.step s _ hr hs; have hi' := fc_reachable_inv hr'
    refine ⟨_, hs, hr', Or.inr ⟨hovf, hopen, hi'.streamBounded, ?_⟩⟩
    intro sid1 sid2 w1 w2 h1 h2
    exact ⟨w1 + ((newInit : Int) - (s.initSendWin : Int)),
           w2 + ((newInit : Int) - (s.initSendWin : Int)),
           by simp [adjustAllStreamWins, h1],
           by simp [adjustAllStreamWins, h2],
           by omega⟩

/-- Connection `WINDOW_UPDATE` overflow (`connSendWin + inc > MAX_WINDOW`) fails closed with
    `GOAWAY(FLOW_CONTROL_ERROR)` and drops all open stream send windows
    (`writer-window-update`, `lib/acr_h2.aln:1798-1801`). -/
theorem connWindowUpdate_overflow_fails_closed {s : FCState} (inc : Nat)
    (hr : FCReachable s) (hopen : s.closed = false)
    (hpos : inc > 0) (hovf : s.connSendWin + inc > MAX_WINDOW) :
    ∃ s', FCStep s s' ∧ FCReachable s' ∧
      s'.closed = true ∧ s'.goawayCode = some FLOW_CONTROL_ERROR ∧
      ∀ sid, s'.streamSendWin sid = none := by
  have hs := FCStep.connWindowUpdateOverflow s inc hopen hpos hovf
  exact ⟨_, hs, FCReachable.step s _ hr hs, rfl, rfl, fun _ => rfl⟩

/-- Non-vacuity witness for `FCReachable`: opens streams 1 and 3, sends DATA on stream 1,
    shrinks `SETTINGS_INITIAL_WINDOW_SIZE` to produce a negative stream window (RFC 9113 §6.9.2),
    closes stream 1, boosts stream 3 near `MAX_WINDOW`, and triggers `SETTINGS` overflow closing
    with `GOAWAY(FLOW_CONTROL_ERROR)`. -/
theorem fc_reachable_witness :
    ∃ s_neg s_goaway,
      FCReachable s_neg ∧
      s_neg.streamSendWin 1 = some (-1000 : Int) ∧
      FCReachable s_goaway ∧
      s_goaway.closed = true ∧ s_goaway.goawayCode = some FLOW_CONTROL_ERROR := by
  let s0 : FCState := {
    connSendWin := 65535, connRecvWin := 65535, initSendWin := 65535
    streamSendWin := fun _ => none, streamRecvWin := fun _ => none
    connTotalSent := 0, connTotalWinGranted := 65535
    streamTotalSent := fun _ => 0, streamTotalWinGranted := fun _ => 0
    closed := false, goawayCode := none }
  let s1 : FCState := { s0 with
    streamSendWin := upd s0.streamSendWin 1 (some (65535 : Int))
    streamRecvWin := upd s0.streamRecvWin 1 (some 65535)
    streamTotalSent := upd s0.streamTotalSent 1 0
    streamTotalWinGranted := upd s0.streamTotalWinGranted 1 (65535 : Int) }
  let s2 : FCState := { s1 with
    streamSendWin := upd s1.streamSendWin 3 (some (65535 : Int))
    streamRecvWin := upd s1.streamRecvWin 3 (some 65535)
    streamTotalSent := upd s1.streamTotalSent 3 0
    streamTotalWinGranted := upd s1.streamTotalWinGranted 3 (65535 : Int) }
  let s3 : FCState := { s2 with
    connSendWin := s2.connSendWin - 1000
    streamSendWin := upd s2.streamSendWin 1 (some ((65535 : Int) - (1000 : Int)))
    connTotalSent := s2.connTotalSent + 1000
    streamTotalSent := upd s2.streamTotalSent 1 (s2.streamTotalSent 1 + 1000) }
  let s4 : FCState := { s3 with
    initSendWin := 0
    streamSendWin := adjustAllStreamWins s3.streamSendWin ((0 : Int) - (65535 : Int))
    streamTotalWinGranted := fun sid => s3.streamTotalWinGranted sid + ((0 : Int) - (65535 : Int)) }
  let s5 : FCState := { s4 with
    streamSendWin := upd s4.streamSendWin 1 none
    streamRecvWin := upd s4.streamRecvWin 1 none }
  let s6 : FCState := { s5 with
    streamSendWin := upd s5.streamSendWin 3 (some ((0 : Int) + (MAX_WINDOW : Int)))
    streamTotalWinGranted := upd s5.streamTotalWinGranted 3 (s5.streamTotalWinGranted 3 + (MAX_WINDOW : Int)) }
  let s7 : FCState := { s6 with
    streamSendWin := fun _ => none
    streamRecvWin := fun _ => none
    closed := true
    goawayCode := some FLOW_CONTROL_ERROR }
  have hr0 : FCReachable s0 :=
    FCReachable.init s0 ⟨by decide, by decide, by decide, fun _ => rfl, fun _ => rfl, rfl, rfl, rfl, rfl⟩
  have hr1 := FCReachable.step s0 s1 hr0 (FCStep.openStream s0 1 rfl rfl)
  have hr2 := FCReachable.step s1 s2 hr1 (FCStep.openStream s1 3 rfl (by simp [s1, s0, upd]))
  have hr3 := FCReachable.step s2 s3 hr2
    (FCStep.sendData s2 1 1000 65535 false rfl (by simp [s2, s1, upd]) (by decide) (by decide))
  have hnoOvf : ¬StreamWinsOverflow (adjustAllStreamWins s3.streamSendWin ((0 : Int) - (65535 : Int))) := by
    rintro ⟨sid, w, hw, hgt⟩
    dsimp only [s3, s2, s1, s0, adjustAllStreamWins, upd] at hw <;> grind
  have hr4 := FCReachable.step s3 s4 hr3 (FCStep.writerPeerSettingsOk s3 0 rfl (by decide) hnoOvf)
  have hneg : s4.streamSendWin 1 = some (-1000 : Int) := by rfl
  have hr5 := FCReachable.step s4 s5 hr4 (FCStep.closeStream s4 1 rfl)
  have hr6 := FCReachable.step s5 s6 hr5
    (FCStep.streamWindowUpdateOk s5 3 MAX_WINDOW (0 : Int) rfl
      (by simp [s5, s4, s3, s2, upd, adjustAllStreamWins]) (by decide) (by decide))
  have hovf : StreamWinsOverflow (adjustAllStreamWins s6.streamSendWin ((1 : Int) - (0 : Int))) :=
    ⟨3, (MAX_WINDOW : Int) + 1, by simp [s6, adjustAllStreamWins, upd], by unfold MAX_WINDOW; omega⟩
  have hr7 := FCReachable.step s6 s7 hr6 (FCStep.writerPeerSettingsOverflow s6 1 rfl (by decide) hovf)
  exact ⟨s4, s7, hr4, hneg, hr7, rfl, rfl⟩

end FlowControl

/-! ### 2B. Server Stream Lifecycle (`H2SrvState` in `lib/acr_h2.aln:1985-2365`) -/
namespace SrvStream

/-- Pointwise map update helper. -/
def upd {α β : Type} [DecidableEq α] (f : α → β) (k : α) (v : β) : α → β :=
  fun x => if x = k then v else f x

/-- List duplicate-freeness predicate (Init-only). -/
def NoDup : List Nat → Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ NoDup xs

/-- Bitmask helpers mirroring `active-set` / `active-clear` (`lib/acr_h2.aln:1980-1991`):
    bit 1 = stream open in writer, bit 2 = handler actor running. -/
def activeSetBit (v bit : Nat) : Nat :=
  if bit = 1 then
    if v % 2 = 1 then v else v + 1
  else
    if v / 2 % 2 = 1 then v else v + 2

def activeClearBit (v bit : Nat) : Nat :=
  if bit = 1 then
    if v % 2 = 1 then v - 1 else v
  else
    if v / 2 % 2 = 1 then v - 2 else v

/-- Faithful abstraction of `H2SrvState` (`lib/acr_h2.aln:1985-2365`):
    `streams` tracks streams currently open for receiving request body/trailers,
    `active` tracks the 2-bit concurrency slot mask (bit 1 = writer, bit 2 = handler),
    `lastSid` tracks the highest client-opened stream ID, and `openedHistory` is the ghost log. -/
structure SrvStreamState where
  streams : Nat → Bool
  active : Nat → Nat
  lastSid : Nat
  closed : Bool
  goawayCode : Option Nat
  openedHistory : List Nat

/-- `srv-idle-p` (`lib/acr_h2.aln:1994`): true when `sid` is even (server push is disabled)
    or exceeds `lastSid`. -/
def srvIdleP (s : SrvStreamState) (sid : Nat) : Bool :=
  (sid % 2 == 0) || (sid > s.lastSid)

/-- Initial server stream state before any client streams are opened. -/
def SrvStreamInit (s : SrvStreamState) : Prop :=
  (∀ sid, s.streams sid = false) ∧
  (∀ sid, s.active sid = 0) ∧
  s.lastSid = 0 ∧
  s.closed = false ∧
  s.goawayCode = none ∧
  s.openedHistory = []

/-- Server connection stream lifecycle transitions directly mirroring `srv-on-frame`,
    `srv-on-headers`, `srv-on-new-stream`, `srv-on-trailers`, `srv-on-data`, `srv-dispatch`,
    `srv-reset-stream`, `srv-apply-writer-ev`, and `H2SrvHandlerDone`
    (`lib/acr_h2.aln:2080-2385`). -/
inductive SrvStreamStep : SrvStreamState → SrvStreamState → Prop where
  | recvHeadersNew (s : SrvStreamState) (sid : Nat) (es : Bool)
      (hopen : s.closed = false)
      (hnotOpen : s.streams sid = false)
      (hodd : sid % 2 = 1)
      (hmono : sid > s.lastSid) :
      SrvStreamStep s { s with
        streams := upd s.streams sid (!es)
        active := upd s.active sid (if es then 3 else 1)
        lastSid := sid
        openedHistory := sid :: s.openedHistory }
  | recvHeadersInvalid (s : SrvStreamState) (sid : Nat)
      (hopen : s.closed = false)
      (hnotOpen : s.streams sid = false)
      (hinv : sid % 2 = 0 ∨ sid ≤ s.lastSid) :
      SrvStreamStep s { s with closed := true, goawayCode := some 1 }
  | recvHeadersTrailers (s : SrvStreamState) (sid : Nat) (es : Bool)
      (hopen : s.closed = false)
      (hisOpen : s.streams sid = true) :
      SrvStreamStep s { s with
        streams := upd s.streams sid false
        active := upd s.active sid
          (if es then activeSetBit (s.active sid) 2 else activeClearBit (s.active sid) 1) }
  | recvDataOpen (s : SrvStreamState) (sid : Nat) (es : Bool)
      (hopen : s.closed = false)
      (hisOpen : s.streams sid = true) :
      SrvStreamStep s { s with
        streams := upd s.streams sid (!es)
        active := if es then upd s.active sid (activeSetBit (s.active sid) 2) else s.active }
  | recvDataClosed (s : SrvStreamState) (sid : Nat)
      (hopen : s.closed = false)
      (hnotIdle : srvIdleP s sid = false)
      (hnotOpen : s.streams sid = false) :
      SrvStreamStep s { s with
        active := upd s.active sid (activeClearBit (s.active sid) 1) }
  | recvDataIdle (s : SrvStreamState) (sid : Nat)
      (hopen : s.closed = false)
      (hidle : srvIdleP s sid = true) :
      SrvStreamStep s { s with closed := true, goawayCode := some 1 }
  | recvRstOpen (s : SrvStreamState) (sid : Nat)
      (hopen : s.closed = false)
      (hnotIdle : srvIdleP s sid = false) :
      SrvStreamStep s { s with
        streams := upd s.streams sid false
        active := upd s.active sid (activeClearBit (s.active sid) 1) }
  | recvRstIdle (s : SrvStreamState) (sid : Nat)
      (hopen : s.closed = false)
      (hidle : srvIdleP s sid = true) :
      SrvStreamStep s { s with closed := true, goawayCode := some 1 }
  | recvWindowUpdateValid (s : SrvStreamState) (sid : Nat)
      (hopen : s.closed = false)
      (hvalid : sid = 0 ∨ srvIdleP s sid = false) :
      SrvStreamStep s s
  | recvWindowUpdateIdle (s : SrvStreamState) (sid : Nat)
      (hopen : s.closed = false)
      (hpos : sid ≠ 0)
      (hidle : srvIdleP s sid = true) :
      SrvStreamStep s { s with closed := true, goawayCode := some 1 }
  | recvPushPromise (s : SrvStreamState)
      (hopen : s.closed = false) :
      SrvStreamStep s { s with closed := true, goawayCode := some 1 }
  | recvPriority (s : SrvStreamState)
      (hopen : s.closed = false) :
      SrvStreamStep s s
  | writerEv (s : SrvStreamState) (sid : Nat) (isReset : Bool)
      (hopen : s.closed = false) :
      SrvStreamStep s { s with
        streams := if isReset then upd s.streams sid false else s.streams
        active := upd s.active sid (activeClearBit (s.active sid) 1) }
  | handlerDone (s : SrvStreamState) (sid : Nat)
      (hopen : s.closed = false) :
      SrvStreamStep s { s with
        active := upd s.active sid (activeClearBit (s.active sid) 2) }

inductive SrvStreamReachable : SrvStreamState → Prop where
  | init (s : SrvStreamState) (h : SrvStreamInit s) : SrvStreamReachable s
  | step (s s' : SrvStreamState) (hr : SrvStreamReachable s) (hs : SrvStreamStep s s') :
      SrvStreamReachable s'

/-- Inductive invariant on `H2SrvState` stream tracking:
    - every open receive stream is in `openedHistory`
    - every active concurrency slot (`active sid != 0`) is in `openedHistory` and bounded by `<= 3`
    - every opened stream ID is strictly odd (`sid % 2 = 1`, no even push IDs) and `<= lastSid`
    - `openedHistory` has no duplicates (strictly monotonic client stream IDs, zero reuse). -/
structure SrvStreamInv (s : SrvStreamState) : Prop where
  openInHistory : ∀ sid, s.streams sid = true → sid ∈ s.openedHistory
  activeInHistory : ∀ sid, s.active sid ≠ 0 → sid ∈ s.openedHistory
  activeBounded : ∀ sid, s.active sid ≤ 3
  historyOddBounded : ∀ sid, sid ∈ s.openedHistory → sid % 2 = 1 ∧ sid ≤ s.lastSid
  noReuse : NoDup s.openedHistory

private theorem activeSetBit_le3 {v bit : Nat} (hv : v ≤ 3) : activeSetBit v bit ≤ 3 := by
  grind [activeSetBit]

private theorem activeClearBit_le3 {v bit : Nat} (hv : v ≤ 3) : activeClearBit v bit ≤ 3 := by
  grind [activeClearBit]

private theorem activeClearBit_zero {bit : Nat} : activeClearBit 0 bit = 0 := by
  unfold activeClearBit; split <;> simp

/-- Inductive proof of monotonic odd client stream IDs, zero stream ID reuse, active-bit
    consistency, and push-disabled safety across all server frame and actor lifecycle steps. -/
theorem srv_stream_reachable_inv {s : SrvStreamState} (hr : SrvStreamReachable s) :
    SrvStreamInv s := by
  induction hr with
  | init s h =>
    rcases h with ⟨hstr, hact, _, _, _, hhist⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro sid hs; simp [hstr sid] at hs
    · intro sid ha; simp [hact sid] at ha
    · intro sid; simp [hact sid]
    · intro sid hm; simp [hhist] at hm
    · simp [hhist, NoDup]
  | step s s' _ hs ih =>
    have h1 := ih.openInHistory; have h2 := ih.activeInHistory; have h3 := ih.activeBounded
    have h4 := ih.historyOddBounded; have h5 := ih.noReuse
    cases hs <;> constructor <;> grind [upd, activeClearBit_le3, activeSetBit_le3, activeClearBit_zero, NoDup]

/-- Once a previously opened stream is dropped from `streams` (after `END_STREAM` dispatch or
    `RST_STREAM`), no subsequent `SrvStreamStep` can ever reopen it for incoming `DATA` or
    trailers. -/
theorem dropped_stream_never_reopens {s s' : SrvStreamState} {sid : Nat}
    (hr : SrvStreamReachable s) (hs : SrvStreamStep s s')
    (hopened : sid ∈ s.openedHistory) (hdropped : s.streams sid = false) :
    s'.streams sid = false := by
  have hi := srv_stream_reachable_inv hr
  have hle : sid ≤ s.lastSid := (hi.historyOddBounded sid hopened).2
  cases hs with
  | recvHeadersNew sid' es hopen hnotOpen hodd hmono => grind [upd]
  | recvHeadersInvalid _ _ _ _ => exact hdropped
  | recvHeadersTrailers sid' es hopen hisOpen => grind [upd]
  | recvDataOpen sid' es hopen hisOpen => grind [upd]
  | recvDataClosed _ _ _ _ => exact hdropped
  | recvDataIdle _ _ _ => exact hdropped
  | recvRstOpen sid' _ _ => grind [upd]
  | recvRstIdle _ _ _ => exact hdropped
  | recvWindowUpdateValid _ _ _ => exact hdropped
  | recvWindowUpdateIdle _ _ _ _ => exact hdropped
  | recvPushPromise _ => exact hdropped
  | recvPriority _ => exact hdropped
  | writerEv sid' isReset _ =>
    cases isReset with
    | false => exact hdropped
    | true => grind [upd]
  | handlerDone _ _ => exact hdropped

/-- Any even stream ID or future ID (`> lastSid`) is classified idle by `srvIdleP`, is neither
    open in `streams` nor active in `active`, and causes `HEADERS`/`DATA`/`RST_STREAM` to fail
    closed with `GOAWAY(PROTOCOL_ERROR)`. -/
theorem srv_idle_rejects_even_and_future {s : SrvStreamState} {sid : Nat}
    (hr : SrvStreamReachable s) (hinv : sid % 2 = 0 ∨ sid > s.lastSid) :
    srvIdleP s sid = true ∧ s.streams sid = false ∧ s.active sid = 0 := by
  have hi := srv_stream_reachable_inv hr
  have hidle : srvIdleP s sid = true := by grind [srvIdleP]
  have hnotmem : sid ∉ s.openedHistory := by
    intro hm
    obtain ⟨hodd, hle⟩ := hi.historyOddBounded sid hm
    rcases hinv with hev | hgt <;> omega
  have hstr : s.streams sid = false := by
    cases h : s.streams sid with
    | false => rfl
    | true => exact absurd (hi.openInHistory sid h) hnotmem
  have hact : s.active sid = 0 := by
    by_cases h : s.active sid = 0
    · exact h
    · exact absurd (hi.activeInHistory sid h) hnotmem
  exact ⟨hidle, hstr, hact⟩

/-- Non-vacuity witness for `SrvStreamReachable`: opens stream 1 (with body), receives DATA
    with END_STREAM (dispatching handler: bit 2 set), completes writer + handler (`active = 0`),
    processes WINDOW_UPDATE and PRIORITY, opens stream 3 (with END_STREAM), resets stream 3,
    and rejects a hostile `PUSH_PROMISE` with `GOAWAY(PROTOCOL_ERROR)`. -/
theorem srv_stream_reachable_witness :
    ∃ s_mid s_final,
      SrvStreamReachable s_mid ∧
      s_mid.openedHistory = [3, 1] ∧
      s_mid.streams 1 = false ∧
      s_mid.active 1 = 0 ∧
      SrvStreamReachable s_final ∧
      s_final.closed = true ∧ s_final.goawayCode = some 1 := by
  let s0 : SrvStreamState := {
    streams := fun _ => false, active := fun _ => 0, lastSid := 0
    closed := false, goawayCode := none, openedHistory := [] }
  let s1 : SrvStreamState := { s0 with
    streams := upd s0.streams 1 true, active := upd s0.active 1 1, lastSid := 1, openedHistory := [1] }
  let s2 : SrvStreamState := { s1 with
    streams := upd s1.streams 1 false, active := upd s1.active 1 (activeSetBit (s1.active 1) 2) }
  let s3 : SrvStreamState := { s2 with active := upd s2.active 1 (activeClearBit (s2.active 1) 1) }
  let s4 : SrvStreamState := { s3 with active := upd s3.active 1 (activeClearBit (s3.active 1) 2) }
  let s5 : SrvStreamState := { s4 with
    streams := upd s4.streams 3 false, active := upd s4.active 3 3, lastSid := 3, openedHistory := [3, 1] }
  let s6 : SrvStreamState := { s5 with
    streams := upd s5.streams 3 false, active := upd s5.active 3 (activeClearBit (s5.active 3) 1) }
  let s7 : SrvStreamState := { s6 with closed := true, goawayCode := some 1 }
  have hr0 := SrvStreamReachable.init s0 ⟨fun _ => rfl, fun _ => rfl, rfl, rfl, rfl, rfl⟩
  have hr1 := SrvStreamReachable.step s0 s1 hr0 (SrvStreamStep.recvHeadersNew s0 1 false rfl rfl (by decide) (by decide))
  have hr2 := SrvStreamReachable.step s1 s2 hr1 (SrvStreamStep.recvDataOpen s1 1 true rfl (by simp [s1, upd]))
  have hr3 := SrvStreamReachable.step s2 s3 hr2 (SrvStreamStep.writerEv s2 1 false rfl)
  have hr4 := SrvStreamReachable.step s3 s4 hr3 (SrvStreamStep.handlerDone s3 1 rfl)
  have hr4a := SrvStreamReachable.step s4 s4 hr4 (SrvStreamStep.recvWindowUpdateValid s4 0 rfl (Or.inl rfl))
  have hr4b := SrvStreamReachable.step s4 s4 hr4a (SrvStreamStep.recvPriority s4 rfl)
  have hr5 := SrvStreamReachable.step s4 s5 hr4b
    (SrvStreamStep.recvHeadersNew s4 3 true rfl (by simp [s4, s3, s2, s1, s0, upd]) (by decide) (by decide))
  have hr6 := SrvStreamReachable.step s5 s6 hr5 (SrvStreamStep.recvRstOpen s5 3 rfl (by decide))
  have hr7 := SrvStreamReachable.step s6 s7 hr6 (SrvStreamStep.recvPushPromise s6 rfl)
  exact ⟨s6, s7, hr6, rfl, by simp [s6, s5, s4, s3, s2, upd],
         by simp [s6, s5, s4, s3, s2, s1, upd, activeSetBit, activeClearBit], hr7, rfl, rfl⟩

end SrvStream

/-! ### 2C. HPACK Dynamic Table Boundedness (RFC 7541 §4.4, `lib/acr_h2.aln:983-1035, 1225`) -/
namespace HpackTable

/-- One HPACK header entry `(name, value)` stored as raw octets (`List UInt8`), matching
    RFC 7541 §4.1 and Alien's byte-length `len` (`lib/acr_h2.aln:984`). -/
structure HpackEntry where
  name : List UInt8
  val : List UInt8
  deriving DecidableEq, Repr

/-- RFC 7541 §4.1 entry size in octets: `name.length + val.length + 32` (`hpack-entry-size`,
    `lib/acr_h2.aln:984`). -/
def entrySize (e : HpackEntry) : Nat :=
  e.name.length + e.val.length + 32

/-- Exact recursive sum of RFC 7541 octet sizes in a dynamic table list. -/
def exactTableBytes : List HpackEntry → Nat
  | [] => 0
  | e :: es => entrySize e + exactTableBytes es

/-- HPACK dynamic table state with both active `maxSize` and protocol ceiling `protoMax`
    (`HpackCtx`, `lib/acr_h2.aln:989, 1008-1020, 1225`). -/
structure DynamicTable where
  entries : List HpackEntry
  tableBytes : Nat
  maxSize : Nat
  protoMax : Nat
  deriving DecidableEq, Repr

/-- Drop the oldest (tail) entry from a non-empty list, returning `(init, last)`
    (`drop-last-entry`, `lib/acr_h2.aln:992`). -/
def dropLastEntry : (e : HpackEntry) → (es : List HpackEntry) → List HpackEntry × HpackEntry
  | e, [] => ([], e)
  | e, e2 :: rest =>
    let (init, last) := dropLastEntry e2 rest
    (e :: init, last)

private theorem dropLastEntry_spec (e : HpackEntry) (es : List HpackEntry) :
    let (init, last) := dropLastEntry e es
    e :: es = init ++ [last] ∧
    init.length = es.length ∧
    exactTableBytes (e :: es) = exactTableBytes init + entrySize last := by
  induction es generalizing e with
  | nil =>
    simp [dropLastEntry, exactTableBytes]
  | cons e2 rest ih =>
    have h := ih e2
    unfold dropLastEntry
    dsimp only at h ⊢
    rcases h with ⟨happ, hlen, hbytes⟩
    refine ⟨by simp [happ], by simp [hlen], ?_⟩
    simp only [exactTableBytes] at hbytes ⊢
    omega

/-- Evict oldest entries from the tail until `sz <= targetMax` or empty (`hpack-evict`,
    `lib/acr_h2.aln:998-1005`). Matches `hpack-evict` literally on `[]`. -/
def evictToFit (entries : List HpackEntry) (sz targetMax : Nat) : List HpackEntry × Nat :=
  if sz ≤ targetMax then (entries, sz)
  else match entries with
    | [] => ([], sz)
    | e :: es =>
      evictToFit (dropLastEntry e es).1 (sz - entrySize (dropLastEntry e es).2) targetMax
termination_by entries.length
decreasing_by
  have h := (dropLastEntry_spec e es).2.1
  simp only [List.length_cons]
  omega

/-- Insert `e` at the front of the HPACK dynamic table per RFC 7541 §4.4
    (`hpack-insert`, `lib/acr_h2.aln:1023-1032`). -/
def insert (t : DynamicTable) (e : HpackEntry) : DynamicTable :=
  let esz := entrySize e
  if esz > t.maxSize then
    { t with entries := [], tableBytes := 0 }
  else
    let (es', sz') := evictToFit t.entries t.tableBytes (t.maxSize - esz)
    { t with entries := e :: es', tableBytes := sz' + esz }

/-- Update the HPACK dynamic table active maximum size and evict oldest entries to fit
    (`acr-h2-hpack-set-max-size`, `lib/acr_h2.aln:1008-1011`). -/
def setMaxSize (t : DynamicTable) (newMax : Nat) : DynamicTable :=
  let (es', sz') := evictToFit t.entries t.tableBytes newMax
  { t with entries := es', tableBytes := sz', maxSize := newMax }

/-- Peer-driven dynamic table size update (`hpack-decode-loop`, `lib/acr_h2.aln:1225`):
    rejects `newMax > t.protoMax` with `none` (`HpackErr`), otherwise applies `setMaxSize`. -/
def decodeSizeUpdate (t : DynamicTable) (newMax : Nat) : Option DynamicTable :=
  if newMax > t.protoMax then none
  else some (setMaxSize t newMax)

/-- Apply local/peer `SETTINGS_HEADER_TABLE_SIZE` (`acr-h2-hpack-set-proto-max`,
    `lib/acr_h2.aln:1015-1020`): shrinks `maxSize` to `min maxSize newProtoMax` and evicts. -/
def setProtoMax (t : DynamicTable) (newProtoMax : Nat) : DynamicTable :=
  let effMax := min t.maxSize newProtoMax
  let (es', sz') := evictToFit t.entries t.tableBytes effMax
  { entries := es', tableBytes := sz', maxSize := effMax, protoMax := newProtoMax }

/-- Inductive HPACK dynamic table invariant: cached octet count matches exact sum,
    stays `<= maxSize`, and `maxSize` stays `<= protoMax` (peer cannot exceed `protoMax`). -/
def HpackInv (t : DynamicTable) : Prop :=
  t.tableBytes = exactTableBytes t.entries ∧
  t.tableBytes ≤ t.maxSize ∧
  t.maxSize ≤ t.protoMax

/-- Complete specification of `evictToFit`: exact byte accounting, boundedness `<= targetMax`,
    and strict FIFO tail eviction (`entries = es' ++ evicted`). -/
theorem evictToFit_spec (entries : List HpackEntry) (sz targetMax : Nat)
    (hsz : sz = exactTableBytes entries) :
    let (es', sz') := evictToFit entries sz targetMax
    sz' = exactTableBytes es' ∧
    sz' ≤ targetMax ∧
    ∃ evicted, entries = es' ++ evicted := by
  induction hn : entries.length generalizing entries sz with
  | zero =>
    cases entries with
    | nil =>
      subst hsz
      rw [evictToFit]
      simp [exactTableBytes]
    | cons _ _ => simp at hn
  | succ n ih =>
    cases entries with
    | nil => simp at hn
    | cons e es =>
      rw [evictToFit]
      by_cases hle : sz ≤ targetMax
      · simp only [hle, ↓reduceIte]
        exact ⟨hsz, trivial, [], by simp⟩
      · simp only [hle, ↓reduceIte]
        have hdl := dropLastEntry_spec e es
        dsimp only at hdl
        rcases hdl with ⟨happ, hlen, hbytes⟩
        have hlen' : (dropLastEntry e es).1.length = n := by
          simp at hn; omega
        have hsz' : sz - entrySize (dropLastEntry e es).2 =
            exactTableBytes (dropLastEntry e es).1 := by omega
        have hrec := ih (dropLastEntry e es).1 (sz - entrySize (dropLastEntry e es).2) hsz' hlen'
        dsimp only at hrec ⊢
        rcases hrec with ⟨hb1, hb2, evicted, hev⟩
        refine ⟨hb1, hb2, evicted ++ [(dropLastEntry e es).2], ?_⟩
        exact Eq.trans happ
          (Eq.trans (congrArg (· ++ [(dropLastEntry e es).2]) hev) (List.append_assoc _ _ _))

/-- `insert` preserves `HpackInv` (`tableBytes = exactTableBytes entries /\ tableBytes <= maxSize <= protoMax`),
    and clears the table when `entrySize e > maxSize`. -/
theorem insert_preserves_inv {t : DynamicTable} (e : HpackEntry) (hi : HpackInv t) :
    HpackInv (insert t e) ∧
    (entrySize e > t.maxSize → (insert t e).entries = [] ∧ (insert t e).tableBytes = 0) := by
  unfold insert; dsimp only; split
  · rename_i hgt
    exact ⟨⟨rfl, Nat.zero_le _, hi.2.2⟩, fun _ => ⟨rfl, rfl⟩⟩
  . rename_i hle; have hev := evictToFit_spec t.entries t.tableBytes (t.maxSize - entrySize e) hi.1
    rcases hev with ⟨hb1, hb2, _⟩
    refine ⟨⟨?_, ?_, hi.2.2⟩, fun hgt => absurd hgt hle⟩
    · simp [exactTableBytes, hb1]; omega
    · dsimp only; omega

/-- Soundness of peer-driven `decodeSizeUpdate` (`lib/acr_h2.aln:1225`):
    updates above `protoMax` are rejected with `none`; valid updates `<= protoMax` succeed,
    preserve `HpackInv` (keeping `tableBytes <= newMax <= protoMax`), and evict strictly FIFO
    from the tail. -/
theorem decodeSizeUpdate_sound {t : DynamicTable} (newMax : Nat) (hi : HpackInv t) :
    (newMax > t.protoMax → decodeSizeUpdate t newMax = none) ∧
    (newMax ≤ t.protoMax →
      ∃ t', decodeSizeUpdate t newMax = some t' ∧
        HpackInv t' ∧
        t'.protoMax = t.protoMax ∧
        ∃ evicted, t.entries = t'.entries ++ evicted) := by
  constructor
  · intro hgt; simp [decodeSizeUpdate, hgt]
  · intro hle
    have hnotgt : ¬(newMax > t.protoMax) := by omega
    refine ⟨setMaxSize t newMax, by simp [decodeSizeUpdate, hnotgt], ?_, rfl, ?_⟩
    . unfold setMaxSize; have hev := evictToFit_spec t.entries t.tableBytes newMax hi.1
      exact ⟨hev.1, hev.2.1, hle⟩
    . unfold setMaxSize; have hev := evictToFit_spec t.entries t.tableBytes newMax hi.1; grind

/-- `setProtoMax` (`acr-h2-hpack-set-proto-max`, `lib/acr_h2.aln:1015`) preserves `HpackInv`
    and evicts strictly FIFO from the tail. -/
theorem setProtoMax_preserves_inv {t : DynamicTable} (newProtoMax : Nat) (hi : HpackInv t) :
    HpackInv (setProtoMax t newProtoMax) ∧
    ∃ evicted, t.entries = (setProtoMax t newProtoMax).entries ++ evicted := by
  have hev := evictToFit_spec t.entries t.tableBytes (min t.maxSize newProtoMax) hi.1
  exact ⟨⟨hev.1, hev.2.1, Nat.min_le_right _ _⟩, hev.2.2⟩

/-- `insert` of a fitting entry evicts strictly FIFO from the tail and prepends `e` at the head. -/
theorem insert_evicts_fifo_tail {t : DynamicTable} {e : HpackEntry}
    (hi : HpackInv t) (hfit : entrySize e ≤ t.maxSize) :
    ∃ kept evicted, t.entries = kept ++ evicted ∧ (insert t e).entries = e :: kept := by
  have hnotgt : ¬(entrySize e > t.maxSize) := by omega
  unfold insert; simp only [hnotgt, reduceIte]
  have hev := evictToFit_spec t.entries t.tableBytes (t.maxSize - entrySize e) hi.1; grind

/-- Reachability over arbitrary peer-driven HPACK inserts and validated dynamic table size
    updates (fixing the decoder's `protoMax` ceiling). -/
inductive HpackStep : DynamicTable → DynamicTable → Prop where
  | doInsert (t : DynamicTable) (e : HpackEntry) : HpackStep t (insert t e)
  | doDecodeSizeUpdate (t t' : DynamicTable) (newMax : Nat)
      (hok : decodeSizeUpdate t newMax = some t') : HpackStep t t'

inductive HpackReachable (protoMax : Nat) : DynamicTable → Prop where
  | init : HpackReachable protoMax
      { entries := [], tableBytes := 0, maxSize := protoMax, protoMax := protoMax }
  | step (t t' : DynamicTable) (hr : HpackReachable protoMax t) (hs : HpackStep t t') :
      HpackReachable protoMax t'

/-- Inductive boundedness and exact-octet-size conservation for every reachable HPACK dynamic
    table under arbitrary hostile peer input: `tableBytes <= maxSize <= protoMax` always holds
    for the fixed local `protoMax`. -/
theorem hpack_reachable_inv {protoMax : Nat} {t : DynamicTable} (hr : HpackReachable protoMax t) :
    HpackInv t ∧ t.protoMax = protoMax ∧ t.tableBytes ≤ protoMax := by
  induction hr with
  | init => exact ⟨⟨rfl, Nat.zero_le _, Nat.le_refl _⟩, rfl, Nat.zero_le _⟩
  | step t t' _ hs ih =>
    rcases ih with ⟨hi, hpmax, _⟩
    cases hs with
    | doInsert e =>
      have hi' := (insert_preserves_inv e hi).1
      have hpm' : (insert t e).protoMax = t.protoMax := by unfold insert; dsimp only; split <;> rfl
      exact ⟨hi', by rw [hpm', hpmax], Nat.le_trans hi'.2.1 (by rw [← hpmax, ← hpm']; exact hi'.2.2)⟩
    | doDecodeSizeUpdate t' newMax hok =>
      unfold decodeSizeUpdate at hok; split at hok
      · contradiction
      · rename_i hnotgt
        have hle : newMax ≤ t.protoMax := by omega
        have heq : setMaxSize t newMax = t' := Option.some.inj hok; subst heq
        obtain ⟨t'', hsome, hi', hp', _⟩ := (decodeSizeUpdate_sound newMax hi).2 hle
        have hEq : setMaxSize t newMax = t'' := by
          unfold decodeSizeUpdate at hsome <;> grind
        rw [hEq]
        exact ⟨hi', by rw [hp', hpmax], Nat.le_trans hi'.2.1 (by rw [← hpmax, ← hp']; exact hi'.2.2)⟩

/-- Non-vacuity witness for `HpackReachable`: inserts two entries triggering FIFO eviction,
    applies a valid dynamic table size update `<= protoMax`, confirms a hostile update
    `> protoMax` is rejected with `none`, and verifies `tableBytes <= protoMax`. -/
theorem hpack_reachable_witness :
    ∃ t, HpackReachable 80 t ∧
      decodeSizeUpdate t 81 = none ∧
      t.tableBytes ≤ 80 ∧
      t.entries.length = 1 := by
  let e1 : HpackEntry := { name := [1, 2, 3, 4], val := [5, 6, 7, 8] }
  let e2 : HpackEntry := { name := [9, 10, 11, 12], val := [13, 14, 15, 16] }
  let e3 : HpackEntry := { name := [1, 2], val := [3, 4] }
  let t0 : DynamicTable := { entries := [], tableBytes := 0, maxSize := 80, protoMax := 80 }
  let t1 := insert t0 e1; let t2 := insert t1 e2; let t3 := insert t2 e3; let t4 := setMaxSize t3 40
  have ht1 : t1 = { entries := [e1], tableBytes := 40, maxSize := 80, protoMax := 80 } := by
    simp [t1, t0, insert, entrySize, e1]; rw [evictToFit]; simp
  have ht2 : t2 = { entries := [e2, e1], tableBytes := 80, maxSize := 80, protoMax := 80 } := by
    rw [show t2 = insert t1 e2 from rfl, ht1]
    simp [insert, entrySize, e2]; rw [evictToFit]; simp
  have ht3 : t3 = { entries := [e3, e2], tableBytes := 76, maxSize := 80, protoMax := 80 } := by
    rw [show t3 = insert t2 e3 from rfl, ht2]
    simp [insert, entrySize, e3]; rw [evictToFit]; simp [dropLastEntry, entrySize, e1]
    rw [evictToFit]; simp
  have ht4 : t4 = { entries := [e3], tableBytes := 36, maxSize := 40, protoMax := 80 } := by
    rw [show t4 = setMaxSize t3 40 from rfl, ht3]
    simp [setMaxSize]; rw [evictToFit]; simp [dropLastEntry, entrySize, e2]; rw [evictToFit]; simp
  have hr0 : HpackReachable 80 t0 := HpackReachable.init
  have hr1 := HpackReachable.step t0 t1 hr0 (HpackStep.doInsert t0 e1)
  have hr2 := HpackReachable.step t1 t2 hr1 (HpackStep.doInsert t1 e2)
  have hr3 := HpackReachable.step t2 t3 hr2 (HpackStep.doInsert t2 e3)
  have hok : decodeSizeUpdate t3 40 = some t4 := by rfl
  have hr4 := HpackReachable.step t3 t4 hr3 (HpackStep.doDecodeSizeUpdate t3 t4 40 hok)
  refine ⟨t4, hr4, ?_, ?_, ?_⟩
  all_goals grind [DynamicTable, HpackEntry, HpackReachable, decodeSizeUpdate, dropLastEntry, entrySize, evictToFit,
      insert, setMaxSize]

end HpackTable

end H2Safety

/-! =========================================================================
    Axiom Audit (every public theorem uses only standard Lean core axioms:
    propext, Quot.sound, Classical.choice)
    ========================================================================= -/
#print axioms QuicSentTree.metaValid_exact
#print axioms QuicSentTree.tmax_spec
#print axioms QuicSentTree.rotR_meta
#print axioms QuicSentTree.rotL_meta
#print axioms QuicSentTree.rotR_bst
#print axioms QuicSentTree.rotL_bst
#print axioms QuicSentTree.rebalance_meta
#print axioms QuicSentTree.rebalance_bst
#print axioms QuicSentTree.rebalance_balanced
#print axioms QuicSentTree.insert_metaValid
#print axioms QuicSentTree.insert_bst
#print axioms QuicSentTree.insert_avl
#print axioms QuicSentTree.lookup_insert
#print axioms QuicSentTree.insert_exactBytes_fresh
#print axioms QuicSentTree.delete_bst
#print axioms QuicSentTree.delete_metaValid
#print axioms QuicSentTree.delete_avl
#print axioms QuicSentTree.lookup_delete
#print axioms QuicSentTree.delete_exactBytes_present
#print axioms QuicSentTree.delete_exactBytes_absent
#print axioms QuicSentTree.snAll_exact
#print axioms QuicSentTree.snRangeDesc_exact
#print axioms QuicSentTree.ackedPackets_exact
#print axioms QuicSentTree.lostPackets_exact
#print axioms QuicSentTree.deletePackets_avl_lookup
#print axioms QuicSentTree.ackPackets_lookup_iff
#print axioms QuicSentTree.detectLost_lookup_iff
#print axioms QuicSentTree.avl_fib_size_bound
#print axioms QuicSentTree.avl_log_height_bound
#print axioms QuicSentTree.cong_reachable_inv
#print axioms QuicSentTree.cwnd_ge_min_cwnd
#print axioms QuicSentTree.bif_exact_conservation
#print axioms QuicSentTree.send_nonprobe_cwnd_bound
#print axioms QuicSentTree.ack_unsent_pn_rejected
#print axioms QuicSentTree.cong_reachable_witness
#print axioms H2Safety.FlowControl.fc_reachable_inv
#print axioms H2Safety.FlowControl.sendData_nonneg_and_conserves
#print axioms H2Safety.FlowControl.settings_initial_window_step_sound
#print axioms H2Safety.FlowControl.connWindowUpdate_overflow_fails_closed
#print axioms H2Safety.FlowControl.fc_reachable_witness
#print axioms H2Safety.SrvStream.srv_stream_reachable_inv
#print axioms H2Safety.SrvStream.dropped_stream_never_reopens
#print axioms H2Safety.SrvStream.srv_idle_rejects_even_and_future
#print axioms H2Safety.SrvStream.srv_stream_reachable_witness
#print axioms H2Safety.HpackTable.evictToFit_spec
#print axioms H2Safety.HpackTable.insert_preserves_inv
#print axioms H2Safety.HpackTable.decodeSizeUpdate_sound
#print axioms H2Safety.HpackTable.setProtoMax_preserves_inv
#print axioms H2Safety.HpackTable.insert_evicts_fifo_tail
#print axioms H2Safety.HpackTable.hpack_reachable_inv
#print axioms H2Safety.HpackTable.hpack_reachable_witness

end QuicH2Safety
