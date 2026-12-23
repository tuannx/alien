/- AlienMVC safety models for docs/ALIEN-MVC-DESIGN.md §9 (M1–M6).
   Init only. These are abstract executable specifications, not extracted Alien code.
   Escaping, decoding, authentication, atomic DB commits and broker mailbox serialization
   are boundary assumptions; the proofs concern the composition of their pure results. -/

namespace AlienMvcSafety

-- M1. Byte accounting uses already-escaped emission lengths. The non-void stack
-- owns all future closing tags; a pending void tag is stored separately.
namespace SafeHtmlEmbedStateMachine

inductive Kind where | ordinary | form | anchor | button | rcdata | doc
  deriving DecidableEq

structure Tag where
  nameBytes : Nat
  kind : Kind
  deriving DecidableEq

inductive Pending where | none | normal | voidTag
  deriving DecidableEq

structure Builder where
  stack : List Tag := []
  pending : Pending := .none
  ignoredVoid : Bool := false
  drop : Nat := 0
  hasDocRoot : Bool := false
  scriptIds : List String := []
  hasLiveRoot : Bool := false
  totalBytes : Nat := 0
  overflowed : Bool := false
  deriving DecidableEq

def maxBytes : Nat := 16777216

def pendingBytes : Pending → Nat
  | .none => 0
  | _ => 1

def closeBytes (t : Tag) : Nat := 3 + t.nameBytes

def reserve : List Tag → Nat
  | [] => 0
  | t :: ts => closeBytes t + reserve ts

def reservedCloseBytes (b : Builder) := reserve b.stack + pendingBytes b.pending
def budget (b : Builder) := b.totalBytes + reservedCloseBytes b
def depth (b : Builder) := b.stack.length + (if b.pending = .voidTag then 1 else 0)
def formDepth (b : Builder) := (b.stack.filter fun t => t.kind == .form).length
def interactiveDepth (b : Builder) :=
  (b.stack.filter fun t => t.kind == .anchor || t.kind == .button).length
def inRcdata (b : Builder) := (b.stack.head?.map Tag.kind) = some .rcdata
instance (b : Builder) : Decidable (inRcdata b) := by unfold inRcdata; infer_instance

def sealStart (b : Builder) : Builder :=
  { b with totalBytes := b.totalBytes + pendingBytes b.pending, pending := .none, ignoredVoid := false }

def close (b : Builder) : Builder :=
  if b.ignoredVoid then sealStart b
  else if b.drop > 0 then { b with drop := b.drop - 1 }
  else if b.pending = .voidTag then sealStart b
  else match b.stack with
    | [] => sealStart b
    | t :: ts => { sealStart b with stack := ts, totalBytes := (sealStart b).totalBytes + closeBytes t }

-- The candidate is pure: refusal leaves the original stack and pending tag intact.
def write (b next : Builder) : Builder :=
  if b.overflowed ∨ budget next > maxBytes then { b with overflowed := true } else next

def emit (b : Builder) (n : Nat) : Builder := { b with totalBytes := b.totalBytes + n }

def start (b : Builder) (t : Tag) (voidTag : Bool) : Builder :=
  { emit (sealStart b) (1 + t.nameBytes) with
    pending := if voidTag then .voidTag else .normal
    stack := if voidTag then b.stack else t :: b.stack
    hasDocRoot := b.hasDocRoot || t.kind == .doc }

def openTag (b : Builder) (t : Tag) (voidTag allowed : Bool) : Builder :=
  if b.overflowed then b
  else if !allowed ∨ b.drop > 0 ∨ inRcdata b ∨ depth (sealStart b) ≥ 128 then
    { sealStart b with ignoredVoid := voidTag, drop := b.drop + (if voidTag then 0 else 1) }
  else write b (start b t voidTag)

def attr (b : Builder) (n : Nat) (allowed : Bool) : Builder :=
  if allowed ∧ b.pending ≠ .none ∧ b.drop = 0 ∧ !b.ignoredVoid then write b (emit b n) else b

def text (b : Builder) (n : Nat) : Builder :=
  if b.drop > 0 ∨ (depth (sealStart b) ≥ 128 ∧ ¬ inRcdata b) then b
  else write b (emit (sealStart b) n)

def childRoom (b : Builder) : Prop :=
  b.drop = 0 ∧ depth (sealStart b) < 128 ∧ ¬ inRcdata b
instance (b : Builder) : Decidable (childRoom b) := by unfold childRoom inRcdata; infer_instance

def liveRoot (b : Builder) : Builder :=
  if childRoom b ∧ !b.hasLiveRoot then
    write b { emit (sealStart b) 23 with stack := ⟨3, .ordinary⟩ :: b.stack, hasLiveRoot := true }
  else b

def jsonId (id : String) : Bool := id != "aw-live-root" && id.startsWith "aw-"

def jsonScript (b : Builder) (id : String) (n : Nat) : Builder :=
  if childRoom b ∧ jsonId id ∧ id ∉ b.scriptIds then
    write b { emit (sealStart b) n with scriptIds := id :: b.scriptIds }
  else b

def bootstrap (b : Builder) (n : Nat) (nonceOK manifestHit : Bool) : Builder :=
  if childRoom b ∧ nonceOK ∧ manifestHit then write b (emit (sealStart b) n) else b

def doctype (b : Builder) : Builder :=
  if b.stack = [] ∧ b.drop = 0 ∧ b.totalBytes = 0 ∧ !b.hasDocRoot ∧
      b.pending = .none ∧ !b.ignoredVoid then write b { emit b 15 with hasDocRoot := true }
  else b

-- Trusted minting metadata summarizes the whole tree, not just its top-level tag.
structure Fragment where
  bytes : Nat
  maxDepth : Nat := 0
  page : Option Nat := none -- Presence models a deferred TablePage.
  hasDocRoot : Bool := false
  containsForm : Bool := false
  containsInteractive : Bool := false
  scriptIds : List String := []
  hasLiveRoot : Bool := false

def embedOK (b : Builder) (f : Fragment) : Prop :=
  b.overflowed = false ∧ childRoom b ∧ depth (sealStart b) + f.maxDepth ≤ 128 ∧ f.page = none ∧
  f.scriptIds.Nodup ∧ f.scriptIds.all jsonId = true ∧
  ¬ (f.hasLiveRoot ∧ b.hasLiveRoot) ∧
  (f.hasDocRoot = true → b.stack = [] ∧ b.totalBytes = 0 ∧ b.hasDocRoot = false) ∧
  ¬ (f.containsForm ∧ formDepth b > 0) ∧
  ¬ (f.containsInteractive ∧ interactiveDepth b > 0) ∧
  f.scriptIds.any (fun id => b.scriptIds.contains id) = false
instance (b : Builder) (f : Fragment) : Decidable (embedOK b f) := by
  unfold embedOK; infer_instance

def embed (b : Builder) (f : Fragment) : Builder :=
  if embedOK b f then write b { emit (sealStart b) f.bytes with
    hasDocRoot := b.hasDocRoot || f.hasDocRoot, hasLiveRoot := b.hasLiveRoot || f.hasLiveRoot,
    scriptIds := f.scriptIds ++ b.scriptIds }
  else b

def admissible (f : Fragment) : Prop :=
  f.page = none ∧ f.hasDocRoot = false ∧ f.scriptIds.Nodup ∧ f.hasLiveRoot = false ∧
  f.maxDepth ≤ 128 ∧ f.bytes ≤ 262144
instance (f : Fragment) : Decidable (admissible f) := by unfold admissible; infer_instance

abbrev SafeHtmlFragment := { f : Fragment // admissible f }
def toFragment (f : Fragment) : Option SafeHtmlFragment :=
  if h : admissible f then some ⟨f, h⟩ else none

def voidLeaf (b : Builder) (t : Tag) (allowed : Bool) := sealStart (openTag b t true allowed)

def leaf (b : Builder) (t : Tag) (voidTag allowed : Bool) (n : Nat) : Builder :=
  if voidTag then voidLeaf b t allowed else close (text (openTag b t false allowed) n)

theorem fresh_cap : budget ({} : Builder) ≤ maxBytes := by decide

theorem seal_budget (b : Builder) : budget (sealStart b) = budget b := by
  simp [budget, reservedCloseBytes, sealStart, pendingBytes]; omega

theorem start_budget (b : Builder) (t : Tag) (v : Bool) :
    budget (start b t v) = budget b + (1 + t.nameBytes) + 1 + (if v then 0 else closeBytes t) := by
  cases v <;> simp [budget, reservedCloseBytes, start, emit, sealStart, pendingBytes, reserve] <;> omega

theorem emit_budget (b : Builder) (n : Nat) : budget (emit b n) = budget b + n := by
  simp [budget, reservedCloseBytes, emit]; omega

theorem write_cap {b : Builder} (h : budget b ≤ maxBytes) (next : Builder) :
    budget (write b next) ≤ maxBytes := by
  unfold write; split; (. exact h); . omega

theorem write_over_cap {b next : Builder} (h : budget next > maxBytes) :
    write b next = { b with overflowed := true } := by simp [write, h]

theorem close_budget (b : Builder) : budget (close b) = budget b := by
  unfold close; split; (. exact seal_budget b); split; (. rfl); split; (. exact seal_budget b); split
  (. exact seal_budget b); . simp_all [budget, reservedCloseBytes, sealStart, reserve, pendingBytes]; omega

theorem close_pops_even_overflowed (b : Builder) (hstack : b.stack ≠ [])
    (hi : b.ignoredVoid = false) (hd : b.drop = 0) (hp : b.pending ≠ .voidTag) :
    (close b).stack = b.stack.tail ∧ depth (close b) < depth b := by
  cases hs : b.stack with
  | nil => contradiction
  | cons t ts => simp [close, hi, hd, hp, hs, depth, sealStart]

theorem void_completion (b : Builder) (hp : b.pending = .voidTag) :
    (sealStart b).stack = b.stack ∧ depth (sealStart b) < depth b ∧ budget (sealStart b) = budget b := by
  exact .intro rfl (.intro (by simp [depth, sealStart, hp]) (seal_budget b))

theorem void_leaf_keeps_parent (b : Builder) (t : Tag) (ok : Bool) :
    (voidLeaf b t ok).stack = b.stack := by
  simp only [voidLeaf, sealStart, openTag]; split <;> try rfl
  split <;> try rfl
  unfold write; split <;> rfl

inductive Command where
  | openTag (t : Tag) (voidTag allowed : Bool) | endOpen | attr (n : Nat) (allowed : Bool)
  | text (n : Nat) | embed (f : Fragment) | liveRoot | jsonScript (id : String) (n : Nat)
  | bootstrap (n : Nat) (nonceOK manifestHit : Bool) | doctype | voidLeaf (t : Tag) (ok : Bool) | close

def run (b : Builder) : Command → Builder
  | .openTag t v ok => openTag b t v ok | .endOpen => sealStart b | .attr n ok => attr b n ok
  | .text n => text b n | .embed f => embed b f | .liveRoot => liveRoot b
  | .jsonScript id n => jsonScript b id n | .bootstrap n ok hit => bootstrap b n ok hit
  | .doctype => doctype b | .voidLeaf t ok => voidLeaf b t ok | .close => close b

theorem open_cap {b : Builder} (h : budget b ≤ maxBytes) (t : Tag) (v ok : Bool) :
    budget (openTag b t v ok) ≤ maxBytes := by
  unfold openTag; split <;> try exact h
  split
  · exact (seal_budget b) ▸ h
  . exact write_cap h _

theorem step_cap {b} (h : budget b ≤ maxBytes) (c : Command) : budget (run b c) ≤ maxBytes := by
  cases c with
  | openTag t v ok => exact open_cap h t v ok
  | endOpen => simpa [run, seal_budget] using h
  | close => simpa [run, close_budget] using h
  | voidLeaf t ok => simpa [run, voidLeaf, seal_budget] using open_cap h t true ok
  | attr | text | embed | liveRoot | jsonScript | bootstrap | doctype =>
    simp only [run, attr, text, embed, liveRoot, jsonScript, bootstrap, doctype]
    split <;> first | exact write_cap h _ | exact h

inductive Reachable : Builder → Prop where
  | fresh : Reachable {}
  | step : Reachable b → (c : Command) → Reachable (run b c)

theorem reachable_cap {b} (h : Reachable b) : budget b ≤ maxBytes := by
  induction h with
  | fresh => exact fresh_cap
  | step _ c ih => exact step_cap ih c

theorem seal_depth_le (b : Builder) : depth (sealStart b) ≤ depth b := by
  simp [depth, sealStart]

theorem start_depth (b : Builder) (t : Tag) (v : Bool) :
    depth (start b t v) = depth (sealStart b) + 1 := by cases v <;> simp [depth, start, sealStart, emit]

theorem write_depth_cap {b next : Builder} (hb : depth b ≤ 128) (hn : depth next ≤ 128) :
    depth (write b next) ≤ 128 := by
  unfold write; split <;> assumption

-- Opening checks the post-seal depth: a pending void at depth 128 can finish
-- before its sibling is opened, without adding a 129th level.
theorem open_at_depth_limit {b : Builder} (h : depth (sealStart b) ≥ 128) (t : Tag) (v ok : Bool) :
    openTag b t v ok = if b.overflowed then b else
      { sealStart b with ignoredVoid := v, drop := b.drop + (if v then 0 else 1) } := by
  simp [openTag, h]

theorem open_at_raw_depth_limit {b : Builder} (h : depth b ≥ 128)
    (hp : b.pending ≠ .voidTag ∨ depth b > 128) (t : Tag) (v ok : Bool) :
    openTag b t v ok = if b.overflowed then b else
      { sealStart b with ignoredVoid := v, drop := b.drop + (if v then 0 else 1) } := by
  apply open_at_depth_limit; rcases hp with noVoid | over; . simpa [depth, sealStart, noVoid] using h
  . simp [depth, sealStart] at over |-; split at over <;> omega

theorem open_depth_cap {b : Builder} (hb : depth b ≤ 128) (t : Tag) (v ok : Bool) :
    depth (openTag b t v ok) ≤ 128 := by
  unfold openTag; split; (. exact hb); split; . exact Nat.le_trans (seal_depth_le b) hb
  · rename_i room
    apply write_depth_cap hb; rw [start_depth]
    have h : ¬ depth (sealStart b) ≥ 128 := fun hd => room (Or.inr (Or.inr (Or.inr hd)))
    omega

theorem close_depth_le (b : Builder) : depth (close b) ≤ depth b := by
  unfold close; split; (. exact seal_depth_le b); split; (. exact Nat.le_refl _); split; . exact seal_depth_le b
  split; (. exact seal_depth_le b); . rename_i t ts hs; simp [depth, sealStart, hs]; omega

theorem step_depth_cap {b : Builder} (hb : depth b ≤ 128) (c : Command) : depth (run b c) ≤ 128 := by
  have hs := Nat.le_trans (seal_depth_le b) hb; cases c with
  | openTag t v ok => exact open_depth_cap hb t v ok
  | close => exact Nat.le_trans (close_depth_le b) hb
  | endOpen => exact hs
  | voidLeaf t ok => exact Nat.le_trans (seal_depth_le _) (open_depth_cap hb t true ok)
  | liveRoot =>
    simp only [run, liveRoot]; split
    · rename_i room
      apply write_depth_cap hb; have h := room.1.2.1; simp [depth, sealStart] at h
      simpa [depth, emit, sealStart] using (show b.stack.length + 1 <= 128 by omega)
    . exact hb
  | attr | text | embed | jsonScript | bootstrap | doctype =>
    simp only [run, attr, text, embed, jsonScript, bootstrap, doctype]
    split <;> first | exact write_depth_cap hb hs | exact write_depth_cap hb hb | exact hb

theorem reachable_depth_cap {b} (h : Reachable b) : depth b ≤ 128 := by
  induction h with
  | fresh => decide
  | step _ c ih => exact step_depth_cap ih c

theorem leaf_depth_cap {b : Builder} (hb : depth b ≤ 128) (t : Tag) (v ok : Bool) (n : Nat) :
    depth (leaf b t v ok n) ≤ 128 := by
  cases v; . exact step_depth_cap (step_depth_cap (open_depth_cap hb t false ok) (.text n)) .close
  . exact step_depth_cap hb (.voidLeaf t ok)

theorem close_cap_and_progress {b : Builder} (h : budget b ≤ maxBytes) (hi : b.ignoredVoid = false)
    (hd : b.drop = 0) (hframe : b.pending = .voidTag ∨ b.stack ≠ []) :
    budget (close b) ≤ maxBytes ∧ depth (close b) < depth b := by
  refine .intro (by rwa [close_budget]) ?_; by_cases hp : b.pending = .voidTag
  . simpa [close, hi, hd, hp] using (void_completion b hp).2.1
  . exact (close_pops_even_overflowed b (hframe.resolve_left hp) hi hd hp).2

theorem embed_refusal {b f} (h : ¬ embedOK b f) : embed b f = b := by simp [embed, h]
theorem refused_embed_keeps_pending_void {b f} (bad : ¬ embedOK b f) (hp : b.pending = .voidTag) :
    (embed b f).pending = .voidTag := by rwa [embed_refusal bad]
theorem embed_internal_duplicates {b f} (h : ¬ f.scriptIds.Nodup) : embed b f = b :=
  embed_refusal fun ok => h ok.2.2.2.2.1
theorem embed_over_cap_keeps_state {b f} (ok : embedOK b f) (h : budget b + f.bytes > maxBytes) :
    embed b f = { b with overflowed := true } := by
  simp only [embed, ok, ite_true]; apply write_over_cap; change budget (emit (sealStart b) f.bytes) > maxBytes
  rwa [emit_budget, seal_budget]

theorem embed_at_depth_limit {b f} (h : depth (sealStart b) ≥ 128) : embed b f = b :=
  embed_refusal fun ok => by have := ok.2.1.2.1; omega

theorem embed_depth_sum {b f} (h : embed b f ≠ b) : depth (sealStart b) + f.maxDepth ≤ 128 := by
  by_cases ok : embedOK b f; (. exact ok.2.2.1); . exact False.elim (h (embed_refusal ok))

theorem embed_doc_root_refused {b f} (root : f.hasDocRoot = true)
    (used : b.stack ≠ [] ∨ b.totalBytes > 0 ∨ b.hasDocRoot = true) : embed b f = b := by
  apply embed_refusal; intro ok
  obtain ⟨hs, hb, hd⟩ := ok.2.2.2.2.2.2.2.1 root
  exact used.elim (fun h => h hs) (fun h => h.elim (fun ht => by omega) (by simp [hd]))

theorem embed_nested_form {b f} (has : f.containsForm = true) (d : formDepth b > 0) :
    embed b f = b := embed_refusal fun ok => ok.2.2.2.2.2.2.2.2.1 ⟨has, d⟩

theorem embed_nested_anchor_or_button {b f} (has : f.containsInteractive = true)
    (d : interactiveDepth b > 0) : embed b f = b :=
  embed_refusal fun ok => ok.2.2.2.2.2.2.2.2.2.1 ⟨has, d⟩

theorem embed_rcdata {b f} (h : inRcdata b) : embed b f = b := embed_refusal fun ok => ok.2.1.2.2 h

theorem embed_duplicate_id {b f id} (hf : id ∈ f.scriptIds) (hb : id ∈ b.scriptIds) : embed b f = b := by
  apply embed_refusal; intro ok
  have hit : f.scriptIds.any (fun id => b.scriptIds.contains id) = true :=
    List.any_eq_true.mpr ⟨id, hf, by simpa using hb⟩
  have miss := ok.2.2.2.2.2.2.2.2.2.2; rw [hit] at miss; contradiction

theorem json_duplicate {b id n} (h : id ∈ b.scriptIds) : jsonScript b id n = b := by simp [jsonScript, h]

theorem json_reserved_live_root (b : Builder) (n : Nat) : jsonScript b "aw-live-root" n = b := by
  have h : jsonId "aw-live-root" = false := by simp [jsonId]
  simp [jsonScript, h]

theorem fragment_admission {f result} (h : toFragment f = some result) : admissible f ∧ result.val = f := by
  unfold toFragment at h; split at h; (. cases h; exact .intro (by assumption) rfl); . contradiction

end SafeHtmlEmbedStateMachine

-- M4 first so M2 can use the actual generic chain, rather than a successful-before flag.
namespace BeforeActionFailClosed

inductive BeforeOutcome (Ctx Resp : Type) where
  | beforeContinue (ctx : Ctx)
  | beforeHalt (resp : Resp)

def chain {C R : Type} (fs : List (C → BeforeOutcome C R)) (ctx : C) : BeforeOutcome C R :=
  match fs with
  | [] => .beforeContinue ctx
  | f :: tail => match f ctx with
    | .beforeContinue next => chain tail next
    | .beforeHalt r => .beforeHalt r

def invoke {C R : Type} (fs : List (C → BeforeOutcome C R)) (ctx : C) (action : C → R) : Bool × R :=
  match chain fs ctx with
  | .beforeContinue final => (true, action final)
  | .beforeHalt r => (false, r)

theorem chain_append {C R : Type} (pre post : List (C → BeforeOutcome C R)) (ctx : C) :
    chain (pre ++ post) ctx = match chain pre ctx with
      | .beforeContinue next => chain post next
      | .beforeHalt r => .beforeHalt r := by
  induction pre generalizing ctx with
  | nil => rfl
  | cons f fs ih => cases h : f ctx <;> simp [chain, h, ih]

theorem halt_short_circuits {C R : Type} {pre post : List (C → BeforeOutcome C R)}
    {ctx next f r} (hp : chain pre ctx = .beforeContinue next) (hf : f next = .beforeHalt r)
    (action : C → R) : invoke (pre ++ f :: post) ctx action = (false, r) := by
  simp [invoke, chain_append, hp, chain, hf]

theorem halt_discards_suffix {C R : Type} {pre post : List (C → BeforeOutcome C R)} {ctx r}
    (h : chain pre ctx = .beforeHalt r) (action : C → R) : invoke (pre ++ post) ctx action = (false, r) := by
  simp [invoke, chain_append, h]

theorem all_continue_invokes_final {C R : Type} {fs : List (C → BeforeOutcome C R)} {ctx final}
    (h : chain fs ctx = .beforeContinue final) (action : C → R) : invoke fs ctx action = (true, action final) := by
  simp [invoke, h]

end BeforeActionFailClosed

-- M2. Events denote framework operations (body parsing, not TLS buffering).
namespace PipelineCsrfMethodSafety
open BeforeActionFailClosed

inductive Method where | mget | head | options | post | patch | put | delete | custom (name : String)
  deriving DecidableEq
inductive Mode where | session | bearer
  deriving DecidableEq
inductive Media where | form | multipart | json | other
  deriving DecidableEq

def safe (m : Method) : Bool := m == .mget || m == .head || m == .options
def overrideTarget (m : Method) : Bool := m == .patch || m == .put || m == .delete
def formMedia (m : Media) : Bool := m == .form || m == .multipart
abbrev Bytes := List UInt8

structure Request where
  path : String
  orig : Method
  media : Media
  bodyMethod : Option Method
  queryMethod : Option Method
  headersOK : Bool
  origin : Option String
  fetchSite : Option String
  headerTokens : List Bytes
  formTokens : List Bytes
  cookieOK : Bool -- AEAD, expiration and current epoch/SID where required
  bearerOK : Bool
  parsedOK : Bool -- bounded decoder, including form control-key hygiene

structure Config where
  scope : String → Mode
  route : String → Method → Option Mode -- matched RoutePolicy.authMode
  canonical : String
  decodeToken : Bytes → Option Bytes
  checkMaskedMac : Bytes → Bytes → Bytes → Bool
  subkey : Bytes
  sid : Bytes

def Consistent (cfg : Config) :=
  ∀ path m mode, cfg.route path m = some mode → cfg.scope path = mode

def effective (r : Request) (mode : Mode) : Method :=
  if mode = .session ∧ r.orig = .post ∧ formMedia r.media then
    match r.bodyMethod with
    | some m => if overrideTarget m then m else r.orig
    | none => r.orig
  else r.orig

def originOK (cfg : Config) (r : Request) : Prop :=
  (r.origin ≠ none ∨ r.fetchSite ≠ none) ∧
  (r.fetchSite = none ∨ r.fetchSite = some "same-origin") ∧
  (r.origin = none ∨ r.origin = some cfg.canonical)
instance (cfg : Config) (r : Request) : Decidable (originOK cfg r) := by unfold originOK; infer_instance

def separator (b : UInt8) : Bool := b == 44 || b == 32 || (9 ≤ b && b ≤ 13)
def bodyTokens (r : Request) := if formMedia r.media then r.formTokens else []
def ambiguous (r : Request) : Prop :=
  r.headerTokens.length > 1 ∨ (bodyTokens r).length > 1 ∨
  r.headerTokens.any (fun xs => xs.any separator) = true ∨
  (match r.headerTokens.head?, (bodyTokens r).head? with
   | some h, some f => h ≠ f
   | _, _ => False)
instance (r : Request) : Decidable (ambiguous r) := by
  unfold ambiguous; split <;> infer_instance

def maskedOK (cfg : Config) (r : Request) : Bool :=
  match (r.headerTokens.head?.or (bodyTokens r).head?).bind cfg.decodeToken with
  | none => false
  | some token => token.length == 64 && cfg.subkey.length == 32 && !cfg.sid.isEmpty &&
      cfg.checkMaskedMac cfg.subkey cfg.sid token

def mutating (r : Request) (m : Method) : Prop := safe r.orig = false ∨ safe m = false
instance (r : Request) (m : Method) : Decidable (mutating r m) := by unfold mutating; infer_instance

def preParse (r : Request) (mode : Mode) : Prop :=
  mode = .session ∧ safe r.orig = false ∧ r.media ≠ .other
instance (r : Request) (mode : Mode) : Decidable (preParse r mode) := by unfold preParse; infer_instance

def sessionGate (cfg : Config) (r : Request) (m : Method) : Option Nat :=
  if !r.cookieOK then some 401 else if mutating r m then
    if ¬ originOK cfg r then some 403 else if ambiguous r then some 400
    else if maskedOK cfg r then none else some 403
  else none

inductive Event where
  | headers | pathAuthMode (mode : Mode) | preBodyGate | cookie | parseBody | route (m : Method)
  | authCsrfGate | bearerVerified | beforeHooks | action | write
  deriving DecidableEq
abbrev Trace := List Event × Nat
abbrev Hook := Nat → BeforeOutcome Nat Nat -- Abstract context; the routed method is immutable.
structure Action where
  respond : Method → Nat → Nat
  writes : Method → Nat → Bool

def finish (hooks : List Hook) (action : Action) (m : Method) : Trace :=
  match chain hooks 0 with
  | .beforeContinue ctx =>
    ([.beforeHooks, .action] ++ (if action.writes m ctx then [.write] else []), action.respond m ctx)
  | .beforeHalt resp => ([.beforeHooks], resp)
def record (es : List Event) (t : Trace) : Trace := (es ++ t.1, t.2)

-- Continuations are thunks so routing, hooks and action are not evaluated early.
def bearerGate (r : Request) (next : Unit → Trace) : Trace :=
  if r.bearerOK then
    if r.media = .other then record [.bearerVerified] (next ())
    else if r.parsedOK then record [.bearerVerified, .parseBody] (next ())
    else ([.bearerVerified, .parseBody], 400)
  else ([], 401)

def authCsrfGate (cfg : Config) (r : Request) (mode : Mode) (m : Method) (next : Unit → Trace) : Trace :=
  record [.authCsrfGate] <| match mode with
  | .bearer => bearerGate r next
  | .session => record [.cookie] <| match sessionGate cfg r m with
    | some code => ([], code)
    | none => next ()

def preBodyGate (cfg : Config) (r : Request) (mode : Mode) (next : Unit → Trace) : Trace :=
  record [.pathAuthMode mode, .preBodyGate] <| if preParse r mode then
    record [.cookie] <| if ¬ originOK cfg r ∨ r.cookieOK = false then ([], 403)
    else record [.parseBody] (if r.parsedOK then next () else ([], 400))
  else next ()

def routeStage (cfg : Config) (r : Request) (m : Method) (next : Unit → Trace) : Trace :=
  record [.route m] <| match cfg.route r.path m with
  | none => ([], 404)
  | some policy => authCsrfGate cfg r policy m next

def dispatch (cfg : Config) (r : Request) (hooks : List Hook) (action : Action) : Trace :=
  record [.headers] <| if !r.headersOK then ([], 400) else
    let mode := cfg.scope r.path
    preBodyGate cfg r mode fun () =>
      let m := effective r mode
      routeStage cfg r m (fun () => finish hooks action m)

theorem override_only_session_post_form {r mode} (h : effective r mode ≠ r.orig) :
    mode = .session ∧ r.orig = .post ∧ formMedia r.media = true ∧
    r.bodyMethod = some (effective r mode) ∧ overrideTarget (effective r mode) = true := by
  by_cases guard : mode = .session /\ r.orig = .post /\ formMedia r.media = true
  · cases hr : r.bodyMethod with
    | none => simp [effective, guard, hr] at h
    | some m =>
      by_cases target : overrideTarget m = true
      · exact ⟨guard.1, guard.2.1, guard.2.2, by simp [effective, guard, hr, target],
          by simp [effective, guard, hr, target]⟩
      . simp [effective, guard, hr, target] at h
  . simp [effective, guard] at h

theorem override_never_safe {r mode} (h : effective r mode ≠ r.orig) : safe (effective r mode) = false := by
  have ht := (override_only_session_post_form h).2.2.2.2
  cases he : effective r mode <;> simp_all [overrideTarget, safe]

theorem bearer_method (r : Request) : effective r .bearer = r.orig := by simp [effective]

theorem query_method_inert (cfg : Config) (r : Request) (q : Option Method) (hs : List Hook) (a : Action) :
    dispatch cfg { r with queryMethod := q } hs a = dispatch cfg r hs a := rfl

theorem safe_request_not_overridden {r mode} (h : safe r.orig = true) : effective r mode = r.orig := by
  by_cases e : effective r mode = r.orig; . exact e
  . have hp := (override_only_session_post_form e).2.1; simp [hp, safe] at h

theorem safe_handlers_no_write {r mode hs a} (h : safe r.orig = true)
    (contract : ∀ m ctx, safe m = true → a.writes m ctx = false) :
    Event.write ∉ (finish hs a (effective r mode)).1 := by
  have hm := safe_request_not_overridden (mode := mode) h; cases hc : chain hs 0 with
  | beforeHalt resp => simp [finish, hc]
  | beforeContinue ctx => simp [finish, hc, hm, contract _ _ h]

theorem three_origin_checks {cfg r} (h : originOK cfg r) :
    (r.origin ≠ none ∨ r.fetchSite ≠ none) ∧
    (∀ s, r.fetchSite = some s → s = "same-origin") ∧
    (∀ o, r.origin = some o → o = cfg.canonical) := by
  refine .intro h.1 (.intro ?_ ?_) <;> intro x hx; (. simpa [hx] using h.2.1); . simpa [hx] using h.2.2

theorem duplicate_header_ambiguous {r} (h : r.headerTokens.length > 1) : ambiguous r := Or.inl h
theorem duplicate_form_ambiguous {r} (h : (bodyTokens r).length > 1) : ambiguous r := Or.inr (Or.inl h)
theorem coalesced_header_ambiguous {r xs b} (ht : xs ∈ r.headerTokens) (hb : b ∈ xs)
    (h : separator b = true) : ambiguous r :=
  Or.inr (Or.inr (Or.inl (List.any_eq_true.mpr ⟨xs, ht, List.any_eq_true.mpr ⟨b, hb, h⟩⟩)))

theorem conflicting_tokens_ambiguous {r h f} (hh : r.headerTokens.head? = some h)
    (hf : (bodyTokens r).head? = some f) (hne : h ≠ f) : ambiguous r := by
  exact Or.inr (Or.inr (Or.inr (by simpa [hh, hf] using hne)))

theorem ambiguous_mutating_400 {cfg r m} (hc : r.cookieOK = true) (ho : originOK cfg r)
    (hm : mutating r m) (ha : ambiguous r) : sessionGate cfg r m = some 400 := by simp [sessionGate, hc, hm, ho, ha]

theorem session_gate_sound {cfg r m} (hm : mutating r m) (h : sessionGate cfg r m = none) :
    originOK cfg r ∧ maskedOK cfg r = true := by
  unfold sessionGate at h; simp only [hm, ite_true] at h; repeat (split at h <;> simp_all)

theorem masked_verification_sound {cfg r} (h : maskedOK cfg r = true) :
    ∃ token, (r.headerTokens.head?.or (bodyTokens r).head?).bind cfg.decodeToken = some token ∧
      token.length = 64 ∧ cfg.subkey.length = 32 ∧ cfg.sid ≠ [] ∧
      cfg.checkMaskedMac cfg.subkey cfg.sid token = true := by
  unfold maskedOK at h; split at h; (. contradiction); . rename_i token ht; simp_all [Bool.and_eq_true]

theorem bearer_trace {cfg r hs a} (hc : Consistent cfg) (hb : cfg.scope r.path = .bearer) :
    dispatch cfg r hs a = record [.headers] (if !r.headersOK then ([], 400) else
      record [.pathAuthMode .bearer, .preBodyGate, .route r.orig] (match cfg.route r.path r.orig with
        | none => ([], 404)
        | some _ => record [.authCsrfGate] (bearerGate r (fun () => finish hs a r.orig)))) := by
  cases hr : cfg.route r.path r.orig with
  | none => simp [dispatch, routeStage, hb, hr, bearer_method, preBodyGate, preParse, record]
  | some policy => have hp : policy = .bearer := (hc _ _ _ hr).symm.trans hb; simp [dispatch, routeStage, hb, hr, hp,
      bearer_method, preBodyGate, preParse, authCsrfGate, record]

theorem bearer_never_reads_cookie {cfg r hs a} (hc : Consistent cfg) (hb : cfg.scope r.path = .bearer) :
    Event.cookie ∉ (dispatch cfg r hs a).1 := by
  rw [bearer_trace hc hb]
  have hfinish : Event.cookie ∉ (finish hs a r.orig).1 := by unfold finish; split <;> simp
  cases r.headersOK <;> cases cfg.route r.path r.orig <;> cases ha : r.bearerOK <;> simp [bearerGate, ha, record]
  by_cases hm : r.media = .other <;> cases r.parsedOK <;> simp [hm, hfinish]

theorem bearer_parse_post_auth {cfg r hs a} (hc : Consistent cfg) (hb : cfg.scope r.path = .bearer)
    (h : Event.parseBody ∈ (dispatch cfg r hs a).1) :
    r.bearerOK = true ∧ ∃ pre post, (dispatch cfg r hs a).1 = pre ++ [.bearerVerified, .parseBody] ++ post := by
  rw [bearer_trace hc hb] at h |-
  have hfinish : Event.parseBody ∉ (finish hs a r.orig).1 := by unfold finish; split <;> simp
  cases hh : r.headersOK <;> cases hr : cfg.route r.path r.orig <;> cases ha : r.bearerOK <;>
    simp [hh, hr, bearerGate, ha, record] at h ⊢
  by_cases hm : r.media = .other; . simp [hm, hfinish] at h
  · refine ⟨[.headers, .pathAuthMode .bearer, .preBodyGate, .route r.orig, .authCsrfGate],
      if r.parsedOK then (finish hs a r.orig).1 else [], ?_⟩
    cases r.parsedOK <;> simp [hm]

theorem prebody_no_action {cfg r mode next} (h : Event.action ∉ (next ()).1) :
    Event.action ∉ (preBodyGate cfg r mode next).1 := by
  by_cases hp : preParse r mode
  · by_cases hf : ¬ originOK cfg r ∨ r.cookieOK = false <;>
      cases hr : r.parsedOK <;> simp [preBodyGate, hp, hf, hr, record, h]
  . simp [preBodyGate, hp, record, h]

theorem session_action_passes_both {cfg r hs a} (hc : Consistent cfg)
    (hsession : cfg.scope r.path = .session) (hm : mutating r (effective r .session))
    (h : Event.action ∈ (dispatch cfg r hs a).1) : originOK cfg r ∧ maskedOK cfg r = true := by
  cases hg : sessionGate cfg r (effective r .session) with
  | none => exact session_gate_sound hm hg
  | some code =>
    have noAction : Event.action ∉ (routeStage cfg r (effective r .session)
        (fun () => finish hs a (effective r .session))).1 := by
      cases hr : cfg.route r.path (effective r .session) with
      | none => simp [routeStage, hr, record]
      | some p => have hp : p = .session := (hc _ _ _ hr).symm.trans hsession; simp [routeStage, hr, hp, authCsrfGate,
          hg, record]
    cases hh : r.headersOK with
    | false => simp [dispatch, hh, record] at h
    | true =>
      simp only [dispatch, hh, Bool.not_true, Bool.false_eq_true, ite_false, hsession] at h
      exact False.elim ((List.mem_cons.mp h).elim (by intro he; cases he) (prebody_no_action noAction))

-- Earlier independent gates may reject first (e.g. bad Origin or no route).
theorem ambiguous_dispatch_400 {cfg r hs a} (hsession : cfg.scope r.path = .session)
    (hr : cfg.route r.path (effective r .session) = some .session) (hh : r.headersOK = true)
    (hc : r.cookieOK = true) (ho : originOK cfg r) (hm : mutating r (effective r .session))
    (ha : ambiguous r) : (dispatch cfg r hs a).2 = 400 := by
  have hg := ambiguous_mutating_400 hc ho hm ha
  by_cases hp : preParse r .session <;> cases hb : r.parsedOK <;>
    simp [dispatch, routeStage, preBodyGate, authCsrfGate, record, hsession, hr, hh, hc, ho, hg, hp, hb]

end PipelineCsrfMethodSafety

-- M3. Input keys are already percent-decoded and UTF-8 checked. Only form and
-- query use this parser; the JSON unique-key decoder is a separate boundary.
namespace StrongParamsAndNamespaceSafety

abbrev Key := List Char
abbrev Fields := List (Key × String)
abbrev RawParams := Key → List String

def normalize : Key → Key
  | 'u' :: '-' :: k => k
  | k => k

def spellingConflict (a b : Key) : Bool := normalize a == normalize b && a != b
def conflict (fields : Fields) : Bool :=
  fields.any (fun a => fields.any (fun b => spellingConflict a.1 b.1))
def values (fields : Fields) (k : Key) : List String :=
  (fields.filterMap fun (raw, value) => if normalize raw = k then some value else none)
def parse (fields : Fields) : Except Nat RawParams :=
  if conflict fields ∨ (values fields "_csrf".toList).length > 1 ∨
      (values fields "_method".toList).length > 1 then .error 400 else .ok (values fields)
def scalar (vals : List String) : Except Nat (Option String) :=
  match vals with | [] => .ok none | [v] => .ok (some v) | _ :: _ :: _ => .error 400

-- Per-operation opt-in keys, with a separate hard exclusion for protected fields.
def permit (raw : RawParams) (allowed deny : List Key) : RawParams :=
  fun k => if k ∈ allowed ∧ k ∉ deny then raw k else []

def permitScalar (raw : RawParams) (allowed deny : List Key) (k : Key) :=
  scalar (permit raw allowed deny k)

abbrev ParamLookup (V : Type) := String → Option V

def insertParam (params : ParamLookup V) (key : String) (value : V) : ParamLookup V :=
  fun k => if k = key then some value else params k

def resolvePathParam (path : ParamLookup V) (k : String) : Option V := path k

def resolveParam (path query body : ParamLookup V) (k : String) : Option V :=
  (resolvePathParam path k).or ((query k).or (body k))

theorem one_prefix (k : Key) : normalize ('u' :: '-' :: k) = k := rfl

theorem distinct_spellings_400 {fields a b} (ha : a ∈ fields) (hb : b ∈ fields)
    (hk : normalize a.1 = normalize b.1) (hn : a.1 ≠ b.1) : parse fields = .error 400 := by
  have h : conflict fields = true := List.any_eq_true.mpr
    ⟨a, ha, List.any_eq_true.mpr ⟨b, hb, by simp [spellingConflict, hk, hn]⟩⟩
  simp [parse, h]

theorem prefixed_and_plain_400 {fields k a b} (ha : ('u' :: '-' :: k, a) ∈ fields)
    (hb : (k, b) ∈ fields) (plain : normalize k = k) : parse fields = .error 400 := by
  apply distinct_spellings_400 ha hb (by exact plain.symm); intro h; have hl := congrArg List.length h
  simp at hl; omega

theorem duplicate_control_400 {fields} (h : (values fields "_csrf".toList).length > 1 ∨
    (values fields "_method".toList).length > 1) : parse fields = .error 400 := by exact ite_eq_left (Or.inr h)

theorem scalar_ambiguity_400 {vs} (h : vs.length > 1) : scalar vs = .error 400 := by
  cases vs with
  | nil => simp at h
  | cons a tail => cases tail <;> simp_all [scalar]

theorem permitted_domain {raw allowed deny k} (h : permit raw allowed deny k ≠ []) :
    k ∈ allowed ∧ k ∉ deny ∧ permit raw allowed deny k = raw k := by
  by_cases ok : k ∈ allowed ∧ k ∉ deny
  (. exact .intro ok.1 (.intro ok.2 (by simp [permit, ok]))); . simp [permit, ok] at h

theorem protected_absent {raw allowed deny k} (h : k ∈ deny) :
    permit raw allowed deny k = [] := by simp [permit, h]

theorem unpermitted_absent {raw allowed deny k} (h : k ∉ allowed) :
    permit raw allowed deny k = [] := by simp [permit, h]

theorem permit_scalar_rejects_multiple {raw : RawParams} {allowed deny k}
    (ha : k ∈ allowed) (hp : k ∉ deny) (h : (raw k).length > 1) :
    permitScalar raw allowed deny k = .error 400 := by simpa [permitScalar, permit, ha, hp] using scalar_ambiguity_400 h

theorem namespace_isolation {path : ParamLookup V} {k value} (h : path k = some value)
    (query body : ParamLookup V) :
    resolvePathParam path k = some value ∧ resolveParam path query body k = some value := by
  simp [resolveParam, resolvePathParam, h]

theorem path_shadows_insertions {path : ParamLookup V} {k value} (h : path k = some value)
    (query body : ParamLookup V) (qv bv : V) :
    resolvePathParam path k = some value ∧
    resolveParam path (insertParam query k qv) (insertParam body k bv) k = some value := namespace_isolation h _ _

theorem resolve_param_falls_back {path query body : ParamLookup V} {k} (h : path k = none) :
    resolveParam path query body k = (query k).or (body k) := by simp [resolveParam, resolvePathParam, h]

end StrongParamsAndNamespaceSafety

-- M5. Nonce uniqueness is per AEAD key: epochs and worker counters must not
-- roll back or be reused under that key (restore/clone requires key rotation).
namespace ChangesetRedirectNonceSafety

inductive OpKind where | create | update | delete
  deriving DecidableEq
structure Changeset (Data : Type) where
  modelTag : String
  opKind : OpKind
  expectedVersion : Nat
  data : Data
  errors : List String := []
  valid : Bool := true

def csCast (tag : String) (op : OpKind) (version : Nat) (data : D) (errors : List String) : Changeset D :=
  ⟨tag, op, version, data, errors, errors.isEmpty⟩

def csAddError (cs : Changeset D) (err : String) : Changeset D :=
  { cs with errors := err :: cs.errors, valid := false }

def csValidate (cs : Changeset D) (validate : D → Option String) : Changeset D :=
  match validate cs.data with
  | none => cs
  | some err => csAddError cs err

def csPutChange (cs : Changeset D) (edit : D → D) : Changeset D :=
  { cs with data := edit cs.data }

inductive CsEdit (D : Type) where
  | checkData (validate : D → Option String)
  | changeData (edit : D → D)
  | recordError (err : String)

def csApply (cs : Changeset D) : CsEdit D → Changeset D
  | .checkData validate => csValidate cs validate
  | .changeData edit => csPutChange cs edit
  | .recordError err => csAddError cs err

def csChain (cs : Changeset D) (edits : List (CsEdit D)) : Changeset D :=
  edits.foldl csApply cs

def CsInv (cs : Changeset D) : Prop := cs.valid = true ↔ cs.errors = []

theorem cast_validity (tag : String) (op : OpKind) (version : Nat) (data : D) (errors : List String) :
    CsInv (csCast tag op version data errors) := by cases errors <;> simp [CsInv, csCast]

theorem cs_step_validity {cs : Changeset D} (h : CsInv cs) (edit : CsEdit D) : CsInv (csApply cs edit) := by
  cases edit with
  | checkData validate =>
    cases hv : validate cs.data with
    | none => simpa [csApply, csValidate, hv] using h
    | some err => simp [csApply, csValidate, hv, CsInv, csAddError]
  | changeData _ => exact h
  | recordError _ => simp [csApply, csAddError, CsInv]

theorem cs_chain_validity {cs : Changeset D} (h : CsInv cs) (edits : List (CsEdit D)) :
    CsInv (csChain cs edits) := by
  induction edits generalizing cs with
  | nil => exact h
  | cons edit rest ih => exact ih (cs_step_validity h edit)

theorem cs_step_keeps_invalid {cs : Changeset D} (h : cs.valid = false) (edit : CsEdit D) :
    (csApply cs edit).valid = false := by
  cases edit with
  | checkData validate => cases hv : validate cs.data <;> simp [csApply, csValidate, hv, csAddError, h]
  | changeData _ => exact h
  | recordError _ => rfl

theorem cs_chain_keeps_invalid {cs : Changeset D} (h : cs.valid = false) (edits : List (CsEdit D)) :
    (csChain cs edits).valid = false := by
  induction edits generalizing cs with
  | nil => exact h
  | cons edit rest ih => exact ih (cs_step_keeps_invalid h edit)

def writeGate (cs : Changeset D) (tag : String) (op : OpKind) : Bool :=
  cs.valid && cs.modelTag == tag && cs.opKind == op

theorem write_gate_sound {cs : Changeset D} {tag op} (h : writeGate cs tag op = true) :
    cs.valid = true ∧ cs.modelTag = tag ∧ cs.opKind = op := by
  simp [writeGate] at h; exact .intro h.1.1 (.intro h.1.2 h.2)
theorem write_rejects_invalid_or_mismatched {cs : Changeset D} {tag op}
    (h : cs.valid = false ∨ cs.modelTag ≠ tag ∨ cs.opKind ≠ op) : writeGate cs tag op = false := by
  cases hw : writeGate cs tag op; . rfl
  · obtain ⟨hv, ht, ho⟩ := write_gate_sound hw
    simp [hv, ht, ho] at h

theorem invalid_chain_blocks_write {cs : Changeset D} (h : cs.valid = false)
    (edits : List (CsEdit D)) (tag : String) (op : OpKind) :
    writeGate (csChain cs edits) tag op = false :=
  write_rejects_invalid_or_mismatched (Or.inl (cs_chain_keeps_invalid h edits))

theorem added_error_blocks_write (cs : Changeset D) (e : String) (edits : List (CsEdit D))
    (tag : String) (op : OpKind) : writeGate (csChain (csAddError cs e) edits) tag op = false :=
  invalid_chain_blocks_write rfl edits tag op

def cleanByte (b : UInt8) : Bool := b > 31 && b != 127 && b != 92
def safeLocalRedirect (u : List UInt8) : Bool :=
  decide (u.length ≤ 4096) && u.head? == some 47 && u[1]? != some 47 &&
    u[1]? != some 92 && u.all cleanByte
def redirect (u : List UInt8) := if safeLocalRedirect u then u else [47]

theorem redirect_guard_sound {u} (h : safeLocalRedirect u = true) :
    1 ≤ u.length ∧ u.length ≤ 4096 ∧ u.head? = some 47 ∧ u[1]? ≠ some 47 ∧
    u[1]? ≠ some 92 ∧ ∀ b ∈ u, b > 31 ∧ b ≠ 127 ∧ b ≠ 92 := by
  simp [safeLocalRedirect] at h
  obtain ⟨⟨⟨⟨hlen, hfirst⟩, hsecond⟩, hslash⟩, hall⟩ := h
  have hn : Not (u = []) := by intro e; simp [e] at hfirst
  refine .intro (by cases u <;> simp_all) (.intro hlen (.intro hfirst (.intro hsecond (.intro hslash ?_)))); intro b hb
  have hc := hall b hb; simp [cleanByte] at hc; exact .intro hc.1.1 (.intro hc.1.2 hc.2)

theorem fallback_safe : safeLocalRedirect [47] = true := by decide
theorem redirect_always_safe (u : List UInt8) : safeLocalRedirect (redirect u) = true := by
  unfold redirect; split; (. assumption); . exact fallback_safe

structure NonceInput where
  bootEpoch : Nat
  workerSlot : Nat
  sealSeq : Nat
  deriving DecidableEq

def fits (n : NonceInput) := n.bootEpoch < 2^31 ∧ n.workerSlot < 2^16 ∧ n.sealSeq < 2^40
-- Big-endian 32 || 16 || 48, interpreted as an unsigned integer.
def encode (n : NonceInput) := n.bootEpoch * 2^64 + n.workerSlot * 2^48 + n.sealSeq

theorem encode_fits_96 {n} (h : fits n) : encode n < 2^96 := by
  obtain ⟨he, hw, hs⟩ := h; unfold encode; omega

def nonce96 (n : NonceInput) (h : fits n) : Fin (2^96) := ⟨encode n, encode_fits_96 h⟩
def lexLt (a b : NonceInput) := a.bootEpoch < b.bootEpoch ∨ a.bootEpoch = b.bootEpoch ∧
  (a.workerSlot < b.workerSlot ∨ a.workerSlot = b.workerSlot ∧ a.sealSeq < b.sealSeq)

theorem nonce_lex_order {a b} (ha : fits a) (hb : fits b) : lexLt a b ↔ encode a < encode b := by
  obtain ⟨_, _, _⟩ := ha; obtain ⟨_, _, _⟩ := hb
  unfold lexLt encode; omega

theorem nonce_no_collision {a b} (ha : fits a) (hb : fits b) (hne : a ≠ b) :
    nonce96 a ha ≠ nonce96 b hb := by
  intro h; have he := congrArg Fin.val h
  have hab : ¬ lexLt a b := fun hl => by have := (nonce_lex_order ha hb).mp hl; change encode a = encode b at he; omega
  have hba : ¬ lexLt b a := fun hl => by have := (nonce_lex_order hb ha).mp hl; change encode a = encode b at he; omega
  apply hne; unfold lexLt at hab hba; have e : a.bootEpoch = b.bootEpoch := by omega
  have w : a.workerSlot = b.workerSlot := by omega
  have s : a.sealSeq = b.sealSeq := by omega
  cases a; cases b; simp_all

end ChangesetRedirectNonceSafety

-- M6. A migration step models the atomic recording of a successful :up.
namespace MigrationStreamJobFencingSafety

structure Migration where
  version : Nat
  checksum : String
structure History where
  maxApplied : Nat
  checksumAt : Nat → Option String
inductive MigrationErr where | duplicate | outOfOrder | drift
  deriving DecidableEq

def migrate (h : History) (prev : Option Nat) (m : Migration) : Except MigrationErr History :=
  if prev = some m.version then .error .duplicate
  else if prev.any (fun v => m.version < v) then .error .outOfOrder
  else match h.checksumAt m.version with
    | some old => if old = m.checksum then .ok h else .error .drift
    | none => if m.version ≤ h.maxApplied then .error .outOfOrder else
      .ok ⟨m.version, fun v => if v = m.version then some m.checksum else h.checksumAt v⟩

def migrateAll (h : History) (prev : Option Nat) : List Migration → Except MigrationErr History
  | [] => .ok h
  | m :: ms => match migrate h prev m with
    | .error e => .error e
    | .ok next => migrateAll next (some m.version) ms

def Ascending (prev : Option Nat) : List Migration → Prop
  | [] => True
  | m :: ms => (∀ v, prev = some v → v < m.version) ∧ Ascending (some m.version) ms

theorem migration_duplicate (h : History) (m : Migration) : migrate h (some m.version) m = .error .duplicate := by
  simp [migrate]
theorem migration_old_unseen {h prev m} (hu : h.checksumAt m.version = none) (hv : m.version ≤ h.maxApplied) :
    ∃ e, migrate h prev m = .error e := by
  by_cases same : prev = some m.version; . exact .intro (.duplicate) (by simp [migrate, same])
  by_cases old : prev.any (fun v => m.version < v) = true <;> exact
    ⟨.outOfOrder, by simp [migrate, same, old, hu, hv]⟩
theorem migration_batch_order {h v m} (hv : m.version < v) :
    migrate h (some v) m = .error .outOfOrder := by
  have hn : Not (v = m.version) := by omega
  simp [migrate, hn, hv]
theorem migration_drift {h prev m old} (ho : h.checksumAt m.version = some old) (hne : old ≠ m.checksum) :
    ∃ e, migrate h prev m = .error e := by
  unfold migrate; split <;> try exact .intro _ rfl
  split <;> simp [ho, hne]
theorem successful_batch_strictly_ascending {h prev ms next} (ok : migrateAll h prev ms = .ok next) :
    Ascending prev ms := by
  induction ms generalizing h prev with
  | nil => trivial
  | cons m ms ih =>
    unfold migrateAll at ok; split at ok
    · contradiction
    · rename_i state step
      refine ⟨?_, ih ok⟩
      intro v hv
      by_cases he : v = m.version
      · simp [hv, he, migrate] at step
      by_cases hl : m.version < v
      · simp [hv, he, hl, migrate] at step
      omega

theorem migration_rerun {ms h prev} (order : Ascending prev ms)
    (known : ∀ m ∈ ms, h.checksumAt m.version = some m.checksum) : migrateAll h prev ms = .ok h := by
  induction ms generalizing prev with
  | nil => rfl
  | cons m ms ih =>
    obtain ⟨lt, rest⟩ := order
    have step : migrate h prev m = .ok h := by
      have hm := known m (by simp); cases prev with
      | none => simp [migrate, hm]
      | some v =>
        have hv := lt v rfl; have ne : Not (v = m.version) := by omega
        have nlt : Not (m.version < v) := by omega
        simp [migrate, ne, nlt, hm]
    simpa only [migrateAll, step] using ih rest (fun x hx => known x (List.mem_cons_of_mem m hx))

-- Per-channel sequence abstraction: the ring stores every op in its interval.
-- Receiving a noncontiguous op or observing a newer DB watermark re-anchors it.
structure Channel where
  brokerSeq : Nat
  ringOldest : Option Nat
structure Subscriber where
  lastSent : Nat
  gapPending : Bool := false
  authorized : Bool := true

def SubSyncInv (ch : Channel) (s : Subscriber) : Prop :=
  s.authorized = true → s.gapPending = false → s.lastSent ≥ ch.brokerSeq

def reanchor (watermark : Nat) (s : Subscriber) : Channel × Subscriber × Bool :=
  (⟨watermark, none⟩, { s with gapPending := s.gapPending || s.lastSent < watermark }, false)
def receive (b : Channel) (s : Subscriber) (seq watermark : Nat) : Channel × Subscriber × Bool :=
  if seq ≤ b.brokerSeq then (b, s, false)
  else if seq > b.brokerSeq + 1 then reanchor (max seq watermark) s
  else
    let ring : Channel := ⟨seq, some (max (b.ringOldest.getD seq) (seq - 255))⟩
    if s.authorized ∧ !s.gapPending ∧ seq = s.lastSent + 1 then
      (ring, { s with lastSent := seq }, true)
    else (ring, s, false)

def sweep (b : Channel) (s : Subscriber) (watermark : Nat) : Channel × Subscriber × Bool :=
  if b.brokerSeq < watermark then reanchor watermark s else (b, s, false)

theorem reanchor_sync (watermark : Nat) (s : Subscriber) :
    SubSyncInv (reanchor watermark s).1 (reanchor watermark s).2.1 := by
  intro _ gap; have h : Not (s.lastSent < watermark) := by simpa [reanchor] using (Bool.or_eq_false_iff.mp gap).2
  exact Nat.le_of_not_gt h

theorem receive_sync {b s} (inv : SubSyncInv b s) (seq w : Nat) :
    SubSyncInv (receive b s seq w).1 (receive b s seq w).2.1 := by
  unfold receive; split; (. exact inv); split; (. exact reanchor_sync _ _); split; . intro _ _; exact Nat.le_refl _
  · rename_i newer contiguous skip
    intro auth gap; change s.gapPending = false at gap; have hs := inv auth gap
    have ne : Not (seq = s.lastSent + 1) := fun he => skip (.intro auth (.intro (by simp [gap]) he))
    show seq <= s.lastSent; omega

theorem sweep_sync {b s} (inv : SubSyncInv b s) (w : Nat) :
    SubSyncInv (sweep b s w).1 (sweep b s w).2.1 := by unfold sweep; split; (. exact reanchor_sync _ _); . exact inv

theorem sweep_detects_missed_commit {b s watermark} (h : b.brokerSeq < watermark)
    (hs : s.lastSent < watermark) :
    sweep b s watermark = (⟨watermark, none⟩, { s with gapPending := true }, false) := by
  simp [sweep, reanchor, h, hs]
theorem duplicate_op_dropped {b s seq watermark} (h : seq ≤ b.brokerSeq) :
    receive b s seq watermark = (b, s, false) := by simp [receive, h]
theorem gap_reanchors {b s seq watermark} (hg : seq > b.brokerSeq + 1) (hw : seq ≤ watermark)
    (behind : s.lastSent < watermark) :
    receive b s seq watermark = (⟨watermark, none⟩, { s with gapPending := true }, false) := by
  have hn : Not (seq <= b.brokerSeq) := by omega
  simp [receive, hg, hw, hn, reanchor, behind, Nat.max_eq_right]
theorem gap_sticky {b s seq w} (h : s.gapPending = true) :
    (receive b s seq w).2.1.gapPending = true ∧ (receive b s seq w).2.2 = false := by
  unfold receive; split <;> try exact .intro h rfl
  split <;> simp [reanchor, h]
theorem patch_only_contiguous_authorized {b s seq w} (h : (receive b s seq w).2.2 = true) :
    seq = b.brokerSeq + 1 ∧ seq = s.lastSent + 1 ∧ s.authorized = true ∧ s.gapPending = false := by
  unfold receive at h; split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i hd hg deliver; exact .intro (by omega) (.intro deliver.2.2 (.intro deliver.1 (by simpa using deliver.2.1)))

-- Typed broker input: removal has no payload, every other operation carries a
-- materialized fragment, and the target is a single canonical user ID.
def userTarget : List UInt8 → Bool
  | 117 :: 45 :: rest => !rest.isEmpty && rest.length ≤ 64 &&
      rest.all (fun b => (97 ≤ b && b ≤ 122) || (48 ≤ b && b ≤ 57) || b == 95 || b == 45)
  | _ => false

open SafeHtmlEmbedStateMachine (SafeHtmlFragment)
inductive Patch where
  | append (f : SafeHtmlFragment) | prepend (f : SafeHtmlFragment)
  | replace (f : SafeHtmlFragment) | update (f : SafeHtmlFragment) | remove
structure StreamOp where
  seq : Nat
  target : { bytes : List UInt8 // userTarget bytes = true }
  patch : Patch

def receiveOp (b : Channel) (s : Subscriber) (op : StreamOp) (watermark : Nat) :=
  receive b s op.seq watermark

theorem contiguous_op_delivered_or_covered {b s op w} (inv : SubSyncInv b s)
    (auth : s.authorized = true) (gap : s.gapPending = false) (next : op.seq = b.brokerSeq + 1) :
    let result := receiveOp b s op w
    result.1.brokerSeq = op.seq ∧
      ((s.lastSent = b.brokerSeq ∧ result.2 = ({ s with lastSent := op.seq }, true)) ∨
       (s.lastSent > b.brokerSeq ∧ result.2 = (s, false) ∧ op.seq ≤ s.lastSent)) := by
  have hs := inv auth gap; have hd : Not (op.seq <= b.brokerSeq) := by omega
  have hg : Not (op.seq > b.brokerSeq + 1) := by omega
  simp only [receiveOp, receive, hd, hg, ite_false]; by_cases eq : s.lastSent = b.brokerSeq
  · have deliver : op.seq = s.lastSent + 1 := by omega
    simp [auth, gap, eq, deliver]
  · have covered : op.seq ≤ s.lastSent := by omega
    have ahead : s.lastSent > b.brokerSeq := by omega
    have skip : Not (op.seq = s.lastSent + 1) := by omega
    simp [auth, gap, eq, skip, ahead, covered]

theorem patch_delivery_fenced {b s op w} (h : (receiveOp b s op w).2.2 = true) :
    s.authorized = true ∧ s.gapPending = false ∧ userTarget op.target.val = true := by
  have guard := (patch_only_contiguous_authorized h).2.2; exact .intro guard.1 (.intro guard.2 op.target.property)

def ringCovers (b : Channel) (after : Nat) : Bool := b.ringOldest.any (fun oldest => oldest ≤ after + 1)
inductive Attach where | equal | ahead | replay (first last : Nat) | resync (minSnapSeq : Nat)
  deriving DecidableEq

def cursorCase (b : Channel) (after : Nat) : Attach :=
  if after = b.brokerSeq then .equal else if after > b.brokerSeq then .ahead
  else if ringCovers b after then .replay (after + 1) b.brokerSeq else .resync b.brokerSeq

theorem attach_equal {b after} : cursorCase b after = .equal ↔ after = b.brokerSeq := by
  unfold cursorCase; split <;> try simp_all
  split <;> try simp_all
  split <;> simp_all
theorem attach_ahead {b after} : cursorCase b after = .ahead ↔ after > b.brokerSeq := by
  by_cases he : after = b.brokerSeq <;> by_cases hg : after > b.brokerSeq <;>
    cases hr : ringCovers b after <;> simp_all [cursorCase]
theorem attach_replays_exact_range {b after first last} : cursorCase b after = .replay first last ↔
    after < b.brokerSeq ∧ ringCovers b after = true ∧ first = after + 1 ∧ last = b.brokerSeq := by
  unfold cursorCase; split; (. simp_all); split; (. simp_all <;> omega); split <;> simp_all <;> omega
theorem attach_resync_if_outside_ring {b after minSnap} : cursorCase b after = .resync minSnap ↔
    after < b.brokerSeq ∧ ringCovers b after = false ∧ minSnap = b.brokerSeq := by
  unfold cursorCase; split; (. simp_all); split; (. simp_all <;> omega); split <;> simp_all <;> omega
theorem attach_cases_exhaustive (b : Channel) (after : Nat) :
    cursorCase b after = .equal ∨ cursorCase b after = .ahead ∨
    cursorCase b after = .replay (after + 1) b.brokerSeq ∨ cursorCase b after = .resync b.brokerSeq := by
  unfold cursorCase; split; (. exact Or.inl rfl); split; (. exact Or.inr (Or.inl rfl)); split <;> simp
theorem ahead_subscriber_skips_catchup {b s seq w} (h : seq ≤ s.lastSent) :
    (receive b s seq w).2.2 = false := by
  cases hp : (receive b s seq w).2.2; (. rfl); . have := (patch_only_contiguous_authorized hp).2.1; omega

def resume (after : Nat) : Attach → Subscriber
  | .equal | .ahead => ⟨after, false, true⟩
  | .replay _ last => ⟨last, false, true⟩
  | .resync _ => ⟨after, true, true⟩

theorem resume_sync (b : Channel) (after : Nat) : SubSyncInv b (resume after (cursorCase b after)) := by
  rcases attach_cases_exhaustive b after with he | ha | hr | hg
  . simpa [he, resume, SubSyncInv] using (Nat.le_of_eq (attach_equal.mp he).symm)
  (. simpa [ha, resume, SubSyncInv] using (Nat.le_of_lt (attach_ahead.mp ha))); . simp [hr, resume, SubSyncInv]
  . simp [hg, resume, SubSyncInv]

theorem snapshot_retry_resumes_if_covered {b after} (h : after ≥ b.brokerSeq ∨ ringCovers b after = true) :
    (resume after (cursorCase b after)).gapPending = false := by
  rcases attach_cases_exhaustive b after with he | ha | hr | hg; (. simp [he, resume]); . simp [ha, resume]
  . simp [hr, resume]
  · obtain ⟨behind, uncovered, _⟩ := attach_resync_if_outside_ring.mp hg
    exact False.elim (h.elim (by omega) (by simp [uncovered]))

-- Each failed retry reads a snapshot at or above the previous floor and faces a
-- broker that has moved beyond that snapshot and no longer has its replay range.
inductive ResyncRetries : Nat → List Channel → Nat → Prop where
  | finished : ResyncRetries floor [] floor
  | retry (snapshot : Nat) :
      floor ≤ snapshot → cursorCase ch snapshot = .resync next →
      ResyncRetries next rest last → ResyncRetries floor (ch :: rest) last

theorem resync_floor_advances {b floor snapshot next} (fresh : floor ≤ snapshot)
    (retry : cursorCase b snapshot = .resync next) : floor < next := by
  obtain ⟨behind, _, seq⟩ := attach_resync_if_outside_ring.mp retry
  omega

theorem resync_retries_bounded {floor channels last} (h : ResyncRetries floor channels last) :
    floor + channels.length ≤ last := by
  induction h with
  | finished => simp
  | retry _ fresh retry _ ih => have := resync_floor_advances fresh retry; simp only [List.length_cons]; omega

structure Principal where
  uid : Nat
  epoch : Nat
  sid : String
structure Broker where
  minEpoch : Nat → Nat
  revoked : List String
  active : List Principal

def allowed (b : Broker) (p : Principal) : Bool := p.epoch ≥ b.minEpoch p.uid && !b.revoked.contains p.sid
def revoke (b : Broker) (uid minEp : Nat) (sid : Option String) : Broker :=
  let next := { b with minEpoch := fun u => if u = uid then max (b.minEpoch u) minEp else b.minEpoch u,
                       revoked := sid.toList ++ b.revoked }
  { next with active := b.active.filter (allowed next) }
-- The grant is already authenticated, single-use and bound to p, channel and cursor.
def streamAttach (b : Broker) (c : Channel) (p : Principal) (after : Nat) : Option (Attach × Subscriber × Broker) :=
  if allowed b p then
    let result := cursorCase c after
    some (result, resume after result, { b with active := p :: b.active })
  else none

def streamRevoke (b : Broker) (s : Subscriber) (p : Principal) (uid minEp : Nat) (sid : Option String) :
    Broker × Subscriber :=
  let next := revoke b uid minEp sid
  (next, { s with authorized := s.authorized && allowed next p })

theorem stream_attach_sync {b c p after result s next} (h : streamAttach b c p after = some (result, s, next)) :
    SubSyncInv c s := by unfold streamAttach at h; split at h; (. cases h; exact resume_sync c after); . contradiction

theorem stream_revoke_sync {b c s p uid minEp sid} (inv : SubSyncInv c s) :
    SubSyncInv c (streamRevoke b s p uid minEp sid).2 := by
  intro auth gap; change (s.authorized && allowed (revoke b uid minEp sid) p) = true at auth
  simp only [Bool.and_eq_true] at auth; exact inv auth.1 gap

inductive SubReachable : Broker → Channel → Principal → Subscriber → Prop where
  | attached : streamAttach b c p after = some (result, s, next) → SubReachable next c p s
  | received (seq w : Nat) : SubReachable b c p s →
      SubReachable b (receive c s seq w).1 p (receive c s seq w).2.1
  | swept (w : Nat) : SubReachable b c p s → SubReachable b (sweep c s w).1 p (sweep c s w).2.1
  | revoked (uid minEp : Nat) (sid : Option String) : SubReachable b c p s →
      SubReachable (streamRevoke b s p uid minEp sid).1 c p (streamRevoke b s p uid minEp sid).2

theorem reachable_sub_sync {b c p s} (h : SubReachable b c p s) : SubSyncInv c s := by
  induction h with
  | attached h => exact stream_attach_sync h
  | received seq w _ ih => exact receive_sync ih seq w
  | swept w _ ih => exact sweep_sync ih w
  | revoked _ _ _ _ ih => exact stream_revoke_sync ih

theorem stale_epoch_denied {b uid minEp sid p} (hu : p.uid = uid) (he : p.epoch < minEp) :
    allowed (revoke b uid minEp sid) p = false := by
  have hl : p.epoch < max (b.minEpoch uid) minEp := by omega
  simp [allowed, revoke, hu, show Not (max (b.minEpoch uid) minEp <= p.epoch) by omega]
theorem revoked_sid_denied (b : Broker) (uid minEp : Nat) (p : Principal) :
    allowed (revoke b uid minEp (some p.sid)) p = false := by simp [allowed, revoke]
theorem revoke_disconnects {b uid minEp sid p} (h : allowed (revoke b uid minEp sid) p = false) :
    p ∉ (revoke b uid minEp sid).active := by
  have hf : p ∈ (revoke b uid minEp sid).active → allowed (revoke b uid minEp sid) p = true :=
    fun hm => (List.mem_filter.mp hm).2
  simp [h] at hf; exact hf

theorem revoke_fences_inflight {b uid minEp sid p} (h : sid = some p.sid ∨ (p.uid = uid ∧ p.epoch < minEp))
    (c : Channel) (after : Nat) :
    p ∉ (revoke b uid minEp sid).active ∧ streamAttach (revoke b uid minEp sid) c p after = none := by
  have denied : allowed (revoke b uid minEp sid) p = false :=
    h.elim (fun hs => hs ▸ revoked_sid_denied b uid minEp p) (fun he => stale_epoch_denied he.1 he.2)
  exact .intro (revoke_disconnects denied) (by simp [streamAttach, denied])

theorem stream_revoke_fences_patches {b s p uid minEp sid} (denied : allowed (revoke b uid minEp sid) p = false)
    (c : Channel) (op : StreamOp) (w : Nat) :
    (receiveOp c (streamRevoke b s p uid minEp sid).2 op w).2.2 = false := by
  cases h : (receiveOp c (streamRevoke b s p uid minEp sid).2 op w).2.2; . rfl
  . have auth := (patch_delivery_fenced h).1; simp [streamRevoke, denied] at auth

inductive Status where | pending | running | done | dlq
  deriving DecidableEq
structure Job where
  status : Status
  attempts : Nat
  maxAttempts : Nat
  leaseEpoch : Nat
  leaseUntil : Nat
  runAt : Nat

def claimable (j : Job) (now : Nat) : Prop :=
  (j.status = .pending ∧ j.runAt ≤ now) ∨ (j.status = .running ∧ j.leaseUntil < now)
instance (j : Job) (now : Nat) : Decidable (claimable j now) := by unfold claimable; infer_instance

def claim (j : Job) (now lease : Nat) : Option Job :=
  if claimable j now then
    if j.attempts < j.maxAttempts then
      some { j with status := .running, attempts := j.attempts + 1, leaseEpoch := j.leaseEpoch + 1,
                    leaseUntil := now + lease }
    else some { j with status := .dlq }
  else none

inductive JobOp where | renew (lease : Nat) | complete | retry (delay : Nat) | dlq

def workerWrite (j : Job) (expected now : Nat) (op : JobOp) : Option Job :=
  if j.status = .running ∧ j.leaseEpoch = expected ∧ now ≤ j.leaseUntil then
    some (match op with
      | .renew lease => { j with leaseUntil := now + lease }
      | .complete => { j with status := .done }
      | .retry delay => { j with status := .pending, runAt := now + delay }
      | .dlq => { j with status := .dlq })
  else none

theorem claim_exhausted_dlq {j now lease} (hd : claimable j now) (h : j.attempts ≥ j.maxAttempts) :
    claim j now lease = some { j with status := .dlq } := by
  simp [claim, hd, show Not (j.attempts < j.maxAttempts) by omega]
theorem claim_increments_both {j now lease next} (h : claim j now lease = some next) (hr : next.status = .running) :
    j.attempts < j.maxAttempts ∧ next.attempts = j.attempts + 1 ∧ next.leaseEpoch = j.leaseEpoch + 1 := by
  unfold claim at h; split at h <;> try contradiction
  split at h <;> cases h <;> simp_all
theorem worker_write_fence {j expected now op} (h : workerWrite j expected now op ≠ none) :
    j.status = .running ∧ j.leaseEpoch = expected ∧ now ≤ j.leaseUntil := by
  unfold workerWrite at h; split at h <;> simp_all
theorem expired_worker_rejected {j expected now} (h : now > j.leaseUntil) (op : JobOp) :
    workerWrite j expected now op = none := by
  have hn : Not (now <= j.leaseUntil) := by omega
  simp [workerWrite, hn]
theorem superseded_worker_rejected {j expected now} (h : expected < j.leaseEpoch) (op : JobOp) :
    workerWrite j expected now op = none := by
  have hn : Not (j.leaseEpoch = expected) := by omega
  simp [workerWrite, hn]

end MigrationStreamJobFencingSafety

-- =============================================================================
-- M7: Universal Capability Attenuation, Touch Mask Separation & Route Bounds
-- =============================================================================
namespace UniversalCapRouteSafety

def CAP_ALL : Nat := 1023
def CAP_DB_READ : Nat := 1
def CAP_DB_WRITE : Nat := 2
def CAP_NET_SYNC : Nat := 4
def CAP_DISPLAY : Nat := 8
def CAP_HAPTIC : Nat := 16
def CAP_SHARE : Nat := 32
def CAP_CLIPBOARD : Nat := 64
def CAP_OPEN_URL : Nat := 128
def CAP_TIMER : Nat := 256
def CAP_CONSOLE : Nat := 512

def AM_CAP_TIMER : Nat := 1
def AM_CAP_LOG : Nat := 2
def AM_CAP_HAPTIC : Nat := 4
def AM_CAP_NET : Nat := 8
def AM_CAP_STORAGE : Nat := 16
def AM_CAP_NATIVE : Nat := 32

def capAttenuate (parent allow : Nat) : Nat :=
  (parent &&& (allow &&& CAP_ALL))

def hasBit (m b : Nat) : Bool :=
  (m &&& b) != 0

def capsToTouchMask (caps hostPolicy : Nat) : Nat :=
  let b0 := if hasBit caps CAP_TIMER then AM_CAP_TIMER else 0
  let b1 := if hasBit caps CAP_CONSOLE then AM_CAP_LOG else 0
  let b2 := if hasBit caps CAP_HAPTIC then AM_CAP_HAPTIC else 0
  let b3 := if hasBit caps CAP_NET_SYNC then AM_CAP_NET else 0
  let b4 := if hasBit caps CAP_DB_WRITE then AM_CAP_STORAGE else 0
  let natReq := CAP_SHARE ||| CAP_CLIPBOARD ||| CAP_OPEN_URL
  let b5 := if hasBit caps natReq then AM_CAP_NATIVE else 0
  let translated := b0 ||| b1 ||| b2 ||| b3 ||| b4 ||| b5
  translated &&& hostPolicy

def SYNC_MAX_ID : Nat := 4503599627370495

def validCrossPlatformId (n : Nat) : Bool :=
  decide (n ≤ SYNC_MAX_ID)

theorem attenuate_never_widens (parent allow : Nat) :
    (capAttenuate parent allow &&& parent) = capAttenuate parent allow := by
  unfold capAttenuate; apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and]; cases parent.testBit i <;> simp

theorem attenuate_idempotent (parent allow : Nat) :
    capAttenuate (capAttenuate parent allow) allow = capAttenuate parent allow := by
  unfold capAttenuate; apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and]

theorem attenuate_zero_denies_all (parent : Nat) :
    capAttenuate parent 0 = 0 := by simp [capAttenuate]

theorem read_only_never_grants_touch_storage (hostPolicy : Nat) :
    hasBit (capsToTouchMask CAP_DB_READ hostPolicy) AM_CAP_STORAGE = false := by
  simp [capsToTouchMask, hasBit, CAP_DB_READ, CAP_TIMER, CAP_CONSOLE, CAP_HAPTIC,
        CAP_NET_SYNC, CAP_DB_WRITE, CAP_SHARE, CAP_CLIPBOARD, CAP_OPEN_URL, AM_CAP_STORAGE]

theorem touch_mask_bounded_by_host_policy (caps hostPolicy : Nat) :
    (capsToTouchMask caps hostPolicy &&& hostPolicy) = capsToTouchMask caps hostPolicy := by
  unfold capsToTouchMask; dsimp only; apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and]

theorem cross_platform_id_within_js_and_imob (n : Nat) (h : validCrossPlatformId n = true) :
    n ≤ 9007199254740991 ∧ n ≤ 288230376151711743 := by
  have h1 : n <= SYNC_MAX_ID := of_decide_eq_true h; unfold SYNC_MAX_ID at h1; omega

theorem cross_platform_id_rejects_2_52 :
    validCrossPlatformId 4503599627370496 = false := by
  decide

end UniversalCapRouteSafety

-- =============================================================================
-- M8: Universal 3-State Generation-Qualified SyncCursor Safety
-- =============================================================================
namespace UniversalSyncCursorSafety

def SYNC_MAX_SEQ : Nat := 4503599627370495

inductive SyncState where
  | live
  | needsResync (targetGen minSeq : Nat)
  | revoked
  deriving DecidableEq

structure SyncCursor where
  channel : String
  lastSeq : Nat
  dbGen : Nat
  state : SyncState
  deriving DecidableEq

inductive SyncEv where
  | keepalive
  | revoked
  | invalid
  | resync (ch : String) (minGen minSeq : Nat)
  | delta (ch : String) (gen seq : Nat)

def resyncMax (g1 s1 g2 s2 : Nat) : SyncState :=
  if g2 > g1 then .needsResync g2 s2
  else if g2 = g1 then .needsResync g1 (if s2 > s1 then s2 else s1)
  else .needsResync g1 s1

def advance (c : SyncCursor) (ev : SyncEv) : SyncCursor × Bool :=
  match ev with
  | .keepalive => (c, false)
  | .revoked => ({ c with state := .revoked }, false)
  | .invalid =>
    match c.state with
    | .live => ({ c with state := .needsResync c.dbGen c.lastSeq }, false)
    | _ => (c, false)
  | .resync ch mg ms =>
    if ch ≠ c.channel then (c, false)
    else match c.state with
      | .revoked => (c, false)
      | .live => ({ c with state := resyncMax c.dbGen c.lastSeq mg ms }, false)
      | .needsResync tg ts => ({ c with state := resyncMax tg ts mg ms }, false)
  | .delta ch eg es =>
    if ch ≠ c.channel then (c, false)
    else match c.state with
      | .live =>
        if eg < c.dbGen then ({ c with state := .needsResync c.dbGen c.lastSeq }, false)
        else if eg > c.dbGen then ({ c with state := .needsResync eg es }, false)
        else if es ≤ c.lastSeq then (c, false)
        else if c.lastSeq < SYNC_MAX_SEQ ∧ es = c.lastSeq + 1 then
          ({ c with lastSeq := es, state := .live }, true)
        else ({ c with state := .needsResync c.dbGen es }, false)
      | _ => (c, false)

def applySnapshot (c : SyncCursor) (snapCh : String) (dbGen snapSeq : Nat) : Option SyncCursor :=
  if snapCh ≠ c.channel ∨ dbGen < 1 ∨ dbGen > SYNC_MAX_SEQ ∨ snapSeq > SYNC_MAX_SEQ then none
  else match c.state with
    | .revoked => none
    | .live =>
      if dbGen < c.dbGen then none
      else if dbGen = c.dbGen ∧ snapSeq < c.lastSeq then none
      else some { c with lastSeq := snapSeq, dbGen := dbGen, state := .live }
    | .needsResync tg ts =>
      let reqGen := if tg > c.dbGen then tg else c.dbGen
      let effFloor := if reqGen = c.dbGen then (if c.lastSeq > ts then c.lastSeq else ts) else ts
      if dbGen < reqGen then none
      else if dbGen = reqGen ∧ snapSeq < effFloor then none
      else some { c with lastSeq := snapSeq, dbGen := dbGen, state := .live }

def reauthorize (c : SyncCursor) (snapCh : String) (dbGen snapSeq : Nat) : Option SyncCursor :=
  if snapCh ≠ c.channel ∨ dbGen < 1 ∨ dbGen > SYNC_MAX_SEQ ∨ snapSeq > SYNC_MAX_SEQ then none
  else match c.state with
    | .revoked =>
      if dbGen < c.dbGen then none
      else if dbGen = c.dbGen ∧ snapSeq < c.lastSeq then none
      else some { c with lastSeq := snapSeq, dbGen := dbGen, state := .live }
    | _ => none

theorem revoked_blocks_delta (c : SyncCursor) (ch : String) (eg es : Nat)
    (hr : c.state = .revoked) :
    (advance c (.delta ch eg es)).2 = false ∧ (advance c (.delta ch eg es)).1.state = .revoked := by
  simp [advance, hr]

theorem revoked_blocks_snapshot (c : SyncCursor) (ch : String) (dg ss : Nat)
    (hr : c.state = .revoked) :
    applySnapshot c ch dg ss = none := by unfold applySnapshot; split; (. rfl); . simp [hr]

theorem applied_delta_is_contiguous (c c1 : SyncCursor) (ch : String) (eg es : Nat)
    (h : advance c (.delta ch eg es) = (c1, true)) :
    ch = c.channel ∧ c.state = .live ∧ eg = c.dbGen ∧ es = c.lastSeq + 1 ∧
    c1.lastSeq = es ∧ c1.dbGen = c.dbGen ∧ c1.state = .live := by
  unfold advance at h; dsimp only at h; split at h; . simp at h
  · rename_i hch
    have hcheq : ch = c.channel := Classical.not_not.mp hch; cases hs : c.state with
    | live =>
      simp only [hs] at h; split at h; . simp at h
      · split at h
        . simp at h
        · split at h
          . simp at h
          · split at h
            · rename_i hlt hgt hle hok
              simp only [Prod.mk.injEq, and_true] at h; rw [<- h]
              exact .intro hcheq (.intro rfl (.intro (by omega) (.intro hok.2 (.intro rfl (.intro rfl rfl)))))
            . simp at h
    | needsResync _ _ => simp [hs] at h
    | revoked => simp [hs] at h

theorem duplicate_delta_dropped (c : SyncCursor) (es : Nat)
    (hl : c.state = .live) (hdup : es ≤ c.lastSeq) :
    advance c (.delta c.channel c.dbGen es) = (c, false) := by simp [advance, hl, hdup]

theorem corrupt_tail_does_not_stall_past_last_seq (c : SyncCursor) (hl : c.state = .live) :
    advance c .invalid = ({ c with state := .needsResync c.dbGen c.lastSeq }, false) := by simp [advance, hl]

theorem live_resync_always_honored (c : SyncCursor) (mg ms : Nat) (hl : c.state = .live) :
    (advance c (.resync c.channel mg ms)).1.state = resyncMax c.dbGen c.lastSeq mg ms := by simp [advance, hl]

theorem snapshot_never_rolls_back_same_gen (c c1 : SyncCursor) (ch : String) (dg ss : Nat)
    (h : applySnapshot c ch dg ss = some c1) :
    dg ≥ c.dbGen ∧ (dg = c.dbGen → ss ≥ c.lastSeq) ∧ c1.state = .live := by
  unfold applySnapshot at h; split at h; . contradiction
  · cases hs : c.state with
    | revoked => simp [hs] at h
    | live =>
      simp only [hs] at h; split at h; . contradiction
      · split at h
        . contradiction
        · rename_i hbad hlt hfl
          simp only [Option.some.injEq] at h; rw [<- h]; refine .intro (by omega) (.intro ?_ rfl); intro heq
          have hns : Not (ss < c.lastSeq) := fun hss => hfl (.intro heq hss)
          omega
    | needsResync tg ts =>
      simp only [hs] at h; by_cases htg : tg > c.dbGen
      · have hne : tg ≠ c.dbGen := by omega
        simp only [htg, hne, reduceIte] at h; by_cases hlt : dg < tg; . simp [hlt] at h
        · by_cases hfl : dg = tg ∧ ss < ts
          . simp [hfl] at h
          . simp only [hlt, hfl, reduceIte,
              Option.some.injEq] at h; rw [<- h]; exact .intro (by omega) (.intro (fun heq => by omega) rfl)
      · simp only [htg, ↓reduceIte] at h
        by_cases hlt : dg < c.dbGen; . simp [hlt] at h
        · by_cases hfl : dg = c.dbGen ∧ ss < (if c.lastSeq > ts then c.lastSeq else ts)
          . simp [hfl] at h
          · simp only [hlt, hfl, ↓reduceIte, Option.some.injEq] at h
            rw [<- h]; refine .intro (by omega) (.intro ?_ rfl); intro heq
            have hns : Not (ss < (if c.lastSeq > ts then c.lastSeq else ts)) := fun hss => hfl (.intro heq hss)
            by_cases hcs : c.lastSeq > ts <;> simp only [hcs, reduceIte] at hns <;> omega

theorem reauth_monotonic (c c1 : SyncCursor) (ch : String) (dg ss : Nat)
    (h : reauthorize c ch dg ss = some c1) :
    c.state = .revoked ∧ dg ≥ c.dbGen ∧ (dg = c.dbGen → ss ≥ c.lastSeq) ∧ c1.state = .live := by
  unfold reauthorize at h; split at h; . contradiction
  · cases hs : c.state with
    | live => simp [hs] at h
    | needsResync _ _ => simp [hs] at h
    | revoked =>
      simp only [hs] at h; split at h; . contradiction
      · split at h
        . contradiction
        · rename_i hbad hlt hfl
          simp only [Option.some.injEq] at h; rw [<- h]; refine .intro rfl (.intro (by omega) (.intro ?_ rfl))
          intro heq; have hns : Not (ss < c.lastSeq) := fun hss => hfl (.intro heq hss)
          omega

end UniversalSyncCursorSafety
end AlienMvcSafety
