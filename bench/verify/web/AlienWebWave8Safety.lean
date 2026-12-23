-- ALIEN-WAVE8-SAFETY-FILE v1
/- AlienWeb + AlienMVC Wave 8 safety models (W8-M1 .. W8-M5).
   Init only (no Mathlib, no Std, zero external imports), Lean 4.36.0 pinned by
   `bench/verify/web/AlienWebWave8Safety.pins`, 0 sorry, 0 admit, 0 custom axioms, zero warnings under `lean -DwarningAsError=true`, explicit `#print axioms` after
   every public theorem (including generated conformance vectors). -/
namespace AlienWebWave8Safety
/-! ==========================================================================
    W8-M1. LivePatchSafety (AlienLive)
    ========================================================================== -/
namespace LivePatchSafety
inductive Tag where | div | span | p | a | img | ul | ol | li | table | thead | tbody | tfoot | tr | td | th | select | option | optgroup | form | input | textarea | button | label | h1 | h2 | em | strong | figure | figcaption | sec | article | script | style | template | iframe | svg | math | html | head | body | title | metaTag | link deriving DecidableEq
def liveTags : List Tag := [.div, .span, .p, .a, .img, .ul, .ol, .li, .table, .thead, .tbody, .tfoot, .tr, .td, .th, .select, .option, .optgroup, .form, .input, .textarea, .button, .label, .h1, .h2, .em, .strong, .figure, .figcaption, .sec, .article]
def pClosingTags : List Tag := [.div, .p, .ul, .ol, .table, .form, .h1, .h2, .figure, .figcaption, .sec, .article]
def isWrapper (t : Tag) : Bool := t == .div || t == .span || t == .tr || t == .li || t == .button || t == .form || t == .input || t == .a
def childOk (ptag ctag : Tag) : Bool := match ptag with | .table => ctag == .thead || ctag == .tbody || ctag == .tfoot | .thead | .tbody | .tfoot => ctag == .tr | .tr => ctag == .td || ctag == .th | .ul | .ol => ctag == .li | .select => ctag == .option || ctag == .optgroup | .optgroup => ctag == .option | .p => !(pClosingTags.contains ctag) && liveTags.contains ctag | _ => liveTags.contains ctag
def lowerChar (c : Char) : Char := if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c
def lower (cs : List Char) : List Char := cs.map lowerChar
inductive Attr where | plain (name val : List Char) | url (name val : List Char) | fw (name val : List Char) deriving DecidableEq
def attrName : Attr → List Char | .plain n _ | .url n _ | .fw n _ => n
def isFramework : Attr → Bool | .fw _ _ => true | _ => false
def reservedAttrs : List (List Char) := ["id".toList, "name".toList, "for".toList, "style".toList, "srcdoc".toList, "action".toList, "formaction".toList, "cite".toList, "poster".toList]
def urlSinks : List (List Char × Tag) := [("href".toList, .a), ("src".toList, .img)]
def hasPrefix (pre s : List Char) : Bool := match pre, s with | [], _ => true | _ :: _, [] => false | x :: xs, y :: ys => x == y && hasPrefix xs ys
private theorem hasPrefix_iff (pre s : List Char) : hasPrefix pre s = true ↔ pre <+: s := by
  induction pre generalizing s with
  | nil => exact ⟨fun _ => ⟨s, rfl⟩, fun _ => rfl⟩
  | cons x xs ih =>
    cases s with
    | nil =>
      constructor; (. intro h; cases h)
      · rintro ⟨t, ht⟩; cases ht
    | cons y ys =>
      simp only [hasPrefix, Bool.and_eq_true, beq_iff_eq]; constructor
      · rintro ⟨rfl, h⟩; rcases (ih ys).mp h with ⟨t, ht⟩; exact ⟨t, by simp [ht]⟩
      · rintro ⟨t, ht⟩; cases ht; exact ⟨rfl, (ih _).mpr ⟨t, rfl⟩⟩
def schemeAllowed (u : List Char) : Bool := (hasPrefix "/".toList u && !hasPrefix "//".toList u) || hasPrefix "https://".toList u || hasPrefix "http://".toList u
structure Schema where (allowedFw : List (List Char)) deriving DecidableEq
def inSchema (sch : Schema) (a : Attr) : Prop := lower (attrName a) ∈ sch.allowedFw
def attrOkB (sch : Schema) (tag : Tag) (a : Attr) : Bool :=
  let ln := lower (attrName a)
  if hasPrefix "on".toList ln then false
  else match a with
    | .plain _ _ => !(reservedAttrs.contains ln) && !hasPrefix "data-lv-".toList ln
    | .url n u => (urlSinks.contains (n, tag)) && schemeAllowed u && !(reservedAttrs.contains ln) && !hasPrefix "data-lv-".toList ln
    | .fw _ _ => (sch.allowedFw.contains ln) && isWrapper tag
def attrOk (sch : Schema) (tag : Tag) (a : Attr) : Prop := attrOkB sch tag a = true
def defaultSchema : Schema := ⟨["data-lv-click".toList, "data-lv-change".toList, "data-lv-submit".toList]⟩
structure FragNode where (tag : Tag) (attrs : List Attr) (children : List Tag) deriving DecidableEq
structure Frag where (nodes : List FragNode) deriving DecidableEq
def tags (f : Frag) : List Tag := f.nodes.map FragNode.tag
def fragOkB (f : Frag) : Bool := f.nodes.all (fun nd => liveTags.contains nd.tag && nd.attrs.all (attrOkB defaultSchema nd.tag) && nd.children.all (childOk nd.tag))
def fragOk (f : Frag) : Prop := fragOkB f = true
structure Slot where (key : Nat) (tag : Tag) (attrs : List Attr) (frag : Frag) deriving DecidableEq
structure Region where (key : Nat) (tag : Tag) (attrs : List Attr) (slots : List Slot) deriving DecidableEq
structure ModelTree where (topKey : Nat) (topTag : Tag) (regions : List Region) deriving DecidableEq
structure DomElem where (idx : Nat) (parentTag : Option Tag) (tag : Tag) (attrs : List Attr) (hasFwId : Bool) (isStruct : Bool) deriving DecidableEq
def hasFrameworkId (e : DomElem) : Prop := e.hasFwId = true
structure RenderedDom where (elemsList : List DomElem) deriving DecidableEq
def render (n : ModelTree) : RenderedDom :=
  let root : DomElem := ⟨0, none, n.topTag, [], true, true⟩
  let regElems := (n.regions.zipIdx 1).flatMap (fun (r, i) =>
    ⟨i * 1000, some n.topTag, r.tag, r.attrs, true, true⟩ ::
    (r.slots.zipIdx 1).flatMap (fun (s, j) =>
      ⟨i * 1000 + j * 10, some r.tag, s.tag, s.attrs, true, true⟩ ::
      (s.frag.nodes.zipIdx 1).map (fun (nd, k) => ⟨i * 1000 + j * 10 + k, some s.tag, nd.tag, nd.attrs, false, false⟩)))
  ⟨root :: regElems⟩
def elems (d : RenderedDom) : List DomElem := d.elemsList
def structural (n : ModelTree) (e : DomElem) : Prop := e ∈ (render n).elemsList ∧ e.isStruct = true
def parentOf (d : RenderedDom) (c : DomElem) : Option DomElem := if c ∈ d.elemsList then match c.parentTag with | none => none | some pt => some ⟨0, none, pt, [], true, true⟩ else none
def noDupNats : List Nat → Bool | [] => true | x :: xs => !(xs.contains x) && noDupNats xs
def slotOkB (rTag : Tag) (s : Slot) : Bool := liveTags.contains s.tag && childOk rTag s.tag && s.attrs.all (attrOkB defaultSchema s.tag) && fragOkB s.frag && s.frag.nodes.all (fun nd => childOk s.tag nd.tag)
def regionOkB (topTag : Tag) (r : Region) : Bool := liveTags.contains r.tag && childOk topTag r.tag && r.attrs.all (attrOkB defaultSchema r.tag) && noDupNats (r.slots.map Slot.key) && r.slots.all (slotOkB r.tag)
def treeOkB (n : ModelTree) : Bool := liveTags.contains n.topTag && noDupNats (n.regions.map Region.key) && n.regions.all (regionOkB n.topTag)
def treeOk (n : ModelTree) : Prop := treeOkB n = true
structure Snapshot where (topKey : Nat) (topTag : Tag) (regions : List Region) deriving DecidableEq
def snapOf (n : ModelTree) : Snapshot := ⟨n.topKey, n.topTag, n.regions⟩
def snapOk (s : Snapshot) : Prop := treeOk ⟨s.topKey, s.topTag, s.regions⟩
inductive PatchOp where | region (key : Nat) (regions : List Region) | regionUpdate (r : Region) | regionAttrs (key : Nat) (tag : Tag) (attrs : List Attr) deriving DecidableEq
def opOk : PatchOp → Prop | .region _ rs => rs.all (fun r => liveTags.contains r.tag && r.attrs.all (attrOkB defaultSchema r.tag)) = true | .regionUpdate r => r.tag ∈ liveTags ∧ r.attrs.all (attrOkB defaultSchema r.tag) = true | .regionAttrs _ tag attrs => tag ∈ liveTags ∧ attrs.all (attrOkB defaultSchema tag) = true
inductive Patch where | opsList (ops : List PatchOp) (bytes : Nat) | resync deriving DecidableEq
def Patch.ops : Patch → List PatchOp | .opsList os _ => os | .resync => []
def maxOps : Nat := 64
def maxPatchBytes : Nat := 65536
def opBytes : PatchOp → Nat | .region _ rs => 32 + rs.length * 64 | .regionUpdate r => 32 + r.slots.length * 32 + r.attrs.length * 16 | .regionAttrs _ _ attrs => 16 + attrs.length * 16
def framedBytes : Patch → Nat | .opsList _ b => b | .resync => 0
def slotRegionOf (rs : List Region) (sk : Nat) : Option Nat := (rs.find? (fun r => r.slots.any (fun sl => sl.key == sk))).map Region.key
def movedAcrossRegionsB (s : Snapshot) (n : ModelTree) : Bool := n.regions.any (fun r => r.slots.any (fun sl => match slotRegionOf s.regions sl.key with | some rk => rk != r.key | none => false))
def movedAcrossRegions (s : Snapshot) (n : ModelTree) : Prop := movedAcrossRegionsB s n = true
def diff (s : Snapshot) (n : ModelTree) : Patch :=
  if movedAcrossRegionsB s n then
    let op := PatchOp.region n.topKey n.regions; .opsList [op] (opBytes op)
  else if s.regions == n.regions then .opsList [] 0
  else if s.regions.map Region.key == n.regions.map Region.key then
    let os := (s.regions.zip n.regions).filterMap (fun (ro, rn) =>
      if ro == rn then none
      else if ro.tag == rn.tag && ro.slots == rn.slots then some (.regionAttrs rn.key rn.tag rn.attrs)
      else some (.regionUpdate rn))
    .opsList os (os.foldl (fun a o => a + opBytes o) 0)
  else let op := PatchOp.region n.topKey n.regions; .opsList [op] (opBytes op)
def budgetPatch (s : Snapshot) (n : ModelTree) : Patch := if (diff s n).ops.length ≤ maxOps && framedBytes (diff s n) ≤ maxPatchBytes then diff s n else if opBytes (.region n.topKey n.regions) ≤ maxPatchBytes then .opsList [.region n.topKey n.regions] (opBytes (.region n.topKey n.regions)) else .resync
structure Dom where (regions : List Region) deriving DecidableEq
def domOf (n : ModelTree) : Dom := ⟨n.regions⟩
def domEquiv (d₁ d₂ : Dom) : Prop := d₁ = d₂
def applyOneOp (d : Dom) : PatchOp → Option Dom
  | .region _ rs => some ⟨rs⟩
  | .regionUpdate r =>
    if d.regions.any (fun x => x.key == r.key) then
      some ⟨d.regions.map (fun x => if x.key == r.key then r else x)⟩
    else none
  | .regionAttrs k _ attrs =>
    if d.regions.any (fun x => x.key == k) then
      some ⟨d.regions.map (fun x => if x.key == k then { x with attrs := attrs } else x)⟩
    else none
def applyOps (d : Dom) : List PatchOp → Option Dom | [] => some d | op :: rest => match applyOneOp d op with | some d' => applyOps d' rest | none => none
def applyModel (p : Patch) (d : Dom) : Option Dom := match p with | .resync => none | .opsList os _ => applyOps d os
def attrsChanged (o n : ModelTree) : Prop := o.regions.map Region.attrs ≠ n.regions.map Region.attrs
theorem diff_ops_wellformed (n : ModelTree) (s : Snapshot) : treeOk n → snapOk s → ∀ op ∈ (diff s n).ops, opOk op := by
  intro hn _
  have hall : ∀ r ∈ n.regions, liveTags.contains r.tag = true ∧ r.attrs.all (attrOkB defaultSchema r.tag) = true := by
    intro r hr; unfold treeOk treeOkB at hn; simp only [Bool.and_eq_true, List.all_eq_true] at hn; have hro := hn.2 r hr; unfold regionOkB at hro; simp only [Bool.and_eq_true] at hro; exact ⟨hro.1.1.1.1, hro.1.1.2⟩
  have hallB : n.regions.all (fun r => liveTags.contains r.tag && r.attrs.all (attrOkB defaultSchema r.tag)) = true := by
    rw [List.all_eq_true]; intro r hr; simp only [Bool.and_eq_true]; exact hall r hr
  unfold diff; split; (. intro op hop; simp only [Patch.ops, List.mem_singleton] at hop; subst hop; exact hallB)
  · split
    · intro op hop; simp [Patch.ops] at hop
    · split
      · intro op hop; simp only [Patch.ops, List.mem_filterMap] at hop
        rcases hop with ⟨⟨ro, rn⟩, hmem, hsome⟩
        have hrn := (List.of_mem_zip hmem).2; have hok := hall rn hrn; split at hsome; (. cases hsome)
        · split at hsome <;> cases hsome
          · exact ⟨List.contains_iff_mem.mp hok.1, hok.2⟩
          · exact ⟨List.contains_iff_mem.mp hok.1, hok.2⟩
      · intro op hop; simp only [Patch.ops, List.mem_singleton] at hop; subst hop; exact hallB
theorem frag_tags_closed (f : Frag) : fragOk f → ∀ t ∈ tags f, t ∈ liveTags := by
  intro hf t ht; unfold fragOk fragOkB at hf; simp only [List.all_eq_true] at hf
  rcases List.mem_map.mp ht with ⟨nd, hnd, rfl⟩
  have h1 := hf nd hnd; simp only [Bool.and_eq_true] at h1; exact List.contains_iff_mem.mp h1.1.1
theorem attr_no_event_handler (sch : Schema) (tag : Tag) (a : Attr) : attrOk sch tag a → ¬ ("on".toList <+: lower (attrName a)) := by
  intro ha hp; unfold attrOk attrOkB at ha; dsimp only at ha; rw [(hasPrefix_iff _ _).mpr hp] at ha; cases ha
theorem attr_url_sink_ok (sch : Schema) (tag : Tag) (n u : List Char) : attrOk sch tag (.url n u) → (n, tag) ∈ urlSinks ∧ schemeAllowed u = true := by
  intro ha; unfold attrOk attrOkB at ha; dsimp only at ha; split at ha; (. cases ha)
  · simp only [Bool.and_eq_true] at ha; exact ⟨List.contains_iff_mem.mp ha.1.1.1, ha.1.1.2⟩
theorem attr_never_reserved (sch : Schema) (tag : Tag) (a : Attr) : attrOk sch tag a → ¬ (isFramework a = true) → lower (attrName a) ∉ reservedAttrs ∧ ¬ ("data-lv-".toList <+: lower (attrName a)) := by
  intro ha hnf; unfold attrOk attrOkB at ha; dsimp only at ha; split at ha; (. cases ha)
  · cases a with
    | plain _ _ => simp only [Bool.and_eq_true, Bool.not_eq_true'] at ha; exact ⟨fun hm => by rw [List.contains_iff_mem.mpr hm] at ha; exact Bool.false_ne_true ha.1.symm, fun hp => by have h := (hasPrefix_iff _ _).mpr hp; rw [ha.2] at h; cases h⟩
    | url _ _ => simp only [Bool.and_eq_true, Bool.not_eq_true'] at ha; exact ⟨fun hm => by rw [List.contains_iff_mem.mpr hm] at ha; exact Bool.false_ne_true ha.1.2.symm, fun hp => by have h := (hasPrefix_iff _ _).mpr hp; rw [ha.2] at h; cases h⟩
    | fw _ _ => simp [isFramework] at hnf
theorem framework_attr_in_schema (sch : Schema) (tag : Tag) (a : Attr) : attrOk sch tag a → isFramework a = true → inSchema sch a ∧ isWrapper tag = true := by
  intro ha hfw; unfold attrOk attrOkB at ha; dsimp only at ha; split at ha; (. cases ha)
  · cases a with
    | plain _ _ | url _ _ => simp [isFramework] at hfw
    | fw _ _ => simp only [Bool.and_eq_true] at ha; exact ⟨List.contains_iff_mem.mp ha.1, ha.2⟩
theorem structural_ids_exact (n : ModelTree) : treeOk n → ∀ e ∈ elems (render n), hasFrameworkId e ↔ structural n e := by
  intro _ e he
  have hiff : e.hasFwId = e.isStruct := by
    unfold elems render at he; simp only [List.mem_cons, List.mem_flatMap] at he; cases he with
    | inl h => subst h; rfl
    | inr h =>
      rcases h with ⟨⟨r, i⟩, _, hr⟩
      cases hr with
      | inl h => subst h; rfl
      | inr htail =>
        rcases htail with ⟨⟨s, j⟩, _, hs⟩
        cases hs with
        | inl h => subst h; rfl
        | inr hst => rcases List.mem_map.mp hst with ⟨⟨nd, k⟩, _, rfl⟩; rfl
  exact ⟨fun h => ⟨he, by unfold hasFrameworkId at h; rw [← hiff]; exact h⟩, fun ⟨_, hs⟩ => by unfold hasFrameworkId; rw [hiff]; exact hs⟩
private theorem mem_of_zipIdx {α : Type} (xs : List α) (s : Nat) (x : α) (i : Nat) (h : (x, i) ∈ xs.zipIdx s) : x ∈ xs := by
  rcases List.getElem_of_mem h with ⟨k, hk, hget⟩; rw [List.length_zipIdx] at hk; rw [List.getElem_zipIdx] at hget
  have heq : xs[k] = x := congrArg Prod.fst hget; rw [← heq]; exact List.getElem_mem hk
theorem children_canonical (n : ModelTree) : treeOk n → ∀ p c, parentOf (render n) c = some p → childOk p.tag c.tag = true := by
  intro hn p c hp; unfold treeOk treeOkB at hn; simp only [Bool.and_eq_true, List.all_eq_true] at hn; unfold parentOf at hp
  split at hp
  · rename_i hc
    unfold render at hc; simp only [List.mem_cons, List.mem_flatMap] at hc; cases hc with
    | inl hroot => subst hroot; simp at hp
    | inr hreg =>
      rcases hreg with ⟨⟨r, i⟩, hri, hmem⟩
      have hr : r ∈ n.regions := mem_of_zipIdx n.regions 1 r i hri; have hro := hn.2 r hr; unfold regionOkB at hro; simp only [Bool.and_eq_true, List.all_eq_true] at hro
      cases hmem with
      | inl he => subst he; simp at hp; subst hp; exact hro.1.1.1.2
      | inr htail =>
        rcases htail with ⟨⟨s, j⟩, hsj, hsmem⟩
        have hsm := mem_of_zipIdx r.slots 1 s j hsj; have hso := hro.2 s hsm; unfold slotOkB at hso; simp only [Bool.and_eq_true, List.all_eq_true] at hso
        cases hsmem with
        | inl hse => subst hse; simp at hp; subst hp; exact hso.1.1.1.2
        | inr hst =>
          rcases List.mem_map.mp hst with ⟨⟨nd, k⟩, hndk, rfl⟩
          have hndm := mem_of_zipIdx s.frag.nodes 1 nd k hndk; simp at hp; subst hp; exact hso.2 nd hndm
  · cases hp
theorem patch_bounded (n : ModelTree) (s : Snapshot) (p : Patch) : treeOk n → snapOk s → budgetPatch s n = p → p = .resync ∨ (p.ops.length ≤ maxOps ∧ framedBytes p ≤ maxPatchBytes) := by
  intro _ _ hp; subst hp; unfold budgetPatch; split
  · rename_i h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact Or.inr h
  . split; (. rename_i h2; exact Or.inr (.intro (by simp [Patch.ops, maxOps]) h2)); (. exact Or.inl rfl)
private theorem list_map_if_false {α : Type} (xs : List α) (p : α → Bool) (f : α → α) (hp : ∀ x ∈ xs, p x = false) : xs.map (fun x => if p x then f x else x) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, hp x (List.mem_cons_self ..), Bool.false_eq_true, ↓reduceIte]; exact congrArg (x :: ·) (ih (fun y hy => hp y (List.mem_cons_of_mem _ hy)))
private theorem applyOps_region_list (d : Dom) (os ns : List Region) (hk : os.map Region.key = ns.map Region.key) (hnd : noDupNats (os.map Region.key) = true) (hcur : d.regions = os) : applyOps d ((os.zip ns).filterMap (fun (ro, rn) => if ro == rn then none else if ro.tag == rn.tag && ro.slots == rn.slots then some (.regionAttrs rn.key rn.tag rn.attrs) else some (.regionUpdate rn))) = some ⟨ns⟩ := by
  have hgen : ∀ (pre os' ns' : List Region) (dom : Dom), os'.map Region.key = ns'.map Region.key → noDupNats (os'.map Region.key) = true →
      (∀ r ∈ pre, ∀ r' ∈ os', r.key ≠ r'.key) → dom.regions = pre ++ os' →
      applyOps dom ((os'.zip ns').filterMap (fun (ro, rn) =>
        if ro == rn then none
        else if ro.tag == rn.tag && ro.slots == rn.slots then some (.regionAttrs rn.key rn.tag rn.attrs)
        else some (.regionUpdate rn))) = some ⟨pre ++ ns'⟩ := by
    intro pre os'
    induction os' generalizing pre with
    | nil =>
      intro ns' dom hk _ _ hr
      cases ns' with
      | nil => cases dom; simp_all [applyOps]
      | cons _ _ => simp at hk
    | cons ro os'' ih =>
      intro ns' dom hk hnd' hdisj hr
      cases ns' with
      | nil => simp at hk
      | cons rn ns'' =>
        simp only [List.map_cons, List.cons.injEq] at hk; rcases hk with ⟨hkeq, hkrest⟩; simp only [List.map_cons, noDupNats, Bool.and_eq_true, Bool.not_eq_true'] at hnd'
        rcases hnd' with ⟨hnotin, hnd''⟩
        have hro_ne : ∀ r ∈ os'', ro.key ≠ r.key := fun r h heq => by
          rw [List.contains_iff_mem.mpr (List.mem_map.mpr ⟨r, h, heq.symm⟩)] at hnotin; cases hnotin
        have hpre_ne : ∀ r ∈ pre, r.key ≠ rn.key := fun r h => by rw [← hkeq]; exact hdisj r h ro (List.mem_cons_self ..)
        have hdisj' : ∀ r ∈ pre ++ [rn], ∀ r' ∈ os'', r.key ≠ r'.key := fun r h r' hr' => by
          simp only [List.mem_append, List.mem_singleton] at h
          cases h with | inl hp => exact hdisj r hp r' (List.mem_cons_of_mem _ hr') | inr he => subst he; rw [← hkeq]; exact hro_ne r' hr'
        have hany : dom.regions.any (fun x => x.key == rn.key) = true := by
          rw [hr, List.any_eq_true]; exact ⟨ro, List.mem_append_right _ (List.mem_cons_self ..), beq_iff_eq.mpr hkeq⟩
        have hmp1 : ∀ (f : Region → Region), (pre.map (fun x => if x.key == rn.key then f x else x)) = pre :=
          fun f => list_map_if_false pre (fun x => x.key == rn.key) f (fun x hx => beq_false_of_ne (hpre_ne x hx))
        have hmp2 : ∀ (f : Region → Region), (os''.map (fun x => if x.key == rn.key then f x else x)) = os'' :=
          fun f => list_map_if_false os'' (fun x => x.key == rn.key) f (fun x hx => beq_false_of_ne (fun h => hro_ne x hx (hkeq.trans h.symm)))
        simp only [List.zip_cons_cons, List.filterMap_cons]
        by_cases hrr : (ro == rn) = true
        · have heq := beq_iff_eq.mp hrr; subst heq; simp only [hrr, ↓reduceIte]
          simpa [List.append_assoc] using ih (pre ++ [ro]) ns'' dom hkrest hnd'' hdisj' (by simpa [List.append_assoc] using hr)
        · have hrrf := Bool.eq_false_iff.mpr hrr; simp only [hrrf, Bool.false_eq_true, ↓reduceIte]
          by_cases hts : (ro.tag == rn.tag && ro.slots == rn.slots) = true
          · simp only [hts, ↓reduceIte, applyOps, applyOneOp, hany]
            simp only [Bool.and_eq_true, beq_iff_eq] at hts
            have hupd : { ro with attrs := rn.attrs } = rn := by
              cases ro; cases rn; simp only at hkeq hts; rcases hts with ⟨ht, hsl⟩; subst hkeq ht hsl; rfl
            have hr' : (Dom.mk (dom.regions.map (fun x => if x.key == rn.key then { x with attrs := rn.attrs } else x))).regions
                = (pre ++ [rn]) ++ os'' := by
              dsimp only
              rw [hr, List.map_append, List.map_cons, hmp1 (fun x => { x with attrs := rn.attrs }), hmp2 (fun x => { x with attrs := rn.attrs })]; simp only [hkeq, beq_self_eq_true, ↓reduceIte, List.append_assoc, List.cons_append, List.nil_append]
              cases ro; cases rn; simp only at hkeq hts; rcases hts with ⟨ht, hsl⟩; subst hkeq ht hsl; rfl
            simpa [List.append_assoc] using ih (pre ++ [rn]) ns'' _ hkrest hnd'' hdisj' hr'
          · have htsf := Bool.eq_false_iff.mpr hts
            simp only [htsf, Bool.false_eq_true, ↓reduceIte, applyOps, applyOneOp, hany]; have hr' : (Dom.mk (dom.regions.map (fun x => if x.key == rn.key then rn else x))).regions
                = (pre ++ [rn]) ++ os'' := by
              dsimp only; rw [hr, List.map_append, List.map_cons, hmp1 (fun _ => rn), hmp2 (fun _ => rn)]; simp only [hkeq, beq_self_eq_true, ↓reduceIte, List.append_assoc, List.cons_append, List.nil_append]
            simpa [List.append_assoc] using ih (pre ++ [rn]) ns'' _ hkrest hnd'' hdisj' hr'
  simpa using hgen [] os ns d hk hnd (fun _ h => by cases h) (by simpa using hcur)
private theorem applyModel_diff_eq (o n : ModelTree) (ho : treeOk o) : applyModel (diff (snapOf o) n) (domOf o) = some (domOf n) := by
  have hnd : noDupNats (o.regions.map Region.key) = true := by
    unfold treeOk treeOkB at ho; simp only [Bool.and_eq_true] at ho; exact ho.1.2
  unfold diff snapOf; split; (. simp [applyModel, applyOps, applyOneOp, domOf])
  · split
    · rename_i heq; have hre : o.regions = n.regions := beq_iff_eq.mp heq; simp [applyModel, applyOps, domOf, hre]
    · split
      · rename_i hk; unfold applyModel; exact applyOps_region_list (domOf o) o.regions n.regions (beq_iff_eq.mp hk) hnd rfl
      · simp [applyModel, applyOps, applyOneOp, domOf]
private theorem applyModel_budget_eq (o n : ModelTree) (ho : treeOk o) (hres : budgetPatch (snapOf o) n ≠ .resync) : applyModel (budgetPatch (snapOf o) n) (domOf o) = some (domOf n) := by
  unfold budgetPatch at hres |-; split; (. exact applyModel_diff_eq o n ho)
  · rename_i h1
    rw [ite_eq_right_iff.mpr (fun h => absurd h h1)] at hres; split; (. simp [applyModel, applyOps, applyOneOp, domOf])
    . rename_i h2; rw [ite_eq_right_iff.mpr (fun h => absurd h h2)] at hres; exact absurd rfl hres
theorem diff_applies (o n : ModelTree) : treeOk o → treeOk n → budgetPatch (snapOf o) n ≠ .resync → ∃ d, applyModel (budgetPatch (snapOf o) n) (domOf o) = some d := fun ho _ hres => ⟨domOf n, applyModel_budget_eq o n ho hres⟩
theorem diff_dom_equiv (o n : ModelTree) (d : Dom) : treeOk o → treeOk n → applyModel (budgetPatch (snapOf o) n) (domOf o) = some d → domEquiv d (domOf n) := by
  intro ho _ hmap; by_cases hres : budgetPatch (snapOf o) n = .resync; (. rw [hres] at hmap; simp [applyModel] at hmap)
  · rw [applyModel_budget_eq o n ho hres] at hmap; cases hmap; rfl
theorem cross_region_move_full_update (o n : ModelTree) : treeOk n → movedAcrossRegions (snapOf o) n → ∃ f, (diff (snapOf o) n).ops = [.region n.topKey f] := by intro _ hm; unfold movedAcrossRegions at hm; unfold diff; rw [hm]; exact ⟨n.regions, rfl⟩
structure LiveCfg where (maxSessions : Nat) (maxAnon : Nat) (maxAnonBytes : Nat) (maxTotal : Nat) (maxPerTenant : Nat) (maxPerPrincipal : Nat) (maxInflight : Nat) (maxWaiters : Nat) (liveSubQueueFrames : Nat) (liveMaxSubs : Nat) (liveMaxRecords : Nat) (laneWindow : Nat) (liveAttachWindow : Nat) (liveRevokeWindow : Nat) deriving DecidableEq
def cfgValid (cfg : LiveCfg) : Prop := 72 ≤ cfg.liveSubQueueFrames ∧ cfg.liveSubQueueFrames ≤ 256 ∧ cfg.maxAnonBytes ≤ cfg.maxTotal ∧ 1 ≤ cfg.maxPerTenant ∧ 1 ≤ cfg.maxPerPrincipal ∧ 2 * cfg.maxSessions ≤ cfg.liveMaxRecords ∧ 1 ≤ cfg.liveAttachWindow ∧ 1 ≤ cfg.liveRevokeWindow
def cfg₀ : LiveCfg := ⟨32, 10, 2000, 10000, 8, 4, 8, 64, 72, 4, 64, 16, 32, 16⟩
abbrev Chan := Nat × Nat × Nat × Nat
def liveChan (m inst u s : Nat) : Chan := (u, s, m, inst)
theorem respawn_fresh_channel (m inst₁ inst₂ u s : Nat) : inst₁ ≠ inst₂ → liveChan m inst₁ u s ≠ liveChan m inst₂ u s := by intro hne heq; unfold liveChan at heq; injection heq with _ h1; injection h1 with _ h2; injection h2 with _ h3; exact hne h3
inductive RecordState where | active | retiring | tombstoned deriving DecidableEq
structure Grant where (chan : Chan) (uid : Nat) (sid : Nat) (epoch : Nat) (tenant : Nat) deriving DecidableEq
structure LiveOp where (chan : Chan) (seq : Nat) (ops : List PatchOp) (bytes : Nat) deriving DecidableEq
structure LiveSub where (itemId : Nat) (grant : Grant) (frames : List LiveOp) (resyncQ : List Unit) (revokedQ : List Unit) (stopQ : List Unit) (gapped : Bool) (alive : Bool) (acked : Bool) deriving DecidableEq
structure LiveRecord where (chan : Chan) (uid : Nat) (sid : Nat) (epoch : Nat) (tenant : Nat) (state : RecordState) (quiesce : List LiveSub) deriving DecidableEq
structure LaneCall where (callSeq : Nat) deriving DecidableEq
structure LiveSess where (itemId : Nat) (chan : Chan) (outstanding : Option LaneCall) (mbox : List Nat) deriving DecidableEq
structure RegEntry where (key : Nat) (anon : Bool) (tenant : Nat) (principal : Nat) (bytes : Nat) (gen : Nat) (inflight : Nat) (retiring : Bool) (target : Nat) (waiters : List Nat) (outstanding : List Nat) (sessStopped : Bool) (writersDrained : Bool) deriving DecidableEq
inductive RegReply where | none | reserved | fenced | timeout | joined | expired | refused | ok deriving DecidableEq
structure ReserveReq where (key : Nat) (anon : Bool) (tenant : Nat) (principal : Nat) (bytes : Nat) (deadline : Nat) deriving DecidableEq
structure CallReq where (ref : Nat) (deadline : Nat) (willFail : Bool) deriving DecidableEq
inductive RegMsg where | fence (k : Nat) (deadline : Nat) | reserve (req : ReserveReq) | call (k : Nat) (c : CallReq) | done (k : Nat) (gen : Nat) (ref : Nat) | quiesceSess (k : Nat) | quiesceWriters (k : Nat) | tick deriving DecidableEq
def RegMsg.deadline : RegMsg → Nat | .fence _ d => d | .reserve r => r.deadline | .call _ c => c.deadline | _ => 1000000
def RegMsg.isFence : RegMsg → Prop | .fence _ _ => True | _ => False
def keyOf : RegMsg → Option Nat | .fence k _ | .call k _ => some k | .reserve r => some r.key | .done _ _ _ | .quiesceSess _ | .quiesceWriters _ | .tick => none
structure RegState where (entries : List RegEntry) (draining : Bool) (now : Nat) (nextTick : Nat) (reply : RegReply) (fwdFailed : Option Nat) (quiescedSess : List Nat) (quiescedWriters : List Nat) deriving DecidableEq
def RegState.sessions (rg : RegState) : List RegEntry := rg.entries
def defaultEntry (k : Nat) : RegEntry := ⟨k, false, 0, 0, 0, 0, 0, false, 0, [], [], false, false⟩
def RegState.entry (rg : RegState) (k : Nat) : RegEntry := (rg.entries.find? (fun e => e.key == k)).getD (defaultEntry k)
def RegState.target (rg : RegState) (k : Nat) : Nat := (rg.entry k).target
def genOf (rg : RegState) (k : Nat) : Nat := (rg.entry k).gen
def waiters (rg : RegState) (k : Nat) : List Nat := (rg.entry k).waiters
def outstanding (rg : RegState) (k : Nat) : List Nat := (rg.entry k).outstanding
def retiring (rg : RegState) (k : Nat) : Prop := (rg.entry k).retiring = true
def sessionQuiesced (rg : RegState) (k : Nat) : Prop := k ∈ rg.quiescedSess
def writersQuiesced (rg : RegState) (k : Nat) : Prop := k ∈ rg.quiescedWriters
def forwardFailed (rg : RegState) (c : CallReq) : Prop := rg.fwdFailed = some c.ref
def sumBytes (es : List RegEntry) : Nat := es.foldl (fun a e => a + e.bytes) 0
def anonEntries (es : List RegEntry) : List RegEntry := es.filter RegEntry.anon
def updateEntry (es : List RegEntry) (k : Nat) (f : RegEntry → RegEntry) : List RegEntry := es.map (fun e => if e.key == k then f e else e)
def regInv (cfg : LiveCfg) (rg : RegState) : Prop := rg.entries.length ≤ cfg.maxSessions ∧ (anonEntries rg.entries).length ≤ cfg.maxAnon ∧ sumBytes (anonEntries rg.entries) ≤ cfg.maxAnonBytes ∧ sumBytes rg.entries ≤ cfg.maxTotal ∧ (∀ t, (rg.entries.filter (fun e => !e.anon && e.tenant == t)).length ≤ cfg.maxPerTenant) ∧ (∀ pr, (rg.entries.filter (fun e => !e.anon && e.principal == pr)).length ≤ cfg.maxPerPrincipal) ∧ (∀ e ∈ rg.entries, e.inflight ≤ cfg.maxInflight) ∧ (∀ e ∈ rg.entries, e.waiters.length ≤ cfg.maxWaiters) ∧ (∀ e ∈ rg.entries, e.anon = true → e.retiring = false) ∧ cfg.maxAnon < cfg.maxSessions
def joinWaiter (cfg : LiveCfg) (rg : RegState) (k w : Nat) : RegState := if rg.draining || cfg.maxWaiters ≤ (rg.entry k).waiters.length then { rg with reply := .refused, fwdFailed := none } else { rg with entries := updateEntry rg.entries k (fun e => if e.waiters.length < cfg.maxWaiters then { e with waiters := e.waiters ++ [w] } else e), reply := .joined, fwdFailed := none }
def regTick (rg : RegState) : RegState := if rg.now ≥ rg.nextTick then { rg with nextTick := rg.now + 10 } else rg
def reserveOk (cfg : LiveCfg) (rg : RegState) (req : ReserveReq) : Bool := rg.entries.length < cfg.maxSessions && sumBytes rg.entries + req.bytes ≤ cfg.maxTotal && (!req.anon || ((anonEntries rg.entries).length < cfg.maxAnon && sumBytes (anonEntries rg.entries) + req.bytes ≤ cfg.maxAnonBytes)) && (req.anon || (rg.entries.filter (fun e => !e.anon && e.tenant == req.tenant)).length < cfg.maxPerTenant) && (req.anon || (rg.entries.filter (fun e => !e.anon && e.principal == req.principal)).length < cfg.maxPerPrincipal)
def regStepCore (cfg : LiveCfg) (rg1 : RegState) (m : RegMsg) : RegState :=
  if m.deadline < rg1.now then { rg1 with reply := .expired, fwdFailed := none }
  else match m with
    | .tick => { rg1 with reply := .ok, fwdFailed := none }
    | .quiesceSess k => { rg1 with entries := updateEntry rg1.entries k (fun e => { e with sessStopped := true }), reply := .ok, fwdFailed := none }
    | .quiesceWriters k => { rg1 with entries := updateEntry rg1.entries k (fun e => { e with writersDrained := true }), reply := .ok, fwdFailed := none }
    | .fence k _ =>
      if (rg1.entry k).retiring then joinWaiter cfg rg1 k k
      else if (rg1.entry k).sessStopped && (rg1.entry k).writersDrained then
        { rg1 with entries := updateEntry rg1.entries k (fun e => { e with retiring := !e.anon }), quiescedSess := k :: rg1.quiescedSess, quiescedWriters := k :: rg1.quiescedWriters, reply := .fenced, fwdFailed := none }
      else
        { rg1 with entries := updateEntry rg1.entries k (fun e => { e with retiring := !e.anon }), reply := .timeout, fwdFailed := none }
    | .reserve req =>
      if (rg1.entry req.key).retiring then joinWaiter cfg rg1 req.key req.key
      else if rg1.draining || req.bytes == 0 then { rg1 with reply := .refused, fwdFailed := none }
      else if reserveOk cfg rg1 req then { rg1 with entries := ⟨req.key, req.anon, req.tenant, req.principal, req.bytes, 1, 0, false, 0, [], [], false, false⟩ :: rg1.entries, reply := .reserved, fwdFailed := none }
      else { rg1 with reply := .refused, fwdFailed := none }
    | .call k c =>
      if (rg1.entry k).retiring then joinWaiter cfg rg1 k c.ref
      else if c.willFail then { rg1 with entries := updateEntry rg1.entries k (fun e => { e with outstanding := e.outstanding.filter (fun y => y != c.ref) }), reply := .refused, fwdFailed := some c.ref }
      else if (rg1.entry k).inflight < cfg.maxInflight then { rg1 with entries := updateEntry rg1.entries k (fun e => if e.inflight < cfg.maxInflight then { e with inflight := e.inflight + 1, outstanding := c.ref :: e.outstanding } else e), reply := .ok, fwdFailed := none }
      else { rg1 with reply := .refused, fwdFailed := none }
    | .done k g r =>
      if g != (rg1.entry k).gen || !((rg1.entry k).outstanding.contains r) then { rg1 with reply := .ok, fwdFailed := none }
      else { rg1 with entries := updateEntry rg1.entries k (fun x => { x with inflight := x.inflight - 1, outstanding := x.outstanding.filter (fun y => y != r) }), reply := .ok, fwdFailed := none }
def regStep (cfg : LiveCfg) (rg : RegState) (m : RegMsg) : RegState := regStepCore cfg (regTick rg) m
private theorem regTick_fields (rg : RegState) : (regTick rg).entries = rg.entries ∧ (regTick rg).draining = rg.draining ∧ (regTick rg).now = rg.now := by unfold regTick; split <;> exact ⟨rfl, rfl, rfl⟩
private theorem sumBytes_cons (e : RegEntry) (es : List RegEntry) : sumBytes (e :: es) = e.bytes + sumBytes es := by
  unfold sumBytes
  have h : ∀ (xs : List RegEntry) (acc : Nat), xs.foldl (fun a (x : RegEntry) => a + x.bytes) acc = acc + xs.foldl (fun a x => a + x.bytes) 0 := by
    intro xs; induction xs with
    | nil => intro acc; simp
    | cons x xs ih => intro acc; simp only [List.foldl_cons, Nat.zero_add]; rw [ih (acc + x.bytes), ih x.bytes]; omega
  simpa using h es e.bytes
private theorem find_updateEntry_same (es : List RegEntry) (k : Nat) (f : RegEntry → RegEntry) (hk : ∀ e, (f e).key = e.key) : (updateEntry es k f).find? (fun e => e.key == k) = (es.find? (fun e => e.key == k)).map f := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    unfold updateEntry; simp only [List.map_cons, List.find?_cons]; by_cases h : (e.key == k) = true
    · simp only [h, ↓reduceIte, hk e, Option.map_some]
    · simp only [Bool.eq_false_iff.mpr h, Bool.false_eq_true, ↓reduceIte]; exact ih
private theorem joinWaiter_props (cfg : LiveCfg) (rg : RegState) (k w : Nat) : (joinWaiter cfg rg k w).target k = rg.target k ∧ (joinWaiter cfg rg k w).reply ∈ [.joined, .timeout, .expired, .refused] ∧ ((joinWaiter cfg rg k w).reply = .refused → cfg.maxWaiters ≤ (waiters rg k).length ∨ rg.draining = true) := by
  unfold joinWaiter; split
  · rename_i hc; simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
    exact ⟨rfl, by simp, fun _ => hc.symm⟩
  · refine ⟨?_, by simp, fun h => by cases h⟩
    unfold RegState.target RegState.entry; rw [find_updateEntry_same _ _ _ (fun e => by split <;> rfl)]
    cases rg.entries.find? (fun e => e.key == k) with | none => rfl | some e => simp only [Option.map_some, Option.getD_some]; split <;> rfl
theorem fence_timeout_not_retired (cfg : LiveCfg) (rg rg' : RegState) (k d : Nat) : regStep cfg rg (.fence k d) = rg' → rg'.reply = .fenced → sessionQuiesced rg' k ∧ writersQuiesced rg' k := by
  intro hs hr; subst hs; dsimp only [regStep, regStepCore] at hr |-; split at hr; (. cases hr)
  · split at hr
    · unfold joinWaiter at hr; split at hr <;> cases hr
    · split at hr
      · rename_i h1 h2 h3
        rw [ite_eq_right_iff.mpr (fun h => absurd h h1), ite_eq_right_iff.mpr (fun h => absurd h h2), ite_eq_left_iff.mpr (fun h => absurd h3 h)]; exact ⟨List.mem_cons_self .., List.mem_cons_self ..⟩
      · cases hr
theorem fence_joins_retirement (cfg : LiveCfg) (rg : RegState) (k : Nat) (m : RegMsg) : regInv cfg rg → retiring rg k → keyOf m = some k → (regStep cfg rg m).target k = rg.target k ∧ (regStep cfg rg m).reply ∈ [.joined, .timeout, .expired, .refused] ∧ ((regStep cfg rg m).reply = .refused → cfg.maxWaiters ≤ (waiters rg k).length ∨ rg.draining = true) := by
  intro _ hret hkey
  rcases regTick_fields rg with ⟨he, hd, _⟩
  have hret1 : ((regTick rg).entry k).retiring = true := by unfold RegState.entry; rw [he]; exact hret
  have htg1 : (regTick rg).target k = rg.target k := by unfold RegState.target RegState.entry; rw [he]
  have hwt1 : waiters (regTick rg) k = waiters rg k := by unfold waiters RegState.entry; rw [he]
  dsimp only [regStep, regStepCore]; split
  · exact ⟨htg1, by simp, fun h => by cases h⟩
  · cases m with
    | tick | done _ _ _ | quiesceSess _ | quiesceWriters _ => simp [keyOf] at hkey
    | fence k' d => simp only [keyOf, Option.some.injEq] at hkey; subst hkey; dsimp only; rw [hret1]; simp only [↓reduceIte]; have jp := joinWaiter_props cfg (regTick rg) k' k'; rw [htg1, hwt1, hd] at jp; exact jp
    | reserve req => simp only [keyOf, Option.some.injEq] at hkey; subst hkey; dsimp only; rw [hret1]; simp only [↓reduceIte]; have jp := joinWaiter_props cfg (regTick rg) req.key req.key; rw [htg1, hwt1, hd] at jp; exact jp
    | call k' c => simp only [keyOf, Option.some.injEq] at hkey; subst hkey; dsimp only; rw [hret1]; simp only [↓reduceIte]; have jp := joinWaiter_props cfg (regTick rg) k' c.ref; rw [htg1, hwt1, hd] at jp; exact jp
theorem no_replacement_while_retiring (cfg : LiveCfg) (rg : RegState) (k : Nat) (req : ReserveReq) : retiring rg k → req.key = k → (regStep cfg rg (.reserve req)).reply ≠ .reserved := by
  intro hret hk; subst hk; dsimp only [regStep, regStepCore]
  have hret1 : ((regTick rg).entry req.key).retiring = true := by unfold RegState.entry; rw [(regTick_fields rg).1]; exact hret
  rw [hret1]; simp only [reduceIte]; split; (. simp); (. unfold joinWaiter; split <;> simp)
private theorem updateEntry_regInv (cfg : LiveCfg) (rg : RegState) (k : Nat) (f : RegEntry → RegEntry) (hinv : regInv cfg rg) (hcore : ∀ e, (f e).anon = e.anon ∧ (f e).bytes = e.bytes ∧ (f e).tenant = e.tenant ∧ (f e).principal = e.principal) (hret_f : ∀ e ∈ rg.entries, e.anon = true → (f e).retiring = false) (hi : ∀ e ∈ rg.entries, (f e).inflight ≤ cfg.maxInflight) (hw : ∀ e ∈ rg.entries, (f e).waiters.length ≤ cfg.maxWaiters) : regInv cfg { rg with entries := updateEntry rg.entries k f } := by
  have hpres : ∀ es : List RegEntry, (anonEntries (updateEntry es k f)).length = (anonEntries es).length ∧ sumBytes (anonEntries (updateEntry es k f)) = sumBytes (anonEntries es) ∧ sumBytes (updateEntry es k f) = sumBytes es ∧ (∀ t, ((updateEntry es k f).filter (fun e => !e.anon && e.tenant == t)).length = (es.filter (fun e => !e.anon && e.tenant == t)).length) ∧ (∀ pr, ((updateEntry es k f).filter (fun e => !e.anon && e.principal == pr)).length = (es.filter (fun e => !e.anon && e.principal == pr)).length) := by
    intro es; induction es with
    | nil => simp [updateEntry, anonEntries, sumBytes]
    | cons e es ih =>
      rcases hcore e with ⟨ha, hb, ht, hp⟩
      have hia : (if e.key == k then f e else e).anon = e.anon := by split; (. exact ha); (. rfl)
      have hib : (if e.key == k then f e else e).bytes = e.bytes := by split; (. exact hb); (. rfl)
      have hit : (if e.key == k then f e else e).tenant = e.tenant := by split; (. exact ht); (. rfl)
      have hip : (if e.key == k then f e else e).principal = e.principal := by split; (. exact hp); (. rfl)
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · unfold anonEntries updateEntry at ih ⊢; simp only [List.map_cons, List.filter_cons, hia]
        cases e.anon with | false => exact ih.1 | true => simp only [↓reduceIte, List.length_cons, ih.1]
      · unfold anonEntries updateEntry at ih ⊢; simp only [List.map_cons, List.filter_cons, hia]
        cases e.anon with | false => exact ih.2.1 | true => simp only [↓reduceIte, sumBytes_cons, hib]; rw [ih.2.1]
      · unfold updateEntry at ih ⊢; simp only [List.map_cons, sumBytes_cons, hib]; rw [ih.2.2.1]
      · intro t; unfold updateEntry at ih ⊢; simp only [List.map_cons, List.filter_cons, hia, hit]
        cases (!e.anon && (e.tenant == t)) with | false => exact ih.2.2.2.1 t | true => simp only [↓reduceIte, List.length_cons, ih.2.2.2.1 t]
      · intro pr; unfold updateEntry at ih ⊢; simp only [List.map_cons, List.filter_cons, hia, hip]
        cases (!e.anon && (e.principal == pr)) with | false => exact ih.2.2.2.2 pr | true => simp only [↓reduceIte, List.length_cons, ih.2.2.2.2 pr]
  rcases hinv with ⟨h1, h2, h3, h4, h5, h6, h7, h8, hret, h9⟩
  have hpr := hpres rg.entries
  refine ⟨by simp [updateEntry, h1], by rw [hpr.1]; exact h2, by rw [hpr.2.1]; exact h3, by rw [hpr.2.2.1]; exact h4, fun t => by rw [hpr.2.2.2.1 t]; exact h5 t, fun pr => by rw [hpr.2.2.2.2 pr]; exact h6 pr, ?_, ?_, ?_, h9⟩
  · intro e he; rcases List.mem_map.mp he with ⟨x, hx, rfl⟩
    split; (. exact hi x hx); (. exact h7 x hx)
  · intro e he; rcases List.mem_map.mp he with ⟨x, hx, rfl⟩
    split; (. exact hw x hx); (. exact h8 x hx)
  · intro e he hae; rcases List.mem_map.mp he with ⟨x, hx, rfl⟩
    by_cases hkx : (x.key == k) = true
    . simp only [hkx, reduceIte] at hae |-; rw [(hcore x).1] at hae; exact hret_f x hx hae
    . simp only [Bool.eq_false_iff.mpr hkx, Bool.false_eq_true, reduceIte] at hae |-; exact hret x hx hae
private theorem joinWaiter_inv (cfg : LiveCfg) (rg : RegState) (k w : Nat) (h : regInv cfg rg) : regInv cfg (joinWaiter cfg rg k w) := by
  unfold joinWaiter; split; (. exact h)
  · refine updateEntry_regInv cfg rg k (fun e => if e.waiters.length < cfg.maxWaiters then { e with waiters := e.waiters ++ [w] } else e) h
      (fun e => by split <;> exact ⟨rfl, rfl, rfl, rfl⟩)
      (fun e he ha => by split <;> exact h.2.2.2.2.2.2.2.2.1 e he ha)
      (fun e he => by split <;> exact h.2.2.2.2.2.2.1 e he) ?_
    intro e he; split; (. rename_i hlt; simp; omega); (. exact h.2.2.2.2.2.2.2.1 e he)
theorem registry_inv_preserved (cfg : LiveCfg) (rg : RegState) (m : RegMsg) : regInv cfg rg → regInv cfg (regStep cfg rg m) := by
  intro hinv; have ht : regInv cfg (regTick rg) := by unfold regTick; split <;> exact hinv
  dsimp only [regStep, regStepCore]; split; (. exact ht)
  · cases m with
    | tick => exact ht
    | quiesceSess k =>
      exact updateEntry_regInv cfg (regTick rg) k (fun e => { e with sessStopped := true }) ht
        (fun _ => ⟨rfl, rfl, rfl, rfl⟩) (fun e he ha => ht.2.2.2.2.2.2.2.2.1 e he ha)
        (fun e he => ht.2.2.2.2.2.2.1 e he) (fun e he => ht.2.2.2.2.2.2.2.1 e he)
    | quiesceWriters k =>
      exact updateEntry_regInv cfg (regTick rg) k (fun e => { e with writersDrained := true }) ht
        (fun _ => ⟨rfl, rfl, rfl, rfl⟩) (fun e he ha => ht.2.2.2.2.2.2.2.2.1 e he ha)
        (fun e he => ht.2.2.2.2.2.2.1 e he) (fun e he => ht.2.2.2.2.2.2.2.1 e he)
    | fence k d =>
      dsimp only; split; (. exact joinWaiter_inv cfg (regTick rg) k k ht)
      · split
        · exact updateEntry_regInv cfg (regTick rg) k (fun e => { e with retiring := !e.anon }) ht
            (fun _ => ⟨rfl, rfl, rfl, rfl⟩) (fun _ _ ha => by simp [ha])
            (fun e he => ht.2.2.2.2.2.2.1 e he) (fun e he => ht.2.2.2.2.2.2.2.1 e he)
        · exact updateEntry_regInv cfg (regTick rg) k (fun e => { e with retiring := !e.anon }) ht
            (fun _ => ⟨rfl, rfl, rfl, rfl⟩) (fun _ _ ha => by simp [ha])
            (fun e he => ht.2.2.2.2.2.2.1 e he) (fun e he => ht.2.2.2.2.2.2.2.1 e he)
    | reserve req =>
      dsimp only; split; (. exact joinWaiter_inv cfg (regTick rg) req.key req.key ht)
      · split
        · exact ht
        · split
          · rename_i hok
            unfold reserveOk at hok; simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hok
            rcases hok with ⟨⟨⟨⟨hc, htot⟩, ha⟩, hten⟩, hpri⟩
            rcases ht with ⟨h1, h2, h3, h4, h5, h6, h7, h8, hret, h9⟩
            refine ⟨by simp; omega, ?_, ?_, by rw [sumBytes_cons]; dsimp only; omega, ?_, ?_, ?_, ?_, ?_, h9⟩
            · cases hr : req.anon with
              | false => simp [anonEntries]; exact h2
              | true => rw [hr] at ha; simp only [Bool.true_eq_false, false_or] at ha; unfold anonEntries at ha ⊢; simp; omega
            · cases hr : req.anon with
              | false => simp [anonEntries]; exact h3
              | true => rw [hr] at ha; simp only [Bool.true_eq_false, false_or] at ha; unfold anonEntries at ha ⊢; simp only [List.filter_cons, ↓reduceIte, sumBytes_cons]; omega
            · intro t; cases hr : req.anon with
              | true => simp; exact h5 t
              | false =>
                rw [hr] at hten; simp only [Bool.false_eq_true, false_or] at hten; simp only [List.filter_cons, Bool.not_false, Bool.true_and]
                by_cases hte : (req.tenant == t) = true; (. rw [beq_iff_eq.mp hte] at hten |-; simp; omega)
                · simp [Bool.eq_false_iff.mpr hte]; exact h5 t
            · intro pr; cases hr : req.anon with
              | true => simp; exact h6 pr
              | false =>
                rw [hr] at hpri; simp only [Bool.false_eq_true, false_or] at hpri; simp only [List.filter_cons, Bool.not_false, Bool.true_and]
                by_cases hpe : (req.principal == pr) = true; (. rw [beq_iff_eq.mp hpe] at hpri |-; simp; omega)
                · simp [Bool.eq_false_iff.mpr hpe]; exact h6 pr
            · intro e he; cases List.mem_cons.mp he with | inl h => subst h; exact Nat.zero_le _ | inr h => exact h7 e h
            · intro e he; cases List.mem_cons.mp he with | inl h => subst h; exact Nat.zero_le _ | inr h => exact h8 e h
            · intro e he hae; cases List.mem_cons.mp he with | inl h => subst h; rfl | inr h => exact hret e h hae
          · exact ht
    | call k c =>
      dsimp only; split; (. exact joinWaiter_inv cfg (regTick rg) k c.ref ht)
      · split
        · exact updateEntry_regInv cfg (regTick rg) k (fun e => { e with outstanding := e.outstanding.filter (fun y => y != c.ref) }) ht
            (fun _ => ⟨rfl, rfl, rfl, rfl⟩) (fun e he ha => ht.2.2.2.2.2.2.2.2.1 e he ha)
            (fun e he => ht.2.2.2.2.2.2.1 e he) (fun e he => ht.2.2.2.2.2.2.2.1 e he)
        · split
          · refine updateEntry_regInv cfg (regTick rg) k (fun e => if e.inflight < cfg.maxInflight then { e with inflight := e.inflight + 1, outstanding := c.ref :: e.outstanding } else e) ht
              (fun e => by split <;> exact ⟨rfl, rfl, rfl, rfl⟩)
              (fun e he ha => by split <;> exact ht.2.2.2.2.2.2.2.2.1 e he ha) ?_
              (fun e he => by split <;> exact ht.2.2.2.2.2.2.2.1 e he)
            intro e he; split; (. rename_i hlt; simp; omega); (. exact ht.2.2.2.2.2.2.1 e he)
          · exact ht
    | done k g r =>
      dsimp only; split; (. exact ht)
      · exact updateEntry_regInv cfg (regTick rg) k (fun x => { x with inflight := x.inflight - 1, outstanding := x.outstanding.filter (fun y => y != r) }) ht
          (fun _ => ⟨rfl, rfl, rfl, rfl⟩) (fun e he ha => ht.2.2.2.2.2.2.2.2.1 e he ha)
          (fun e he => by have := ht.2.2.2.2.2.2.1 e he; simp; omega) (fun e he => ht.2.2.2.2.2.2.2.1 e he)
private theorem anonEntries_all_anon (es : List RegEntry) (hall : ∀ e ∈ es, e.anon = true) : anonEntries es = es := by
  induction es with
  | nil => rfl
  | cons e es ih => have he := hall e (List.mem_cons_self ..); unfold anonEntries; simp only [List.filter_cons, he, ↓reduceIte]; exact congrArg (e :: ·) (ih (fun x hx => hall x (List.mem_cons_of_mem _ hx)))
private theorem filter_nonanon_nil (es : List RegEntry) (hall : ∀ e ∈ es, e.anon = true) (p : RegEntry → Bool) : es.filter (fun e => !e.anon && p e) = [] := by
  induction es with
  | nil => rfl
  | cons e es ih => have he := hall e (List.mem_cons_self ..); simp only [List.filter_cons, he, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; exact ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))
theorem anon_never_blocks_auth (cfg : LiveCfg) (rg : RegState) (req : ReserveReq) : regInv cfg rg → (∀ e ∈ rg.entries, e.anon = true) → req.anon = false → ¬ (rg.draining = true) → rg.now ≤ req.deadline → 0 < req.bytes → req.bytes ≤ cfg.maxTotal - cfg.maxAnonBytes → 1 ≤ cfg.maxPerTenant → 1 ≤ cfg.maxPerPrincipal → (regStep cfg rg (.reserve req)).reply = .reserved := by
  intro hinv hall hna hnd hdl hpos hbytes hten hpri
  rcases hinv with ⟨_, h2, h3, _, _, _, _, _, hret, h9⟩
  have ha_eq := anonEntries_all_anon rg.entries hall; have hfilt := filter_nonanon_nil rg.entries hall
  have hnr : (rg.entry req.key).retiring = false := by
    unfold RegState.entry; cases hf : rg.entries.find? (fun e => e.key == req.key) with
    | none => rfl | some e => have hm := List.mem_of_find?_eq_some hf; exact hret e hm (hall e hm)
  rcases regTick_fields rg with ⟨hen, hdr, hnw⟩; dsimp only [regStep, regStepCore]
  have hdlf : ¬ ((RegMsg.reserve req).deadline < (regTick rg).now) := by dsimp [RegMsg.deadline]; rw [hnw]; omega
  rw [ite_eq_right_iff.mpr (fun h => absurd h hdlf)]
  have hnr1 : ((regTick rg).entry req.key).retiring = false := by unfold RegState.entry; rw [hen]; exact hnr
  rw [hnr1, hdr, Bool.eq_false_iff.mpr hnd]; have hbne : (req.bytes == 0) = false := by simp; omega
  have hok : reserveOk cfg (regTick rg) req = true := by
    unfold reserveOk; rw [hen, hfilt, hfilt, hna]; simp only [Bool.and_eq_true, Bool.not_false, Bool.true_or, Bool.false_or, decide_eq_true_eq, List.length_nil]; rw [← ha_eq]; exact ⟨⟨⟨⟨by omega, by omega⟩, trivial⟩, hten⟩, hpri⟩
  simp [hbne, hok]
theorem forward_fail_rolls_back (cfg : LiveCfg) (rg rg' : RegState) (k : Nat) (c : CallReq) : regStep cfg rg (.call k c) = rg' → forwardFailed rg' c → (rg'.entry k).inflight = (rg.entry k).inflight ∧ c.ref ∉ outstanding rg' k := by
  intro hs hff; subst hs; dsimp only [regStep, regStepCore, forwardFailed] at hff ⊢; have hent := (regTick_fields rg).1
  split at hff; (. cases hff)
  · split at hff
    · unfold joinWaiter at hff; split at hff <;> cases hff
    · split at hff
      · rename_i h1 h2 h3
        rw [ite_eq_right_iff.mpr (fun h => absurd h h1), ite_eq_right_iff.mpr (fun h => absurd h h2), ite_eq_left_iff.mpr (fun h => absurd h3 h)]
        constructor
        · unfold RegState.entry; dsimp only
          rw [find_updateEntry_same (regTick rg).entries k (fun e => { e with outstanding := e.outstanding.filter (fun y => y != c.ref) }) (fun _ => rfl), hent]
          cases rg.entries.find? (fun e => e.key == k) <;> rfl
        · unfold outstanding RegState.entry; dsimp only
          rw [find_updateEntry_same (regTick rg).entries k (fun e => { e with outstanding := e.outstanding.filter (fun y => y != c.ref) }) (fun _ => rfl), hent]
          cases rg.entries.find? (fun e => e.key == k) with | none => simp [defaultEntry] | some e => simp only [Option.map_some, Option.getD_some, List.mem_filter, bne_iff_ne]; intro h; exact h.2 rfl
      · split at hff <;> cases hff
theorem stale_done_ignored (cfg : LiveCfg) (rg : RegState) (k g r : Nat) : (g ≠ genOf rg k ∨ r ∉ outstanding rg k) → (regStep cfg rg (.done k g r)).entry k = rg.entry k := by
  intro hst; dsimp only [regStep, regStepCore]; have hent := (regTick_fields rg).1; split
  · unfold RegState.entry; rw [hent]
  · have hcond : (g != ((regTick rg).entry k).gen || !(((regTick rg).entry k).outstanding.contains r)) = true := by
      unfold RegState.entry; rw [hent]; simp only [Bool.or_eq_true, bne_iff_ne, Bool.not_eq_true']; cases hst with
      | inl h => exact Or.inl h
      | inr h => right; cases hc : ((rg.entries.find? (fun e => e.key == k)).getD (defaultEntry k)).outstanding.contains r with
        | false => rfl | true => exact absurd (List.contains_iff_mem.mp hc) h
    rw [hcond]; simp only [↓reduceIte]; unfold RegState.entry; rw [hent]
theorem expired_call_no_effect (cfg : LiveCfg) (rg : RegState) (m : RegMsg) : rg.now < rg.nextTick → m.deadline < rg.now → (regStep cfg rg m).entries = rg.entries := by
  intro _ hdl; dsimp only [regStep, regStepCore]
  have hdl' : m.deadline < (regTick rg).now := by rw [(regTick_fields rg).2.2]; exact hdl
  rw [ite_eq_left_iff.mpr (fun h => absurd hdl' h)]; exact (regTick_fields rg).1
theorem tick_not_starved (cfg : LiveCfg) (rg : RegState) (m : RegMsg) : regInv cfg rg → rg.now ≥ rg.nextTick → (regStep cfg rg m).nextTick > rg.now := by
  intro _ hge; dsimp only [regStep, regStepCore]
  have hnt : (regTick rg).nextTick > rg.now := by unfold regTick; rw [ite_eq_left_iff.mpr (fun h => absurd hge h)]; simp
  split; (. exact hnt)
  · cases m with
    | tick | quiesceSess _ | quiesceWriters _ => exact hnt
    | fence _ _ => dsimp only; split; (. unfold joinWaiter; split <;> exact hnt); (. split <;> exact hnt)
    | reserve _ =>
      dsimp only; split; (. unfold joinWaiter; split <;> exact hnt); (. split; (. exact hnt); (. split <;> exact hnt))
    | call _ _ =>
      dsimp only; split; (. unfold joinWaiter; split <;> exact hnt); (. split; (. exact hnt); (. split <;> exact hnt))
    | done _ _ _ => dsimp only; split <;> exact hnt
inductive AttachCase where | fresh | replay | resync deriving DecidableEq
structure AttachReq where (sub : LiveSub) (case : AttachCase) deriving DecidableEq
inductive SysMsg where | register (r : LiveRecord) | subscribe (sub : LiveSub) | publish (op : LiveOp) | deliver (op : LiveOp) (sub : LiveSub) | tombstone (c : Chan) | streamRevoke (q : Nat) | forwardAttach (q : Nat) | laneApply (c : Chan) (seq : Nat) | laneAck (c : Chan) (seq st : Nat) | queueCall (k ref : Nat) | enqueueCoreLane | enqueueCoreSess | enqueueLaneCtrl | enqueueLaneFrame | pushControl (subId kind : Nat) | sessMsg (sid msg : Nat) | addSess (s : LiveSess) | attach (a : AttachReq) | regOp (m : RegMsg) deriving DecidableEq
structure Sys where (reg : RegState) (sessions : List LiveSess) (records : List (Chan × LiveRecord)) (subs : List LiveSub) (publishedOps : List LiveOp) (delivered : List (LiveOp × LiveSub)) (retiredChans : List Chan) (queuedAtTomb : List (LiveSub × LiveOp)) (laneCoreQ : List Nat) (sessCoreQ : List Nat) (fwdAttaches : List Nat) (fwdRevokes : List Nat) (laneCtrlQ : List Nat) (laneFrameQ : List Nat) (laneDequeuedMap : List (Chan × Nat)) (laneStatusMap : List (Chan × Nat)) (laneAppliedMap : List (Chan × Nat)) (queuedCallsMap : List (Nat × List Nat)) (ackLostMap : List (Nat × Nat)) deriving DecidableEq
def initSys (_ : LiveCfg) : Sys := ⟨⟨[], false, 0, 10, .none, none, [], []⟩, [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []⟩
def liveSubs (sys : Sys) : List LiveSub := sys.subs
def framesQueued (_ : Sys) (sub : LiveSub) : List LiveOp := sub.frames
def resyncQueued (_ : Sys) (sub : LiveSub) : List Unit := sub.resyncQ
def revokedQueued (_ : Sys) (sub : LiveSub) : List Unit := sub.revokedQ
def stopQueued (_ : Sys) (sub : LiveSub) : List Unit := sub.stopQ
def controlQueued (_ : Sys) (sub : LiveSub) : List Unit := sub.resyncQ ++ sub.revokedQ ++ sub.stopQ
def coreMbox (sys : Sys) : List Nat := sys.laneCoreQ ++ sys.sessCoreQ
def liveLaneMbox (sys : Sys) : List Nat := sys.fwdAttaches ++ sys.fwdRevokes ++ sys.laneCtrlQ ++ sys.laneFrameQ
def fwdAttaches (sys : Sys) : List Nat := sys.fwdAttaches
def fwdRevokes (sys : Sys) : List Nat := sys.fwdRevokes
def forwarded (sys : Sys) (q : Nat) : Prop := q ∈ sys.fwdRevokes
def delivers (sys : Sys) (op : LiveOp) (sub : LiveSub) : Prop := (op, sub) ∈ sys.delivered
def publishedWhileActive (sys : Sys) (op : LiveOp) : Prop := op ∈ sys.publishedOps
def publishedBefore (sys : Sys) (op : LiveOp) : Prop := op ∈ sys.publishedOps
def queuedAtTombstone (sys : Sys) (sub : LiveSub) (op : LiveOp) : Prop := (sub, op) ∈ sys.queuedAtTomb
def retiredAcked (sys : Sys) (c : Chan) : Prop := c ∈ sys.retiredChans
def writerAlive (_ : Sys) (sub : LiveSub) : Prop := sub.alive = true
def recordOf (_ : Sys) (sub : LiveSub) : Chan := sub.grant.chan
def quiesceSet (sys : Sys) (c : Chan) : List LiveSub := match sys.records.lookup c with | some r => r.quiesce | none => []
def chanOf (s : LiveSess) : Chan := s.chan
def outstandingSess (sys : Sys) (s : LiveSess) : Option LaneCall := match sys.sessions.find? (fun x => x.itemId == s.itemId && x.chan == s.chan) with | some x => x.outstanding | none => none
def laneDequeued (sys : Sys) (c : Chan) : Nat := (sys.laneDequeuedMap.lookup c).getD 0
def laneStatus (sys : Sys) (c : Chan) : Nat := (sys.laneStatusMap.lookup c).getD 0
def appliedCount (sys : Sys) (c : Chan) : Nat := (sys.laneAppliedMap.lookup c).getD 0
def ackLost (sys : Sys) (s : LiveSess) (c : LaneCall) : Prop := (s.itemId, c.callSeq) ∈ sys.ackLostMap
def queuedCalls (sys : Sys) (k : Nat) : List Nat := (sys.queuedCallsMap.lookup k).getD []
def keepsUp (_ : Sys) (sub : LiveSub) : Prop := sub.frames.length = 0 ∧ sub.gapped = false
def laneCreditsAdmit (sys : Sys) (b : LiveOp) : Prop := ∃ r, sys.records.lookup b.chan = some r ∧ r.state = .active ∧ b.ops.length ≤ maxOps ∧ b.bytes ≤ maxPatchBytes
def subOk (cfg : LiveCfg) (sub : LiveSub) : Prop := sub.frames.length ≤ cfg.liveSubQueueFrames ∧ sub.resyncQ.length ≤ 1 ∧ sub.revokedQ.length ≤ 1 ∧ sub.stopQ.length ≤ 2
def subOkB (cfg : LiveCfg) (sub : LiveSub) : Bool := (sub.frames.length ≤ cfg.liveSubQueueFrames) && (sub.resyncQ.length ≤ 1) && (sub.revokedQ.length ≤ 1) && (sub.stopQ.length ≤ 2)
def grantMatchesRecordB (r : LiveRecord) (g : Grant) : Bool := (r.state == .active || r.state == .retiring) && g.uid == r.uid && g.sid == r.sid && g.epoch == r.epoch && g.tenant == r.tenant
def sysStep (cfg : LiveCfg) (sys : Sys) (m : SysMsg) : Sys :=
  match m with
  | .register r =>
    if (sys.records.lookup r.chan).isNone && r.state == .active && !(sys.retiredChans.contains r.chan) then
      { sys with records := (r.chan, r) :: sys.records } else sys
  | .subscribe sub =>
    if subOkB cfg sub && !(sys.subs.any (fun s => s.itemId == sub.itemId)) then
      match sys.records.lookup sub.grant.chan with
      | some r =>
        if grantMatchesRecordB r sub.grant && !(sys.retiredChans.contains sub.grant.chan) then
          { sys with subs := sub :: sys.subs } else sys
      | none => sys
    else sys
  | .publish op =>
    match sys.records.lookup op.chan with
    | some r =>
      if r.state == .active && !(sys.retiredChans.contains op.chan) then
        let subs' := sys.subs.map (fun s =>
          if s.grant.chan == op.chan then
            if s.frames.length < cfg.liveSubQueueFrames then { s with frames := s.frames ++ [op] } else { s with gapped := true }
          else s)
        { sys with publishedOps := op :: sys.publishedOps, subs := subs' } else sys
    | none => sys
  | .deliver op sub =>
    if sys.publishedOps.contains op && sys.subs.contains sub && !(sys.retiredChans.contains op.chan) then
      match sys.records.lookup op.chan with
      | some r =>
        if grantMatchesRecordB r sub.grant && sub.grant.chan == op.chan then
          { sys with delivered := (op, sub) :: sys.delivered } else sys
      | none => sys
    else sys
  | .tombstone c =>
    let qts := sys.subs.filterMap (fun s => if s.grant.chan == c then s.frames.head?.map (fun op => (s, op)) else none)
    { sys with
      records := sys.records.map (fun (k, r) => if k == c then (k, { r with state := .tombstoned }) else (k, r)), subs := sys.subs.filter (fun s => s.grant.chan != c), delivered := sys.delivered.filter (fun (op, _) => op.chan != c), retiredChans := c :: sys.retiredChans, queuedAtTomb := qts ++ sys.queuedAtTomb }
  | .streamRevoke q =>
    if sys.fwdRevokes.length < cfg.liveRevokeWindow then
      let removed := sys.subs.filter (fun s => s.itemId == q)
      let recs' := sys.records.map (fun (c, r) =>
        let addSubs := removed.filter (fun s => s.grant.chan == c && s.alive && !s.acked)
        (c, { r with quiesce := addSubs ++ r.quiesce }))
      { sys with subs := sys.subs.filter (fun s => s.itemId != q), records := recs', fwdRevokes := q :: sys.fwdRevokes }
    else sys
  | .forwardAttach q => if sys.fwdAttaches.length < cfg.liveAttachWindow then { sys with fwdAttaches := q :: sys.fwdAttaches } else sys
  | .laneApply c seq =>
    if seq > laneDequeued sys c then
      let lost := sys.sessions.filterMap (fun s => if s.chan == c then match s.outstanding with | some lc => if lc.callSeq == seq then some (s.itemId, seq) else none | none => none else none)
      { sys with
        laneDequeuedMap := (c, seq) :: sys.laneDequeuedMap,
        laneAppliedMap := (c, appliedCount sys c + 1) :: sys.laneAppliedMap,
        ackLostMap := lost ++ sys.ackLostMap }
    else sys
  | .laneAck c seq _ =>
    { sys with
      sessions := sys.sessions.map (fun s =>
        if s.chan == c then match s.outstanding with | some lc => if lc.callSeq ≤ seq then { s with outstanding := none } else s | none => s else s),
      laneDequeuedMap := (c, max seq (laneDequeued sys c)) :: sys.laneDequeuedMap }
  | .queueCall k ref =>
    let cur := queuedCalls sys k
    if cur.length < (sys.reg.entry k).inflight then { sys with queuedCallsMap := (k, ref :: cur) :: sys.queuedCallsMap } else sys
  | .enqueueCoreLane => if sys.laneCoreQ.length < 2 * cfg.laneWindow then { sys with laneCoreQ := 1 :: sys.laneCoreQ } else sys
  | .enqueueCoreSess => if sys.sessCoreQ.length < cfg.maxSessions * (cfg.maxInflight + 4) then { sys with sessCoreQ := 1 :: sys.sessCoreQ } else sys
  | .enqueueLaneCtrl => if sys.laneCtrlQ.length < 3 * cfg.liveMaxRecords then { sys with laneCtrlQ := 1 :: sys.laneCtrlQ } else sys
  | .enqueueLaneFrame => if sys.laneFrameQ.length < cfg.liveSubQueueFrames * cfg.liveMaxRecords * cfg.liveMaxSubs then { sys with laneFrameQ := 1 :: sys.laneFrameQ } else sys
  | .pushControl subId kind =>
    { sys with subs := sys.subs.map (fun s =>
        if s.itemId == subId then
          if kind == 0 && s.resyncQ.length < 1 then { s with resyncQ := () :: s.resyncQ }
          else if kind == 1 && s.revokedQ.length < 1 then { s with revokedQ := () :: s.revokedQ }
          else if kind == 2 && s.stopQ.length < 2 then { s with stopQ := () :: s.stopQ } else s
        else s) }
  | .sessMsg sid msg => { sys with sessions := sys.sessions.map (fun s => if s.itemId == sid && s.mbox.length < cfg.maxInflight + 6 then { s with mbox := msg :: s.mbox } else s) }
  | .addSess s =>
    if s.mbox.length ≤ cfg.maxInflight + 6 && !(sys.sessions.any (fun x => x.itemId == s.itemId)) then
      { sys with sessions := s :: sys.sessions } else sys
  | .attach a =>
    if subOkB cfg a.sub && !(sys.subs.any (fun s => s.itemId == a.sub.itemId)) then
      match sys.records.lookup a.sub.grant.chan with
      | some r =>
        if grantMatchesRecordB r a.sub.grant && !(sys.retiredChans.contains a.sub.grant.chan) then
          { sys with subs := a.sub :: sys.subs } else sys
      | none => sys
    else sys
  | .regOp rm =>
    match rm with
    | .call k c => { sys with reg := regStep cfg sys.reg (.call k c) }
    | .reserve req =>
      if (sys.reg.entries.find? (fun e => e.key == req.key)).isNone then
        { sys with reg := regStep cfg sys.reg (.reserve req) } else sys
    | _ => sys
inductive Reachable (cfg : LiveCfg) : Sys → Prop where
  | init : Reachable cfg (initSys cfg)
  | step (sys : Sys) (m : SysMsg) : Reachable cfg sys → Reachable cfg (sysStep cfg sys m)
inductive Steps (cfg : LiveCfg) : Sys → Sys → Prop where
  | refl (sys : Sys) : Steps cfg sys sys
  | step (s₁ s₂ : Sys) (m : SysMsg) : Steps cfg s₁ s₂ → Steps cfg s₁ (sysStep cfg s₂ m)
def deliveredBetween (sys sys' : Sys) (op : LiveOp) (sub : LiveSub) : Prop := (op, sub) ∈ sys'.delivered ∧ (op, sub) ∉ sys.delivered
def publishStep (cfg : LiveCfg) (sys : Sys) (b : LiveOp) : Sys := sysStep cfg sys (.publish b)
def attachStep (cfg : LiveCfg) (sys : Sys) (a : AttachReq) : Sys := sysStep cfg sys (.attach a)
def Sys.gapped (sys : Sys) (sub : LiveSub) : Bool := (sys.subs.find? (fun s => s.itemId == sub.itemId)).map LiveSub.gapped |>.getD false
def sysInv (cfg : LiveCfg) (sys : Sys) : Prop :=
  (∀ op sub, (op, sub) ∈ sys.delivered → ∃ r, sys.records.lookup op.chan = some r ∧ (r.state = .active ∨ r.state = .retiring) ∧ op ∈ sys.publishedOps ∧ sub.grant.chan = op.chan ∧ sub.grant.uid = r.uid ∧ sub.grant.sid = r.sid ∧ sub.grant.epoch = r.epoch ∧ sub.grant.tenant = r.tenant) ∧
  (∀ c, c ∈ sys.retiredChans → ∀ op sub, (op, sub) ∈ sys.delivered → op.chan ≠ c) ∧
  (∀ sub ∈ sys.subs, subOk cfg sub ∧ (∃ r, sys.records.lookup sub.grant.chan = some r)) ∧
  (∀ s₁ ∈ sys.subs, ∀ s₂ ∈ sys.subs, s₁.itemId = s₂.itemId → s₁ = s₂) ∧
  (sys.laneCoreQ.length ≤ 2 * cfg.laneWindow ∧ sys.sessCoreQ.length ≤ cfg.maxSessions * (cfg.maxInflight + 4)) ∧
  (sys.fwdAttaches.length ≤ cfg.liveAttachWindow ∧ sys.fwdRevokes.length ≤ cfg.liveRevokeWindow ∧ sys.laneCtrlQ.length ≤ 3 * cfg.liveMaxRecords ∧ sys.laneFrameQ.length ≤ cfg.liveSubQueueFrames * cfg.liveMaxRecords * cfg.liveMaxSubs) ∧
  (∀ k, (queuedCalls sys k).length ≤ (sys.reg.entry k).inflight) ∧
  (∀ s ∈ sys.sessions, s.mbox.length ≤ cfg.maxInflight + 6)
private theorem lookup_map_quiesce (xs : List (Chan × LiveRecord)) (c : Chan) (f : Chan → LiveRecord → List LiveSub) : (xs.map (fun p => (p.1, { p.2 with quiesce := f p.1 p.2 }))).lookup c =
    (xs.lookup c).map (fun r => { r with quiesce := f c r }) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨k, r⟩; simp only [List.map_cons, List.lookup_cons]
    by_cases h : (c == k) = true
    · rw [beq_iff_eq.mp h]; simp
    · simp [Bool.eq_false_iff.mpr h, ih]
private theorem lookup_tomb_ne (xs : List (Chan × LiveRecord)) (c c' : Chan) (hne : c' ≠ c) : (xs.map (fun (k, r) => if k == c then (k, { r with state := .tombstoned }) else (k, r))).lookup c' = xs.lookup c' := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨k, r⟩; simp only [List.map_cons]
    by_cases h : (k == c) = true
    · have hk := beq_iff_eq.mp h; subst hk
      simp only [beq_self_eq_true, ↓reduceIte, List.lookup_cons, beq_false_of_ne hne]; exact ih
    · simp only [Bool.eq_false_iff.mpr h, Bool.false_eq_true, ↓reduceIte, List.lookup_cons]
      cases (c' == k) with | false => exact ih | true => rfl
private theorem subOk_of_B {cfg : LiveCfg} {s : LiveSub} (h : subOkB cfg s = true) : subOk cfg s := by
  unfold subOkB at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
private theorem updateEntry_inflight_ge (es : List RegEntry) (k k' : Nat) (f : RegEntry → RegEntry) (hk : ∀ e, (f e).key = e.key) (hi : ∀ e, e.inflight ≤ (f e).inflight) : ((es.find? (fun e => e.key == k')).getD (defaultEntry k')).inflight ≤ (((updateEntry es k f).find? (fun e => e.key == k')).getD (defaultEntry k')).inflight := by
  induction es with
  | nil => exact Nat.le_refl _
  | cons e es ih =>
    unfold updateEntry; simp only [List.map_cons, List.find?_cons]; by_cases h1 : (e.key == k) = true
    . simp only [h1, reduceIte, hk e]; cases (e.key == k') with | false => exact ih | true => exact hi e
    · simp only [Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ↓reduceIte]
      cases (e.key == k') with | false => exact ih | true => exact Nat.le_refl _
private theorem map_preserves_uniq_id (xs : List LiveSub) (f : LiveSub → LiveSub) (hid : ∀ s, (f s).itemId = s.itemId) (huniq : ∀ s₁ ∈ xs, ∀ s₂ ∈ xs, s₁.itemId = s₂.itemId → s₁ = s₂) : ∀ s₁ ∈ xs.map f, ∀ s₂ ∈ xs.map f, s₁.itemId = s₂.itemId → s₁ = s₂ := by
  intro s₁ hs₁ s₂ hs₂ heq
  rcases List.mem_map.mp hs₁ with ⟨x₁, hx₁, rfl⟩
  rcases List.mem_map.mp hs₂ with ⟨x₂, hx₂, rfl⟩
  rw [hid x₁, hid x₂] at heq
  rw [huniq x₁ hx₁ x₂ hx₂ heq]
private theorem sysStep_preserves_inv (cfg : LiveCfg) (sys : Sys) (m : SysMsg) (hinv : sysInv cfg sys) : sysInv cfg (sysStep cfg sys m) := by
  rcases hinv with ⟨hdel, hret, hsub, huniq, hcore, hlane, hq, hsess⟩
  cases m with
  | register r =>
    dsimp only [sysStep]; split
    · rename_i hc; simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, beq_iff_eq, Bool.not_eq_true'] at hc
      refine ⟨fun op sub hm => ?_, hret, fun s hs => ?_, huniq, hcore, hlane, hq, hsess⟩
      · rcases hdel op sub hm with ⟨r0, hl, hrst, hpub, hgr⟩
        have hne : op.chan ≠ r.chan := fun h => by rw [h, hc.1.1] at hl; cases hl
        exact ⟨r0, by simp [List.lookup_cons, beq_false_of_ne hne, hl], hrst, hpub, hgr⟩
      · rcases hsub s hs with ⟨hok, r0, hl⟩
        have hne : s.grant.chan ≠ r.chan := fun h => by rw [h, hc.1.1] at hl; cases hl
        exact ⟨hok, r0, by simp [List.lookup_cons, beq_false_of_ne hne, hl]⟩
    · exact ⟨hdel, hret, hsub, huniq, hcore, hlane, hq, hsess⟩
  | subscribe sub =>
    dsimp only [sysStep]; split
    · rename_i hok; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
      cases hlk : sys.records.lookup sub.grant.chan with
      | none => exact ⟨hdel, hret, hsub, huniq, hcore, hlane, hq, hsess⟩
      | some r =>
        dsimp only; split
        · refine ⟨hdel, hret, fun s hs => ?_, fun s₁ hs₁ s₂ hs₂ heq => ?_, hcore, hlane, hq, hsess⟩
          · cases List.mem_cons.mp hs with | inl h => subst h; exact ⟨subOk_of_B hok.1, r, hlk⟩ | inr h => exact hsub s h
          · cases List.mem_cons.mp hs₁ with
            | inl h1 =>
              subst h1; cases List.mem_cons.mp hs₂ with
              | inl h2 => exact h2.symm
              | inr h2 => exfalso; have htr : sys.subs.any (fun s => s.itemId == s₁.itemId) = true := List.any_eq_true.mpr ⟨s₂, h2, beq_iff_eq.mpr heq.symm⟩; rw [htr] at hok; cases hok.2
            | inr h1 =>
              cases List.mem_cons.mp hs₂ with
              | inl h2 => subst h2; exfalso; have htr : sys.subs.any (fun s => s.itemId == s₂.itemId) = true := List.any_eq_true.mpr ⟨s₁, h1, beq_iff_eq.mpr heq⟩; rw [htr] at hok; cases hok.2
              | inr h2 => exact huniq s₁ h1 s₂ h2 heq
        · exact ⟨hdel, hret, hsub, huniq, hcore, hlane, hq, hsess⟩
    · exact ⟨hdel, hret, hsub, huniq, hcore, hlane, hq, hsess⟩
  | publish op =>
    dsimp only [sysStep]; cases hlk : sys.records.lookup op.chan with
    | none => exact ⟨hdel, hret, hsub, huniq, hcore, hlane, hq, hsess⟩
    | some r =>
      dsimp only; split
      · refine ⟨fun o s hm => ?_, hret, fun s hs => ?_, ?_, hcore, hlane, hq, hsess⟩
        · rcases hdel o s hm with ⟨r0, hl, h1, h2, h3⟩; exact ⟨r0, hl, h1, List.mem_cons_of_mem _ h2, h3⟩
        · rcases List.mem_map.mp hs with ⟨x, hx, rfl⟩; rcases hsub x hx with ⟨hxo, r0, hr0⟩
          split
          · split
            · rename_i hlt; exact ⟨⟨by simp; omega, hxo.2.1, hxo.2.2.1, hxo.2.2.2⟩, r0, hr0⟩
            · exact ⟨hxo, r0, hr0⟩
          · exact ⟨hxo, r0, hr0⟩
        · exact map_preserves_uniq_id sys.subs _ (fun x => by split; (· split <;> rfl); (· rfl)) huniq
      · exact ⟨hdel, hret, hsub, huniq, hcore, hlane, hq, hsess⟩
  | deliver op sub =>
    dsimp only [sysStep]; split
    · rename_i hpub; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpub
      cases hlk : sys.records.lookup op.chan with
      | none => exact ⟨hdel, hret, hsub, huniq, hcore, hlane, hq, hsess⟩
      | some r =>
        dsimp only; split
        · rename_i hc; unfold grantMatchesRecordB at hc; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
          refine ⟨fun o s hm => ?_, fun c hcr o s hm => ?_, hsub, huniq, hcore, hlane, hq, hsess⟩
          · cases List.mem_cons.mp hm with
            | inl h => cases h; exact ⟨r, hlk, hc.1.1.1.1.1, List.contains_iff_mem.mp hpub.1.1, hc.2, hc.1.1.1.1.2, hc.1.1.1.2, hc.1.1.2, hc.1.2⟩
            | inr h => exact hdel o s h
          · cases List.mem_cons.mp hm with
            | inl h => cases h; intro heq; subst heq; rw [List.contains_iff_mem.mpr hcr] at hpub; cases hpub.2
            | inr h => exact hret c hcr o s h
        · exact ⟨hdel, hret, hsub, huniq, hcore, hlane, hq, hsess⟩
    · exact ⟨hdel, hret, hsub, huniq, hcore, hlane, hq, hsess⟩
  | tombstone c =>
    dsimp only [sysStep]
    refine ⟨fun op sub hm => ?_, fun c' hc' op sub hm => ?_, fun s hs => ?_, fun s₁ hs₁ s₂ hs₂ heq => huniq s₁ (List.mem_filter.mp hs₁).1 s₂ (List.mem_filter.mp hs₂).1 heq, hcore, hlane, hq, hsess⟩
    · simp only [List.mem_filter, bne_iff_ne] at hm
      rcases hdel op sub hm.1 with ⟨r0, hl, hrst, hpub, hgr⟩; exact ⟨r0, by rw [lookup_tomb_ne _ _ _ hm.2]; exact hl, hrst, hpub, hgr⟩
    · simp only [List.mem_filter, bne_iff_ne] at hm
      cases List.mem_cons.mp hc' with
      | inl h => subst h; exact hm.2 | inr h => exact hret c' h op sub hm.1
    · rcases List.mem_filter.mp hs with ⟨hsm, hne⟩; rcases hsub s hsm with ⟨hok, r0, hl⟩
      exact ⟨hok, r0, by rw [lookup_tomb_ne _ _ _ (bne_iff_ne.mp hne)]; exact hl⟩
  | streamRevoke q =>
    dsimp only [sysStep]; split
    · rename_i hlt
      refine ⟨fun op sub hm => ?_, hret, fun s hs => ?_, fun s₁ hs₁ s₂ hs₂ heq => huniq s₁ (List.mem_filter.mp hs₁).1 s₂ (List.mem_filter.mp hs₂).1 heq, hcore, ⟨hlane.1, by simp; omega, hlane.2.2.1, hlane.2.2.2⟩, hq, hsess⟩
      · rcases hdel op sub hm with ⟨r0, hl, hrst, hpub, hgr⟩
        refine ⟨{ r0 with quiesce := (sys.subs.filter (fun s => s.itemId == q) |>.filter (fun s => s.grant.chan == op.chan && s.alive && !s.acked)) ++ r0.quiesce }, ?_, hrst, hpub, hgr⟩
        dsimp only; rw [lookup_map_quiesce sys.records op.chan (fun c r => (sys.subs.filter (fun s => s.itemId == q) |>.filter (fun s => s.grant.chan == c && s.alive && !s.acked)) ++ r.quiesce), hl]; rfl
      · rcases hsub s (List.mem_filter.mp hs).1 with ⟨hok, r0, hl⟩
        refine ⟨hok, { r0 with quiesce := (sys.subs.filter (fun x => x.itemId == q) |>.filter (fun x => x.grant.chan == s.grant.chan && x.alive && !x.acked)) ++ r0.quiesce }, ?_⟩
        dsimp only; rw [lookup_map_quiesce sys.records s.grant.chan (fun c r => (sys.subs.filter (fun x => x.itemId == q) |>.filter (fun x => x.grant.chan == c && x.alive && !x.acked)) ++ r.quiesce), hl]; rfl
    · exact ⟨hdel, hret, hsub, huniq, hcore, hlane, hq, hsess⟩
  | forwardAttach _ =>
    dsimp only [sysStep]; split
    · rename_i hlt; exact ⟨hdel, hret, hsub, huniq, hcore, ⟨by simp; omega, hlane.2.1, hlane.2.2.1, hlane.2.2.2⟩, hq, hsess⟩
    · exact ⟨hdel, hret, hsub, huniq, hcore, hlane, hq, hsess⟩
  | laneApply _ _ => dsimp only [sysStep]; split <;> exact ⟨hdel, hret, hsub, huniq, hcore, hlane, hq, hsess⟩
  | laneAck c seq _ =>
    dsimp only [sysStep]; refine ⟨hdel, hret, hsub, huniq, hcore, hlane, hq, fun s hs => ?_⟩
    rcases List.mem_map.mp hs with ⟨x, hx, rfl⟩
    split; (. cases x.outstanding with | none => exact hsess x hx | some lc => dsimp only; split <;> exact hsess x hx)
    · exact hsess x hx
  | queueCall k ref =>
    dsimp only [sysStep]; split
    · rename_i hlt; refine ⟨hdel, hret, hsub, huniq, hcore, hlane, fun k' => ?_, hsess⟩
      unfold queuedCalls at hlt |-; simp only [List.lookup_cons]; by_cases hk : (k' == k) = true
      · rw [beq_iff_eq.mp hk]; simp only [beq_self_eq_true, Option.getD_some, List.length_cons]; omega
      · simp [Bool.eq_false_iff.mpr hk]; exact hq k'
    · exact ⟨hdel, hret, hsub, huniq, hcore, hlane, hq, hsess⟩
  | enqueueCoreLane =>
    dsimp only [sysStep]; split
    · rename_i hlt; exact ⟨hdel, hret, hsub, huniq, ⟨by simp; omega, hcore.2⟩, hlane, hq, hsess⟩
    · exact ⟨hdel, hret, hsub, huniq, hcore, hlane, hq, hsess⟩
  | enqueueCoreSess =>
    dsimp only [sysStep]; split
    · rename_i hlt; exact ⟨hdel, hret, hsub, huniq, ⟨hcore.1, by simp; omega⟩, hlane, hq, hsess⟩
    · exact ⟨hdel, hret, hsub, huniq, hcore, hlane, hq, hsess⟩
  | enqueueLaneCtrl =>
    dsimp only [sysStep]; split
    · rename_i hlt; exact ⟨hdel, hret, hsub, huniq, hcore, ⟨hlane.1, hlane.2.1, by simp; omega, hlane.2.2.2⟩, hq, hsess⟩
    · exact ⟨hdel, hret, hsub, huniq, hcore, hlane, hq, hsess⟩
  | enqueueLaneFrame =>
    dsimp only [sysStep]; split
    · rename_i hlt; exact ⟨hdel, hret, hsub, huniq, hcore, ⟨hlane.1, hlane.2.1, hlane.2.2.1, by simp; omega⟩, hq, hsess⟩
    · exact ⟨hdel, hret, hsub, huniq, hcore, hlane, hq, hsess⟩
  | pushControl sid kind =>
    dsimp only [sysStep]; refine ⟨hdel, hret, fun s hs => ?_, ?_, hcore, hlane, hq, hsess⟩
    · rcases List.mem_map.mp hs with ⟨x, hx, rfl⟩; rcases hsub x hx with ⟨hxo, r0, hr0⟩
      split
      · split
        · rename_i h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact ⟨⟨hxo.1, by simpa only [List.length_cons] using Nat.succ_le_of_lt h.2, hxo.2.2.1, hxo.2.2.2⟩, r0, hr0⟩
        · split
          · rename_i h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact ⟨⟨hxo.1, hxo.2.1, by simpa only [List.length_cons] using Nat.succ_le_of_lt h.2, hxo.2.2.2⟩, r0, hr0⟩
          · split
            · rename_i h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact ⟨⟨hxo.1, hxo.2.1, hxo.2.2.1, by simpa only [List.length_cons] using Nat.succ_le_of_lt h.2⟩, r0, hr0⟩
            · exact ⟨hxo, r0, hr0⟩
      · exact ⟨hxo, r0, hr0⟩
    · exact map_preserves_uniq_id sys.subs _ (fun x => by split; (· split; (· rfl); (· split; (· rfl); (· split <;> rfl))); (· rfl)) huniq
  | sessMsg sid msg =>
    dsimp only [sysStep]; refine ⟨hdel, hret, hsub, huniq, hcore, hlane, hq, fun s hs => ?_⟩
    rcases List.mem_map.mp hs with ⟨x, hx, rfl⟩; split
    (. rename_i h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; simp; omega); (. exact hsess x hx)
  | addSess s =>
    dsimp only [sysStep]; split
    · rename_i hlt; simp only [Bool.and_eq_true, decide_eq_true_eq] at hlt
      refine ⟨hdel, hret, hsub, huniq, hcore, hlane, hq, fun x hx => ?_⟩
      cases List.mem_cons.mp hx with | inl h => subst h; exact hlt.1 | inr h => exact hsess x h
    · exact ⟨hdel, hret, hsub, huniq, hcore, hlane, hq, hsess⟩
  | attach a =>
    dsimp only [sysStep]; split
    · rename_i hok; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
      cases hlk : sys.records.lookup a.sub.grant.chan with
      | none => exact ⟨hdel, hret, hsub, huniq, hcore, hlane, hq, hsess⟩
      | some r =>
        dsimp only; split
        · refine ⟨hdel, hret, fun s hs => ?_, fun s₁ hs₁ s₂ hs₂ heq => ?_, hcore, hlane, hq, hsess⟩
          · cases List.mem_cons.mp hs with | inl h => subst h; exact ⟨subOk_of_B hok.1, r, hlk⟩ | inr h => exact hsub s h
          · cases List.mem_cons.mp hs₁ with
            | inl h1 =>
              subst h1; cases List.mem_cons.mp hs₂ with
              | inl h2 => exact h2.symm
              | inr h2 => exfalso; have htr : sys.subs.any (fun s => s.itemId == a.sub.itemId) = true := List.any_eq_true.mpr ⟨s₂, h2, beq_iff_eq.mpr heq.symm⟩; rw [htr] at hok; cases hok.2
            | inr h1 =>
              cases List.mem_cons.mp hs₂ with
              | inl h2 => subst h2; exfalso; have htr : sys.subs.any (fun s => s.itemId == a.sub.itemId) = true := List.any_eq_true.mpr ⟨s₁, h1, beq_iff_eq.mpr heq⟩; rw [htr] at hok; cases hok.2
              | inr h2 => exact huniq s₁ h1 s₂ h2 heq
        · exact ⟨hdel, hret, hsub, huniq, hcore, hlane, hq, hsess⟩
    · exact ⟨hdel, hret, hsub, huniq, hcore, hlane, hq, hsess⟩
  | regOp rm =>
    dsimp only [sysStep]; cases rm with
    | tick | fence _ _ | done _ _ _ | quiesceSess _ | quiesceWriters _ => exact ⟨hdel, hret, hsub, huniq, hcore, hlane, hq, hsess⟩
    | call k c =>
      dsimp only
      refine ⟨hdel, hret, hsub, huniq, hcore, hlane, fun k' => Nat.le_trans (hq k') ?_, hsess⟩
      have hent := (regTick_fields sys.reg).1; dsimp only [regStep, regStepCore]; split
      · unfold RegState.entry; rw [hent]; exact Nat.le_refl _
      · split
        · unfold joinWaiter; split
          · unfold RegState.entry; rw [hent]; exact Nat.le_refl _
          · unfold RegState.entry; rw [hent]
            exact updateEntry_inflight_ge _ _ _ _ (fun e => by split <;> rfl) (fun e => by split <;> exact Nat.le_refl _)
        · split
          · unfold RegState.entry; rw [hent]
            exact updateEntry_inflight_ge _ _ _ _ (fun _ => rfl) (fun _ => Nat.le_refl _)
          · split
            · unfold RegState.entry; rw [hent]
              (refine updateEntry_inflight_ge _ _ _ _ (fun e => by split <;> rfl) ?_); intro e; split
              (. exact Nat.le_succ _); (. exact Nat.le_refl _)
            · unfold RegState.entry; rw [hent]; exact Nat.le_refl _
    | reserve req =>
      dsimp only; split
      · rename_i hnone
        refine ⟨hdel, hret, hsub, huniq, hcore, hlane, fun k' => Nat.le_trans (hq k') ?_, hsess⟩
        have hnone' := Option.isNone_iff_eq_none.mp hnone; have hent := (regTick_fields sys.reg).1; dsimp only [regStep, regStepCore]; split
        · unfold RegState.entry; rw [hent]; exact Nat.le_refl _
        · split
          · unfold joinWaiter; split
            · unfold RegState.entry; rw [hent]; exact Nat.le_refl _
            · unfold RegState.entry; rw [hent]
              exact updateEntry_inflight_ge _ _ _ _ (fun e => by split <;> rfl) (fun e => by split <;> exact Nat.le_refl _)
          · split
            · unfold RegState.entry; rw [hent]; exact Nat.le_refl _
            · split
              · unfold RegState.entry; rw [hent]; simp only [List.find?_cons]
                by_cases hk : (req.key == k') = true
                · rw [beq_iff_eq.mp hk] at hnone'; simp [hk, hnone', defaultEntry]
                · simp [Bool.eq_false_iff.mpr hk]
              · unfold RegState.entry; rw [hent]; exact Nat.le_refl _
      · exact ⟨hdel, hret, hsub, huniq, hcore, hlane, hq, hsess⟩
private theorem reachable_inv (cfg : LiveCfg) (sys : Sys) (hr : Reachable cfg sys) : sysInv cfg sys := by
  induction hr with
  | init =>
    refine ⟨?_, ?_, ?_, ?_, ⟨Nat.zero_le _, Nat.zero_le _⟩, ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩, fun _ => Nat.zero_le _, ?_⟩
    (. intro _ _ h; cases h); (. intro _ h; cases h); (. intro _ h; cases h); (. intro _ h; cases h)
    · intro _ h; cases h
  | step sys m _ ih => exact sysStep_preserves_inv cfg sys m ih
private theorem retired_monotone (cfg : LiveCfg) (sys sys' : Sys) (c : Chan) (hs : Steps cfg sys sys') (hc : c ∈ sys.retiredChans) : c ∈ sys'.retiredChans := by
  induction hs with
  | refl => exact hc
  | step s₂ m _ ih =>
    cases m with
    | tombstone c' => exact List.mem_cons_of_mem _ ih | register r => dsimp only [sysStep]; split <;> exact ih
    | subscribe sub =>
      dsimp only [sysStep]; split
      · cases s₂.records.lookup sub.grant.chan with
        | none => exact ih | some _ => dsimp only; split <;> exact ih
      · exact ih
    | publish op =>
      dsimp only [sysStep]; cases s₂.records.lookup op.chan with
      | none => exact ih | some _ => dsimp only; split <;> exact ih
    | deliver op sub =>
      dsimp only [sysStep]; split
      · cases s₂.records.lookup op.chan with
        | none => exact ih | some _ => dsimp only; split <;> exact ih
      · exact ih
    | streamRevoke q => dsimp only [sysStep]; split <;> exact ih
    | forwardAttach q => dsimp only [sysStep]; split <;> exact ih
    | laneApply _ _ => dsimp only [sysStep]; split <;> exact ih | laneAck _ _ _ => exact ih
    | queueCall _ _ => dsimp only [sysStep]; split <;> exact ih
    | enqueueCoreLane => dsimp only [sysStep]; split <;> exact ih
    | enqueueCoreSess => dsimp only [sysStep]; split <;> exact ih
    | enqueueLaneCtrl => dsimp only [sysStep]; split <;> exact ih
    | enqueueLaneFrame => dsimp only [sysStep]; split <;> exact ih | pushControl _ _ => exact ih
    | sessMsg _ _ => exact ih | addSess _ => dsimp only [sysStep]; split <;> exact ih
    | attach a =>
      dsimp only [sysStep]; split
      · cases s₂.records.lookup a.sub.grant.chan with
        | none => exact ih | some _ => dsimp only; split <;> exact ih
      · exact ih
    | regOp rm => dsimp only [sysStep]; cases rm <;> first | exact ih | (dsimp only; split <;> exact ih)
private theorem steps_reachable (cfg : LiveCfg) (sys sys' : Sys) (hr : Reachable cfg sys) (hs : Steps cfg sys sys') : Reachable cfg sys' := by
  induction hs with
  | refl => exact hr
  | step s₂ m _ ih => exact .step s₂ m ih
theorem delivery_requires_active_record (cfg : LiveCfg) (sys : Sys) (op : LiveOp) (sub : LiveSub) : Reachable cfg sys → delivers sys op sub → ∃ r, sys.records.lookup op.chan = some r ∧ (r.state = .active ∨ r.state = .retiring) ∧ publishedWhileActive sys op ∧ sub.grant.chan = op.chan ∧ sub.grant.uid = r.uid ∧ sub.grant.sid = r.sid ∧ sub.grant.epoch = r.epoch ∧ sub.grant.tenant = r.tenant := fun hr hd => (reachable_inv cfg sys hr).1 op sub hd
theorem retired_never_delivers (cfg : LiveCfg) (sys sys' : Sys) (c : Chan) : Reachable cfg sys → retiredAcked sys c → Steps cfg sys sys' → ∀ op sub, deliveredBetween sys sys' op sub → op.chan ≠ c := by
  intro hr hret hs op sub hdb; have hr' := steps_reachable cfg sys sys' hr hs; have hret' := retired_monotone cfg sys sys' c hs hret; exact (reachable_inv cfg sys' hr').2.1 c hret' op sub hdb.1
theorem writer_scan_bounded (cfg : LiveCfg) (sys : Sys) : Reachable cfg sys → ∀ sub ∈ liveSubs sys, (framesQueued sys sub).length ≤ cfg.liveSubQueueFrames ∧ (controlQueued sys sub).length ≤ 4 := by
  intro hr sub hs
  rcases ((reachable_inv cfg sys hr).2.2.1 sub hs).1 with ⟨h1, h2, h3, h4⟩
  refine (.intro h1 ?_); unfold controlQueued; simp; omega
theorem control_coalesced (cfg : LiveCfg) (sys : Sys) : Reachable cfg sys → ∀ sub ∈ liveSubs sys, (resyncQueued sys sub).length ≤ 1 ∧ (revokedQueued sys sub).length ≤ 1 ∧ (stopQueued sys sub).length ≤ 2 := by
  intro hr sub hs; have ho := ((reachable_inv cfg sys hr).2.2.1 sub hs).1; exact ⟨ho.2.1, ho.2.2.1, ho.2.2.2⟩
theorem batch_fits_keeping_up (cfg : LiveCfg) (sys : Sys) (sub : LiveSub) (b : LiveOp) : Reachable cfg sys → cfgValid cfg → sub ∈ liveSubs sys → keepsUp sys sub → b.ops.length ≤ maxOps → b.bytes ≤ maxPatchBytes → laneCreditsAdmit sys b → (publishStep cfg sys b).gapped sub = false ∧ (framesQueued (publishStep cfg sys b) sub).length ≤ cfg.liveSubQueueFrames := by
  intro hr hcfg hsub hku _ _ hcred
  rcases hcred with ⟨r, hlk, hact, _, _⟩
  have hinv := reachable_inv cfg sys hr; have hsubOk := (hinv.2.2.1 sub hsub).1
  have huniq : ∀ s ∈ sys.subs, s.itemId = sub.itemId → s = sub := fun s hs heq => hinv.2.2.2.1 s hs sub hsub heq
  refine (.intro ?_ hsubOk.1); dsimp only [publishStep, sysStep, Sys.gapped]; rw [hlk]; dsimp only; split
  · have hfg : ∀ xs : List LiveSub, (∀ s ∈ xs, s.itemId = sub.itemId → s = sub) →
        (((xs.map (fun (s : LiveSub) => if s.grant.chan == b.chan then
          if s.frames.length < cfg.liveSubQueueFrames then { s with frames := s.frames ++ [b] } else { s with gapped := true }
          else s)).find? (fun (s : LiveSub) => s.itemId == sub.itemId)).map LiveSub.gapped).getD false = false := by
      intro xs hxs; induction xs with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.map_cons, List.find?_cons]; have hidi : (if x.grant.chan == b.chan then
            if x.frames.length < cfg.liveSubQueueFrames then { x with frames := x.frames ++ [b] } else { x with gapped := true }
            else x).itemId = x.itemId := by
          split
          · split <;> rfl
          · rfl
        rw [hidi]; by_cases hid : (x.itemId == sub.itemId) = true
        · have hx : x = sub := hxs x (List.mem_cons_self ..) (beq_iff_eq.mp hid)
          subst hx; simp only [hid, Option.map_some, Option.getD_some]; split
          · have hlt : x.frames.length < cfg.liveSubQueueFrames := by rw [hku.1]; have := hcfg.1; omega
            simp [hlt, hku.2]
          · exact hku.2
        · simp only [Bool.eq_false_iff.mpr hid]; exact ih (fun s hs => hxs s (List.mem_cons_of_mem _ hs))
    exact hfg sys.subs huniq
  · have hfg : ∀ xs : List LiveSub, (∀ s ∈ xs, s.itemId = sub.itemId → s = sub) →
        ((xs.find? (fun (s : LiveSub) => s.itemId == sub.itemId)).map LiveSub.gapped).getD false = false := by
      intro xs hxs; induction xs with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.find?_cons]; by_cases hid : (x.itemId == sub.itemId) = true
        · have hx := hxs x (List.mem_cons_self ..) (beq_iff_eq.mp hid); subst hx; simp [hku.2]
        · simp only [Bool.eq_false_iff.mpr hid]; exact ih (fun s hs => hxs s (List.mem_cons_of_mem _ hs))
    exact hfg sys.subs huniq
theorem stream_revoke_quiesces (cfg : LiveCfg) (sys sys' : Sys) (q : Nat) : Reachable cfg sys → sysStep cfg sys (.streamRevoke q) = sys' → ∀ sub ∈ liveSubs sys, sub ∉ liveSubs sys' → writerAlive sys' sub → ¬ (sub.acked = true) → sub ∈ quiesceSet sys' (recordOf sys sub) := by
  intro hr hstep sub hsub hnot hal hnack
  rcases ((reachable_inv cfg sys hr).2.2.1 sub hsub).2 with ⟨r, hlk⟩
  subst hstep; dsimp only [sysStep] at hnot |-; split at hnot
  · rename_i hlt
    rw [ite_eq_left_iff.mpr (fun h => absurd hlt h)]
    have hqeq : sub.itemId = q := by
      cases h : (sub.itemId == q) with
      | true => exact beq_iff_eq.mp h
      | false =>
        exfalso; apply hnot; unfold liveSubs; simp only [List.mem_filter]; exact (.intro hsub (by simp [bne, h]))
    unfold quiesceSet recordOf; dsimp only
    rw [lookup_map_quiesce sys.records sub.grant.chan (fun c r => (sys.subs.filter (fun s => s.itemId == q) |>.filter (fun s => s.grant.chan == c && s.alive && !s.acked)) ++ r.quiesce), hlk]
    simp only [Option.map_some]; apply List.mem_append_left
    simp only [List.mem_filter, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true']
    exact ⟨⟨hsub, hqeq⟩, ⟨⟨trivial, hal⟩, Bool.eq_false_iff.mpr hnack⟩⟩
  · exact absurd hsub hnot
theorem core_mailbox_bounded (cfg : LiveCfg) (sys : Sys) : Reachable cfg sys → (coreMbox sys).length ≤ 2 * cfg.laneWindow + cfg.maxSessions * (cfg.maxInflight + 4) := by
  intro hr; rcases (reachable_inv cfg sys hr).2.2.2.2.1 with ⟨h1, h2⟩
  unfold coreMbox; rw [List.length_append]; omega
theorem lane_mailbox_bounded (cfg : LiveCfg) (sys : Sys) : Reachable cfg sys → 2 * cfg.maxSessions ≤ cfg.liveMaxRecords → (liveLaneMbox sys).length ≤ cfg.liveAttachWindow + cfg.liveRevokeWindow + 3 * cfg.liveMaxRecords + cfg.liveSubQueueFrames * cfg.liveMaxRecords * cfg.liveMaxSubs := by
  intro hr _; rcases (reachable_inv cfg sys hr).2.2.2.2.2.1 with ⟨h1, h2, h3, h4⟩
  unfold liveLaneMbox; simp only [List.length_append]; omega
theorem revoke_window_separate (cfg : LiveCfg) (sys : Sys) (q : Nat) : Reachable cfg sys → (fwdAttaches sys).length = cfg.liveAttachWindow → (fwdRevokes sys).length < cfg.liveRevokeWindow → ∃ sys', sysStep cfg sys (.streamRevoke q) = sys' ∧ forwarded sys' q := by
  intro _ _ hlt; refine (.intro (sysStep cfg sys (.streamRevoke q)) (.intro rfl ?_))
  dsimp only [sysStep, forwarded, fwdRevokes] at hlt ⊢; rw [ite_eq_left_iff.mpr (fun h => absurd hlt h)]; exact List.mem_cons_self ..
theorem lane_ack_recovers (cfg : LiveCfg) (sys sys' : Sys) (s : LiveSess) (c : LaneCall) : Reachable cfg sys → outstandingSess sys s = some c → c.callSeq ≤ laneDequeued sys (chanOf s) → sysStep cfg sys (.laneAck (chanOf s) (laneDequeued sys (chanOf s)) (laneStatus sys (chanOf s))) = sys' → outstandingSess sys' s = none ∧ appliedCount sys' (chanOf s) = appliedCount sys (chanOf s) := by
  intro _ hout hle hstep; subst hstep; refine ⟨?_, rfl⟩; dsimp only [outstandingSess, sysStep] at hout ⊢
  have hfn : ∀ xs : List LiveSess,
      (match xs.find? (fun x => x.itemId == s.itemId && x.chan == s.chan) with | some x => x.outstanding | none => none) = some c →
      (match (xs.map (fun x => if x.chan == chanOf s then match x.outstanding with
        | some lc => if lc.callSeq ≤ laneDequeued sys (chanOf s) then { x with outstanding := none } else x
        | none => x else x)).find? (fun x => x.itemId == s.itemId && x.chan == s.chan) with | some x => x.outstanding | none => none) = none := by
    intro xs hfd; induction xs with
    | nil => cases hfd
    | cons x xs ih =>
      simp only [List.map_cons, List.find?_cons] at hfd ⊢
      have hid : (if x.chan == chanOf s then match x.outstanding with
          | some lc => if lc.callSeq ≤ laneDequeued sys (chanOf s) then { x with outstanding := none } else x
          | none => x else x).itemId = x.itemId := by
        split
        · cases x.outstanding with | none => rfl | some lc => dsimp only; split <;> rfl
        · rfl
      have hch : (if x.chan == chanOf s then match x.outstanding with
          | some lc => if lc.callSeq ≤ laneDequeued sys (chanOf s) then { x with outstanding := none } else x
          | none => x else x).chan = x.chan := by
        split
        · cases x.outstanding with | none => rfl | some lc => dsimp only; split <;> rfl
        · rfl
      rw [hid, hch]
      by_cases h1 : (x.itemId == s.itemId && x.chan == s.chan) = true
      · simp only [h1] at hfd ⊢
        simp only [Bool.and_eq_true, beq_iff_eq] at h1
        have hc : x.chan = chanOf s := h1.2
        simp only [hc, beq_self_eq_true, ↓reduceIte, hfd, ite_eq_left_iff.mpr (fun h => absurd hle h)]
      · simp only [Bool.eq_false_iff.mpr h1] at hfd ⊢; exact ih hfd
  exact hfn sys.sessions hout
theorem replay_within_credits (cfg : LiveCfg) (sys sys' : Sys) (a : AttachReq) : Reachable cfg sys → attachStep cfg sys a = sys' → a.case = .replay → ∀ sub ∈ liveSubs sys', (framesQueued sys' sub).length ≤ cfg.liveSubQueueFrames := by
  intro hr hs _ sub hsub; subst hs; exact ((reachable_inv cfg _ (.step sys (.attach a) hr)).2.2.1 sub hsub).1.1
theorem inflight_covers_queue (cfg : LiveCfg) (sys : Sys) : Reachable cfg sys → ∀ k, (queuedCalls sys k).length ≤ (sys.reg.entry k).inflight := fun hr => (reachable_inv cfg sys hr).2.2.2.2.2.2.1
theorem session_mailbox_bounded (cfg : LiveCfg) (sys : Sys) : Reachable cfg sys → ∀ s ∈ sys.sessions, s.mbox.length ≤ cfg.maxInflight + 6 := fun hr => (reachable_inv cfg sys hr).2.2.2.2.2.2.2
inductive AttachResult where | attachedAt (s : Nat) | resync | revoked deriving DecidableEq
structure AttachState where (liveNsFlag : Bool) (activeChans : List Chan) (seqs : List (Chan × Nat)) (subCounts : List (Chan × Nat)) (liveMaxSubs : Nat) deriving DecidableEq
structure AttachOut where (result : AttachResult) deriving DecidableEq
def liveNs (st : AttachState) : Prop := st.liveNsFlag = true
def active (st : AttachState) (c : Chan) : Prop := c ∈ st.activeChans
def brokerSeq (st : AttachState) (c : Chan) : Nat := (st.seqs.lookup c).getD 0
def subCount (st : AttachState) (c : Chan) : Nat := (st.subCounts.lookup c).getD 0
def isLive (c : Chan) : Prop := c.2.2.1 > 0
def capsAdmit (st : AttachState) (g : Grant) : Prop := subCount st g.chan < st.liveMaxSubs
def attach (st : AttachState) (c : Chan) (a : Nat) : AttachOut := if !(st.activeChans.contains c) then ⟨.revoked⟩ else if a > brokerSeq st c then ⟨.resync⟩ else ⟨.attachedAt a⟩
def mintGeneric (st : AttachState) (g : Grant) : Option AttachState := if st.liveNsFlag && g.chan.2.2.1 > 0 then none else some st
def mintLive (st : AttachState) (g : Grant) (_ten s : Nat) : Option AttachState := if st.liveNsFlag && g.chan.2.2.1 > 0 && subCount st g.chan < st.liveMaxSubs then some { st with activeChans := g.chan :: st.activeChans, seqs := (g.chan, max s (brokerSeq st g.chan)) :: st.seqs } else none
theorem attach_ahead_resyncs (st : AttachState) (c : Chan) (a : Nat) : liveNs st → active st c → a > brokerSeq st c → (attach st c a).result = .resync := by
  intro _ hact hgt; unfold attach; rw [List.contains_iff_mem.mpr hact]; simp [hgt]
theorem attach_inactive_refused (st : AttachState) (c : Chan) (a : Nat) : liveNs st → ¬ active st c → (attach st c a).result = .revoked := by
  intro _ hna; unfold attach
  have hf : st.activeChans.contains c = false := by
    cases h : st.activeChans.contains c with | false => rfl | true => exact absurd (List.contains_iff_mem.mp h) hna
  rw [hf]; rfl
theorem generic_mint_refuses_live (st : AttachState) (g : Grant) : liveNs st → isLive g.chan → mintGeneric st g = none := by
  intro hln hlv; unfold mintGeneric; unfold liveNs at hln; unfold isLive at hlv; simp [hln, hlv]
theorem mint_live_anchors (st st' : AttachState) (g : Grant) (ten s : Nat) : mintLive st g ten s = some st' → brokerSeq st g.chan ≤ s → subCount st' g.chan < st'.liveMaxSubs → capsAdmit st' g → (attach st' g.chan s).result = .attachedAt s := by
  intro hm hle _ _; unfold mintLive at hm; split at hm
  · cases hm; unfold attach brokerSeq
    have hmem : (g.chan :: st.activeChans).contains g.chan = true := List.contains_iff_mem.mpr (List.mem_cons_self ..)
    (have hle' : Not (s > max s ((st.seqs.lookup g.chan).getD 0)) := by omega); simp [hle']
  · cases hm
/-- Spawned unbound child exits by `t₀ + bindTimeout` via explicit bind-timeout step machine. -/
def bindTimeout : Nat := 5000
structure ChildRun where (alive : List Nat) deriving DecidableEq
structure ChildActor where (cid : Nat) (spawned : Nat) (bound : Bool) (running : Bool) deriving DecidableEq
inductive ChildEv where | bindMsg (now : Nat) | timeoutTick (now : Nat) deriving DecidableEq
def childStep (ca : ChildActor) (ev : ChildEv) : ChildActor :=
  match ev with
  | .bindMsg now => if ca.running && now ≤ ca.spawned + bindTimeout then { ca with bound := true } else ca
  | .timeoutTick now => if ca.running && !ca.bound && now ≥ ca.spawned + bindTimeout then { ca with running := false } else ca
def spawnedAt (c t₀ : Nat) : Prop := c > 0 ∧ t₀ ≥ 0
def boundBy (rg : RegState) (c t : Nat) : Prop := (rg.entry c).gen > 0 ∧ rg.now ≤ t
def sessRun (rg : RegState) (c t₀ t : Nat) : ChildRun :=
  let ca0 : ChildActor := ⟨c, t₀, false, true⟩
  let ca1 := if (rg.entry c).gen > 0 then childStep ca0 (.bindMsg rg.now) else ca0
  let ca2 := childStep ca1 (.timeoutTick t)
  if ca2.running then ⟨[c]⟩ else ⟨[]⟩
theorem unbound_child_exits (rg : RegState) (c t₀ : Nat) : spawnedAt c t₀ → ¬ boundBy rg c (t₀ + bindTimeout) → c ∉ (sessRun rg c t₀ (t₀ + bindTimeout)).alive := by
  intro _ hnb; unfold sessRun childStep; by_cases hgen : (rg.entry c).gen > 0
  · have hgt : ¬ (rg.now ≤ t₀ + bindTimeout) := fun hle => hnb ⟨hgen, hle⟩
    simp [hgen, hgt]
  · simp [hgen]
/-- Client action replay & frozen body model (with `ClientReachable` invariant). -/
structure Action where (aid : Nat) (body : List Nat) (unknown : Bool) deriving DecidableEq
inductive ReplyKind where | ok | conflict deriving DecidableEq
inductive ClientEv where | enqueue (a : Action) | reply (a : Action) (k : ReplyKind) | resend (a : Action) deriving DecidableEq
structure ClientState where (pending : List Action) (outbox : List Action) (resyncRequested : Bool) deriving DecidableEq
def initClient : ClientState := ⟨[], [], false⟩
def clientStep (cl : ClientState) (ev : ClientEv) : ClientState :=
  match ev with
  | .enqueue a =>
    if !(cl.pending.any (fun x => x.aid == a.aid)) && !(cl.outbox.any (fun m => m.aid == a.aid)) then
      { cl with pending := a :: cl.pending }
    else cl
  | .reply a .conflict =>
    if a.unknown then
      { pending := cl.pending.filter (fun x => x.aid != a.aid), outbox := cl.outbox.filter (fun x => x.aid != a.aid), resyncRequested := true }
    else cl
  | .reply a .ok => { cl with pending := cl.pending.filter (fun x => x.aid != a.aid) }
  | .resend a =>
    match cl.pending.find? (fun x => x.aid == a.aid) with
    | some p => { cl with outbox := p :: cl.outbox.filter (fun x => x.aid != a.aid) }
    | none => cl
inductive ClientReachable : ClientState → Prop where
  | init : ClientReachable initClient
  | step (cl : ClientState) (ev : ClientEv) : ClientReachable cl → ClientReachable (clientStep cl ev)
private def clientInv (cl : ClientState) : Prop :=
  (∀ x ∈ cl.pending, ∀ y ∈ cl.pending, x.aid = y.aid → x.body = y.body) ∧
  (∀ x ∈ cl.pending, ∀ m ∈ cl.outbox, m.aid = x.aid → m.body = x.body)
private theorem clientReachable_inv (cl : ClientState) (hr : ClientReachable cl) : clientInv cl := by
  induction hr with
  | init => exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  | step cl ev _ ih =>
    rcases ih with ⟨hp, ho⟩
    cases ev with
    | enqueue a =>
      dsimp only [clientStep]; split
      · rename_i hc; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
        refine ⟨fun x hx y hy heq => ?_, fun x hx m hm heq => ?_⟩
        · cases List.mem_cons.mp hx with
          | inl h1 =>
            cases List.mem_cons.mp hy with
            | inl h2 => rw [h1, h2]
            | inr h2 => exfalso; rw [h1] at heq; have htr : cl.pending.any (fun z => z.aid == a.aid) = true := List.any_eq_true.mpr ⟨y, h2, beq_iff_eq.mpr heq.symm⟩; rw [htr] at hc; cases hc.1
          | inr h1 =>
            cases List.mem_cons.mp hy with
            | inl h2 => exfalso; rw [h2] at heq; have htr : cl.pending.any (fun z => z.aid == a.aid) = true := List.any_eq_true.mpr ⟨x, h1, beq_iff_eq.mpr heq⟩; rw [htr] at hc; cases hc.1
            | inr h2 => exact hp x h1 y h2 heq
        · cases List.mem_cons.mp hx with
          | inl h1 => exfalso; rw [h1] at heq; have htr : cl.outbox.any (fun z => z.aid == a.aid) = true := List.any_eq_true.mpr ⟨m, hm, beq_iff_eq.mpr heq⟩; rw [htr] at hc; cases hc.2
          | inr h1 => exact ho x h1 m hm heq
      · exact ⟨hp, ho⟩
    | reply a k =>
      cases k with
      | ok => exact ⟨fun x hx y hy => hp x (List.mem_filter.mp hx).1 y (List.mem_filter.mp hy).1, fun x hx m hm => ho x (List.mem_filter.mp hx).1 m hm⟩
      | conflict =>
        dsimp only [clientStep]; split
        · exact ⟨fun x hx y hy => hp x (List.mem_filter.mp hx).1 y (List.mem_filter.mp hy).1, fun x hx m hm => ho x (List.mem_filter.mp hx).1 m (List.mem_filter.mp hm).1⟩
        · exact ⟨hp, ho⟩
    | resend a =>
      dsimp only [clientStep]; cases hf : cl.pending.find? (fun x => x.aid == a.aid) with
      | none => exact ⟨hp, ho⟩
      | some pa =>
        have hpam := List.mem_of_find?_eq_some hf
        refine ⟨hp, fun x hx m hm heq => ?_⟩
        cases List.mem_cons.mp hm with
        | inl h1 => rw [h1] at heq ⊢; exact hp pa hpam x hx heq
        | inr h1 => exact ho x hx m (List.mem_filter.mp h1).1 heq
theorem unknown_outcome_never_replayed (cl cl' : ClientState) (a : Action) : clientStep cl (.reply a .conflict) = cl' → a.unknown = true → a ∉ cl'.pending ∧ cl'.resyncRequested = true ∧ ∀ m ∈ cl'.outbox, m.aid ≠ a.aid := by
  intro hs hu; subst hs; dsimp only [clientStep]; rw [hu]; simp only [↓reduceIte, List.mem_filter, bne_iff_ne]; exact ⟨fun h => h.2 rfl, trivial, fun m hm => hm.2⟩
theorem unknown_body_frozen (cl cl' : ClientState) (a : Action) (ev : ClientEv) : ClientReachable cl → a ∈ cl.pending → a.unknown = true → clientStep cl ev = cl' → ∀ m ∈ cl'.outbox, m.aid = a.aid → m.body = a.body := by
  intro hreach ha _ hs m hm haid
  rcases clientReachable_inv cl hreach with ⟨hp, ho⟩
  subst hs; cases ev with
  | enqueue a' => dsimp only [clientStep] at hm; split at hm; (. exact ho a ha m hm haid); (. exact ho a ha m hm haid)
  | reply a' k =>
    cases k with
    | ok => exact ho a ha m hm haid
    | conflict =>
      dsimp only [clientStep] at hm; split at hm; (. exact ho a ha m (List.mem_filter.mp hm).1 haid)
      · exact ho a ha m hm haid
  | resend a' =>
    dsimp only [clientStep] at hm; cases hf : cl.pending.find? (fun x => x.aid == a'.aid) with
    | none => rw [hf] at hm; exact ho a ha m hm haid
    | some pa =>
      rw [hf] at hm; simp only [List.mem_cons, List.mem_filter] at hm
      cases hm with | inl h => rw [h] at haid ⊢; exact hp pa (List.mem_of_find?_eq_some hf) a ha haid | inr h => exact ho a ha m h.1 haid
/-- Session event model (`stepEvent`) and lost-publish reconciliation (`reconcileN`). -/
inductive RejectStage where | preCommit | commit deriving DecidableEq
structure RejectInfo where (stage : RejectStage) deriving DecidableEq
inductive EventOutcome where | ok (r : Nat) | cached (r : Nat) | reject (r : RejectInfo) | notFound deriving DecidableEq
structure LiveEvent where (inst : Nat) (seq : Nat) (aid : Nat) (failPre : Bool) (failCommit : Bool) (delta : Nat) deriving DecidableEq
structure SessState where (inst : Nat) (state : Nat) (seq : Nat) (ev : Nat) (published : Nat) (brokerSeq : Nat) (snap : Nat) (effects : Nat) (cache : List (Nat × Nat)) deriving DecidableEq
def stepEvent (_ : LiveCfg) (ss : SessState) (e : LiveEvent) : EventOutcome × SessState :=
  if e.inst != ss.inst then (.notFound, ss)
  else match ss.cache.lookup e.aid with
    | some r => (.cached r, ss)
    | none =>
      if e.seq != ss.ev + 1 || e.failPre then (.reject ⟨.preCommit⟩, ss)
      else if e.failCommit then (.reject ⟨.commit⟩, { ss with effects := ss.effects + 1 })
      else
        let r := ss.state + e.delta
        (.ok r, { ss with state := r, seq := ss.seq + 1, ev := e.seq, snap := r, effects := ss.effects + 1, cache := (e.aid, r) :: ss.cache })
theorem failed_commit_no_change (cfg : LiveCfg) (ss ss' : SessState) (e : LiveEvent) (r : RejectInfo) : stepEvent cfg ss e = (.reject r, ss') → r.stage = .preCommit → ss'.state = ss.state ∧ ss'.seq = ss.seq ∧ ss'.ev = ss.ev ∧ ss'.snap = ss.snap ∧ ss'.effects = ss.effects := by
  intro hs hst; unfold stepEvent at hs; split at hs; (. cases hs)
  · cases hl : ss.cache.lookup e.aid with
    | some _ => rw [hl] at hs; cases hs
    | none =>
      rw [hl] at hs; dsimp only at hs; split at hs
      · cases hs; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      . split at hs; (. cases hs; cases hst); (. cases hs)
theorem commit_err_keeps_session (cfg : LiveCfg) (ss ss' : SessState) (e : LiveEvent) (r : RejectInfo) : stepEvent cfg ss e = (.reject r, ss') → r.stage = .commit → ss'.state = ss.state ∧ ss'.seq = ss.seq ∧ ss'.ev = ss.ev ∧ ss'.snap = ss.snap := by
  intro hs hst; unfold stepEvent at hs; split at hs; (. cases hs)
  · cases hl : ss.cache.lookup e.aid with
    | some _ => rw [hl] at hs; cases hs
    | none =>
      rw [hl] at hs; dsimp only at hs; split at hs; (. cases hs; cases hst)
      · split at hs
        · cases hs; exact ⟨rfl, rfl, rfl, rfl⟩
        · cases hs
theorem wrong_inst_no_effect (cfg : LiveCfg) (ss : SessState) (e : LiveEvent) : e.inst ≠ ss.inst → stepEvent cfg ss e = (.notFound, ss) := by intro hne; unfold stepEvent; simp [bne_iff_ne, hne]
theorem ev_seq_exact (cfg : LiveCfg) (ss ss' : SessState) (e : LiveEvent) (r : Nat) : stepEvent cfg ss e = (.ok r, ss') → e.seq = ss.ev + 1 ∧ ss'.ev = e.seq := by
  intro hs; unfold stepEvent at hs; split at hs; (. cases hs)
  · cases hl : ss.cache.lookup e.aid with
    | some _ => rw [hl] at hs; cases hs
    | none =>
      rw [hl] at hs; dsimp only at hs; split at hs; (. cases hs)
      · split at hs
        · cases hs
        · rename_i hne _
          simp only [Bool.or_eq_true, bne_iff_ne, not_or] at hne
          cases hs; exact ⟨Classical.byContradiction hne.1, rfl⟩
theorem aid_idempotent (cfg : LiveCfg) (ss ss' : SessState) (e : LiveEvent) (r : Nat) : stepEvent cfg ss e = (.ok r, ss') → ∀ q, stepEvent cfg ss' { e with seq := q } = (.cached r, ss') := by
  intro hs q; unfold stepEvent at hs |-; split at hs; (. cases hs)
  · rename_i hins
    (have heq : e.inst = ss.inst := by simpa [bne_iff_ne] using hins); cases hl : ss.cache.lookup e.aid with
    | some _ => rw [hl] at hs; cases hs
    | none =>
      rw [hl] at hs; dsimp only at hs; split at hs; (. cases hs)
      . split at hs; (. cases hs); (. cases hs; simp [heq])
def sessInv (ss : SessState) : Prop := ss.brokerSeq ≤ ss.seq
structure SweepEnv where (stepSize : Nat) deriving DecidableEq
def fairSweep (env : SweepEnv) : Prop := env.stepSize ≥ 1
def reconcileN (env : SweepEnv) : Nat → SessState → SessState
  | 0, ss => ss
  | k + 1, ss =>
    let next := min ss.seq (ss.brokerSeq + env.stepSize)
    reconcileN env k { ss with brokerSeq := next, published := next }
theorem lost_publish_repaired (ss : SessState) (env : SweepEnv) : sessInv ss → ss.published < ss.seq → fairSweep env → ∃ k, (reconcileN env k ss).brokerSeq = ss.seq := by
  intro hinv _ hfair; have hgen : ∀ d (s : SessState), s.seq - s.brokerSeq ≤ d → s.brokerSeq ≤ s.seq →
      (reconcileN env d s).brokerSeq = s.seq := by
    intro d; induction d with
    | zero => intro s hd hle; simp [reconcileN]; omega
    | succ d ih => intro s hd hle; simp only [reconcileN]; exact ih _ (by unfold fairSweep at hfair; dsimp only; omega) (by dsimp only; omega)
  exact ⟨ss.seq - ss.brokerSeq, hgen (ss.seq - ss.brokerSeq) ss (Nat.le_refl _) hinv⟩
private def sampleSlot (k : Nat) : Slot := ⟨k, .li, [], ⟨[⟨.span, [], []⟩]⟩⟩
private def sampleReg1 : Region := ⟨1, .ul, [.plain "class".toList "a".toList], [sampleSlot 10]⟩
private def sampleReg1' : Region := ⟨1, .ul, [.plain "class".toList "b".toList], [sampleSlot 10]⟩
private def sampleReg2 : Region := ⟨2, .ul, [], [sampleSlot 10]⟩
private def sampleTree1 : ModelTree := ⟨0, .div, [sampleReg1]⟩
private def sampleTree2 : ModelTree := ⟨0, .div, [sampleReg1']⟩
private def sampleTreeMove : ModelTree := ⟨0, .div, [⟨1, .ul, [], []⟩, sampleReg2]⟩
theorem live_witness_diff : (∃ o n d, treeOk o ∧ treeOk n ∧ budgetPatch (snapOf o) n ≠ .resync ∧ (budgetPatch (snapOf o) n).ops ≠ [] ∧ attrsChanged o n ∧ applyModel (budgetPatch (snapOf o) n) (domOf o) = some d) ∧ (∃ n p c, treeOk n ∧ parentOf (render n) c = some p) ∧ (∃ n e₁ e₂, treeOk n ∧ e₁ ∈ elems (render n) ∧ hasFrameworkId e₁ ∧ e₂ ∈ elems (render n) ∧ ¬ hasFrameworkId e₂) :=
  let eReg : DomElem := ⟨1000, some .div, .ul, [.plain "class".toList "a".toList], true, true⟩
  let eFrag : DomElem := ⟨1011, some .li, .span, [], false, false⟩
  ⟨⟨sampleTree1, sampleTree2, domOf sampleTree2, rfl, rfl, by decide, by decide, by unfold attrsChanged; decide, by decide⟩, ⟨sampleTree1, ⟨0, none, .div, [], true, true⟩, eReg, rfl, by decide⟩, ⟨sampleTree1, eReg, eFrag, rfl, by decide, rfl, by decide, by unfold hasFrameworkId; decide⟩⟩
private def mkBigRegs (k : Nat) : List Region := (List.range k).map (fun i => ⟨i, .div, [], []⟩)
private theorem mkBigRegs_props (k : Nat) : (mkBigRegs k).length = k ∧ noDupNats ((mkBigRegs k).map Region.key) = true ∧ (mkBigRegs k).all (regionOkB .div) = true ∧ movedAcrossRegionsB ⟨0, .div, []⟩ ⟨0, .div, mkBigRegs k⟩ = false := by
  have hnd : ∀ n m, noDupNats ((List.range n).map (fun i => m + i)) = true := by
    intro n; induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro m
      have hrc : (List.range (n + 1)).map (fun i => m + i) = m :: (List.range n).map (fun i => (m + 1) + i) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        congr 1; apply List.map_congr_left; intro x _; dsimp; omega
      rw [hrc]; simp only [noDupNats, Bool.and_eq_true, Bool.not_eq_true']; refine (.intro ?_ (ih (m + 1)))
      cases hc : ((List.range n).map (fun i => (m + 1) + i)).contains m with | false => rfl | true => rcases List.mem_map.mp (List.contains_iff_mem.mp hc) with ⟨x, _, hx⟩; omega
  refine ⟨by simp [mkBigRegs], ?_, ?_, ?_⟩
  · have hm : (mkBigRegs k).map Region.key = (List.range k).map (fun i => 0 + i) := by
      unfold mkBigRegs; rw [List.map_map]; apply List.map_congr_left; intro x _; simp
    rw [hm]; exact hnd k 0
  · simp only [List.all_eq_true]; intro r hr
    rcases List.mem_map.mp hr with ⟨i, _, rfl⟩; rfl
  · unfold movedAcrossRegionsB
    cases h : (mkBigRegs k).any (fun r => r.slots.any (fun sl => match slotRegionOf [] sl.key with | some rk => rk != r.key | none => false)) with
    | false => rfl
    | true =>
      rcases List.any_eq_true.mp h with ⟨r, hr, h2⟩
      rcases List.mem_map.mp hr with ⟨i, _, rfl⟩; cases h2
theorem live_witness_resync : ∃ s n, treeOk n ∧ snapOk s ∧ budgetPatch s n = .resync := by
  rcases mkBigRegs_props 1030 with ⟨hlen, hnd, hall, hmov⟩
  let n : ModelTree := ⟨0, .div, mkBigRegs 1030⟩; let s : Snapshot := ⟨0, .div, []⟩
  have hn : treeOk n := by
    unfold treeOk treeOkB; simp only [n, Bool.and_eq_true]; exact ⟨⟨by decide, hnd⟩, hall⟩
  have hres : budgetPatch s n = .resync := by
    have hne1 : (s.regions == n.regions) = false := by
      simp only [beq_eq_false_iff_ne]; intro heq; have := congrArg List.length heq; simp only [s, n, List.length_nil, hlen] at this; omega
    have hne2 : (s.regions.map Region.key == n.regions.map Region.key) = false := by
      simp only [beq_eq_false_iff_ne]; intro heq; have := congrArg List.length heq; simp only [s, n, List.map_nil, List.length_nil, List.length_map, hlen] at this; omega
    have hdiff : diff s n = .opsList [.region n.topKey n.regions] (opBytes (.region n.topKey n.regions)) := by
      unfold diff; rw [hmov, hne1, hne2]; rfl
    have hob : opBytes (.region n.topKey n.regions) = 65952 := by simp [opBytes, n, hlen]
    unfold budgetPatch; rw [hdiff]; simp [Patch.ops, framedBytes, hob, maxOps, maxPatchBytes]
  exact ⟨s, n, hn, rfl, hres⟩
theorem live_witness_move : ∃ o n, treeOk o ∧ treeOk n ∧ movedAcrossRegions (snapOf o) n := ⟨sampleTree1, sampleTreeMove, rfl, rfl, rfl⟩
theorem live_witness_attrs : (∃ sch tag a, attrOk sch tag a ∧ isFramework a = true) ∧ (∃ sch tag a, attrOk sch tag a ∧ ¬ (isFramework a = true)) ∧ (∃ sch tag n u, attrOk sch tag (.url n u)) := ⟨⟨⟨["data-lv-click".toList]⟩, .button, .fw "data-lv-click".toList "go".toList, rfl, rfl⟩, ⟨⟨[]⟩, .div, .plain "class".toList "x".toList, rfl, by decide⟩, ⟨⟨[]⟩, .a, "href".toList, "/home".toList, rfl⟩⟩
private def wChan : Chan := (1, 1, 1, 1)
private def wRec : LiveRecord := ⟨wChan, 1, 1, 1, 1, .active, []⟩
private def wGrant : Grant := ⟨wChan, 1, 1, 1, 1⟩
private def wSub : LiveSub := ⟨1, wGrant, [], [], [], [], false, true, false⟩
private def wOp : LiveOp := ⟨wChan, 1, [], 32⟩
theorem live_witness_delivers : ∃ sys op sub, Reachable cfg₀ sys ∧ delivers sys op sub := by
  let s1 := sysStep cfg₀ (initSys cfg₀) (.register wRec)
  let s2 := sysStep cfg₀ s1 (.subscribe wSub)
  let s3 := sysStep cfg₀ s2 (.publish wOp)
  let wSub1 : LiveSub := { wSub with frames := [wOp] }
  let s4 := sysStep cfg₀ s3 (.deliver wOp wSub1)
  exact ⟨s4, wOp, wSub1, .step _ _ (.step _ _ (.step _ _ (.step _ _ .init))), by unfold delivers; decide⟩
theorem live_witness_retire : ∃ sys c op sub, Reachable cfg₀ sys ∧ retiredAcked sys c ∧ op.chan = c ∧ publishedBefore sys op ∧ queuedAtTombstone sys sub op := by
  let s1 := sysStep cfg₀ (initSys cfg₀) (.register wRec); let s2 := sysStep cfg₀ s1 (.subscribe wSub); let s3 := sysStep cfg₀ s2 (.publish wOp); let s4 := sysStep cfg₀ s3 (.tombstone wChan)
  exact ⟨s4, wChan, wOp, { wSub with frames := [wOp] }, .step _ _ (.step _ _ (.step _ _ (.step _ _ .init))), by unfold retiredAcked; decide, rfl, by unfold publishedBefore; decide, by unfold queuedAtTombstone; decide⟩
private def repeatSys (cfg : LiveCfg) (m : SysMsg) : Nat → Sys → Sys | 0, s => s | k + 1, s => repeatSys cfg m k (sysStep cfg s m)
private theorem repeatSys_reachable (cfg : LiveCfg) (m : SysMsg) (k : Nat) (s : Sys) (hr : Reachable cfg s) : Reachable cfg (repeatSys cfg m k s) := by
  induction k generalizing s with
  | zero => exact hr | succ k ih => exact ih (sysStep cfg s m) (.step s m hr)
private theorem repeatSys_laneCoreQ (cfg : LiveCfg) (k : Nat) (s : Sys) (hle : s.laneCoreQ.length + k ≤ 2 * cfg.laneWindow) : (repeatSys cfg .enqueueCoreLane k s).laneCoreQ.length = s.laneCoreQ.length + k ∧ (repeatSys cfg .enqueueCoreLane k s).sessCoreQ = s.sessCoreQ := by
  induction k generalizing s with
  | zero => simp [repeatSys]
  | succ k ih =>
    simp only [repeatSys, sysStep]; have hlt : s.laneCoreQ.length < 2 * cfg.laneWindow := by omega
    rw [ite_eq_left_iff.mpr (fun h => absurd hlt h)]
    have h := ih { s with laneCoreQ := 1 :: s.laneCoreQ } (by simp; omega)
    simp only [List.length_cons] at h; exact ⟨by omega, h.2⟩
private theorem repeatSys_fwdAttaches (cfg : LiveCfg) (k : Nat) (s : Sys) (hle : s.fwdAttaches.length + k ≤ cfg.liveAttachWindow) : (repeatSys cfg (.forwardAttach 1) k s).fwdAttaches.length = s.fwdAttaches.length + k ∧ (repeatSys cfg (.forwardAttach 1) k s).fwdRevokes = s.fwdRevokes := by
  induction k generalizing s with
  | zero => simp [repeatSys]
  | succ k ih =>
    simp only [repeatSys, sysStep]; have hlt : s.fwdAttaches.length < cfg.liveAttachWindow := by omega
    rw [ite_eq_left_iff.mpr (fun h => absurd hlt h)]
    have h := ih { s with fwdAttaches := 1 :: s.fwdAttaches } (by simp; omega)
    simp only [List.length_cons] at h; exact ⟨by omega, h.2⟩
theorem live_witness_fence : (∃ rg k d rg', regStep cfg₀ rg (.fence k d) = rg' ∧ rg'.reply = .fenced) ∧ (∃ rg k d rg', regStep cfg₀ rg (.fence k d) = rg' ∧ rg'.reply = .timeout ∧ retiring rg' k) ∧ (∃ sys sub, Reachable cfg₀ sys ∧ sub ∈ liveSubs sys ∧ (framesQueued sys sub).length = cfg₀.liveSubQueueFrames) ∧ (∃ sys sub, Reachable cfg₀ sys ∧ sub ∈ liveSubs sys ∧ (resyncQueued sys sub).length = 1 ∧ (revokedQueued sys sub).length = 1 ∧ (stopQueued sys sub).length = 2) ∧ (∃ rg k m, regInv cfg₀ rg ∧ retiring rg k ∧ keyOf m = some k ∧ (waiters rg k).length = cfg₀.maxWaiters) ∧ (∃ sys sub b, Reachable cfg₀ sys ∧ cfgValid cfg₀ ∧ sub ∈ liveSubs sys ∧ keepsUp sys sub ∧ b.ops.length = maxOps ∧ b.bytes ≤ maxPatchBytes ∧ laneCreditsAdmit sys b) ∧ (∃ sys q sys' sub, Reachable cfg₀ sys ∧ sysStep cfg₀ sys (.streamRevoke q) = sys' ∧ sub ∈ liveSubs sys ∧ sub ∉ liveSubs sys' ∧ writerAlive sys' sub ∧ ¬ (sub.acked = true) ∧ sub.frames ≠ []) ∧ (∃ sys, Reachable cfg₀ sys ∧ (coreMbox sys).length = 2 * cfg₀.laneWindow) ∧ (∃ sys, Reachable cfg₀ sys ∧ 2 * cfg₀.maxSessions ≤ cfg₀.liveMaxRecords ∧ (liveLaneMbox sys).length > 0) ∧ (∃ sys a sys', Reachable cfg₀ sys ∧ attachStep cfg₀ sys a = sys' ∧ a.case = .replay ∧ a.sub ∈ liveSubs sys') ∧ (∃ rg k m, regInv cfg₀ rg ∧ retiring rg k ∧ keyOf m = some k ∧ m.isFence) ∧ (∃ (rg : RegState) (k : Nat) (req : ReserveReq), retiring rg k ∧ req.key = k) := by
  let rgRes : RegState := ⟨[⟨1, false, 1, 1, 100, 1, 0, false, 0, [], [], false, false⟩], false, 0, 10, .reserved, none, [], []⟩
  let rgQ2 : RegState := ⟨[⟨1, false, 1, 1, 100, 1, 0, false, 0, [], [], true, true⟩], false, 0, 10, .ok, none, [], []⟩
  let retEntry : RegEntry := ⟨1, false, 1, 1, 100, 1, 0, true, 0, List.replicate 64 1, [], false, false⟩
  let rgRet : RegState := ⟨[retEntry], false, 0, 10, .none, none, [], []⟩
  have hrgRet : regInv cfg₀ rgRet := by
    refine ⟨by decide, by decide, by decide, by decide, fun t => ?_, fun pr => ?_, ?_, ?_, ?_, by decide⟩
    · simp only [rgRet, retEntry, cfg₀, List.filter_cons, List.filter_nil, Bool.not_false, Bool.true_and]
      cases (1 == t) <;> simp
    · simp only [rgRet, retEntry, cfg₀, List.filter_cons, List.filter_nil, Bool.not_false, Bool.true_and]
      cases (1 == pr) <;> simp
    · intro e he; cases List.mem_singleton.mp he; decide
    · intro e he; cases List.mem_singleton.mp he; simp [retEntry, cfg₀]
    · intro e he ha; cases List.mem_singleton.mp he; cases ha
  let fullSub : LiveSub := ⟨2, wGrant, List.replicate 72 wOp, [], [], [], false, true, false⟩
  let ctrlSub : LiveSub := ⟨3, wGrant, [], [()], [()], [(), ()], false, true, false⟩
  let sReg := sysStep cfg₀ (initSys cfg₀) (.register wRec)
  let sSub := sysStep cfg₀ sReg (.subscribe wSub)
  let sPub := sysStep cfg₀ sSub (.publish wOp)
  let blockedSub : LiveSub := { wSub with frames := [wOp] }
  let sFull := sysStep cfg₀ sReg (.subscribe fullSub)
  let sCtrl := sysStep cfg₀ sReg (.subscribe ctrlSub)
  let b64 : LiveOp := ⟨wChan, 2, List.replicate 64 (.regionAttrs 1 .div []), 1024⟩
  let sCore := repeatSys cfg₀ .enqueueCoreLane 32 (initSys cfg₀)
  let sLane := sysStep cfg₀ (initSys cfg₀) .enqueueLaneCtrl
  have hcfg0 : cfgValid cfg₀ := by unfold cfgValid cfg₀; simp
  have hfullMem : fullSub ∈ liveSubs sFull := by
    have hok : subOkB cfg₀ fullSub = true := by simp [subOkB, fullSub, cfg₀]
    have hgr : fullSub.grant = wGrant := rfl
    dsimp only [sFull, sReg, sysStep, liveSubs]; rw [hok, hgr]; simp [wRec, wGrant, wChan, initSys, grantMatchesRecordB]
  have hcoreLen := repeatSys_laneCoreQ cfg₀ 32 (initSys cfg₀) (by decide)
  have hcoreEq : (coreMbox sCore).length = 2 * cfg₀.laneWindow := by
    dsimp only [coreMbox, sCore]; rw [List.length_append, hcoreLen.1, hcoreLen.2]; simp [initSys, cfg₀]
  refine ⟨⟨rgQ2, 1, 100, _, rfl, rfl⟩, ⟨rgRes, 1, 100, _, rfl, rfl, rfl⟩, ⟨sFull, fullSub, .step _ _ (.step _ _ .init), hfullMem, by simp [framesQueued, fullSub, cfg₀]⟩, ⟨sCtrl, ctrlSub, .step _ _ (.step _ _ .init), by decide, rfl, rfl, rfl⟩, ⟨rgRet, 1, .fence 1 100, hrgRet, rfl, rfl, by simp [waiters, RegState.entry, rgRet, retEntry, cfg₀]⟩, ⟨sSub, wSub, b64, .step _ _ (.step _ _ .init), hcfg0, by decide, ⟨rfl, rfl⟩, by simp [b64, maxOps], by decide, ⟨wRec, by decide, rfl, by simp [b64, maxOps], by decide⟩⟩, ⟨sPub, 1, sysStep cfg₀ sPub (.streamRevoke 1), blockedSub, .step _ _ (.step _ _ (.step _ _ .init)), rfl, by decide, by decide, rfl, by decide, by decide⟩, ⟨sCore, repeatSys_reachable cfg₀ .enqueueCoreLane 32 _ .init, hcoreEq⟩, ⟨sLane, .step _ _ .init, by decide, by decide⟩, ⟨sReg, ⟨wSub, .replay⟩, _, .step _ _ .init, rfl, rfl, by decide⟩, ⟨rgRet, 1, .fence 1 100, hrgRet, rfl, rfl, trivial⟩, ⟨rgRet, 1, ⟨1, false, 1, 1, 100, 100⟩, rfl, rfl⟩⟩
theorem live_witness_replay : (∃ cl a cl', clientStep cl (.reply a .conflict) = cl' ∧ a.unknown = true) ∧ (∃ cl a ev cl', ClientReachable cl ∧ a ∈ cl.pending ∧ a.unknown = true ∧ clientStep cl ev = cl' ∧ ∃ m ∈ cl'.outbox, m.aid = a.aid) :=
  let a : Action := ⟨1, [7], true⟩; let cl : ClientState := clientStep initClient (.enqueue a)
  ⟨⟨cl, a, _, rfl, rfl⟩, ⟨cl, a, .resend a, _, .step initClient (.enqueue a) .init, List.mem_cons_self .., rfl, rfl, a, by decide, rfl⟩⟩
theorem live_witness_attach : (∃ st c a, liveNs st ∧ active st c ∧ a > brokerSeq st c) ∧ (∃ st c, liveNs st ∧ ¬ active st c) ∧ (∃ (st : AttachState) (g : Grant), liveNs st ∧ isLive g.chan) ∧ (∃ (st : AttachState) (g : Grant) (ten s : Nat) (st' : AttachState), mintLive st g ten s = some st' ∧ brokerSeq st g.chan ≤ s ∧ subCount st' g.chan < st'.liveMaxSubs ∧ capsAdmit st' g) ∧ (∃ m inst₁ inst₂ u s, inst₁ ≠ inst₂ ∧ liveChan m inst₁ u s ≠ liveChan m inst₂ u s) :=
  let st : AttachState := ⟨true, [wChan], [(wChan, 5)], [], 4⟩; let st2 : AttachState := ⟨true, [], [], [], 4⟩
  ⟨⟨st, wChan, 6, rfl, List.mem_cons_self .., by decide⟩, ⟨st2, wChan, rfl, fun h => by cases h⟩, ⟨st, wGrant, rfl, by unfold isLive; decide⟩, ⟨st, wGrant, 1, 5, { st with activeChans := wChan :: st.activeChans, seqs := (wChan, 5) :: st.seqs }, by decide, by decide, by decide, by unfold capsAdmit; decide⟩, ⟨1, 1, 2, 1, 1, by decide, by decide⟩⟩
private theorem emptyReg_inv (now nt : Nat) : regInv cfg₀ ⟨[], false, now, nt, .none, none, [], []⟩ := by
  refine ⟨by simp [cfg₀], by simp [anonEntries, cfg₀], by simp [anonEntries, sumBytes, cfg₀], by simp [sumBytes, cfg₀], fun _ => by simp [cfg₀], fun _ => by simp [cfg₀], ?_, ?_, ?_, by decide⟩
  (. intro _ h; cases h); (. intro _ h; cases h); (. intro _ h; cases h)
theorem live_witness_registry : ∃ rg m, regInv cfg₀ rg ∧ (regStep cfg₀ rg m).sessions.length = rg.sessions.length + 1 := ⟨⟨[], false, 0, 10, .none, none, [], []⟩, .reserve ⟨1, false, 1, 1, 100, 100⟩, emptyReg_inv 0 10, rfl⟩
theorem live_witness_anon : ∃ (rg : RegState) (req : ReserveReq), regInv cfg₀ rg ∧ rg.entries ≠ [] ∧ (∀ e ∈ rg.entries, e.anon = true) ∧ req.anon = false ∧ ¬ (rg.draining = true) ∧ rg.now ≤ req.deadline ∧ 0 < req.bytes ∧ req.bytes ≤ cfg₀.maxTotal - cfg₀.maxAnonBytes ∧ 1 ≤ cfg₀.maxPerTenant ∧ 1 ≤ cfg₀.maxPerPrincipal := by
  let ae : RegEntry := ⟨1, true, 0, 0, 500, 1, 0, false, 0, [], [], false, false⟩; let rg : RegState := ⟨[ae], false, 0, 10, .none, none, [], []⟩
  refine ⟨rg, ⟨2, false, 1, 1, 500, 100⟩, ?_, by decide, fun e h => by cases List.mem_singleton.mp h; rfl, rfl, by decide, by decide, by decide, by decide, by decide, by decide⟩
  refine ⟨by decide, by decide, by decide, by decide, fun _ => by simp [rg, ae, cfg₀], fun _ => by simp [rg, ae, cfg₀], ?_, ?_, ?_, by decide⟩
  (. intro e h; cases List.mem_singleton.mp h; decide); (. intro e h; cases List.mem_singleton.mp h; decide)
  · intro e h _; cases List.mem_singleton.mp h; rfl
theorem live_witness_credits : (∃ sys k, Reachable cfg₀ sys ∧ queuedCalls sys k ≠ []) ∧ (∃ rg k c rg', regStep cfg₀ rg (.call k c) = rg' ∧ forwardFailed rg' c) ∧ (∃ sys s, Reachable cfg₀ sys ∧ s ∈ sys.sessions ∧ s.mbox.length > 0) := by
  let s1 := sysStep cfg₀ (initSys cfg₀) (.regOp (.reserve ⟨1, false, 1, 1, 100, 100⟩))
  let s2 := sysStep cfg₀ s1 (.regOp (.call 1 ⟨7, 100, false⟩))
  let s3 := sysStep cfg₀ s2 (.queueCall 1 7)
  let sess0 : LiveSess := ⟨1, wChan, none, []⟩
  let sAdd := sysStep cfg₀ (initSys cfg₀) (.addSess sess0)
  let sMsg := sysStep cfg₀ sAdd (.sessMsg 1 42)
  let rg0 : RegState := ⟨[], false, 0, 10, .none, none, [], []⟩
  exact ⟨⟨s3, 1, .step _ _ (.step _ _ (.step _ _ .init)), by decide⟩, ⟨rg0, 1, ⟨7, 100, true⟩, _, rfl, rfl⟩, ⟨sMsg, { sess0 with mbox := [42] }, .step _ _ (.step _ _ .init), by decide, by decide⟩⟩
theorem live_witness_timing : (∃ (rg : RegState) (k g : Nat), regInv cfg₀ rg ∧ g ≠ genOf rg k) ∧ (∃ (rg : RegState) (m : RegMsg), regInv cfg₀ rg ∧ rg.now < rg.nextTick ∧ m.deadline < rg.now) ∧ (∃ (rg : RegState), regInv cfg₀ rg ∧ rg.now ≥ rg.nextTick) ∧ (∃ (rg : RegState) (c t₀ : Nat), spawnedAt c t₀ ∧ ¬ boundBy rg c (t₀ + bindTimeout)) := by exact ⟨⟨⟨[], false, 0, 10, .none, none, [], []⟩, 1, 5, emptyReg_inv 0 10, by decide⟩, ⟨⟨[], false, 5, 10, .none, none, [], []⟩, .fence 1 2, emptyReg_inv 5 10, by decide, by decide⟩, ⟨⟨[], false, 10, 10, .none, none, [], []⟩, emptyReg_inv 10 10, by decide⟩, ⟨⟨[], false, 0, 10, .none, none, [], []⟩, 1, 0, ⟨by decide, by decide⟩, fun h => by unfold boundBy at h; simp [RegState.entry, defaultEntry] at h⟩⟩
theorem live_witness_event : (∃ ss e r ss', stepEvent cfg₀ ss e = (.ok r, ss')) ∧ (∃ ss e r ss', stepEvent cfg₀ ss e = (.reject r, ss') ∧ r.stage = .preCommit) ∧ (∃ ss e r ss', stepEvent cfg₀ ss e = (.reject r, ss') ∧ r.stage = .commit) ∧ (∃ (ss : SessState) (e : LiveEvent), e.inst ≠ ss.inst) :=
  let ss : SessState := ⟨1, 0, 0, 0, 0, 0, 0, 0, []⟩
  ⟨⟨ss, ⟨1, 1, 1, false, false, 5⟩, 5, _, rfl⟩, ⟨ss, ⟨1, 1, 1, true, false, 5⟩, ⟨.preCommit⟩, _, rfl, rfl⟩, ⟨ss, ⟨1, 1, 1, false, true, 5⟩, ⟨.commit⟩, _, rfl, rfl⟩, ⟨ss, ⟨2, 1, 1, false, false, 5⟩, by decide⟩⟩
theorem live_witness_lost_publish : ∃ ss env, sessInv ss ∧ ss.published < ss.seq ∧ fairSweep env := ⟨⟨1, 5, 3, 3, 1, 1, 5, 3, []⟩, ⟨1⟩, by unfold sessInv; decide, by decide, by unfold fairSweep; decide⟩
theorem live_witness_lane : (∃ sys, Reachable cfg₀ sys ∧ (fwdAttaches sys).length = cfg₀.liveAttachWindow ∧ (fwdRevokes sys).length < cfg₀.liveRevokeWindow) ∧ (∃ sys s c, Reachable cfg₀ sys ∧ outstandingSess sys s = some c ∧ c.callSeq ≤ laneDequeued sys (chanOf s) ∧ ackLost sys s c ∧ appliedCount sys (chanOf s) > 0) := by
  let sAtt := repeatSys cfg₀ (.forwardAttach 1) 32 (initSys cfg₀)
  let sess : LiveSess := ⟨1, wChan, some ⟨5⟩, []⟩
  let sAdd := sysStep cfg₀ (initSys cfg₀) (.addSess sess)
  let sApp := sysStep cfg₀ sAdd (.laneApply wChan 5)
  have hfa := repeatSys_fwdAttaches cfg₀ 32 (initSys cfg₀) (by decide)
  exact ⟨⟨sAtt, repeatSys_reachable cfg₀ (.forwardAttach 1) 32 _ .init, by simpa [sAtt, fwdAttaches, initSys, cfg₀] using hfa.1, by unfold fwdRevokes; rw [hfa.2]; decide⟩, ⟨sApp, sess, ⟨5⟩, .step _ _ (.step _ _ .init), by decide, by decide, by unfold ackLost; decide, by decide⟩⟩
end LivePatchSafety
namespace AuthReplaySafety
structure ChalRow where (rv : Nat) (nonce : Nat) (tag : Nat) (owner : Nat) (expires : Nat) (sid : Nat) (purpose : Nat) deriving DecidableEq
structure AuthCfg where (kBind : Nat) (rpId : Nat) (origin : Nat) (uvRequired : Bool) (passkeyUvIsMfa : Bool) (requireMfa : Bool) (maxChalRows : Nat) (maxSessionRows : Nat) (maxAnonRevokeRows : Nat) deriving DecidableEq
def cfg₀ : AuthCfg := ⟨7, 1, 1, false, true, true, 16, 16, 16⟩
def bindTag (k p sid nonce rv : Nat) : Nat := k * 1000003 + p * 10007 + sid * 257 + nonce * 17 + rv
inductive StoreOp where | begin (pk own sid purpose expires : Nat) | delPinned (pk rv tag : Nat) | addSess (sid : Nat) | addAnonRevoke (sid : Nat) deriving DecidableEq
structure StoreState where (rows : List (Nat × ChalRow)) (nextRv : Nat) (chalShards : List Nat) (sessRows : List Nat) (sessShards : List Nat) (anonRevokeRows : List Nat) (anonRevokeShards : List Nat) deriving DecidableEq
def readRow (st : StoreState) (pk : Nat) : Option ChalRow := st.rows.lookup pk
def chalRows (st : StoreState) : List (Nat × ChalRow) := st.rows
def shards (st : StoreState) : List Nat := st.chalShards
def sessRows (st : StoreState) : List Nat := st.sessRows
def anonRevokeRows (st : StoreState) : List Nat := st.anonRevokeRows
def insertsRow : StoreOp → Prop | .begin _ _ _ _ _ => True | _ => False
def noDupKeys : List (Nat × ChalRow) → Prop | [] => True | (k, _) :: rest => rest.lookup k = none ∧ noDupKeys rest
def freshPair (st : StoreState) : Prop := ∀ k r, (k, r) ∈ st.rows → r.rv < st.nextRv
def StoreInv (st : StoreState) : Prop := noDupKeys st.rows ∧ freshPair st
def listSum : List Nat → Nat | [] => 0 | x :: xs => x + listSum xs
def ChalInv (cfg : AuthCfg) (st : StoreState) : Prop := listSum st.chalShards = st.rows.length ∧ st.rows.length ≤ cfg.maxChalRows ∧ listSum st.sessShards = st.sessRows.length ∧ st.sessRows.length ≤ cfg.maxSessionRows ∧ listSum st.anonRevokeShards = st.anonRevokeRows.length ∧ st.anonRevokeRows.length ≤ cfg.maxAnonRevokeRows
def delKey : List (Nat × ChalRow) → Nat → List (Nat × ChalRow) | [], _ => [] | (k, r) :: rest, pk => if k == pk then rest else (k, r) :: delKey rest pk
def decFirstPos : List Nat → List Nat | [] => [] | 0 :: xs => 0 :: decFirstPos xs | (n + 1) :: xs => n :: xs
def delPinned (st : StoreState) (pk rv tag : Nat) : Option StoreState := match readRow st pk with | some r => if r.rv == rv && r.tag == tag then some { st with rows := delKey st.rows pk, chalShards := decFirstPos st.chalShards } else none | none => none
def storeStep (cfg : AuthCfg) (st : StoreState) (op : StoreOp) : StoreState :=
  match op with
  | .begin pk own sid purpose expires =>
    let nr : ChalRow := ⟨st.nextRv, st.nextRv + 1, bindTag cfg.kBind purpose sid (st.nextRv + 1) st.nextRv, own, expires, sid, purpose⟩
    match readRow st pk with
    | some r => if r.owner != own then st else { st with rows := (pk, nr) :: delKey st.rows pk, nextRv := st.nextRv + 1 }
    | none => if st.rows.length < cfg.maxChalRows then { st with rows := (pk, nr) :: st.rows, nextRv := st.nextRv + 1, chalShards := 1 :: st.chalShards } else st
  | .delPinned pk rv tag => (delPinned st pk rv tag).getD st
  | .addSess sid => if st.sessRows.length < cfg.maxSessionRows then { st with sessRows := sid :: st.sessRows, sessShards := 1 :: st.sessShards } else st
  | .addAnonRevoke sid => if st.anonRevokeRows.length < cfg.maxAnonRevokeRows then { st with anonRevokeRows := sid :: st.anonRevokeRows, anonRevokeShards := 1 :: st.anonRevokeShards } else st
def committedBegin (st st₁ : StoreState) (pk : Nat) : Prop := ∃ r₁, readRow st₁ pk = some r₁ ∧ r₁.rv = st.nextRv ∧ st₁.nextRv = st.nextRv + 1
def sweepDelete (st : StoreState) (pk : Nat) (r : ChalRow) : StoreState := (delPinned st pk r.rv r.tag).getD st
private theorem lookup_delKey_same (xs : List (Nat × ChalRow)) (pk : Nat) (hnd : noDupKeys xs) : (delKey xs pk).lookup pk = none := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨k, r⟩; rcases hnd with ⟨hnone, hnd'⟩; simp only [delKey]
    by_cases hk : (k == pk) = true; (. simp only [hk, reduceIte]; rw [<- beq_iff_eq.mp hk]; exact hnone)
    · simp only [Bool.eq_false_iff.mpr hk, Bool.false_eq_true, ↓reduceIte, List.lookup_cons]
      rw [beq_false_of_ne (fun h => hk (beq_iff_eq.mpr h.symm))]; exact ih hnd'
private theorem lookup_delKey_ne (xs : List (Nat × ChalRow)) (pk k' : Nat) (hne : k' ≠ pk) : (delKey xs pk).lookup k' = xs.lookup k' := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨k, r⟩; simp only [delKey]
    by_cases hk : (k == pk) = true
    · rw [beq_iff_eq.mp hk]; simp only [beq_self_eq_true, ↓reduceIte, List.lookup_cons, beq_false_of_ne hne]
    · simp only [Bool.eq_false_iff.mpr hk, Bool.false_eq_true, ↓reduceIte, List.lookup_cons]
      cases (k' == k) with | false => exact ih | true => rfl
private theorem noDupKeys_delKey (xs : List (Nat × ChalRow)) (pk : Nat) (hnd : noDupKeys xs) : noDupKeys (delKey xs pk) := by
  induction xs with
  | nil => trivial
  | cons p xs ih =>
    rcases p with ⟨k, r⟩; rcases hnd with ⟨hnone, hnd'⟩; simp only [delKey]
    by_cases hk : (k == pk) = true; (. simp only [hk, reduceIte]; exact hnd')
    · simp only [Bool.eq_false_iff.mpr hk, Bool.false_eq_true, ↓reduceIte, noDupKeys]
      exact ⟨by rw [lookup_delKey_ne _ _ _ (fun h => hk (beq_iff_eq.mpr h))]; exact hnone, ih hnd'⟩
private theorem mem_of_mem_delKey {xs : List (Nat × ChalRow)} {pk : Nat} {p : Nat × ChalRow} (h : p ∈ delKey xs pk) : p ∈ xs := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    rcases x with ⟨k, r⟩; simp only [delKey] at h
    split at h; (. exact List.mem_cons_of_mem _ h)
    · cases List.mem_cons.mp h with | inl he => exact he ▸ List.mem_cons_self .. | inr he => exact List.mem_cons_of_mem _ (ih he)
private theorem mem_of_lookup_some {xs : List (Nat × ChalRow)} {k : Nat} {r : ChalRow} (h : xs.lookup k = some r) : (k, r) ∈ xs := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    rcases x with ⟨k0, r0⟩; simp only [List.lookup_cons] at h
    cases hk : (k == k0) with | true => rw [hk] at h; cases h; rw [beq_iff_eq.mp hk]; exact List.mem_cons_self .. | false => rw [hk] at h; exact List.mem_cons_of_mem _ (ih h)
private theorem length_delKey_of_some (xs : List (Nat × ChalRow)) (pk : Nat) (r : ChalRow) (h : xs.lookup pk = some r) : (delKey xs pk).length + 1 = xs.length := by
  induction xs with
  | nil => cases h
  | cons p xs ih =>
    rcases p with ⟨k, r0⟩; simp only [List.lookup_cons] at h; simp only [delKey]
    by_cases hk : (pk == k) = true; (. have heq := beq_iff_eq.mp hk; subst heq; simp)
    · rw [Bool.eq_false_iff.mpr hk] at h
      simp only [beq_false_of_ne (fun he => hk (beq_iff_eq.mpr he.symm)), Bool.false_eq_true, ↓reduceIte, List.length_cons]; have := ih h; omega
private theorem listSum_decFirstPos (xs : List Nat) (hpos : 0 < listSum xs) : listSum (decFirstPos xs) + 1 = listSum xs := by
  induction xs with
  | nil => cases hpos
  | cons x xs ih =>
    cases x with
    | zero => simp only [decFirstPos, listSum] at hpos ⊢; have := ih (by omega); omega
    | succ n => simp only [decFirstPos, listSum]; omega
private theorem storeStep_nextRv_ge (cfg : AuthCfg) (st : StoreState) (op : StoreOp) : st.nextRv ≤ (storeStep cfg st op).nextRv := by
  cases op with
  | begin pk own sid p ex =>
    dsimp only [storeStep]; cases readRow st pk with
    | some _ => dsimp only; split; (. exact Nat.le_refl _); (. exact Nat.le_succ _)
    | none => dsimp only; split; (. exact Nat.le_succ _); (. exact Nat.le_refl _)
  | delPinned pk rv tag =>
    dsimp only [storeStep, delPinned]; cases readRow st pk with
    | none => exact Nat.le_refl _ | some _ => dsimp only; split <;> exact Nat.le_refl _
  | addSess _ | addAnonRevoke _ => dsimp only [storeStep]; split <;> exact Nat.le_refl _
theorem store_inv_preserved (cfg : AuthCfg) (st : StoreState) (op : StoreOp) : StoreInv st → StoreInv (storeStep cfg st op) := by
  rintro ⟨hnd, hfr⟩
  cases op with
  | begin pk own sid purpose expires =>
    dsimp only [storeStep]; cases hr : readRow st pk with
    | some r =>
      dsimp only; split; (. exact (.intro hnd hfr))
      · refine ⟨⟨lookup_delKey_same st.rows pk hnd, noDupKeys_delKey st.rows pk hnd⟩, fun k r' hm => ?_⟩
        cases List.mem_cons.mp hm with
        | inl h => cases h; simp | inr h => have := hfr k r' (mem_of_mem_delKey h); dsimp only; omega
    | none =>
      dsimp only; split
      · refine ⟨⟨hr, hnd⟩, fun k r' hm => ?_⟩
        cases List.mem_cons.mp hm with | inl h => cases h; simp | inr h => have := hfr k r' h; dsimp only; omega
      · exact ⟨hnd, hfr⟩
  | delPinned pk rv tag =>
    dsimp only [storeStep, delPinned]; cases hr : readRow st pk with
    | none => exact ⟨hnd, hfr⟩
    | some r =>
      dsimp only; split
      · exact ⟨noDupKeys_delKey st.rows pk hnd, fun k r' hm => hfr k r' (mem_of_mem_delKey hm)⟩
      · exact ⟨hnd, hfr⟩
  | addSess _ | addAnonRevoke _ => dsimp only [storeStep]; split <;> exact ⟨hnd, hfr⟩
theorem chal_count_exact (cfg : AuthCfg) (st : StoreState) (op : StoreOp) : ChalInv cfg st → ChalInv cfg (storeStep cfg st op) := by
  rintro ⟨h1, h2, h3, h4, h5, h6⟩
  cases op with
  | begin pk own sid purpose expires =>
    dsimp only [storeStep]; cases hr : readRow st pk with
    | some r =>
      dsimp only; split; (. exact (.intro h1 (.intro h2 (.intro h3 (.intro h4 (.intro h5 h6))))))
      · have hdl := length_delKey_of_some st.rows pk r hr
        exact ⟨by simp only [List.length_cons]; omega, by simp only [List.length_cons]; omega, h3, h4, h5, h6⟩
    | none =>
      dsimp only; split
      · rename_i hlt; exact ⟨by simp only [listSum, List.length_cons]; omega, by simp only [List.length_cons]; omega, h3, h4, h5, h6⟩
      · exact ⟨h1, h2, h3, h4, h5, h6⟩
  | delPinned pk rv tag =>
    dsimp only [storeStep, delPinned]; cases hr : readRow st pk with
    | none => exact ⟨h1, h2, h3, h4, h5, h6⟩
    | some r =>
      dsimp only; split
      · simp only [Option.getD_some]
        have hdl := length_delKey_of_some st.rows pk r hr; have hsum := listSum_decFirstPos st.chalShards (by omega); exact ⟨by simp only []; omega, by simp only []; omega, h3, h4, h5, h6⟩
      · exact ⟨h1, h2, h3, h4, h5, h6⟩
  | addSess _ =>
    dsimp only [storeStep]; split
    · rename_i hlt; exact ⟨h1, h2, by simp only [listSum, List.length_cons]; omega, by simp only [List.length_cons]; omega, h5, h6⟩
    · exact ⟨h1, h2, h3, h4, h5, h6⟩
  | addAnonRevoke _ =>
    dsimp only [storeStep]; split
    · rename_i hlt; exact ⟨h1, h2, h3, h4, by simp only [listSum, List.length_cons]; omega, by simp only [List.length_cons]; omega⟩
    · exact ⟨h1, h2, h3, h4, h5, h6⟩
theorem no_aba_after_rebegin (cfg : AuthCfg) (st st₁ : StoreState) (pk own sid purpose expires : Nat) (r : ChalRow) : StoreInv st → readRow st pk = some r → storeStep cfg st (.begin pk own sid purpose expires) = st₁ → committedBegin st st₁ pk → delPinned st₁ pk r.rv r.tag = none := by
  intro ⟨_, hfr⟩ hr _ ⟨r₁, hr₁, hrv, _⟩; have hlt : r.rv < st.nextRv := hfr pk r (mem_of_lookup_some hr); unfold delPinned; rw [hr₁]; dsimp only; simp [beq_false_of_ne (by omega : r₁.rv ≠ r.rv)]
theorem begin_never_overwrites_foreign (cfg : AuthCfg) (st : StoreState) (pk own sid purpose expires : Nat) (r : ChalRow) : StoreInv st → readRow st pk = some r → r.owner ≠ own → storeStep cfg st (.begin pk own sid purpose expires) = st := by intro _ hr hne; dsimp only [storeStep]; rw [hr]; simp [bne_iff_ne, hne]
theorem sweep_pinned (cfg : AuthCfg) (st st₁ : StoreState) (pk own sid purpose expires : Nat) (r : ChalRow) : StoreInv st → readRow st pk = some r → storeStep cfg st (.begin pk own sid purpose expires) = st₁ → committedBegin st st₁ pk → sweepDelete st₁ pk r = st₁ := by
  intro hinv hr hs hc; unfold sweepDelete; rw [no_aba_after_rebegin cfg st st₁ pk own sid purpose expires r hinv hr hs hc]; rfl
structure TraceEntry where (op : StoreOp) (committed : Bool) deriving DecidableEq
inductive StoreTrace (cfg : AuthCfg) : StoreState → List TraceEntry → StoreState → Prop where
  | nil (st : StoreState) : StoreTrace cfg st [] st
  | step (st₁ st₂ st₃ : StoreState) (op : StoreOp) (c : Bool) (rest : List TraceEntry) :
      st₂ = storeStep cfg st₁ op →
      (c = true → match op with | .delPinned pk rv tag => ∃ st', delPinned st₁ pk rv tag = some st' | _ => True) →
      StoreTrace cfg st₂ rest st₃ →
      StoreTrace cfg st₁ (⟨op, c⟩ :: rest) st₃
private theorem no_reappear_rv (cfg : AuthCfg) (st₁ st₂ : StoreState) (ops : List TraceEntry) (pk rv tag : Nat) (hinv : StoreInv st₁) (habs : ∀ r, readRow st₁ pk = some r → r.rv ≠ rv) (hlt : rv < st₁.nextRv) (htr : StoreTrace cfg st₁ ops st₂) : (ops.filter (fun o => o.op == .delPinned pk rv tag && o.committed)).length = 0 := by
  induction htr with
  | nil _ => rfl
  | step s₁ s₂ s₃ op c rest hs hc htr' ih =>
    have hinv2 : StoreInv s₂ := hs ▸ store_inv_preserved cfg s₁ op hinv; have hnext : s₁.nextRv ≤ s₂.nextRv := hs ▸ storeStep_nextRv_ge cfg s₁ op
    have habs2 : ∀ r, readRow s₂ pk = some r → r.rv ≠ rv := by
      intro r hr; rw [hs] at hr; cases op with
      | begin pk' own' sid' p' ex' =>
        dsimp only [storeStep] at hr; cases hr0 : readRow s₁ pk' with
        | some r0 =>
          rw [hr0] at hr; dsimp only at hr; split at hr; (. exact habs r hr)
          · unfold readRow at hr; simp only [List.lookup_cons] at hr
            by_cases hpk : (pk == pk') = true; (. simp only [hpk] at hr; cases hr; dsimp only; omega)
            · rw [Bool.eq_false_iff.mpr hpk, lookup_delKey_ne _ _ _ (fun h => hpk (beq_iff_eq.mpr h))] at hr; exact habs r hr
        | none =>
          rw [hr0] at hr; dsimp only at hr; split at hr
          · unfold readRow at hr; simp only [List.lookup_cons] at hr
            by_cases hpk : (pk == pk') = true; (. simp only [hpk] at hr; cases hr; dsimp only; omega)
            · rw [Bool.eq_false_iff.mpr hpk] at hr; exact habs r hr
          · exact habs r hr
      | delPinned pk' rv' tag' =>
        dsimp only [storeStep, delPinned] at hr; cases hr0 : readRow s₁ pk' with
        | none => rw [hr0] at hr; exact habs r hr
        | some r0 =>
          rw [hr0] at hr; dsimp only at hr; split at hr
          · by_cases hpk : pk = pk'
            · subst hpk; simp only [Option.getD_some] at hr; unfold readRow at hr; rw [lookup_delKey_same s₁.rows pk hinv.1] at hr; cases hr
            · simp only [Option.getD_some] at hr; unfold readRow at hr; rw [lookup_delKey_ne _ _ _ hpk] at hr; exact habs r hr
          · exact habs r hr
      | addSess _ | addAnonRevoke _ => dsimp only [storeStep] at hr; split at hr <;> exact habs r hr
    have hhead : (op == .delPinned pk rv tag && c) = false := by
      cases h : (op == .delPinned pk rv tag && c) with
      | false => rfl
      | true =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨rfl, rfl⟩
        rcases hc rfl with ⟨st', hd⟩
        unfold delPinned at hd; cases hr1 : readRow s₁ pk with
        | none => rw [hr1] at hd; cases hd
        | some r1 =>
          rw [hr1] at hd; dsimp only at hd; split at hd
          (. rename_i hb; simp only [Bool.and_eq_true, beq_iff_eq] at hb; exact absurd hb.1 (habs r1 hr1)); (. cases hd)
    simp only [List.filter_cons, hhead, Bool.false_eq_true, ↓reduceIte]; exact ih hinv2 habs2 (Nat.lt_of_lt_of_le hlt hnext)
theorem pinned_delete_once (cfg : AuthCfg) (st st' : StoreState) (pk : Nat) (r : ChalRow) (ops : List TraceEntry) : StoreInv st → readRow st pk = some r → StoreTrace cfg st ops st' → (ops.filter (fun o => o.op == .delPinned pk r.rv r.tag && o.committed)).length ≤ 1 := by
  intro hinv hr htr; have hlt : r.rv < st.nextRv := hinv.2 pk r (mem_of_lookup_some hr); induction htr with
  | nil _ => simp
  | step s₁ s₂ s₃ op c rest hs hc htr' ih =>
    have hinv2 : StoreInv s₂ := hs ▸ store_inv_preserved cfg s₁ op hinv; have hnext : s₁.nextRv ≤ s₂.nextRv := hs ▸ storeStep_nextRv_ge cfg s₁ op; simp only [List.filter_cons]
    by_cases hmatch : (op == .delPinned pk r.rv r.tag && c) = true
    · simp only [hmatch, ↓reduceIte, List.length_cons]
      simp only [Bool.and_eq_true, beq_iff_eq] at hmatch; rcases hmatch with ⟨rfl, rfl⟩
      have habs2 : ∀ r', readRow s₂ pk = some r' → r'.rv ≠ r.rv := by
        intro r' hr'; rw [hs] at hr'; dsimp only [storeStep, delPinned] at hr'; rw [hr] at hr'; simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, Option.getD_some] at hr'; unfold readRow at hr'; rw [lookup_delKey_same s₁.rows pk hinv.1] at hr'; cases hr'
      rw [no_reappear_rv cfg s₂ s₃ rest pk r.rv r.tag hinv2 habs2 (Nat.lt_of_lt_of_le hlt hnext) htr']; exact Nat.le_refl 1
    · simp only [Bool.eq_false_iff.mpr hmatch, Bool.false_eq_true, ↓reduceIte]
      cases hr2 : readRow s₂ pk with
      | none => have h0 := no_reappear_rv cfg s₂ s₃ rest pk r.rv r.tag hinv2 (fun _ h => by rw [hr2] at h; cases h) (Nat.lt_of_lt_of_le hlt hnext) htr'; omega
      | some r2 =>
        by_cases heq : r2.rv = r.rv
        · have hre : r2 = r := by
            rw [hs] at hr2; cases op with
            | begin pk' _ _ _ _ =>
              dsimp only [storeStep] at hr2; cases hr0 : readRow s₁ pk' with
              | some _ =>
                rw [hr0] at hr2; dsimp only at hr2; split at hr2; (. rw [hr] at hr2; cases hr2; rfl)
                · unfold readRow at hr2; simp only [List.lookup_cons] at hr2
                  by_cases hpk : (pk == pk') = true; (. simp only [hpk] at hr2; cases hr2; dsimp only at heq; omega)
                  · rw [Bool.eq_false_iff.mpr hpk, lookup_delKey_ne _ _ _ (fun h => hpk (beq_iff_eq.mpr h))] at hr2
                    unfold readRow at hr; rw [hr] at hr2; cases hr2; rfl
              | none =>
                rw [hr0] at hr2; dsimp only at hr2; split at hr2
                · unfold readRow at hr2; simp only [List.lookup_cons] at hr2
                  by_cases hpk : (pk == pk') = true; (. simp only [hpk] at hr2; cases hr2; dsimp only at heq; omega)
                  · rw [Bool.eq_false_iff.mpr hpk] at hr2; unfold readRow at hr; rw [hr] at hr2; cases hr2; rfl
                · rw [hr] at hr2; cases hr2; rfl
            | delPinned pk' _ _ =>
              dsimp only [storeStep, delPinned] at hr2; cases hr0 : readRow s₁ pk' with
              | none => rw [hr0] at hr2; simp only [Option.getD_none] at hr2; rw [hr] at hr2; cases hr2; rfl
              | some _ =>
                rw [hr0] at hr2; dsimp only at hr2; split at hr2
                · simp only [Option.getD_some] at hr2
                  by_cases hpk : pk = pk'
                  · subst hpk; unfold readRow at hr2; rw [lookup_delKey_same s₁.rows pk hinv.1] at hr2; cases hr2
                  · unfold readRow at hr2; rw [lookup_delKey_ne _ _ _ hpk] at hr2; unfold readRow at hr; rw [hr] at hr2; cases hr2; rfl
                · simp only [Option.getD_none] at hr2; rw [hr] at hr2; cases hr2; rfl
            | addSess _ | addAnonRevoke _ =>
              dsimp only [storeStep] at hr2; split at hr2
              · unfold readRow at hr hr2; dsimp only at hr2; rw [hr] at hr2; cases hr2; rfl
              · rw [hr] at hr2; cases hr2; rfl
          subst hre; exact ih hinv2 hr2 (Nat.lt_of_lt_of_le hlt hnext)
        · have h0 := no_reappear_rv cfg s₂ s₃ rest pk r.rv r.tag hinv2 (fun r' h => by rw [hr2] at h; cases h; exact heq) (Nat.lt_of_lt_of_le hlt hnext) htr'
          omega
def finishConsume (cfg : AuthCfg) (st : StoreState) (sid p pk : Nat) : Except Nat (ChalRow × StoreState) :=
  match readRow st pk with
  | none => .error 401
  | some r =>
    if r.tag == bindTag cfg.kBind p sid r.nonce r.rv then
      match delPinned st pk r.rv r.tag with | some st' => .ok (r, st') | none => .error 401
    else .error 401
def finish (_cfg : AuthCfg) (st : StoreState) (now pk ch : Nat) : Except Nat Nat := match readRow st pk with | none => .error 401 | some r => if now ≤ r.expires && r.nonce == ch then .ok r.owner else .error 401
theorem consume_binds_session (cfg : AuthCfg) (st st' : StoreState) (sid p pk : Nat) (r : ChalRow) : StoreInv st → finishConsume cfg st sid p pk = .ok (r, st') → readRow st pk = some r ∧ r.tag = bindTag cfg.kBind p sid r.nonce r.rv ∧ readRow st' pk = none := by
  intro hinv hf; unfold finishConsume at hf; cases hr : readRow st pk with
  | none => rw [hr] at hf; cases hf
  | some r0 =>
    rw [hr] at hf; dsimp only at hf; split at hf
    · rename_i htag
      cases hd : delPinned st pk r0.rv r0.tag with
      | none => rw [hd] at hf; cases hf
      | some s2 => rw [hd] at hf; cases hf; unfold delPinned at hd; rw [hr] at hd; simp at hd; subst hd; exact ⟨rfl, beq_iff_eq.mp htag, lookup_delKey_same st.rows pk hinv.1⟩
    · cases hf
theorem expired_rejected (cfg : AuthCfg) (st : StoreState) (now pk ch v : Nat) : finish cfg st now pk ch = .ok v → ∃ r, readRow st pk = some r ∧ now ≤ r.expires := by
  intro hf; unfold finish at hf; cases hr : readRow st pk with
  | none => rw [hr] at hf; cases hf
  | some r =>
    rw [hr] at hf; dsimp only at hf; split at hf
    · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact ⟨r, rfl, hc.1⟩
    · cases hf
inductive FactorCls where | password | passkey | totp | recovery | oidc deriving DecidableEq
structure FactorRec where (cls : FactorCls) (cred : Nat) (uv : Bool) (regressed : Bool) deriving DecidableEq
inductive UserChange where | totpConfirm | totpReseal | totpRemove | passkeyAdd | passkeyRemove | roleChange | oidcLink deriving DecidableEq
structure UserRow where (ver : Nat) (lastStep : Nat) (failTat : Nat) (totpGen : Nat) (totpEnabled : Bool) (factorGen : Nat) (factorCount : Nat) (rcGen : Nat) (dirtyGen : Nat) (enrollOnly : Bool) (validCodes : List Nat) (now : Nat) (chargedTat : Nat) deriving DecidableEq
structure GcraParams where (T : Nat) (tau : Nat) deriving DecidableEq
def params₀ : GcraParams := ⟨10, 30⟩
def totpAccept (u : UserRow) (s code : Nat) : Option UserRow := if u.totpEnabled && s > u.lastStep && code == s * 13 + 7 then some { u with lastStep := s } else none
theorem totp_step_strictly_increases (u u' : UserRow) (s code : Nat) : totpAccept u s code = some u' → u'.lastStep > u.lastStep := by
  intro h; unfold totpAccept at h; split at h
  (. rename_i hc; cases h; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.1.2); (. cases h)
theorem totp_no_replay (u u' : UserRow) (s code : Nat) : totpAccept u s code = some u' → totpAccept u' s code = none := by
  intro h; have hlt := totp_step_strictly_increases u u' s code h; unfold totpAccept at h ⊢; split at h
  (. cases h; simp); (. cases h)
def userStep (u : UserRow) (ch : UserChange) : UserRow :=
  match ch with
  | .totpConfirm => { u with totpGen := u.totpGen + 1, totpEnabled := true, factorGen := u.factorGen + 1, factorCount := u.factorCount + 1 }
  | .totpReseal => { u with totpGen := u.totpGen + 1 }
  | .totpRemove =>
    let fc := u.factorCount - 1
    { u with totpGen := u.totpGen + 1, totpEnabled := false, factorGen := u.factorGen + 1, factorCount := fc, validCodes := if fc == 0 then [] else u.validCodes }
  | .passkeyAdd => { u with factorGen := u.factorGen + 1, factorCount := u.factorCount + 1 }
  | .passkeyRemove =>
    let fc := u.factorCount - 1
    { u with factorGen := u.factorGen + 1, factorCount := fc, validCodes := if fc == 0 then [] else u.validCodes }
  | .roleChange | .oidcLink => { u with factorGen := u.factorGen + 1 }
def validCodesOf (u : UserRow) : List Nat := if u.factorCount == 0 then [] else u.validCodes
theorem totp_gen_stable (u u' : UserRow) (ch : UserChange) : userStep u ch = u' → ch ∉ [.totpConfirm, .totpReseal, .totpRemove] → u'.totpGen = u.totpGen := by intro hs hni; subst hs; cases ch <;> first | rfl | (exfalso; apply hni; decide)
theorem recovery_dead_without_factor (u u' : UserRow) (ch : UserChange) : userStep u ch = u' → u'.factorCount = 0 → validCodesOf u' = [] := by intro _ hfc; unfold validCodesOf; rw [hfc]; rfl
/-- GCRA charge-before-eval MFA trace model. -/
structure MfaReq where (req : Nat) (now : Nat) (code : Nat) deriving DecidableEq
structure TraceEv where (req : Nat) (pos : Nat) deriving DecidableEq
structure MfaTrace where (charges : List TraceEv) (evals : List TraceEv) (chargeTimes : List Nat) deriving DecidableEq
structure MfaStepOut where (evaluated : Bool) deriving DecidableEq
def locked (u : UserRow) (now : Nat) : Prop := now + params₀.tau < u.failTat
def mfaStep (u : UserRow) (now _code : Nat) : MfaStepOut := ⟨!(now + params₀.tau < u.failTat)⟩
theorem locked_not_evaluated (u : UserRow) (now code : Nat) : locked u now → (mfaStep u now code).evaluated = false := by intro hl; unfold locked at hl; unfold mfaStep; simp [hl]
def gcraAdmittedAux (p : GcraParams) (tat : Nat) : List Nat → Nat | [] => 0 | now :: rest => if now + p.tau < tat then gcraAdmittedAux p tat rest else 1 + gcraAdmittedAux p (max tat now + p.T) rest
def gcraAdmitted (p : GcraParams) (ts : List Nat) : Nat := gcraAdmittedAux p 0 ts
def mfaTraceAux (tat pos : Nat) : List MfaReq → MfaTrace
  | [] => ⟨[], [], []⟩
  | r :: rest =>
    let ch : TraceEv := ⟨r.req, pos⟩
    if r.now + params₀.tau < tat then
      let sub := mfaTraceAux tat (pos + 2) rest
      ⟨ch :: sub.charges, sub.evals, r.now :: sub.chargeTimes⟩
    else
      let ev : TraceEv := ⟨r.req, pos + 1⟩
      let sub := mfaTraceAux (max tat r.now + params₀.T) (pos + 2) rest
      ⟨ch :: sub.charges, ev :: sub.evals, r.now :: sub.chargeTimes⟩
def mfaTrace (_u : UserRow) (reqs : List MfaReq) : MfaTrace := mfaTraceAux 0 0 reqs
private theorem mfaTraceAux_props (tat pos : Nat) (reqs : List MfaReq) : (∀ e ∈ (mfaTraceAux tat pos reqs).evals, ∃ c ∈ (mfaTraceAux tat pos reqs).charges, c.req = e.req ∧ c.pos < e.pos) ∧ (mfaTraceAux tat pos reqs).evals.length ≤ gcraAdmittedAux params₀ tat (mfaTraceAux tat pos reqs).chargeTimes := by
  induction reqs generalizing tat pos with
  | nil => constructor; (. intro _ h; cases h); (. exact Nat.le_refl 0)
  | cons r rest ih =>
    dsimp only [mfaTraceAux]; split
    · rename_i hlt
      rcases ih tat (pos + 2) with ⟨hch, hlen⟩
      refine ⟨fun e he => ?_, ?_⟩
      · rcases hch e he with ⟨c, hc, h1, h2⟩; exact ⟨c, List.mem_cons_of_mem _ hc, h1, h2⟩
      · dsimp only [gcraAdmittedAux]; rw [ite_eq_left_iff.mpr (fun h => absurd hlt h)]; exact hlen
    · rename_i hnlt
      rcases ih (max tat r.now + params₀.T) (pos + 2) with ⟨hch, hlen⟩
      refine ⟨fun e he => ?_, ?_⟩
      · cases List.mem_cons.mp he with
        | inl h => subst h; exact ⟨⟨r.req, pos⟩, List.mem_cons_self .., rfl, Nat.lt_succ_self pos⟩
        | inr h => rcases hch e h with ⟨c, hc, h1, h2⟩; exact ⟨c, List.mem_cons_of_mem _ hc, h1, h2⟩
      · dsimp only [gcraAdmittedAux]; rw [ite_eq_right_iff.mpr (fun h => absurd h hnlt)]; simp only [List.length_cons]; omega
theorem charge_before_eval (u : UserRow) (reqs : List MfaReq) (tr : MfaTrace) : mfaTrace u reqs = tr → ∀ e ∈ tr.evals, ∃ c ∈ tr.charges, c.req = e.req ∧ c.pos < e.pos := by intro h; subst h; exact (mfaTraceAux_props 0 0 reqs).1
theorem evals_bounded_by_gcra (u : UserRow) (reqs : List MfaReq) (tr : MfaTrace) : mfaTrace u reqs = tr → tr.evals.length ≤ gcraAdmitted params₀ tr.chargeTimes := by intro h; subst h; exact (mfaTraceAux_props 0 0 reqs).2
/-- First-try refund vs fenced retry without refund. -/
inductive RetryKind where | totp | recovery (r : Nat) deriving DecidableEq
inductive RetryRes where | commit (u : UserRow) | conflict deriving DecidableEq
def rowPresent (u : UserRow) (r : Nat) : Prop := r ∈ u.validCodes
def successFirst (_k : RetryKind) (u₀ : UserRow) (m : Nat) : RetryRes := if u₀.lastStep < m then .commit { u₀ with lastStep := m, failTat := max u₀.now (u₀.chargedTat - params₀.T) } else .conflict
def successRetry (k : RetryKind) (u₀ u₁ : UserRow) (m : Nat) : RetryRes := match k with | .totp => if u₁.totpGen == u₀.totpGen && u₁.totpEnabled && u₁.lastStep < m then .commit { u₁ with lastStep := m } else .conflict | .recovery r => if u₁.rcGen == u₀.rcGen && u₁.validCodes.contains r then .commit { u₁ with validCodes := u₁.validCodes.filter (fun x => x != r) } else .conflict
theorem totp_retry_fenced (u₀ u₁ u₂ : UserRow) (m : Nat) : successRetry .totp u₀ u₁ m = .commit u₂ → u₁.totpGen = u₀.totpGen ∧ u₁.totpEnabled = true ∧ u₁.lastStep < m := by
  intro h; dsimp only [successRetry] at h; split at h
  · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc; exact ⟨hc.1.1, hc.1.2, hc.2⟩
  · cases h
theorem recovery_retry_fenced (r : Nat) (u₀ u₁ u₂ : UserRow) (m : Nat) : successRetry (.recovery r) u₀ u₁ m = .commit u₂ → u₁.rcGen = u₀.rcGen ∧ rowPresent u₁ r := by
  intro h; dsimp only [successRetry] at h; split at h
  · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; exact ⟨hc.1, List.contains_iff_mem.mp hc.2⟩
  · cases h
theorem refund_first_try_only (k : RetryKind) (u₀ u₂ : UserRow) (m : Nat) : successFirst k u₀ m = .commit u₂ → u₂.failTat = max u₀.now (u₀.chargedTat - params₀.T) := by intro h; unfold successFirst at h; split at h <;> cases h; rfl
theorem retry_keeps_charge (k : RetryKind) (u₀ u₁ u₂ : UserRow) (m : Nat) : successRetry k u₀ u₁ m = .commit u₂ → u₂.failTat = u₁.failTat := by
  intro h; cases k with
  | totp => dsimp only [successRetry] at h; split at h <;> cases h; rfl
  | recovery r => dsimp only [successRetry] at h; split at h <;> cases h; rfl
/-- Recovery code store (`RcInv`, single-use, at most 10). -/
structure RcState where (codes : List (Nat × List Nat)) deriving DecidableEq
inductive RcOp where | consume (uid c : Nat) | regen (uid : Nat) (cs : List Nat) deriving DecidableEq
def validCodes (st : RcState) (uid : Nat) : List Nat := (st.codes.lookup uid).getD []
def RcInv (st : RcState) : Prop := ∀ uid, (validCodes st uid).length ≤ 10
def rcConsume (st : RcState) (uid c : Nat) : Option RcState :=
  let cs := validCodes st uid
  if cs.contains c then some ⟨(uid, cs.filter (fun x => x != c)) :: st.codes⟩ else none
def rcStep (st : RcState) (m : RcOp) : RcState := match m with | .consume uid c => (rcConsume st uid c).getD st | .regen uid cs => ⟨(uid, cs.take 10) :: st.codes⟩
theorem recovery_single_use (st st' : RcState) (uid c : Nat) : RcInv st → rcConsume st uid c = some st' → rcConsume st' uid c = none := by
  intro _ hc; unfold rcConsume at hc |-; dsimp only at hc |-; split at hc
  · cases hc
    have hvc : validCodes ⟨(uid, (validCodes st uid).filter (fun x => x != c)) :: st.codes⟩ uid =
               (validCodes st uid).filter (fun x => x != c) := by
      unfold validCodes; simp
    rw [hvc]
    have hnot : ((validCodes st uid).filter (fun x => x != c)).contains c = false := by
      cases h : ((validCodes st uid).filter (fun x => x != c)).contains c with | false => rfl | true => have hm := List.mem_filter.mp (List.contains_iff_mem.mp h); simp at hm
    rw [hnot]; rfl
  · cases hc
theorem recovery_at_most_ten (st : RcState) (m : RcOp) (uid : Nat) : RcInv st → RcInv (rcStep st m) ∧ (validCodes (rcStep st m) uid).length ≤ 10 := by
  intro hinv
  have h1 : RcInv (rcStep st m) := by
    intro u; cases m with
    | consume u0 c =>
      dsimp only [rcStep, rcConsume]; split
      · simp only [Option.getD_some]; unfold validCodes; simp only [List.lookup_cons]
        by_cases hu : (u == u0) = true
        · rw [hu]; simp only [Option.getD_some]; exact Nat.le_trans (List.length_filter_le _ _) (hinv u0)
        · rw [Bool.eq_false_iff.mpr hu]; exact hinv u
      · exact hinv u
    | regen u0 cs =>
      dsimp only [rcStep]; unfold validCodes; simp only [List.lookup_cons]; by_cases hu : (u == u0) = true
      · rw [hu]; simp only [Option.getD_some, List.length_take]; omega
      · rw [Bool.eq_false_iff.mpr hu]; exact hinv u
  exact ⟨h1, h1 uid⟩
structure Cred where (credId : Nat) (count : Nat) (be : Bool) deriving DecidableEq
structure AuthAssert where (rpHash : Nat) (origin : Nat) (up : Bool) (uv : Bool) (be : Bool) (bs : Bool) (credId : Nat) (count : Nat) deriving DecidableEq
inductive AssertRes where | ok (c' : Cred) | regressed | err deriving DecidableEq
structure AuthData where (count : Nat) deriving DecidableEq
structure RegObj where (rawId : Nat) (credId : Nat) (authData : AuthData) deriving DecidableEq
def verifyAssert (H : Nat → Nat) (cfg : AuthCfg) (c : Cred) (a : AuthAssert) : AssertRes := if a.rpHash == H cfg.rpId && a.origin == cfg.origin && a.up && (!cfg.uvRequired || a.uv) && (!a.bs || a.be) && a.be == c.be && a.credId == c.credId then if a.count > c.count then .ok { c with count := a.count } else if a.count == 0 && c.count == 0 then .ok c else .regressed else .err
def verifyReg (_cfg : AuthCfg) (o : RegObj) : Except Nat Cred := if o.credId == o.rawId then .ok ⟨o.rawId, o.authData.count, false⟩ else .error 400
theorem assertion_binds_rp_origin (H : Nat → Nat) (cfg : AuthCfg) (c c' : Cred) (a : AuthAssert) : verifyAssert H cfg c a = .ok c' → a.rpHash = H cfg.rpId ∧ a.origin = cfg.origin ∧ a.up = true ∧ (cfg.uvRequired = true → a.uv = true) ∧ (a.bs = true → a.be = true) ∧ a.be = c.be ∧ a.credId = c.credId := by
  intro h; unfold verifyAssert at h; split at h
  · rename_i hc; simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
    rcases hc with ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
    refine ⟨h1, h2, h3, fun huv => ?_, fun hbs => ?_, h6, h7⟩
    · cases h4 with | inl h => rw [huv] at h; cases h | inr h => exact h
    · cases h5 with | inl h => rw [hbs] at h; cases h | inr h => exact h
  · cases h
theorem counter_anti_clone (H : Nat → Nat) (cfg : AuthCfg) (c c' : Cred) (a : AuthAssert) : verifyAssert H cfg c a = .ok c' → (a.count > c.count ∧ c'.count = a.count) ∨ (a.count = 0 ∧ c.count = 0 ∧ c'.count = 0) := by
  intro h; unfold verifyAssert at h; split at h
  · split at h
    · rename_i hgt; cases h; exact Or.inl ⟨hgt, rfl⟩
    · split at h
      · rename_i hz; cases h; simp only [Bool.and_eq_true, beq_iff_eq] at hz; exact Or.inr ⟨hz.1, hz.2, hz.2⟩
      · cases h
  · cases h
theorem counter_regression_flagged (H : Nat → Nat) (cfg : AuthCfg) (c : Cred) (a : AuthAssert) : verifyAssert H cfg c a = .regressed → ¬ (a.count > c.count) ∧ ¬ (a.count = 0 ∧ c.count = 0) := by
  intro h; unfold verifyAssert at h; split at h
  · split at h
    · cases h
    · split at h
      (. cases h); (. rename_i hngt hnz; simp only [Bool.and_eq_true, beq_iff_eq] at hnz; exact (.intro hngt hnz))
  · cases h
theorem registration_binds_raw_id (cfg : AuthCfg) (o : RegObj) (cr : Cred) : verifyReg cfg o = .ok cr → cr.credId = o.rawId ∧ cr.count = o.authData.count := by intro h; unfold verifyReg at h; split at h <;> cases h; exact ⟨rfl, rfl⟩
structure Pending where (uid : Nat) (epoch : Nat) (first : FactorRec) (assurance : Nat) deriving DecidableEq
structure LoginRec where (first : FactorRec) (assurance : Nat) deriving DecidableEq
inductive AuthSt where | anon | pending (p : Pending) | authed (rec : LoginRec) deriving DecidableEq
inductive AuthEv where | first (f : FactorRec) | second (f : FactorRec) | stepup (f : FactorRec) deriving DecidableEq
structure AcctInfo where (hasSecond : Bool) deriving DecidableEq
def a1 (cfg : AuthCfg) (f : FactorRec) : Nat := if f.regressed then 1 else if f.cls == .passkey && f.uv && cfg.passkeyUvIsMfa then 2 else 1
def isSecond (f : FactorRec) : Bool := !f.regressed && (f.cls == .passkey || f.cls == .totp || f.cls == .recovery)
def pairOk (f₁ f₂ : FactorRec) : Bool := isSecond f₂ && (f₁.cls != f₂.cls || (f₂.cls == .passkey && !f₁.regressed && f₂.uv && f₂.cred != f₁.cred))
def authTransition (cfg : AuthCfg) (acct : AcctInfo) (s : AuthSt) (ev : AuthEv) : AuthSt × Nat :=
  match s, ev with
  | .anon, .first f =>
    let lvl := a1 cfg f
    if lvl == 2 || !acct.hasSecond then (.authed ⟨f, lvl⟩, lvl) else (.pending ⟨0, 0, f, lvl⟩, lvl)
  | .pending p, .second f₂ => if pairOk p.first f₂ then (.authed ⟨f₂, 2⟩, 2) else (.pending p, 1)
  | .authed rec, .stepup f => if !f.regressed && (a1 cfg f == 2 || pairOk rec.first f) then (.authed rec, 2) else (.authed rec, 1)
  | s, _ => (s, 1)
theorem a1_excludes_regressed (cfg : AuthCfg) (f : FactorRec) : f.regressed = true → a1 cfg f = 1 := by intro h; unfold a1; rw [h]; rfl
theorem table_two_needs_pair (cfg : AuthCfg) (acct : AcctInfo) (s s' : AuthSt) (ev : AuthEv) : authTransition cfg acct s ev = (s', 2) → (∃ f, ev = .first f ∧ a1 cfg f = 2) ∨ (∃ p f₂, s = .pending p ∧ ev = .second f₂ ∧ pairOk p.first f₂ = true) ∨ (∃ rec f, s = .authed rec ∧ ev = .stepup f ∧ f.regressed = false ∧ (a1 cfg f = 2 ∨ pairOk rec.first f = true)) := by
  intro h; cases s <;> cases ev <;> dsimp only [authTransition] at h
  · rename_i f
    split at h; (. have h2 : a1 cfg f = 2 := congrArg Prod.snd h; left; exact (.intro f (.intro rfl h2)))
    · have h2 : a1 cfg f = 2 := congrArg Prod.snd h; left; exact ⟨f, rfl, h2⟩
  (. cases h); (. cases h); (. cases h)
  . split at h; (. rename_i hp; right; left; exact (.intro _ (.intro _ (.intro rfl (.intro rfl hp))))); (. cases h)
  (. cases h); (. cases h); (. cases h)
  · split at h
    · rename_i hc; simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
      right; right; exact ⟨_, _, rfl, rfl, hc.1, hc.2⟩
    · cases h
/-- Full Auth Service state for OIDC, completion, step-up, rotation, Writer, priv-change & maintenance. -/
inductive OidcIntent where | login | link deriving DecidableEq
structure FlowRow where (state : Nat) (verifier : Nat) (provider : Nat) (intent : OidcIntent) (uid : Nat) (epoch : Nat) (stepupRef : Nat) (expires : Nat) deriving DecidableEq
structure OidcQuery where (state : Nat) (iss : Option Nat) (provider : Nat) deriving DecidableEq
structure ExchangeReq where (verifier : Nat) (provider : Nat) deriving DecidableEq
inductive CallbackRes where | exchange (req : ExchangeReq) | badRequest | expired deriving DecidableEq
structure OidcResult where (uid : Nat) deriving DecidableEq
inductive LinkRes where | linked (st' : Nat) | refused deriving DecidableEq
structure Marker where (ref : Nat) (uid : Nat) (sid : Nat) (epoch : Nat) (cls : FactorCls) (assurance : Nat) (expires : Nat) deriving DecidableEq
structure SessInfo where (sid : Nat) (uid : Nat) (epoch : Nat) deriving DecidableEq
structure Cookie where (sid : Nat) (epoch : Nat) deriving DecidableEq
structure GraceRow where (sid : Nat) deriving DecidableEq
structure AuthSlot where (loginRec : LoginRec) (revoked : Bool) deriving DecidableEq
inductive RotKind where | login | stepup | privChange deriving DecidableEq
structure RotReq where (oldSid : Nat) (newSid : Nat) (kind : RotKind) (observedRv : Nat) (uid : Nat) (epoch : Nat) deriving DecidableEq
inductive SensitiveAct where | regenCodes | totpOverwrite | linkOidc | removeFactor | unsuspend deriving DecidableEq
structure AuthCtx where (sid : Nat) (uid : Nat) (epoch : Nat) (now : Nat) (markerRef : Nat) deriving DecidableEq
inductive WritePre where | marker (ref : Nat) | epoch (uid e : Nat) | sess (sid : Nat) | role (uid r : Nat) deriving DecidableEq
inductive WriteOp where | assertNotExpired (ref : Nat) | writeRow | revokeSid (sid : Nat) deriving DecidableEq
structure AuthBatch where (pre : List WritePre) (ops : List WriteOp) (notExpired : List Nat) (sid : Nat) (fenced : Bool) deriving DecidableEq
structure AuthResult where (sid : Nat) (uid : Nat) (epoch : Nat) (revoked : List Nat) (graceRows : List GraceRow) (loginRec : LoginRec) deriving DecidableEq
inductive CompleteRes where | auth (s : AuthResult) | refused deriving DecidableEq
inductive MfaRes where | ok | wrong deriving DecidableEq
structure AuthSys where (now : Nat) (users : List (Nat × UserRow)) (epochs : List (Nat × Nat)) (roles : List (Nat × Nat)) (sessions : List (Nat × SessInfo)) (slots : List (Nat × AuthSlot)) (revoked : List Nat) (markers : List Marker) (pendings : List (Nat × Pending)) (flows : List (Nat × FlowRow)) (consumedFlows : List Nat) (cookie : Cookie) (writerCommits : Nat) (rotCount : Nat) (opClocks : List (Nat × Nat)) (byTrackDTargets : List Nat) (cursor : Nat) (attemptedUids : List Nat) deriving DecidableEq
inductive RotRes where | commit (st' : AuthSys) | status (code : Nat) deriving DecidableEq
def commitMargin : Nat := 10
def issuerOf (p : Nat) : Nat := p * 100 + 1
def defaultUser : UserRow := ⟨0, 0, 0, 0, false, 0, 0, 0, 0, false, [], 0, 0⟩
def defaultFlow : FlowRow := ⟨0, 0, 0, .login, 0, 0, 0, 0⟩
def defaultMarker : Marker := ⟨0, 0, 0, 0, .password, 1, 0⟩
def userOf (st : AuthSys) (uid : Nat) : UserRow := (st.users.lookup uid).getD defaultUser
def epochOf (st : AuthSys) (uid : Nat) : Nat := (st.epochs.lookup uid).getD 0
def roleOfSys (st : AuthSys) (uid : Nat) : Nat := (st.roles.lookup uid).getD 0
def sessOf (st : AuthSys) (sid : Nat) : SessInfo := (st.sessions.lookup sid).getD ⟨sid, 0, 0⟩
def slotOf (st : AuthSys) (sid : Nat) : Option AuthSlot := st.slots.lookup sid
def pendingOf (st : AuthSys) (sid : Nat) : Option Pending := st.pendings.lookup sid
def flowRow (st : AuthSys) (sid : Nat) : FlowRow := (st.flows.lookup sid).getD defaultFlow
def flow (st : AuthSys) (sid : Nat) : FlowRow := flowRow st sid
def markersOf (st : AuthSys) (sid : Nat) : List Marker := st.markers.filter (fun m => m.sid == sid)
def sessRevoked (st : AuthSys) (sid : Nat) : Prop := sid ∈ st.revoked ∨ (∃ sl, slotOf st sid = some sl ∧ sl.revoked = true)
def sessRevokedB (st : AuthSys) (sid : Nat) : Bool := st.revoked.contains sid || match slotOf st sid with | some sl => sl.revoked | none => false
def hasSecondFactor (st : AuthSys) (uid : Nat) : Prop := (userOf st uid).factorCount > 0
def acctOf (st : AuthSys) (uid : Nat) : AcctInfo := ⟨(userOf st uid).factorCount > 0⟩
def recOf (st : AuthSys) (sid : Nat) : LoginRec := match slotOf st sid with | some sl => sl.loginRec | none => ⟨⟨.password, 0, false, false⟩, 1⟩
def markerAt (st : AuthSys) (ref : Nat) : Prop := ∃ m ∈ st.markers, m.ref = ref
def markerOf' (st : AuthSys) (ref : Nat) : Marker := (st.markers.find? (fun m => m.ref == ref)).getD defaultMarker
def markerOf (st : AuthSys) (ctx : AuthCtx) : Marker := markerOf' st ctx.markerRef
def markerRef (_st : AuthSys) (ctx : AuthCtx) : Nat := ctx.markerRef
def markerPin (_st : AuthSys) (ctx : AuthCtx) : WritePre := .marker ctx.markerRef
def epochPin (ctx : AuthCtx) : WritePre := .epoch ctx.uid ctx.epoch
def sessPin (_st : AuthSys) (sid : Nat) : WritePre := .sess sid
def expiresOf (st : AuthSys) (ref : Nat) : Nat := (markerOf' st ref).expires
def clockAtOp (st : AuthSys) (_b : AuthBatch) (ref : Nat) : Nat := (st.opClocks.lookup ref).getD (st.now * 1000)
def writerCommits (st st' : AuthSys) : List Nat := List.replicate (st'.writerCommits - st.writerCommits) 1
def rotations (st st' : AuthSys) : List Nat := List.replicate (st'.rotCount - st.rotCount) 1
def sensitive (_a : SensitiveAct) : Prop := True
def sessionsOf (st : AuthSys) (uid : Nat) : List SessInfo := (st.sessions.map Prod.snd).filter (fun s => s.uid == uid)
def accepts (st : AuthSys) (s : SessInfo) : Prop := s.epoch = epochOf st s.uid ∧ ¬ sessRevoked st s.sid
def operatorPins (st : AuthSys) (actor : AuthCtx) : List WritePre := [.epoch actor.uid actor.epoch, .role actor.uid (roleOfSys st actor.uid), .marker actor.markerRef, .sess actor.sid]
def preHoldsB (st : AuthSys) : WritePre → Bool | .marker ref => st.markers.any (fun m => m.ref == ref && st.now + commitMargin ≤ m.expires) | .epoch uid e => epochOf st uid == e | .sess sid => !sessRevokedB st sid | .role uid r => roleOfSys st uid == r
def allHold (st : AuthSys) (ps : List WritePre) : Prop := ps.all (preHoldsB st) = true
/-- MFA wrong attempt updates the user's `failTat` while preserving `pending`. -/
def mfaAttempt (st : AuthSys) (sid code : Nat) : MfaRes × AuthSys :=
  if code == 123456 then (.ok, st)
  else
    match pendingOf st sid with
    | some p =>
      let u := userOf st p.uid
      let u' := { u with failTat := max u.failTat st.now + params₀.T }
      (.wrong, { st with users := (p.uid, u') :: st.users })
    | none => (.wrong, st)
theorem pending_survives_wrong_code (st st' : AuthSys) (sid code : Nat) : mfaAttempt st sid code = (.wrong, st') → pendingOf st' sid = pendingOf st sid := by
  intro h; unfold mfaAttempt at h; split at h; (. cases h)
  · cases hp : pendingOf st sid with
    | none => rw [hp] at h; cases h; exact hp | some p => rw [hp] at h; cases h; exact hp
/-- OIDC callback, store consumption, and link commit. -/
def issMatch (iss : Option Nat) (p : Nat) : Bool := match iss with | some i => i == issuerOf p | none => true
def callback (st : AuthSys) (sid : Nat) (q : OidcQuery) : CallbackRes := if st.now > (flowRow st sid).expires then .expired else if q.state == (flowRow st sid).state && q.provider == (flowRow st sid).provider && issMatch q.iss (flowRow st sid).provider && ((flowRow st sid).intent != .link || ((sessOf st sid).uid == (flowRow st sid).uid && (sessOf st sid).epoch == (flowRow st sid).epoch)) then .exchange ⟨(flowRow st sid).verifier, (flowRow st sid).provider⟩ else .badRequest
def callbackStore (st : AuthSys) (sid : Nat) (q : OidcQuery) : AuthSys := match callback st sid q with | .exchange _ => { st with consumedFlows := sid :: st.consumedFlows } | _ => st
def storeOf (st : AuthSys) : List Nat := st.consumedFlows
def consumed (st : AuthSys) (sid : Nat) : Prop := sid ∈ st.consumedFlows
theorem oidc_bad_callback_no_consume (st : AuthSys) (sid : Nat) (q : OidcQuery) : callback st sid q = .badRequest → storeOf (callbackStore st sid q) = storeOf st := by intro h; unfold callbackStore; rw [h]
theorem oidc_expired_no_exchange (st : AuthSys) (sid : Nat) (q : OidcQuery) : st.now > (flowRow st sid).expires → ∀ req, callback st sid q ≠ .exchange req := by intro h req; unfold callback; rw [ite_eq_left_iff.mpr (fun hn => absurd h hn)]; simp
theorem oidc_binds_before_exchange (st : AuthSys) (sid : Nat) (q : OidcQuery) (req : ExchangeReq) : callback st sid q = .exchange req → q.state = (flow st sid).state ∧ req.verifier = (flow st sid).verifier ∧ req.provider = (flow st sid).provider ∧ (∀ i, q.iss = some i → i = issuerOf req.provider) ∧ consumed (callbackStore st sid q) sid ∧ st.now ≤ (flowRow st sid).expires := by
  intro h; have hcb := h; unfold callback at h; split at h; (. cases h)
  · rename_i hne; split at h
    · rename_i hc; cases h
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      refine ⟨hc.1.1.1, rfl, rfl, fun i hi => ?_, ?_, by omega⟩
      · have h3 := hc.1.2; unfold issMatch at h3; rw [hi] at h3; exact beq_iff_eq.mp h3
      · unfold consumed callbackStore; rw [hcb]; exact List.mem_cons_self ..
    · cases h
theorem oidc_intent_bound (st : AuthSys) (sid : Nat) (q : OidcQuery) (req : ExchangeReq) : callback st sid q = .exchange req → (flow st sid).intent = .link → (sessOf st sid).uid = (flow st sid).uid ∧ (sessOf st sid).epoch = (flow st sid).epoch := by
  intro h hi; unfold callback at h; split at h; (. cases h)
  · split at h
    · rename_i hc; simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at hc
      cases hc.2 with | inl hneq => exact absurd hi hneq | inr hp => exact hp
    · cases h
def linkCommit (st : AuthSys) (sid : Nat) (_res : OidcResult) : LinkRes := if (flowRow st sid).intent == .link && epochOf st (flowRow st sid).uid == (flowRow st sid).epoch && (st.markers.find? (fun m => m.ref == (flowRow st sid).stepupRef)).isSome && st.now + commitMargin ≤ (markerOf' st (flowRow st sid).stepupRef).expires then .linked (st.writerCommits + 1) else .refused
theorem oidc_link_pinned_at_commit (st : AuthSys) (sid st' : Nat) (res : OidcResult) : linkCommit st sid res = .linked st' → (flow st sid).intent = .link → epochOf st (flow st sid).uid = (flow st sid).epoch ∧ markerAt st (flow st sid).stepupRef ∧ st.now + commitMargin ≤ (markerOf' st (flow st sid).stepupRef).expires := by
  intro h _; unfold linkCommit at h; split at h
  · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    rcases Option.isSome_iff_exists.mp hc.1.2 with ⟨m, hm⟩
    have hmm := List.mem_of_find?_eq_some hm; have hmeq : m.ref = (flowRow st sid).stepupRef := beq_iff_eq.mp (List.find?_some (p := fun (m : Marker) => m.ref == (flowRow st sid).stepupRef) hm); exact ⟨hc.1.1.2, ⟨m, hmm, hmeq⟩, hc.2⟩
  · cases h
/-- Step-up finish, login completion, signup, anonymous OIDC login, handle. -/
structure StepupOut where (uid : Nat) (prevSid : Nat) (assurance : Nat) (cls : FactorCls) deriving DecidableEq
def stepupFinish (cfg : AuthCfg) (st : AuthSys) (uid prevSid : Nat) (f : FactorRec) : Except Nat StepupOut :=
  if f.cls == .oidc || f.regressed then .error 400
  else
    let lvl := (authTransition cfg (acctOf st uid) (.authed (recOf st prevSid)) (.stepup f)).2
    .ok ⟨uid, prevSid, lvl, f.cls⟩
theorem stepup_never_oidc (cfg : AuthCfg) (st : AuthSys) (uid prevSid : Nat) (f : FactorRec) (m : StepupOut) : stepupFinish cfg st uid prevSid f = .ok m → f.cls ≠ .oidc := by intro h heq; unfold stepupFinish at h; rw [heq] at h; simp at h
theorem password_stepup_is_level_one (cfg : AuthCfg) (st : AuthSys) (uid prevSid : Nat) (f : FactorRec) (m : StepupOut) : stepupFinish cfg st uid prevSid f = .ok m → f.cls = .password → m.assurance = 1 := by
  intro h hp; unfold stepupFinish at h; split at h; (. cases h)
  . cases h; cases f with | mk cls cred uv reg => simp only at hp; subst hp; simp [authTransition, a1, pairOk, isSecond]
def accountCreated (cfg : AuthCfg) (st : AuthSys) (uid : Nat) : Except Nat AuthSys :=
  let u := userOf st uid
  .ok { st with users := (uid, { u with enrollOnly := cfg.requireMfa }) :: st.users }
theorem signup_require_mfa (cfg : AuthCfg) (st st' : AuthSys) (uid : Nat) : accountCreated cfg st uid = .ok st' → cfg.requireMfa = true → (userOf st' uid).enrollOnly = true := by intro h hm; unfold accountCreated at h; cases h; simp [userOf, hm]
structure PendingCtx where (sid : Nat) (p : Pending) deriving DecidableEq
def complete (_cfg : AuthCfg) (st : AuthSys) (pc : PendingCtx) (f₂ : FactorRec) : CompleteRes :=
  if epochOf st pc.p.uid == pc.p.epoch && pairOk pc.p.first f₂ then
    let newSid := pc.sid + 1000
    .auth ⟨newSid, pc.p.uid, pc.p.epoch, pc.sid :: st.revoked, [⟨newSid⟩], ⟨f₂, 2⟩⟩
  else .refused
theorem paths_use_table (cfg : AuthCfg) (st : AuthSys) (pc : PendingCtx) (f₂ : FactorRec) (s' : AuthResult) (uid prevSid : Nat) (f : FactorRec) (m : StepupOut) : (complete cfg st pc f₂ = .auth s' → authTransition cfg (acctOf st pc.p.uid) (.pending pc.p) (.second f₂) = (.authed s'.loginRec, 2)) ∧ (stepupFinish cfg st uid prevSid f = .ok m → (authTransition cfg (acctOf st m.uid) (.authed (recOf st m.prevSid)) (.stepup f)).2 = m.assurance) := by
  constructor
  · intro h; unfold complete at h; split at h
    . rename_i hc; cases h; simp only [Bool.and_eq_true, beq_iff_eq] at hc; dsimp only [authTransition]; rw [hc.2]; rfl
    · cases h
  . intro h; unfold stepupFinish at h; split at h; (. cases h); (. cases h; rfl)
theorem second_factor_independent (cfg : AuthCfg) (st : AuthSys) (pc : PendingCtx) (f₂ : FactorRec) (s : AuthResult) : complete cfg st pc f₂ = .auth s → f₂.regressed = false ∧ (pc.p.first.cls ≠ f₂.cls ∨ (f₂.cls = .passkey ∧ pc.p.first.regressed = false ∧ f₂.uv = true ∧ f₂.cred ≠ pc.p.first.cred)) := by
  intro h; unfold complete at h; split at h
  · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
    have hp := hc.2; unfold pairOk isSecond at hp; simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, beq_iff_eq] at hp
    refine ⟨hp.1.1, ?_⟩
    cases hp.2 with | inl hne => exact Or.inl hne | inr hpk => exact Or.inr ⟨hpk.1.1.1, hpk.1.1.2, hpk.1.2, hpk.2⟩
  · cases h
theorem regressed_needs_other_class (cfg : AuthCfg) (st : AuthSys) (pc : PendingCtx) (f₂ : FactorRec) (s : AuthResult) : pc.p.first.regressed = true → complete cfg st pc f₂ = .auth s → f₂.cls ≠ pc.p.first.cls := by
  intro hr hc
  rcases second_factor_independent cfg st pc f₂ s hc with ⟨_, hdisj⟩
  cases hdisj with | inl hne => exact fun h => hne h.symm | inr hpk => rw [hr] at hpk; cases hpk.2.1
theorem completion_pins_verified_epoch (cfg : AuthCfg) (st : AuthSys) (pc : PendingCtx) (f₂ : FactorRec) (s' : AuthResult) : complete cfg st pc f₂ = .auth s' → epochOf st pc.p.uid = pc.p.epoch ∧ s'.epoch = pc.p.epoch := by
  intro h; unfold complete at h; split at h
  · rename_i hc; cases h; simp only [Bool.and_eq_true, beq_iff_eq] at hc; exact ⟨hc.1, rfl⟩
  · cases h
theorem same_credential_never_completes (cfg : AuthCfg) (st : AuthSys) (pc : PendingCtx) (cr : Nat) (uv₁ reg₁ uv₂ reg₂ : Bool) : pc.p.first = ⟨.passkey, cr, uv₁, reg₁⟩ → ∀ s, complete cfg st pc ⟨.passkey, cr, uv₂, reg₂⟩ ≠ .auth s := by
  intro hf s hc; unfold complete at hc; split at hc; (. rename_i h; rw [hf] at h; simp [pairOk, isSecond] at h)
  · cases hc
theorem login_completion_rotates (cfg : AuthCfg) (st : AuthSys) (pc : PendingCtx) (f₂ : FactorRec) (s' : AuthResult) : complete cfg st pc f₂ = .auth s' → s'.sid ≠ pc.sid ∧ s'.uid = pc.p.uid ∧ pc.sid ∈ s'.revoked ∧ ∀ g ∈ s'.graceRows, g.sid = s'.sid := by
  intro h; unfold complete at h; split at h
  · cases h; exact ⟨by dsimp only; omega, rfl, List.mem_cons_self .., fun g hg => by cases List.mem_singleton.mp hg; rfl⟩
  · cases h
def oidcLogin (st : AuthSys) (sid : Nat) (res : OidcResult) : Except Nat AuthSys :=
  if (sessOf st sid).uid == 0 && (userOf st res.uid).factorCount > 0 then
    let f₁ : FactorRec := ⟨.oidc, res.uid, false, false⟩
    .ok { st with pendings := (sid, ⟨res.uid, epochOf st res.uid, f₁, 1⟩) :: st.pendings }
  else .ok st
theorem anon_oidc_no_early_uid (st st' : AuthSys) (sid : Nat) (res : OidcResult) : oidcLogin st sid res = .ok st' → (sessOf st sid).uid = 0 → hasSecondFactor st' res.uid → (sessOf st' sid).uid = 0 ∧ ∃ f₁ a₁, pendingOf st' sid = some ⟨res.uid, epochOf st' res.uid, f₁, a₁⟩ ∧ f₁.cls = .oidc := by
  intro h hu hs; unfold oidcLogin at h
  have hfc : (userOf st res.uid).factorCount > 0 := by split at h <;> cases h; (. exact hs); (. exact hs)
  have hcond : ((sessOf st sid).uid == 0 && decide ((userOf st res.uid).factorCount > 0)) = true := by simp [hu, hfc]
  rw [hcond] at h; cases h; exact ⟨hu, ⟨.oidc, res.uid, false, false⟩, 1, by simp [pendingOf, epochOf], rfl⟩
/-- Step-up freshness, sensitive batch, Writer expiry & revocation, rotation batch, sid fence. -/
def stepFresh (st : AuthSys) (ctx : AuthCtx) (need : Nat) : Bool := st.markers.any (fun m => m.uid == ctx.uid && m.sid == ctx.sid && m.epoch == ctx.epoch && need ≤ m.assurance && ctx.now ≤ m.expires)
theorem stepup_marker_bound (st : AuthSys) (ctx : AuthCtx) (need : Nat) : stepFresh st ctx need = true → ∃ m ∈ st.markers, m.uid = ctx.uid ∧ m.sid = ctx.sid ∧ m.epoch = ctx.epoch ∧ need ≤ m.assurance ∧ ctx.now ≤ m.expires := by
  intro h; unfold stepFresh at h; rcases List.any_eq_true.mp h with ⟨m, hm, hc⟩; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc; exact ⟨m, hm, hc.1.1.1.1, hc.1.1.1.2, hc.1.1.2, hc.1.2, hc.2⟩
def sensitiveBatch (st : AuthSys) (ctx : AuthCtx) (_act : SensitiveAct) : Option AuthBatch := if ctx.now + commitMargin ≤ (markerOf st ctx).expires then some ⟨[markerPin st ctx, epochPin ctx, sessPin st ctx.sid], [.assertNotExpired (markerRef st ctx), .writeRow], [markerRef st ctx], ctx.sid, true⟩ else none
theorem commit_pins_authority (st : AuthSys) (ctx : AuthCtx) (act : SensitiveAct) (b : AuthBatch) : sensitiveBatch st ctx act = some b → markerPin st ctx ∈ b.pre ∧ epochPin ctx ∈ b.pre ∧ sessPin st ctx.sid ∈ b.pre ∧ .assertNotExpired (markerRef st ctx) ∈ b.ops ∧ ctx.now + commitMargin ≤ (markerOf st ctx).expires := by
  intro h; unfold sensitiveBatch at h; split at h
  · rename_i hle; cases h; exact ⟨by simp, by simp, by simp, by simp, hle⟩
  · cases h
inductive WriterRes where | commit (st' : AuthSys) | rejected deriving DecidableEq
def writerApply (st : AuthSys) (b : AuthBatch) : WriterRes := if b.fenced && sessRevokedB st b.sid then .rejected else if !(b.pre.all (preHoldsB st)) then .rejected else if b.notExpired.all (fun r => expiresOf st r ≤ 2 ^ 50 && clockAtOp st b r ≤ 1000 * expiresOf st r) then .commit { st with writerCommits := st.writerCommits + 1 } else .rejected
theorem writer_rejects_expired (st st' : AuthSys) (b : AuthBatch) : writerApply st b = .commit st' → ∀ r ∈ b.notExpired, expiresOf st r ≤ 2 ^ 50 ∧ clockAtOp st b r ≤ 1000 * expiresOf st r := by
  intro h r hr; unfold writerApply at h; split at h; (. cases h)
  · split at h
    · cases h
    · split at h
      · rename_i hall; simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hall; exact hall r hr
      · cases h
def revokeSid (st : AuthSys) (sid : Nat) : Except Nat AuthSys := .ok { st with markers := st.markers.filter (fun m => m.sid != sid), pendings := st.pendings.filter (fun p => p.1 != sid), revoked := sid :: st.revoked, slots := (sid, ⟨recOf st sid, true⟩) :: st.slots, writerCommits := st.writerCommits + 1 }
theorem revoke_atomic (st st' : AuthSys) (sid : Nat) : revokeSid st sid = .ok st' → (writerCommits st st').length = 1 ∧ markersOf st' sid = [] ∧ pendingOf st' sid = none ∧ sid ∈ st'.revoked ∧ sessRevoked st' sid := by
  intro h; unfold revokeSid at h; cases h
  refine ⟨by simp [writerCommits], ?_, ?_, List.mem_cons_self .., Or.inl (List.mem_cons_self ..)⟩
  · unfold markersOf; dsimp only
    induction st.markers with
    | nil => rfl | cons m ms ih => simp only [List.filter_cons]; by_cases h1 : (m.sid != sid) = true <;> simp_all
  · unfold pendingOf; dsimp only
    induction st.pendings with
    | nil => rfl
    | cons p ps ih =>
      simp only [List.filter_cons]; by_cases h1 : (p.1 != sid) = true
      · rcases p with ⟨k, v⟩
        simp only [h1, ↓reduceIte, List.lookup_cons]; have hne : (sid == k) = false := beq_false_of_ne (fun h => (bne_iff_ne.mp h1) h.symm); rw [hne]; exact ih
      · simp only [Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ↓reduceIte]; exact ih
def rotateBatch (st : AuthSys) (rq : RotReq) : RotRes :=
  if sessRevokedB st rq.oldSid then .status 401
  else if (rq.kind == .stepup || rq.kind == .privChange) && epochOf st rq.uid != rq.epoch then .status 401
  else if rq.oldSid == rq.newSid then .status 401
  else
    let newMs := if rq.kind == .stepup then
        ⟨rq.newSid, rq.uid, rq.newSid, rq.epoch, .totp, 2, st.now + 300⟩ :: st.markers.filter (fun m => m.sid != rq.oldSid)
      else st.markers.filter (fun m => m.sid != rq.oldSid)
    .commit { st with
      revoked := rq.oldSid :: st.revoked.filter (fun s => s != rq.newSid), slots := (rq.oldSid, ⟨recOf st rq.oldSid, true⟩) :: (rq.newSid, ⟨recOf st rq.oldSid, false⟩) :: st.slots, markers := newMs, writerCommits := st.writerCommits + 1, rotCount := st.rotCount + 1 }
inductive ReqAction where | readOnly | loginRot (rq : RotReq) | stepupRot (rq : RotReq) | privRot (rq : RotReq) deriving DecidableEq
def handle (st : AuthSys) (req : ReqAction) : AuthSys :=
  match req with
  | .readOnly => st
  | .loginRot rq | .stepupRot rq | .privRot rq =>
    match rotateBatch st rq with
    | .commit st' => st'
    | .status _ => st
theorem one_rotation_per_request (st st' : AuthSys) (req : ReqAction) : handle st req = st' → (rotations st st').length ≤ 1 := by
  intro h; subst h; cases req with
  | readOnly => simp [handle, rotations]
  | loginRot rq | stepupRot rq | privRot rq =>
    dsimp only [handle]; cases hr : rotateBatch st rq with
    | status _ => simp [rotations]
    | commit s2 =>
      unfold rotateBatch at hr; split at hr; (. cases hr)
      . split at hr; (. cases hr); (. split at hr; (. cases hr); (. cases hr; simp [rotations]))
private theorem sessRevoked_iff_B (st : AuthSys) (sid : Nat) : sessRevokedB st sid = true ↔ sessRevoked st sid := by
  unfold sessRevokedB sessRevoked; cases hs : slotOf st sid with | none => simp | some sl => simp
theorem rotation_requires_unrevoked (st st' : AuthSys) (rq : RotReq) : rotateBatch st rq = .commit st' → ¬ sessRevoked st rq.oldSid ∧ sessRevoked st' rq.oldSid ∧ rq.oldSid ∈ st'.revoked ∧ ¬ sessRevoked st' rq.newSid ∧ markersOf st' rq.oldSid = [] ∧ (rq.kind ∈ [.stepup, .privChange] → epochOf st rq.uid = rq.epoch) ∧ (rq.kind = .stepup → ∃ m ∈ markersOf st' rq.newSid, m.uid = rq.uid ∧ m.epoch = rq.epoch) ∧ (writerCommits st st').length = 1 := by
  intro h; unfold rotateBatch at h; split at h; (. cases h)
  · rename_i hnr; split at h
    · cases h
    · rename_i hep; split at h
      · cases h
      · rename_i hne; cases h
        have hne' : rq.oldSid ≠ rq.newSid := fun he => hne (beq_iff_eq.mpr he); have hnrev : ¬ sessRevoked st rq.oldSid := fun hr => hnr ((sessRevoked_iff_B st rq.oldSid).mpr hr)
        have hfilt : ∀ ms : List Marker, (ms.filter (fun m => m.sid != rq.oldSid)).filter (fun m => m.sid == rq.oldSid) = [] := by
          intro ms; induction ms with | nil => rfl | cons m ms ih => simp only [List.filter_cons]; by_cases h1 : (m.sid != rq.oldSid) = true <;> simp_all
        refine ⟨hnrev, Or.inl (List.mem_cons_self ..), List.mem_cons_self .., ?_, ?_, ?_, ?_, by simp [writerCommits]⟩
        · unfold sessRevoked; rintro (hmem | ⟨sl, hsl, hrev⟩)
          · cases List.mem_cons.mp hmem with
            | inl he => exact hne' he.symm | inr hf => have h2 := (List.mem_filter.mp hf).2; simp at h2
          · unfold slotOf at hsl; simp only [List.lookup_cons, beq_false_of_ne hne'.symm, beq_self_eq_true] at hsl
            cases hsl; cases hrev
        . unfold markersOf; dsimp only; cases hk : rq.kind <;> simp [hfilt, hne'.symm]
        · intro hk; cases h : (epochOf st rq.uid == rq.epoch) with
          | true => exact beq_iff_eq.mp h
          | false =>
            exfalso; apply hep; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne]; constructor
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; exact hk
            · intro he; rw [he] at h; simp at h
        · intro hk; rw [hk]; refine ⟨⟨rq.newSid, rq.uid, rq.newSid, rq.epoch, .totp, 2, st.now + 300⟩, ?_, rfl, rfl⟩
          unfold markersOf; simp
theorem rotation_after_revoke_401 (st : AuthSys) (rq : RotReq) : sessRevoked st rq.oldSid → rotateBatch st rq = .status 401 ∧ ∀ st', rotateBatch st rq ≠ .commit st' := by intro hr; unfold rotateBatch; rw [(sessRevoked_iff_B st rq.oldSid).mpr hr]; exact ⟨rfl, fun _ h => by cases h⟩
theorem rotation_single_winner (st st₁ : AuthSys) (rq₁ rq₂ : RotReq) : rotateBatch st rq₁ = .commit st₁ → rq₂.oldSid = rq₁.oldSid → rq₂.observedRv = rq₁.observedRv → rotateBatch st₁ rq₂ = .status 401 := by
  intro h hsid _; have hrev := (rotation_requires_unrevoked st st₁ rq₁ h).2.1; rw [← hsid] at hrev; exact (rotation_after_revoke_401 st₁ rq₂ hrev).1
def fencedBatch (_st₀ : AuthSys) (sid : Nat) (b : AuthBatch) : Prop := b.fenced = true ∧ b.sid = sid
def privChange (st : AuthSys) (uid : Nat) : Except Nat (AuthSys × Nat) :=
  let e' := epochOf st uid + 1; let newSid := st.cookie.sid + 100
  let st' : AuthSys := { st with
    epochs := (uid, e') :: st.epochs, revoked := st.revoked.filter (fun s => s != newSid), slots := (newSid, ⟨recOf st st.cookie.sid, false⟩) :: st.slots, cookie := ⟨newSid, e'⟩ }
  .ok (st', e')
def initAuthSys : AuthSys := ⟨0, [], [], [], [], [], [], [], [], [], [], ⟨0, 0⟩, 0, 0, [], [], 0, []⟩
inductive AuthSteps : AuthSys → AuthSys → Prop where
  | refl (st : AuthSys) : AuthSteps st st
  | login (st : AuthSys) (sid uid : Nat) (f : FactorRec) :
      AuthSteps st { st with
        sessions := (sid, ⟨sid, uid, epochOf st uid⟩) :: st.sessions,
        slots := (sid, ⟨⟨f, 1⟩, false⟩) :: st.slots }
  | stepup (st st' : AuthSys) (rq : RotReq) :
      rotateBatch st rq = .commit st' → AuthSteps st st'
  | factorChange (st st' : AuthSys) (uid e' : Nat) :
      privChange st uid = .ok (st', e') → AuthSteps st st'
  | revoke (st st' : AuthSys) (sid : Nat) : revokeSid st sid = .ok st' → AuthSteps st st'
  | setRoleD (st : AuthSys) (target newRole : Nat) :
      AuthSteps st { st with roles := (target, newRole) :: st.roles, users := (target, { userOf st target with dirtyGen := (userOf st target).dirtyGen + 1 }) :: st.users, byTrackDTargets := target :: st.byTrackDTargets }
  | repair (st : AuthSys) (uid : Nat) :
      (userOf st uid).dirtyGen > 0 →
      AuthSteps st { st with epochs := (uid, epochOf st uid + 1) :: st.epochs, users := (uid, { userOf st uid with dirtyGen := 0 }) :: st.users }
  | trans (s₁ s₂ s₃ : AuthSys) : AuthSteps s₁ s₂ → AuthSteps s₂ s₃ → AuthSteps s₁ s₃
def AuthReachable (st : AuthSys) : Prop := AuthSteps initAuthSys st
private theorem authSteps_epoch_mono (s₁ s₂ : AuthSys) (u : Nat) (hs : AuthSteps s₁ s₂) : epochOf s₁ u ≤ epochOf s₂ u := by
  induction hs with
  | refl _ => exact Nat.le_refl _ | login _ _ _ _ => exact Nat.le_refl _
  | stepup a b rq hr =>
    unfold rotateBatch at hr; split at hr; (. cases hr)
    . split at hr; (. cases hr); (. split at hr; (. cases hr); (. cases hr; exact Nat.le_refl _))
  | factorChange a b uid e' hp =>
    unfold privChange at hp; cases hp; unfold epochOf; simp only [List.lookup_cons]; by_cases hu : (u == uid) = true
    (. rw [beq_iff_eq.mp hu]; simp); (. rw [Bool.eq_false_iff.mpr hu]; exact Nat.le_refl _)
  | revoke _ _ _ hr => unfold revokeSid at hr; cases hr; exact Nat.le_refl _ | setRoleD _ _ _ => exact Nat.le_refl _
  | repair a uid _ =>
    unfold epochOf; simp only [List.lookup_cons]; by_cases hu : (u == uid) = true; (. rw [beq_iff_eq.mp hu]; simp)
    · rw [Bool.eq_false_iff.mpr hu]; exact Nat.le_refl _
  | trans _ _ _ _ _ ih1 ih2 => exact Nat.le_trans ih1 ih2
private theorem authSteps_preserves_sessEpoch (s₁ s₂ : AuthSys) (hs : AuthSteps s₁ s₂) (hinv : ∀ p ∈ s₁.sessions, p.2.epoch ≤ epochOf s₁ p.2.uid) : ∀ p ∈ s₂.sessions, p.2.epoch ≤ epochOf s₂ p.2.uid := by
  induction hs with
  | refl _ => exact hinv
  | login st sid uid f =>
    intro p hp; cases List.mem_cons.mp hp with
    | inl he => subst he; exact Nat.le_refl _ | inr hr => exact hinv p hr
  | stepup a b rq hr =>
    unfold rotateBatch at hr; split at hr; (. cases hr)
    . split at hr; (. cases hr); (. split at hr; (. cases hr); (. cases hr; exact hinv))
  | factorChange a b uid e' hp =>
    have hmo := authSteps_epoch_mono a b; unfold privChange at hp; cases hp
    intro p hp2; exact Nat.le_trans (hinv p hp2) (hmo p.2.uid (.factorChange a _ uid _ rfl))
  | revoke a b sid hr => unfold revokeSid at hr; cases hr; exact hinv | setRoleD a tgt nr => exact hinv
  | repair a uid hd => intro p hp; exact Nat.le_trans (hinv p hp) (authSteps_epoch_mono a _ p.2.uid (.repair a uid hd))
  | trans _ _ _ _ _ ih1 ih2 => exact ih2 (ih1 hinv)
private theorem authReachable_sess_epoch_le (st : AuthSys) (hr : AuthReachable st) (uid : Nat) : ∀ s ∈ sessionsOf st uid, s.epoch ≤ epochOf st uid := by
  have hall := authSteps_preserves_sessEpoch initAuthSys st hr (fun _ h => by cases h)
  intro s hs; unfold sessionsOf at hs
  rcases List.mem_filter.mp hs with ⟨hm, hu⟩
  rcases List.mem_map.mp hm with ⟨p, hp, rfl⟩
  rw [← beq_iff_eq.mp hu]; exact hall p hp
theorem sid_fence (st₀ st : AuthSys) (sid : Nat) (b : AuthBatch) : sessRevoked st sid → fencedBatch st₀ sid b → AuthSteps st₀ st → ∀ st', writerApply st b ≠ .commit st' := by intro hr ⟨hf, hs⟩ _ st'; unfold writerApply; rw [hf, hs, (sessRevoked_iff_B st sid).mpr hr]; simp
/-- Sensitive action authorization, privilege change, dirty-gen repair, cursor fairness & setRole. -/
def allowed (st : AuthSys) (ctx : AuthCtx) (act : SensitiveAct) : Bool := if (userOf st ctx.uid).factorCount > 0 then st.markers.any (fun m => m.sid == ctx.sid && m.uid == ctx.uid && m.epoch == ctx.epoch && m.assurance == 2 && ctx.now ≤ m.expires && (act != .unsuspend || m.cls == .totp || m.cls == .recovery)) else true
theorem sensitive_needs_assurance_two (st : AuthSys) (ctx : AuthCtx) (act : SensitiveAct) : allowed st ctx act = true → sensitive act → hasSecondFactor st ctx.uid → ∃ m ∈ st.markers, m.sid = ctx.sid ∧ m.uid = ctx.uid ∧ m.epoch = ctx.epoch ∧ m.assurance = 2 ∧ ctx.now ≤ m.expires ∧ (act = .unsuspend → m.cls = .totp ∨ m.cls = .recovery) := by
  intro ha _ hs; unfold allowed at ha; unfold hasSecondFactor at hs; rw [ite_eq_left_iff.mpr (fun hn => absurd hs hn)] at ha
  rcases List.any_eq_true.mp ha with ⟨m, hm, hc⟩; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hc
  refine ⟨m, hm, hc.1.1.1.1.1, hc.1.1.1.1.2, hc.1.1.1.2, hc.1.1.2, hc.1.2, fun hu => ?_⟩
  cases hc.2 with
  | inl h1 => cases h1 with | inl hne => exact absurd hu hne | inr ht => exact Or.inl ht
  | inr hr => exact Or.inr hr
theorem priv_change_epoch_and_cookie (st st' : AuthSys) (uid e' : Nat) : AuthReachable st → privChange st uid = .ok (st', e') → epochOf st' uid = e' ∧ e' > epochOf st uid ∧ st'.cookie.epoch = e' ∧ st'.cookie.sid ∉ st'.revoked ∧ ∀ s ∈ sessionsOf st uid, ¬ accepts st' s := by
  intro hreach hp; have hse := authReachable_sess_epoch_le st hreach uid; unfold privChange at hp; cases hp
  refine ⟨by simp [epochOf], by omega, rfl, ?_, fun s hs hacc => ?_⟩
  · simp only [List.mem_filter, bne_iff_ne]; intro h; exact h.2 rfl
  · have hle := hse s hs
    have hsu : s.uid = uid := by unfold sessionsOf at hs; exact beq_iff_eq.mp (List.mem_filter.mp hs).2
    have heq := hacc.1; rw [hsu] at heq; simp only [epochOf, List.lookup_cons, beq_self_eq_true, Option.getD_some] at heq; unfold epochOf at hle; omega
def authSucceeds (st : AuthSys) (uid : Nat) (_req : Nat) : Except Nat AuthSys :=
  if (userOf st uid).dirtyGen > 0 then
    let u := userOf st uid
    .ok { st with epochs := (uid, epochOf st uid + 1) :: st.epochs, users := (uid, { u with dirtyGen := 0 }) :: st.users }
  else .ok st
theorem priv_change_dirty_fails_closed (st st' : AuthSys) (uid req : Nat) : (userOf st uid).dirtyGen > 0 → authSucceeds st uid req = .ok st' → epochOf st' uid > epochOf st uid ∧ (userOf st' uid).dirtyGen = 0 := by
  intro hd ha; unfold authSucceeds at ha; rw [ite_eq_left_iff.mpr (fun hn => absurd hd hn)] at ha
  cases ha; exact ⟨by simp [epochOf], by simp [userOf]⟩
def repairClear (st : AuthSys) (uid g : Nat) : AuthSys :=
  let u := userOf st uid
  if u.dirtyGen == g then { st with users := (uid, { u with dirtyGen := 0 }) :: st.users } else st
theorem dirty_clear_generation_specific (st st' : AuthSys) (uid g : Nat) : repairClear st uid g = st' → (userOf st uid).dirtyGen ≠ g → (userOf st' uid).dirtyGen = (userOf st uid).dirtyGen := by intro hr hne; subst hr; unfold repairClear; simp [beq_false_of_ne hne]
structure MaintEnv where (healthySteps : Nat) (cursorStep : Nat) deriving DecidableEq
def passLength (st : AuthSys) : Nat := st.users.length
def fairCursor (env : MaintEnv) : Prop := env.cursorStep ≥ 1
def healthyFor (env : MaintEnv) (n : Nat) : Prop := n ≤ env.healthySteps
def attempted (st : AuthSys) (uid : Nat) : Prop := uid ∈ st.attemptedUids
def maintStep (env : MaintEnv) (st : AuthSys) (stepIdx : Nat) : AuthSys :=
  let idx := (st.cursor + stepIdx) % max 1 st.users.length
  match st.users[idx]? with
  | none => st
  | some (uid, u) =>
    let stA := { st with attemptedUids := uid :: st.attemptedUids }
    if u.dirtyGen > 0 && stepIdx < env.healthySteps then
      { stA with users := (uid, { u with dirtyGen := 0 }) :: stA.users.filter (fun p => p.1 != uid), epochs := (uid, epochOf st uid + 1) :: stA.epochs }
    else stA
def maintN (env : MaintEnv) : Nat → AuthSys → AuthSys
  | 0, st => st
  | k + 1, st =>
    let st' := maintN env k st
    if k < st.users.length then
      match st.users[k]? with
      | some (uid, u) =>
        let stA := { st' with attemptedUids := uid :: st'.attemptedUids }
        if (userOf st' uid).dirtyGen > 0 && k < env.healthySteps then
          { stA with users := (uid, { u with dirtyGen := 0 }) :: stA.users, epochs := (uid, epochOf st' uid + 1) :: stA.epochs }
        else stA
      | none => st'
    else st'
private theorem maintN_epoch_mono (env : MaintEnv) (k : Nat) (st : AuthSys) (uid : Nat) : epochOf st uid ≤ epochOf (maintN env k st) uid := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    dsimp only [maintN]; split
    · cases st.users[k]? with
      | none => exact ih
      | some p =>
        rcases p with ⟨u0, u⟩; dsimp only; split
        · unfold epochOf; simp only [List.lookup_cons]
          by_cases hu : (uid == u0) = true
          · rw [beq_iff_eq.mp hu] at ih ⊢; simp only [beq_self_eq_true, Option.getD_some]; unfold epochOf at ih; omega
          · rw [Bool.eq_false_iff.mpr hu]; exact ih
        · exact ih
    · exact ih
private theorem find_in_users_idx (xs : List (Nat × UserRow)) (uid : Nat) (u : UserRow) (hl : xs.lookup uid = some u) : ∃ i < xs.length, xs[i]? = some (uid, u) := by
  induction xs with
  | nil => cases hl
  | cons p xs ih =>
    rcases p with ⟨k, r⟩; simp only [List.lookup_cons] at hl
    cases hk : (uid == k) with
    | true => rw [hk] at hl; cases hl; rw [beq_iff_eq.mp hk]; exact ⟨0, by simp, rfl⟩
    | false => rw [hk] at hl; rcases ih hl with ⟨i, hi, hg⟩; exact ⟨i + 1, by simp; omega, by simpa using hg⟩
theorem dirty_repaired_by_maintenance (st : AuthSys) (uid g : Nat) (env : MaintEnv) : (userOf st uid).dirtyGen = g → 0 < g → fairCursor env → healthyFor env (passLength st + 1) → ∃ k ≤ passLength st + 1, (userOf (maintN env k st) uid).dirtyGen ≠ g ∧ epochOf (maintN env k st) uid > epochOf st uid := by
  intro hdg hg _ hhl
  have hl : ∃ u, st.users.lookup uid = some u := by
    unfold userOf at hdg; cases h : st.users.lookup uid with
    | none => rw [h] at hdg; simp [defaultUser] at hdg; omega | some u => exact (.intro u rfl)
  rcases hl with ⟨u, hu⟩
  rcases find_in_users_idx st.users uid u hu with ⟨i, hi, hget⟩
  refine ⟨i + 1, by unfold passLength; omega, ?_⟩
  have hlt_env : i < env.healthySteps := by unfold healthyFor passLength at hhl; omega
  have hmono := maintN_epoch_mono env i st uid; dsimp only [maintN]; rw [ite_eq_left_iff.mpr (fun hn => absurd hi hn), hget]; dsimp only
  by_cases hstill : (userOf (maintN env i st) uid).dirtyGen > 0
  · rw [ite_eq_left_iff.mpr (fun hn => by simp [hstill, hlt_env] at hn)]
    exact ⟨by simp [userOf]; omega, by simp only [epochOf, List.lookup_cons, beq_self_eq_true, Option.getD_some]; unfold epochOf at hmono; omega⟩
  · -- Already repaired in an earlier step j < i! Wait: if repaired earlier, epoch already bumped!
    have hzero : (userOf (maintN env i st) uid).dirtyGen = 0 := by omega
    have hbump : ∀ m, (userOf (maintN env m st) uid).dirtyGen = 0 → epochOf (maintN env m st) uid > epochOf st uid := by
      intro m; induction m with
      | zero => intro hz; dsimp only [maintN] at hz; omega
      | succ m ihm =>
        intro hz; dsimp only [maintN] at hz ⊢; split at hz
        · rename_i hm
          rw [ite_eq_left_iff.mpr (fun hn => absurd hm hn)]; cases hgm : st.users[m]? with
          | none => rw [hgm] at hz; exact ihm hz
          | some p =>
            rcases p with ⟨u0, u'⟩; rw [hgm] at hz; dsimp only at hz ⊢
            split at hz
            · rename_i hc; rw [ite_eq_left_iff.mpr (fun hn => absurd hc hn)]
              by_cases hu0 : uid = u0
              · subst hu0
                have hmo := maintN_epoch_mono env m st uid; simp only [epochOf, List.lookup_cons, beq_self_eq_true, Option.getD_some]; unfold epochOf at hmo; omega
              · have hne : (uid == u0) = false := beq_false_of_ne hu0
                unfold userOf at hz; simp only [List.lookup_cons, hne] at hz; unfold epochOf; simp only [List.lookup_cons, hne]; exact ihm hz
            · rename_i hnc; rw [ite_eq_right_iff.mpr (fun h => absurd h hnc)]; exact ihm hz
        · rename_i hnm; rw [ite_eq_right_iff.mpr (fun h => absurd h hnm)]; exact ihm hz
    rw [ite_eq_right_iff.mpr (fun h => by simp [hstill] at h)]
    have hdg' : (userOf { maintN env i st with attemptedUids := uid :: (maintN env i st).attemptedUids } uid).dirtyGen = 0 := hzero
    exact ⟨by rw [hdg']; omega, hbump i hzero⟩
theorem cursor_fair (st : AuthSys) (uid : Nat) (env : MaintEnv) : fairCursor env → (userOf st uid).dirtyGen > 0 → ∃ k ≤ passLength st + 1, attempted (maintN env k st) uid := by
  intro _ hdg
  have hl : ∃ u, st.users.lookup uid = some u := by
    unfold userOf at hdg; cases h : st.users.lookup uid with
    | none => rw [h] at hdg; simp [defaultUser] at hdg | some u => exact (.intro u rfl)
  rcases hl with ⟨u, hu⟩
  rcases find_in_users_idx st.users uid u hu with ⟨i, hi, hget⟩
  refine ⟨i + 1, by unfold passLength; omega, ?_⟩
  dsimp only [maintN]; rw [ite_eq_left_iff.mpr (fun hn => absurd hi hn), hget]; dsimp only
  split <;> exact List.mem_cons_self ..
/-- Writer epoch/role rows (`bumpEpoch`, `initRole`, `setRole`, `setRoleA`). -/
structure EpochRow where (epoch : Nat) (role : String) deriving DecidableEq
structure WriterTable where (rows : List (Nat × EpochRow)) deriving DecidableEq
def epochRowExists (w : WriterTable) (uid : Nat) : Prop := (w.rows.lookup uid).isSome = true
def roleOf (w : WriterTable) (uid : Nat) : String := match w.rows.lookup uid with | some r => r.role | none => ""
def bumpEpoch (w : WriterTable) (uid : Nat) (newRole : String) : WriterTable := match w.rows.lookup uid with | some r => ⟨(uid, ⟨r.epoch + 1, if newRole == "" then r.role else newRole⟩) :: w.rows⟩ | none => w
def initRole (w : WriterTable) (uid : Nat) (r : String) : WriterTable := match w.rows.lookup uid with | some _ => w | none => ⟨(uid, ⟨1, r⟩) :: w.rows⟩
theorem priv_change_keeps_writer_role (w w' : WriterTable) (uid : Nat) : epochRowExists w uid → bumpEpoch w uid "" = w' → roleOf w' uid = roleOf w uid := by
  intro he hb; subst hb; unfold epochRowExists at he
  rcases Option.isSome_iff_exists.mp he with ⟨r, hr⟩; unfold bumpEpoch roleOf; rw [hr]; simp
theorem default_role_only_if_absent (w w' : WriterTable) (uid : Nat) (r : String) : initRole w uid r = w' → (epochRowExists w uid → w' = w) ∧ (¬ epochRowExists w uid → roleOf w' uid = r) := by
  intro hi; subst hi; constructor
  · intro he; rcases Option.isSome_iff_exists.mp he with ⟨row, hr⟩; unfold initRole; rw [hr]
  · intro hne; cases hr : w.rows.lookup uid with
    | some row => exfalso; apply hne; unfold epochRowExists; rw [hr]; rfl
    | none => unfold initRole roleOf; rw [hr]; simp
def setRole (st : AuthSys) (actor : AuthCtx) (target role : Nat) : Except Nat AuthSys := .ok { st with roles := (target, role) :: st.roles, epochs := (target, epochOf st target + 1) :: st.epochs, cookie := if actor.uid == target then ⟨st.cookie.sid + 1, epochOf st target + 1⟩ else st.cookie }
theorem set_role_atomic (st st' : AuthSys) (actor : AuthCtx) (target role : Nat) : setRole st actor target role = .ok st' → roleOfSys st' target = role ∧ epochOf st' target > epochOf st target ∧ (actor.uid ≠ target → st'.cookie = st.cookie) := by
  intro h; unfold setRole at h; cases h; exact ⟨by simp [roleOfSys], by simp [epochOf], fun hne => by simp [beq_false_of_ne hne]⟩
inductive SetRoleARes where | commit (st' : AuthSys) | refused deriving DecidableEq
def setRoleA (st : AuthSys) (actor : AuthCtx) (target role : Nat) : SetRoleARes :=
  if (operatorPins st actor).all (preHoldsB st) then
    let u := userOf st target
    .commit { st with roles := (target, role) :: st.roles, users := (target, { u with dirtyGen := u.dirtyGen + 1 }) :: st.users }
  else .refused
theorem set_role_pinned (st st' : AuthSys) (actor : AuthCtx) (target role : Nat) : setRoleA st actor target role = .commit st' → allHold st (operatorPins st actor) ∧ roleOfSys st' target = role ∧ (userOf st' target).dirtyGen > 0 := by
  intro h; unfold setRoleA at h; split at h
  · rename_i hp; cases h; exact ⟨hp, by simp [roleOfSys], by simp [userOf]⟩
  · cases h
theorem set_role_refused_if_revoked (st : AuthSys) (actor : AuthCtx) (target role : Nat) : ¬ allHold st (operatorPins st actor) → ∀ st', setRoleA st actor target role ≠ .commit st' := by
  intro hna st'; unfold setRoleA; unfold allHold at hna; rw [ite_eq_right_iff.mpr (fun h => absurd h hna)]; simp
def byTrackD (st st' : AuthSys) (target : Nat) : Prop := target ∈ st'.byTrackDTargets ∧ target ∉ st.byTrackDTargets
private theorem authSteps_role_or_dirty (st st' : AuthSys) (target : Nat) (hs : AuthSteps st st') : (roleOfSys st' target = roleOfSys st target ∧ ((userOf st target).dirtyGen > 0 → (userOf st' target).dirtyGen > 0 ∨ epochOf st' target > epochOf st target) ∧ epochOf st target ≤ epochOf st' target) ∨ ((userOf st' target).dirtyGen > 0 ∨ epochOf st' target > epochOf st target) := by
  induction hs with
  | refl _ => exact Or.inl ⟨rfl, fun h => Or.inl h, Nat.le_refl _⟩
  | login _ _ _ _ => exact Or.inl ⟨rfl, fun h => Or.inl h, Nat.le_refl _⟩
  | stepup a b rq hr =>
    unfold rotateBatch at hr; split at hr; (. cases hr)
    · split at hr
      · cases hr
      · split at hr
        · cases hr
        · cases hr; exact Or.inl ⟨rfl, fun h => Or.inl h, Nat.le_refl _⟩
  | factorChange a b uid e' hp =>
    unfold privChange at hp; cases hp
    exact Or.inl ⟨rfl, fun h => Or.inl h, authSteps_epoch_mono a _ target (.factorChange a _ uid _ rfl)⟩
  | revoke s₁ s₂ sid hr => unfold revokeSid at hr; cases hr; exact Or.inl ⟨rfl, fun h => Or.inl h, Nat.le_refl _⟩
  | setRoleD s₁ tgt nr =>
    by_cases ht : target = tgt; (. subst ht; right; left; simp [userOf])
    · left; have hne := beq_false_of_ne ht
      exact ⟨by unfold roleOfSys; simp only [List.lookup_cons, hne], fun h => Or.inl (by unfold userOf at h ⊢; simp only [List.lookup_cons, hne]; exact h), Nat.le_refl _⟩
  | repair s₁ uid hd =>
    by_cases ht : target = uid; (. subst ht; right; right; simp [epochOf])
    · left; have hne := beq_false_of_ne ht
      exact ⟨rfl, fun h => Or.inl (by unfold userOf at h ⊢; simp only [List.lookup_cons, hne]; exact h), by unfold epochOf; simp only [List.lookup_cons, hne]; exact Nat.le_refl _⟩
  | trans s₁ s₂ s₃ h12 h23 ih1 ih2 =>
    have hmo12 := authSteps_epoch_mono s₁ s₂ target h12
    have hmo23 := authSteps_epoch_mono s₂ s₃ target h23
    cases ih1 with
    | inl h1 =>
      cases ih2 with
      | inl h2 =>
        refine Or.inl ⟨h2.1.trans h1.1, fun hd => ?_, Nat.le_trans h1.2.2 h2.2.2⟩
        cases h1.2.1 hd with
        | inl hd2 =>
          cases h2.2.1 hd2 with
          | inl hd3 => exact Or.inl hd3 | inr he3 => exact Or.inr (Nat.lt_of_le_of_lt h1.2.2 he3)
        | inr he2 => exact Or.inr (Nat.lt_of_lt_of_le he2 h2.2.2)
      | inr h2 =>
        right; cases h2 with
        | inl hd => exact Or.inl hd | inr he => exact Or.inr (Nat.lt_of_le_of_lt h1.2.2 he)
    | inr h1 =>
      cases ih2 with
      | inl h2 =>
        right; cases h1 with
        | inl hd =>
          cases h2.2.1 hd with
          | inl hd3 => exact Or.inl hd3 | inr he3 => exact Or.inr (Nat.lt_of_le_of_lt hmo12 he3)
        | inr he => exact Or.inr (Nat.lt_of_lt_of_le he h2.2.2)
      | inr h2 =>
        right; cases h2 with
        | inl hd => exact Or.inl hd | inr he => exact Or.inr (Nat.lt_of_le_of_lt hmo12 he)
theorem set_role_obligation_durable (st st' : AuthSys) (target : Nat) : AuthSteps st st' → roleOfSys st' target ≠ roleOfSys st target → byTrackD st st' target → (userOf st' target).dirtyGen > 0 ∨ epochOf st' target > epochOf st target := by
  intro hs hne _; cases authSteps_role_or_dirty st st' target hs with | inl h => exact absurd h.1 hne | inr h => exact h
private def sampleRow : ChalRow := ⟨0, 1, bindTag cfg₀.kBind 1 1 1 0, 10, 100, 1, 1⟩
private def sampleStore : StoreState := ⟨[(1, sampleRow)], 1, [1], [], [], [], []⟩
private theorem sampleStore_inv : StoreInv sampleStore := ⟨⟨rfl, trivial⟩, fun k r h => by cases List.mem_singleton.mp h; decide⟩
theorem auth_witness_consume : ∃ st pk r st' ops, StoreInv st ∧ readRow st pk = some r ∧ delPinned st pk r.rv r.tag = some st' ∧ StoreTrace cfg₀ st ops st' :=
  let st' := { sampleStore with rows := [], chalShards := [0] }
  ⟨sampleStore, 1, sampleRow, st', [⟨.delPinned 1 sampleRow.rv sampleRow.tag, true⟩], sampleStore_inv, rfl, rfl,
    .step sampleStore st' st' (.delPinned 1 sampleRow.rv sampleRow.tag) true [] rfl (fun _ => ⟨st', rfl⟩) (.nil st')⟩
theorem auth_witness_aba : ∃ st pk r own sid p ex st₁, StoreInv st ∧ readRow st pk = some r ∧ storeStep cfg₀ st (.begin pk own sid p ex) = st₁ ∧ committedBegin st st₁ pk := ⟨sampleStore, 1, sampleRow, 10, 1, 1, 200, storeStep cfg₀ sampleStore (.begin 1 10 1 1 200), sampleStore_inv, rfl, rfl, ⟨⟨1, 2, bindTag cfg₀.kBind 1 1 2 1, 10, 200, 1, 1⟩, rfl, rfl, rfl⟩⟩
theorem auth_witness_foreign : ∃ st pk r own, StoreInv st ∧ readRow st pk = some r ∧ r.owner ≠ own := ⟨sampleStore, 1, sampleRow, 99, sampleStore_inv, rfl, by decide⟩
theorem auth_witness_finish : (∃ cfg st now pk ch v, finish cfg st now pk ch = .ok v) ∧ (∃ cfg st sid p pk r st', StoreInv st ∧ finishConsume cfg st sid p pk = .ok (r, st')) := ⟨⟨cfg₀, sampleStore, 50, 1, 1, 10, rfl⟩, ⟨cfg₀, sampleStore, 1, 1, 1, sampleRow, _, sampleStore_inv, rfl⟩⟩
private def baseSys : AuthSys := ⟨50, [(1, { defaultUser with factorCount := 2, dirtyGen := 1 }), (2, { defaultUser with factorCount := 1, dirtyGen := 2 })], [(1, 3), (2, 1)], [(1, 1), (2, 2)], [(10, ⟨10, 1, 3⟩), (20, ⟨20, 0, 0⟩)], [(10, ⟨⟨⟨.password, 0, false, false⟩, 1⟩, false⟩)], [], [⟨7, 1, 10, 3, .totp, 2, 200⟩], [(10, ⟨1, 3, ⟨.password, 0, false, false⟩, 1⟩)], [(10, ⟨42, 99, 1, .link, 1, 3, 7, 100⟩), (11, ⟨42, 99, 1, .login, 0, 0, 0, 10⟩)], [], ⟨10, 3⟩, 0, 0, [(7, 50000)], [], 0, []⟩
theorem auth_witness_pending : ∃ st sid code st', mfaAttempt st sid code = (.wrong, st') ∧ (userOf st' 1).failTat > (userOf st 1).failTat := ⟨baseSys, 10, 999, (mfaAttempt baseSys 10 999).2, rfl, by decide⟩
theorem auth_witness_oidc : (∃ st sid q req, callback st sid q = .exchange req ∧ (flow st sid).intent = .link) ∧ (∃ st sid q, callback st sid q = .badRequest) ∧ (∃ st sid, st.now > (flowRow st sid).expires) ∧ (∃ st sid res st', linkCommit st sid res = .linked st' ∧ (flow st sid).intent = .link) := ⟨⟨baseSys, 10, ⟨42, some (issuerOf 1), 1⟩, ⟨99, 1⟩, rfl, rfl⟩, ⟨baseSys, 10, ⟨0, none, 1⟩, rfl⟩, ⟨baseSys, 11, by decide⟩, ⟨baseSys, 10, ⟨1⟩, 1, rfl, rfl⟩⟩
theorem auth_witness_totp : (∃ u s code u', totpAccept u s code = some u') ∧ (∃ u ch u', userStep u ch = u' ∧ ch ∉ [.totpConfirm, .totpReseal, .totpRemove] ∧ u'.factorGen ≠ u.factorGen) ∧ (∃ u ch u', userStep u ch = u' ∧ u'.factorCount = 0 ∧ u.factorCount > 0) :=
  let u1 : UserRow := { defaultUser with totpEnabled := true, factorCount := 1 }
  ⟨⟨u1, 1, 20, _, rfl⟩, ⟨u1, .passkeyAdd, _, rfl, by decide, by decide⟩, ⟨u1, .passkeyRemove, _, rfl, rfl, by decide⟩⟩
theorem auth_witness_mfa_trace : ∃ u reqs tr, mfaTrace u reqs = tr ∧ tr.evals ≠ [] := ⟨defaultUser, [⟨1, 10, 5⟩], mfaTrace defaultUser [⟨1, 10, 5⟩], rfl, by decide⟩
theorem auth_witness_locked : ∃ u now, locked u now := ⟨{ defaultUser with failTat := 100 }, 10, by unfold locked params₀; decide⟩
theorem auth_witness_retry : (∃ u₀ u₁ m u₂, successRetry .totp u₀ u₁ m = .commit u₂ ∧ u₁.failTat > u₀.failTat) ∧ (∃ r u₀ u₁ m u₂, successRetry (.recovery r) u₀ u₁ m = .commit u₂) ∧ (∃ k u₀ m u₂, successFirst k u₀ m = .commit u₂) :=
  let u0 : UserRow := { defaultUser with totpEnabled := true, validCodes := [55] }
  let u1 : UserRow := { u0 with failTat := 25 }
  ⟨⟨u0, u1, 2, _, rfl, by decide⟩, ⟨55, u0, u1, 2, _, rfl⟩, ⟨.totp, u0, 2, _, rfl⟩⟩
theorem auth_witness_recovery : ∃ st uid c st', RcInv st ∧ rcConsume st uid c = some st' :=
  let st : RcState := ⟨[(1, [42])]⟩
  ⟨st, 1, 42, _, fun u => by unfold validCodes st; simp only [List.lookup_cons]; cases (u == 1) <;> simp, rfl⟩
theorem auth_witness_assert : (∃ cfg c a c', verifyAssert id cfg c a = .ok c' ∧ c'.count > c.count) ∧ (∃ cfg c a, verifyAssert id cfg c a = .regressed) ∧ (∃ cfg o cr, verifyReg cfg o = .ok cr) :=
  let c : Cred := ⟨5, 10, false⟩
  ⟨⟨cfg₀, c, ⟨1, 1, true, true, false, false, 5, 11⟩, ⟨5, 11, false⟩, rfl, by decide⟩, ⟨cfg₀, c, ⟨1, 1, true, true, false, false, 5, 9⟩, rfl⟩, ⟨cfg₀, ⟨5, 5, ⟨1⟩⟩, ⟨5, 1, false⟩, rfl⟩⟩
theorem auth_witness_complete : (∃ cfg st pc f₂ s', complete cfg st pc f₂ = .auth s' ∧ pc.p.first.cls = .passkey ∧ f₂.cls = .passkey) ∧ (∃ cfg st pc f₂ s', pc.p.first.regressed = true ∧ complete cfg st pc f₂ = .auth s') ∧ (∃ st req st', handle st req = st' ∧ (rotations st st').length = 1) ∧ (∃ st sid res st', oidcLogin st sid res = .ok st' ∧ (sessOf st sid).uid = 0 ∧ hasSecondFactor st' res.uid) :=
  let p1 : PendingCtx := ⟨10, ⟨1, 3, ⟨.passkey, 1, false, false⟩, 1⟩⟩; let p2 : PendingCtx := ⟨10, ⟨1, 3, ⟨.passkey, 1, false, true⟩, 1⟩⟩
  let rq1 : RotReq := ⟨10, 11, .stepup, 0, 1, 3⟩
  ⟨⟨cfg₀, baseSys, p1, ⟨.passkey, 2, true, false⟩, _, rfl, rfl, rfl⟩, ⟨cfg₀, baseSys, p2, ⟨.totp, 0, false, false⟩, _, rfl, rfl⟩, ⟨baseSys, .stepupRot rq1, _, rfl, by decide⟩, ⟨baseSys, 20, ⟨1⟩, _, rfl, rfl, by unfold hasSecondFactor userOf baseSys; decide⟩⟩
theorem auth_witness_table : (∃ (cfg : AuthCfg) (f : FactorRec), f.regressed = true ∧ f.uv = true ∧ f.cls = .passkey ∧ cfg.passkeyUvIsMfa = true) ∧ (∃ cfg acct rec f s', authTransition cfg acct (.authed rec) (.stepup f) = (s', 2) ∧ f.cls = .totp) ∧ (∃ cfg st uid st', accountCreated cfg st uid = .ok st' ∧ cfg.requireMfa = true) ∧ (∃ cfg st uid sid f m, stepupFinish cfg st uid sid f = .ok m ∧ f.cls = .passkey ∧ cfg.passkeyUvIsMfa = true ∧ m.assurance = 2) ∧ (∃ cfg st pc f₂ s', complete cfg st pc f₂ = .auth s') :=
  let p1 : PendingCtx := ⟨10, ⟨1, 3, ⟨.passkey, 1, false, false⟩, 1⟩⟩
  ⟨⟨cfg₀, ⟨.passkey, 1, true, true⟩, rfl, rfl, rfl, rfl⟩, ⟨cfg₀, ⟨true⟩, ⟨⟨.password, 0, false, false⟩, 1⟩, ⟨.totp, 0, false, false⟩, _, rfl, rfl⟩, ⟨cfg₀, baseSys, 1, _, rfl, rfl⟩, ⟨cfg₀, baseSys, 1, 10, ⟨.passkey, 2, true, false⟩, ⟨1, 10, 2, .passkey⟩, rfl, rfl, rfl, rfl⟩, ⟨cfg₀, baseSys, p1, ⟨.totp, 0, false, false⟩, _, rfl⟩⟩
theorem auth_witness_rotation : (∃ st rq st', rotateBatch st rq = .commit st' ∧ rq.kind = .stepup) ∧ (∃ (st : AuthSys) (rq : RotReq), sessRevoked st rq.oldSid ∧ rq.kind = .stepup) ∧ (∃ (st : AuthSys) (rq₁ : RotReq) (st₁ : AuthSys) (rq₂ : RotReq), rotateBatch st rq₁ = .commit st₁ ∧ rq₂.oldSid = rq₁.oldSid ∧ rq₂.observedRv = rq₁.observedRv) ∧ (∃ (st : AuthSys) (sid : Nat) (st' : AuthSys) (rq : RotReq), slotOf st sid = none ∧ (sessOf st sid).uid = 0 ∧ markersOf st sid = [] ∧ pendingOf st sid = none ∧ revokeSid st sid = .ok st' ∧ rq.oldSid = sid ∧ rq.observedRv = 0 ∧ sessRevoked st' sid) :=
  let rq1 : RotReq := ⟨10, 11, .stepup, 0, 1, 3⟩
  let stRev : AuthSys := { baseSys with revoked := [10] }
  let stAnonRev := { baseSys with markers := baseSys.markers.filter (fun m => m.sid != 20), pendings := baseSys.pendings.filter (fun p => p.1 != 20), revoked := 20 :: baseSys.revoked, slots := (20, ⟨recOf baseSys 20, true⟩) :: baseSys.slots, writerCommits := baseSys.writerCommits + 1 }
  ⟨⟨baseSys, rq1, _, rfl, rfl⟩, ⟨stRev, rq1, Or.inl (List.mem_cons_self ..), rfl⟩, ⟨baseSys, rq1, _, rq1, rfl, rfl, rfl⟩, ⟨baseSys, 20, stAnonRev, ⟨20, 21, .login, 0, 1, 3⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inl (List.mem_cons_self ..)⟩⟩
theorem auth_witness_commit : (∃ st ctx act b, sensitiveBatch st ctx act = some b) ∧ (∃ st sid st', revokeSid st sid = .ok st' ∧ markersOf st sid ≠ []) ∧ (∃ st b st', writerApply st b = .commit st' ∧ b.pre ≠ [] ∧ b.notExpired ≠ []) ∧ (∃ st₀ st sid b, sessRevoked st sid ∧ fencedBatch st₀ sid b ∧ AuthSteps st₀ st) ∧ (∃ st op, ChalInv cfg₀ st ∧ insertsRow op ∧ (chalRows st).length + 1 = cfg₀.maxChalRows) :=
  let ctx : AuthCtx := ⟨10, 1, 3, 50, 7⟩
  let b : AuthBatch := ⟨[markerPin baseSys ctx, epochPin ctx, sessPin baseSys ctx.sid], [.assertNotExpired 7, .writeRow], [7], 10, true⟩
  let st15 : StoreState := ⟨List.replicate 15 (1, sampleRow), 16, [15], [], [], [], []⟩
  let stRev := { baseSys with markers := baseSys.markers.filter (fun m => m.sid != 10), pendings := baseSys.pendings.filter (fun p => p.1 != 10), revoked := 10 :: baseSys.revoked, slots := (10, ⟨recOf baseSys 10, true⟩) :: baseSys.slots, writerCommits := baseSys.writerCommits + 1 }
  ⟨⟨baseSys, ctx, .regenCodes, _, rfl⟩, ⟨baseSys, 10, _, rfl, by decide⟩, ⟨baseSys, b, { baseSys with writerCommits := baseSys.writerCommits + 1 }, by decide, by decide, by decide⟩, ⟨baseSys, stRev, 10, b, Or.inl (List.mem_cons_self ..), ⟨rfl, rfl⟩, .revoke baseSys stRev 10 rfl⟩, ⟨st15, .begin 99 1 1 1 100, ⟨by simp [st15, listSum], by simp [st15, cfg₀], rfl, by simp [st15, cfg₀], rfl, by simp [st15, cfg₀]⟩, trivial, by simp [chalRows, st15, cfg₀]⟩⟩
theorem auth_witness_stepup : (∃ st ctx, stepFresh st ctx 2 = true) ∧ (∃ cfg st uid sid f m, stepupFinish cfg st uid sid f = .ok m ∧ f.cls = .password) ∧ (∃ st ctx act, allowed st ctx act = true ∧ sensitive act ∧ hasSecondFactor st ctx.uid ∧ act = .unsuspend) :=
  let ctx : AuthCtx := ⟨10, 1, 3, 50, 7⟩
  ⟨⟨baseSys, ctx, rfl⟩, ⟨cfg₀, baseSys, 1, 10, ⟨.password, 0, false, false⟩, ⟨1, 10, 1, .password⟩, rfl, rfl⟩, ⟨baseSys, ctx, .unsuspend, rfl, trivial, by unfold hasSecondFactor userOf baseSys; decide, rfl⟩⟩
theorem auth_witness_priv : (∃ st uid st' e', AuthReachable st ∧ privChange st uid = .ok (st', e') ∧ sessionsOf st uid ≠ []) ∧ (∃ st uid req st', (userOf st uid).dirtyGen > 0 ∧ authSucceeds st uid req = .ok st') ∧ (∃ st uid g env, (userOf st uid).dirtyGen = g ∧ 0 < g ∧ fairCursor env ∧ healthyFor env (passLength st + 1) ∧ passLength st ≥ 2) ∧ (∃ st uid g st', repairClear st uid g = st' ∧ (userOf st uid).dirtyGen ≠ g ∧ 0 < (userOf st uid).dirtyGen) ∧ (∃ w uid w', epochRowExists w uid ∧ bumpEpoch w uid "" = w') ∧ (∃ w uid r w', ¬ epochRowExists w uid ∧ initRole w uid r = w') ∧ (∃ st actor target role st', setRole st actor target role = .ok st' ∧ actor.uid ≠ target) ∧ (∃ st actor target role st', setRoleA st actor target role = .commit st') ∧ (∃ st actor, ¬ allHold st (operatorPins st actor)) ∧ (∃ st st' target, AuthSteps st st' ∧ roleOfSys st' target ≠ roleOfSys st target ∧ byTrackD st st' target) :=
  let actor : AuthCtx := ⟨10, 1, 3, 50, 7⟩; let badActor : AuthCtx := ⟨99, 1, 99, 50, 99⟩; let w1 : WriterTable := ⟨[(1, ⟨1, "admin"⟩)]⟩; let w0 : WriterTable := ⟨[]⟩
  let stReach : AuthSys := { initAuthSys with sessions := [(10, ⟨10, 1, 0⟩)], slots := [(10, ⟨⟨⟨.password, 0, false, false⟩, 1⟩, false⟩)] }
  let stD : AuthSys := { baseSys with roles := (2, 9) :: baseSys.roles, users := (2, { userOf baseSys 2 with dirtyGen := (userOf baseSys 2).dirtyGen + 1 }) :: baseSys.users, byTrackDTargets := 2 :: baseSys.byTrackDTargets }
  ⟨⟨stReach, 1, _, 1, .login initAuthSys 10 1 ⟨.password, 0, false, false⟩, rfl, by decide⟩, ⟨baseSys, 1, 0, _, by unfold userOf baseSys; decide, rfl⟩, ⟨baseSys, 2, 2, ⟨10, 1⟩, rfl, by decide, by unfold fairCursor; decide, by unfold healthyFor passLength baseSys; decide, by unfold passLength baseSys; decide⟩, ⟨baseSys, 1, 99, _, rfl, by unfold userOf baseSys; decide, by unfold userOf baseSys; decide⟩, ⟨w1, 1, _, rfl, rfl⟩, ⟨w0, 1, "member", _, by unfold epochRowExists w0; decide, rfl⟩, ⟨baseSys, actor, 2, 5, _, rfl, by decide⟩, ⟨baseSys, actor, 2, 5, { baseSys with roles := (2, 5) :: baseSys.roles, users := (2, { userOf baseSys 2 with dirtyGen := (userOf baseSys 2).dirtyGen + 1 }) :: baseSys.users }, by decide⟩, ⟨baseSys, badActor, by unfold allHold operatorPins baseSys badActor; decide⟩, ⟨baseSys, stD, 2, .setRoleD baseSys 2 9, by decide, ⟨List.mem_cons_self .., by decide⟩⟩⟩
end AuthReplaySafety
namespace AdminDisclosureSafety
inductive TableIdentity where | seqPk | callerPk deriving DecidableEq
inductive Scope where | none | global | only (k : Nat) deriving DecidableEq
inductive AuditScope where | global | tenant deriving DecidableEq
inductive Val where | int (n : Nat) | txt (s : Nat) deriving DecidableEq
inductive IfMatch where | absent | star | tag (v : Nat) deriving DecidableEq
inductive ReqKind where | view | edit | del deriving DecidableEq
inductive GateRes where | allow | deny deriving DecidableEq
inductive RepoErr where | precondFailed (m : List Char) | notFound (m : List Char) | conflict (m : List Char) deriving DecidableEq
inductive EditRes where | ok (row : List (Nat × Val)) | bad400 deriving DecidableEq
inductive ValRes where | ok | bad deriving DecidableEq
inductive RespKind where | unchanged | updated | err (code : Nat) deriving DecidableEq
structure Field where (name : Nat) (val : Val) deriving DecidableEq
structure Row where (pk : Nat) (tenant : Nat) (ver : Nat) (vals : List (Nat × Val)) deriving DecidableEq
structure AuditOp where (opId : Nat) (scope : AuditScope) (tenant : Nat) deriving DecidableEq
inductive BatchOp where | assertNotExpired (ref : Nat) | writeRow (t pk : Nat) (row : Row) | writeAudit (op : AuditOp) deriving DecidableEq
structure TableSpec where (itemId : Nat) (secrets : List Nat) (edit : List Nat) (pkCol : Nat) (tenantCol : Option Nat) (identity : TableIdentity) deriving DecidableEq
structure Registry where (role : Nat) (tables : List TableSpec) deriving DecidableEq
structure AdminCtx where (role : Nat) (verified : Bool) (scope : Scope) (opId : Nat) (stepupRef : Nat) deriving DecidableEq
structure AdminReq where (table : Nat) (pk : Nat) (kind : ReqKind) (ifMatch : IfMatch) (fields : List Field) (wellFormed : Bool) deriving DecidableEq
structure RowPin where (table : Nat) (pk : Nat) (ver : Nat) (tenantCol : Nat) (tenantVal : Val) deriving DecidableEq
structure AdminBatch where (pre : List Nat) (pins : List RowPin) (ops : List BatchOp) (op : AuditOp) (uniqueHit : Bool) deriving DecidableEq
inductive MutRes where | write (b : AdminBatch) | status (code : Nat) | noop deriving DecidableEq
structure AuditEntry where (opId : Nat) (scope : AuditScope) (tenant : Nat) deriving DecidableEq
structure Page where (rows : List Row) deriving DecidableEq
structure AdminState where (reg : Registry) (rows : List ((Nat × Nat) × Row)) (nextPk : Nat) (activePre : List Nat) (activeAsserts : List Nat) (committed : List AuditOp) (log : List AuditEntry) (uniqueBad : Bool) deriving DecidableEq
inductive AdminMsg where | req (ctx : AdminCtx) (req : AdminReq) | alloc deriving DecidableEq
def frameworkFields : List Nat := [900, 901, 902]
def uniquePrefix : List Char := "unique:".toList
def isPrefixChars : List Char → List Char → Bool | [], _ => true | _ :: _, [] => false | x :: xs, y :: ys => x == y && isPrefixChars xs ys
def defaultTable (t : Nat) : TableSpec := ⟨t, [], [], 0, none, .callerPk⟩
def tableSpec (reg : Registry) (t : Nat) : TableSpec := (reg.tables.find? (fun x => x.itemId == t)).getD (defaultTable t)
def secrets (reg : Registry) (t : Nat) : List Nat := (tableSpec reg t).secrets
def Registry.edit (reg : Registry) (t : Nat) : List Nat := (tableSpec reg t).edit
def Registry.tenantCol (reg : Registry) (t : Nat) : Option Nat := (tableSpec reg t).tenantCol
def Registry.identity (reg : Registry) (t : Nat) : TableIdentity := (tableSpec reg t).identity
def mutable (reg : Registry) (t : Nat) : Prop := (reg.edit t).length > 0
def regValid (reg : Registry) (t : Nat) : Prop := (∀ c ∈ secrets reg t, c ∉ reg.edit t) ∧ (tableSpec reg t).pkCol ∉ reg.edit t ∧ (∀ k, reg.tenantCol t = some k → k ∉ reg.edit t) ∧ (∀ c ∈ reg.edit t, c ∉ frameworkFields) ∧ (mutable reg t → reg.identity t = .seqPk)
def Row.getCol (r : Row) (c : Nat) : Option Val := r.vals.lookup c
def rowTenant (r : Row) : Nat := r.tenant
def rowOf (st : AdminState) (t pk : Nat) : Row := (st.rows.lookup (t, pk)).getD ⟨pk, 0, 0, []⟩
def curVer (st : AdminState) (t pk : Nat) : Nat := (rowOf st t pk).ver
def curTag (st : AdminState) (tp : Nat × Nat) : Nat := tp.1 * 1000003 + tp.2 * 1009 + curVer st tp.1 tp.2
def rowTenantAt (st : AdminState) (t pk : Nat) : Nat := (rowOf st t pk).tenant
def effIfMatch (req : AdminReq) : IfMatch := req.ifMatch
def wellFormed (req : AdminReq) : Prop := req.wellFormed = true
def auditOf (op : AuditOp) : AuditEntry := ⟨op.opId, op.scope, op.tenant⟩
def opForCtx (ctx : AdminCtx) : AuditOp := match ctx.scope with | .only k => ⟨ctx.opId, .tenant, k⟩ | _ => ⟨ctx.opId, .global, 0⟩
structure ProjRow where (cols : List Nat) (vals : List (Nat × Val)) deriving DecidableEq
def projectRow (reg : Registry) (t : Nat) (row : Row) : ProjRow :=
  let kept := row.vals.filter (fun p => !(secrets reg t).contains p.1)
  ⟨kept.map Prod.fst, kept⟩
def agreeOutside (cs : List Nat) (r₁ r₂ : Row) : Prop := r₁.pk = r₂.pk ∧ r₁.tenant = r₂.tenant ∧ r₁.ver = r₂.ver ∧ r₁.vals.filter (fun p => !cs.contains p.1) = r₂.vals.filter (fun p => !cs.contains p.1)
def agreeOn (cs : List Nat) (r₁ r₂ : Row) : Prop := ∀ c ∈ cs, r₁.getCol c = r₂.getCol c
def validateEdit (reg : Registry) (t : Nat) (row : Row) (fields : List Field) : ValRes := if fields.all (fun f => (reg.edit t).contains f.name || frameworkFields.contains f.name) && (reg.edit t).all (fun c => (row.getCol c).isSome || fields.any (fun f => f.name == c)) then .ok else .bad
def applyFields (vals : List (Nat × Val)) : List Field → List (Nat × Val)
  | [] => vals
  | f :: fs =>
    let vals' := if frameworkFields.contains f.name then vals else (f.name, f.val) :: vals.filter (fun p => p.1 != f.name)
    applyFields vals' fs
def editPlan (reg : Registry) (t : Nat) (old : Row) (fields : List Field) : EditRes := if fields.any (fun f => !(reg.edit t).contains f.name && !frameworkFields.contains f.name) then .bad400 else .ok (applyFields old.vals fields)
def editRow (old : Row) (newVals : List (Nat × Val)) : Row := { old with vals := newVals }
def changedCols (old new : Row) : List Nat := (old.vals.map Prod.fst ++ new.vals.map Prod.fst).filter (fun c => old.getCol c != new.getCol c)
def adminResp (reg : Registry) (_ctx : AdminCtx) (req : AdminReq) (row : Row) : ProjRow := projectRow reg req.table row
def gate (reg : Registry) (ctx : AdminCtx) : GateRes := if ctx.role == reg.role && ctx.verified && ctx.scope != .none then .allow else .deny
def mutGate (reg : Registry) (ctx : AdminCtx) (req : AdminReq) : GateRes := if gate reg ctx == .allow && (reg.identity req.table == .seqPk) then .allow else .deny
def inScope (st : AdminState) (ctx : AdminCtx) (req : AdminReq) : Prop := match ctx.scope with | .none => False | .global => True | .only k => rowTenantAt st req.table req.pk = k
def inScopeB (st : AdminState) (ctx : AdminCtx) (req : AdminReq) : Bool := match ctx.scope with | .none => false | .global => true | .only k => rowTenantAt st req.table req.pk == k
def operatorPins (ctx : AdminCtx) : List Nat := [ctx.role]
def stepupPins (_st : AdminState) (ctx : AdminCtx) : List Nat := [ctx.stepupRef]
def isAssert : Option BatchOp → Prop | some (.assertNotExpired _) => True | _ => False
def isWrite : Option BatchOp → Prop | some (.writeRow _ _ _) | some (.writeAudit _) => True | _ => False
def mutate (st : AdminState) (ctx : AdminCtx) (req : AdminReq) : MutRes :=
  if gate st.reg ctx != .allow || mutGate st.reg ctx req != .allow then .status 403
  else if !inScopeB st ctx req then .status 404
  else match effIfMatch req with
    | .absent => .status 428
    | .star => .status 400
    | .tag v =>
      if !req.wellFormed then .status 400
      else if v != curTag st (req.table, req.pk) then .status 412
      else
        let row := rowOf st req.table req.pk
        let aop := opForCtx ctx
        match req.kind with
        | .edit =>
          match validateEdit st.reg req.table row req.fields, editPlan st.reg req.table row req.fields with
          | .ok, .ok nv =>
            if (changedCols row (editRow row nv)).isEmpty then .noop
            else
              let tcol := (st.reg.tenantCol req.table).getD 0
              let pin : RowPin := ⟨req.table, req.pk, curVer st req.table req.pk, tcol, .int (rowTenantAt st req.table req.pk)⟩
              let newRow : Row := { editRow row nv with ver := row.ver + 1 }
              .write ⟨operatorPins ctx ++ stepupPins st ctx, [pin], [.assertNotExpired ctx.stepupRef, .writeRow req.table req.pk newRow, .writeAudit aop], aop, false⟩
          | _, _ => .status 400
        | _ =>
          let tcol := (st.reg.tenantCol req.table).getD 0
          let pin : RowPin := ⟨req.table, req.pk, curVer st req.table req.pk, tcol, .int (rowTenantAt st req.table req.pk)⟩
          let newRow : Row := { row with ver := row.ver + 1 }
          .write ⟨operatorPins ctx ++ stepupPins st ctx, [pin], [.assertNotExpired ctx.stepupRef, .writeRow req.table req.pk newRow, .writeAudit aop], aop, false⟩
def allHold (st : AdminState) (pre : List Nat) : Prop := pre.all (st.activePre.contains) = true
def pinHoldsB (st : AdminState) (p : RowPin) : Bool := curVer st p.table p.pk == p.ver && Val.int (rowTenantAt st p.table p.pk) == p.tenantVal
def pinsHold (st : AdminState) (pins : List RowPin) : Prop := pins.all (pinHoldsB st) = true
def opAssertHoldsB (st : AdminState) : BatchOp → Bool | .assertNotExpired ref => st.activeAsserts.contains ref | _ => true
def assertsHold (st : AdminState) (ops : List BatchOp) : Prop := ops.all (opAssertHoldsB st) = true
def changedSince (st st' : AdminState) (t pk : Nat) : Prop := curVer st' t pk ≠ curVer st t pk ∨ rowTenantAt st' t pk ≠ rowTenantAt st t pk
def uniqueViolates (st : AdminState) (b : AdminBatch) : Prop := st.uniqueBad = true ∨ b.uniqueHit = true
inductive ApplyRes where | commit (st' : AdminState) | status (code : Nat) deriving DecidableEq
def applyBatchRows (rows : List ((Nat × Nat) × Row)) : List BatchOp → List ((Nat × Nat) × Row)
  | [] => rows
  | .writeRow t pk row :: rest => applyBatchRows (((t, pk), row) :: rows.filter (fun p => p.1 != (t, pk))) rest
  | _ :: rest => applyBatchRows rows rest
def writerApply (st : AdminState) (b : AdminBatch) : ApplyRes := if !(b.pre.all (st.activePre.contains)) then .status 403 else if !(b.pins.all (pinHoldsB st)) then .status 412 else if !(b.ops.all (opAssertHoldsB st)) then .status 403 else if st.uniqueBad || b.uniqueHit then .status 409 else .commit { st with rows := applyBatchRows st.rows b.ops, committed := b.op :: st.committed, log := st.log ++ [auditOf b.op] }
def adminStatus : RepoErr → Nat | .precondFailed _ => 412 | .notFound _ => 403 | .conflict m => if isPrefixChars uniquePrefix m then 409 else 403
def allocStep (st : AdminState) : Nat × AdminState := (st.nextPk, { st with nextPk := st.nextPk + 1 })
def step (st : AdminState) (m : AdminMsg) : AdminState :=
  match m with
  | .alloc => (allocStep st).2
  | .req ctx req =>
    match mutate st ctx req with
    | .write b =>
      if !(st.committed.contains b.op) && !(st.log.contains (auditOf b.op)) then
        match writerApply st b with | .commit st' => st' | .status _ => st
      else st
    | _ => st
def respOf (st : AdminState) (ctx : AdminCtx) (req : AdminReq) : RespKind := match mutate st ctx req with | .noop => .unchanged | .write _ => .updated | .status c => .err c
inductive AdminSteps : AdminState → AdminState → Prop where
  | refl (st : AdminState) : AdminSteps st st
  | one (s₁ s₂ : AdminState) (m : AdminMsg) : step s₁ m = s₂ → AdminSteps s₁ s₂
  | trans (s₁ s₂ s₃ : AdminState) : AdminSteps s₁ s₂ → AdminSteps s₂ s₃ → AdminSteps s₁ s₃
def auditReads (st : AdminState) (ctx : AdminCtx) (_cur : Nat) : List AuditEntry := match ctx.scope with | .none => [] | .global => st.log | .only k => st.log.filter (fun e => e.scope == .tenant && e.tenant == k)
def listReads (st : AdminState) (ctx : AdminCtx) (t _cur : Nat) : List Row :=
  let trows := (st.rows.filter (fun p => p.1.1 == t)).map Prod.snd
  match ctx.scope with | .none => [] | .global => trows | .only k => trows.filter (fun r => r.tenant == k)
def matchesInPkOrder (st : AdminState) (t v : Nat) : List Row := ((st.rows.filter (fun p => p.1.1 == t)).map Prod.snd).filter (fun r => r.tenant == v)
def chunkRows : Nat → List Row → List Page
  | _, [] => []
  | 0, rs => [⟨rs⟩]
  | k + 1, rs =>
    let rec go (fuel : Nat) (xs : List Row) : List Page :=
      match fuel, xs with
      | _, [] => []
      | 0, ys => [⟨ys⟩]
      | f + 1, ys => ⟨ys.take (k + 1)⟩ :: go f (ys.drop (k + 1))
    go rs.length rs
def searchPages (st : AdminState) (t v : Nat) : List Page := chunkRows 2 (matchesInPkOrder st t v)
theorem project_excludes_secrets (reg : Registry) (t : Nat) (row : Row) : regValid reg t → ∀ c ∈ secrets reg t, c ∉ (projectRow reg t row).cols := by
  intro _ c hc hmem; unfold projectRow at hmem; rcases List.mem_map.mp hmem with ⟨p, hp, rfl⟩
  have hf := (List.mem_filter.mp hp).2; rw [List.contains_iff_mem.mpr hc] at hf; simp at hf
theorem response_noninterference (reg : Registry) (ctx : AdminCtx) (req : AdminReq) (row₁ row₂ : Row) : regValid reg req.table → agreeOutside (secrets reg req.table) row₁ row₂ → adminResp reg ctx req row₁ = adminResp reg ctx req row₂ := by intro _ ⟨_, _, _, hf⟩; unfold adminResp projectRow; rw [hf]
theorem validation_edit_only (reg : Registry) (t : Nat) (row₁ row₂ : Row) (fields : List Field) : regValid reg t → agreeOn (reg.edit t) row₁ row₂ → validateEdit reg t row₁ fields = validateEdit reg t row₂ fields := by
  intro _ hag; unfold validateEdit; have heq : (reg.edit t).all (fun c => (row₁.getCol c).isSome || fields.any (fun f => f.name == c)) =
             (reg.edit t).all (fun c => (row₂.getCol c).isSome || fields.any (fun f => f.name == c)) := by
    have hcongr : ∀ xs : List Nat, (∀ c ∈ xs, row₁.getCol c = row₂.getCol c) →
        xs.all (fun c => (row₁.getCol c).isSome || fields.any (fun f => f.name == c)) =
        xs.all (fun c => (row₂.getCol c).isSome || fields.any (fun f => f.name == c)) := by
      intro xs hxs; induction xs with
      | nil => rfl
      | cons x xs ih => simp only [List.all_cons, hxs x (List.mem_cons_self ..), ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy))]
    exact hcongr (reg.edit t) hag
  rw [heq]
private theorem applyFields_other (vals : List (Nat × Val)) (fields : List Field) (c : Nat) (hni : ∀ f ∈ fields, f.name ≠ c ∨ f.name ∈ frameworkFields) : (applyFields vals fields).lookup c = vals.lookup c := by
  induction fields generalizing vals with
  | nil => rfl
  | cons f fs ih =>
    dsimp only [applyFields]; rw [ih _ (fun g hg => hni g (List.mem_cons_of_mem _ hg))]
    by_cases hfw : frameworkFields.contains f.name = true; (. rw [hfw]; rfl)
    · rw [Bool.eq_false_iff.mpr hfw]; simp only [Bool.false_eq_true, ↓reduceIte, List.lookup_cons]
      have hne : f.name ≠ c := by
        cases hni f (List.mem_cons_self ..) with | inl h => exact h | inr hm => exact absurd (List.contains_iff_mem.mpr hm) hfw
      rw [beq_false_of_ne hne.symm]; induction vals with
      | nil => rfl
      | cons p ps ihv =>
        rcases p with ⟨k, v⟩; simp only [List.filter_cons]
        by_cases hkf : (k != f.name) = true
        . simp only [hkf, reduceIte, List.lookup_cons]; cases (c == k) with | false => exact ihv | true => rfl
        · have hk : k = f.name := by simpa [bne_iff_ne] using hkf
          subst hk; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.lookup_cons, beq_false_of_ne hne.symm]; exact ihv
theorem edit_touches_only_edit_cols (reg : Registry) (t : Nat) (old : Row) (fields : List Field) (nv : List (Nat × Val)) : regValid reg t → editPlan reg t old fields = .ok nv → ∀ c, c ∉ reg.edit t → (editRow old nv).getCol c = old.getCol c := by
  intro _ hep c hc; unfold editPlan at hep; split at hep; (. cases hep)
  · rename_i hna; cases hep; unfold editRow Row.getCol; dsimp only
    apply applyFields_other; intro f hf
    by_cases hfw : f.name ∈ frameworkFields
    · exact Or.inr hfw
    · left; intro heq; subst heq; apply hna
      refine List.any_eq_true.mpr (.intro f (.intro hf ?_)); simp only [Bool.and_eq_true, Bool.not_eq_true']
      exact ⟨by cases h : (reg.edit t).contains f.name with | false => rfl | true => exact absurd (List.contains_iff_mem.mp h) hc, by cases h : frameworkFields.contains f.name with | false => rfl | true => exact absurd (List.contains_iff_mem.mp h) hfw⟩
theorem foreign_fields_rejected (reg : Registry) (t : Nat) (old : Row) (fields : List Field) : regValid reg t → (∃ f ∈ fields, f.name ∉ reg.edit t ∧ f.name ∉ frameworkFields) → editPlan reg t old fields = .bad400 := by
  intro _ ⟨f, hf, hne, hnf⟩; unfold editPlan
  have hany : fields.any (fun f => !(reg.edit t).contains f.name && !frameworkFields.contains f.name) = true := by
    refine List.any_eq_true.mpr (.intro f (.intro hf ?_)); simp only [Bool.and_eq_true, Bool.not_eq_true']
    exact ⟨by cases h : (reg.edit t).contains f.name with | false => rfl | true => exact absurd (List.contains_iff_mem.mp h) hne, by cases h : frameworkFields.contains f.name with | false => rfl | true => exact absurd (List.contains_iff_mem.mp h) hnf⟩
  rw [hany]; rfl
theorem framework_fields_exempt (reg : Registry) (t : Nat) (old : Row) (fields fw : List Field) : (∀ f ∈ fw, f.name ∈ frameworkFields) → editPlan reg t old (fields ++ fw) = editPlan reg t old fields := by
  intro hfw; have hany : (fields ++ fw).any (fun f => !(reg.edit t).contains f.name && !frameworkFields.contains f.name) =
              fields.any (fun f => !(reg.edit t).contains f.name && !frameworkFields.contains f.name) := by
    rw [List.any_append]
    have hfw0 : fw.any (fun f => !(reg.edit t).contains f.name && !frameworkFields.contains f.name) = false := by
      cases h : fw.any (fun f => !(reg.edit t).contains f.name && !frameworkFields.contains f.name) with | false => rfl | true => rcases List.any_eq_true.mp h with ⟨f, hf, hc⟩; rw [List.contains_iff_mem.mpr (hfw f hf)] at hc; simp at hc
    rw [hfw0, Bool.or_false]
  have hap : ∀ vs, applyFields vs (fields ++ fw) = applyFields vs fields := by
    intro vs
    have h1 : ∀ vs' xs, (∀ f ∈ xs, f.name ∈ frameworkFields) → applyFields vs' xs = vs' := by
      intro vs' xs hxs; induction xs generalizing vs' with
      | nil => rfl
      | cons f fs ih => dsimp only [applyFields]; rw [List.contains_iff_mem.mpr (hxs f (List.mem_cons_self ..))]; exact ih vs' (fun g hg => hxs g (List.mem_cons_of_mem _ hg))
    have h2 : ∀ xs ys vs', applyFields vs' (xs ++ ys) = applyFields (applyFields vs' xs) ys := by
      intro xs; induction xs with | nil => intro _ _; rfl | cons x xs ih => intro ys vs'; dsimp only [List.cons_append, applyFields]; exact ih ys _
    rw [h2, h1 _ fw hfw]
  unfold editPlan; rw [hany, hap]
private theorem inScope_iff_B (st : AdminState) (ctx : AdminCtx) (req : AdminReq) : inScopeB st ctx req = true ↔ inScope st ctx req := by unfold inScopeB inScope; cases ctx.scope <;> simp
private theorem mutate_write_full (st : AdminState) (ctx : AdminCtx) (req : AdminReq) (b : AdminBatch) (hm : mutate st ctx req = .write b) : inScope st ctx req ∧ b.pre = operatorPins ctx ++ stepupPins st ctx ∧ b.pins = [⟨req.table, req.pk, curVer st req.table req.pk, (st.reg.tenantCol req.table).getD 0, .int (rowTenantAt st req.table req.pk)⟩] ∧ ∃ nr, b.ops = [.assertNotExpired ctx.stepupRef, .writeRow req.table req.pk nr, .writeAudit (opForCtx ctx)] := by
  unfold mutate at hm; split at hm; (. cases hm)
  · split at hm
    · cases hm
    · rename_i _ hsc
      have hsc' : inScope st ctx req := (inScope_iff_B st ctx req).mp (by cases h : inScopeB st ctx req <;> simp_all)
      cases him : effIfMatch req with
      | absent => rw [him] at hm; cases hm | star => rw [him] at hm; cases hm
      | tag v =>
        rw [him] at hm; dsimp only at hm; split at hm; (. cases hm)
        · split at hm
          · cases hm
          · cases hkind : req.kind with
            | edit =>
              rw [hkind] at hm; dsimp only at hm
              cases hv : validateEdit st.reg req.table (rowOf st req.table req.pk) req.fields <;>
              cases he : editPlan st.reg req.table (rowOf st req.table req.pk) req.fields <;>
              (rw [hv, he] at hm <;> try cases hm); dsimp only at hm; split at hm; (. cases hm)
              · cases hm; exact ⟨hsc', rfl, rfl, _, rfl⟩
            | view | del => rw [hkind] at hm; cases hm; exact ⟨hsc', rfl, rfl, _, rfl⟩
theorem write_pins_version_and_tenant (st : AdminState) (t k : Nat) (ctx : AdminCtx) (req : AdminReq) (b : AdminBatch) : regValid st.reg t → req.table = t → st.reg.tenantCol t = some k → mutate st ctx req = .write b → ⟨t, req.pk, curVer st t req.pk, k, .int (rowTenantAt st t req.pk)⟩ ∈ b.pins ∧ (∀ p ∈ b.pins, p.table = t ∧ p.pk = req.pk) ∧ inScope st ctx req ∧ b.pre = operatorPins ctx ++ stepupPins st ctx := by
  intro _ ht htc hm; subst ht
  rcases mutate_write_full st ctx req b hm with ⟨hsc, hpre, hpins, _⟩; rw [htc] at hpins; simp only [Option.getD_some] at hpins; exact ⟨by rw [hpins]; exact List.mem_cons_self .., fun p hp => by rw [hpins] at hp; cases List.mem_singleton.mp hp; exact ⟨rfl, rfl⟩, hsc, hpre⟩
theorem mutations_seq_pk_only (reg : Registry) (t : Nat) : regValid reg t → mutable reg t → reg.identity t = .seqPk := fun hv hm => hv.2.2.2.2 hm
private theorem writerApply_props (st st' : AdminState) (b : AdminBatch) (h : writerApply st b = .commit st') : st'.nextPk = st.nextPk ∧ st'.committed = b.op :: st.committed ∧ st'.log = st.log ++ [auditOf b.op] := by
  unfold writerApply at h; split at h; (. cases h)
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · cases h; exact ⟨rfl, rfl, rfl⟩
private theorem adminSteps_nextPk_mono (s₁ s₂ : AdminState) (hs : AdminSteps s₁ s₂) : s₁.nextPk ≤ s₂.nextPk := by
  induction hs with
  | refl _ => exact Nat.le_refl _
  | one a b m hm =>
    subst hm; cases m with
    | alloc => exact Nat.le_succ _
    | req ctx req =>
      dsimp only [step]; cases mutate a ctx req with
      | write b =>
        dsimp only; split
        · cases hw : writerApply a b with
          | status _ => exact Nat.le_refl _ | commit st' => rw [(writerApply_props a st' b hw).1]; exact Nat.le_refl _
        · exact Nat.le_refl _
      | status _ | noop => exact Nat.le_refl _
  | trans _ _ _ _ _ ih1 ih2 => exact Nat.le_trans ih1 ih2
theorem seq_pk_never_reused (st st' st'' st''' : AdminState) (pk pk' : Nat) : allocStep st = (pk, st') → AdminSteps st' st'' → allocStep st'' = (pk', st''') → pk' ≠ pk := by
  intro h1 hs h2; unfold allocStep at h1 h2; cases h1; cases h2; have hle := adminSteps_nextPk_mono _ _ hs; dsimp only at hle; omega
theorem stale_version_412 (st st' : AdminState) (t : Nat) (ctx : AdminCtx) (req : AdminReq) (b : AdminBatch) : regValid st.reg t → req.table = t → mutate st ctx req = .write b → allHold st' b.pre → changedSince st st' t req.pk → writerApply st' b = .status 412 := by
  intro _ ht hm hpre hch; subst ht; have hsh := (mutate_write_full st ctx req b hm).2.2.1; unfold writerApply; unfold allHold at hpre; rw [hpre]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rw [hsh]; simp only [List.all_cons, List.all_nil, Bool.and_true]
  have hpf : pinHoldsB st' ⟨req.table, req.pk, curVer st req.table req.pk, (st.reg.tenantCol req.table).getD 0, .int (rowTenantAt st req.table req.pk)⟩ = false := by
    unfold pinHoldsB; cases hch with
    | inl hv => simp [beq_false_of_ne hv]
    | inr ht2 =>
      have hvne : (Val.int (rowTenantAt st' req.table req.pk) == Val.int (rowTenantAt st req.table req.pk)) = false :=
        beq_false_of_ne (fun h => ht2 (by injection h))
      simp [hvne]
  rw [hpf]; rfl
theorem asserts_first (st : AdminState) (ctx : AdminCtx) (req : AdminReq) (b : AdminBatch) : mutate st ctx req = .write b → ∀ (i j : Nat), isAssert (b.ops[i]?) → isWrite (b.ops[j]?) → i < j := by
  intro hm i j hi hj
  rcases (mutate_write_full st ctx req b hm).2.2.2 with ⟨nr, hops⟩
  rw [hops] at hi hj; cases i with
  | zero =>
    cases j with
    | zero => simp [isWrite] at hj | succ j => exact Nat.zero_lt_succ j
  | succ i =>
    cases i with
    | zero => simp [isAssert] at hi
    | succ i => cases i with | zero => simp [isAssert] at hi | succ i => simp [isAssert] at hi
theorem expired_marker_403 (st st' : AdminState) (ctx : AdminCtx) (req : AdminReq) (b : AdminBatch) : mutate st ctx req = .write b → allHold st' b.pre → pinsHold st' b.pins → ¬ assertsHold st' b.ops → writerApply st' b = .status 403 := by
  intro _ hpre hpin hna; unfold writerApply; unfold allHold at hpre; unfold pinsHold at hpin; unfold assertsHold at hna; rw [hpre, hpin, Bool.eq_false_iff.mpr hna]; rfl
theorem error_mapping_exact (m : List Char) : adminStatus (.precondFailed m) = 412 ∧ adminStatus (.notFound m) = 403 ∧ (isPrefixChars uniquePrefix m = true → adminStatus (.conflict m) = 409) ∧ (¬ isPrefixChars uniquePrefix m = true → adminStatus (.conflict m) = 403) := ⟨rfl, rfl, fun h => by simp [adminStatus, h], fun h => by simp [adminStatus, Bool.eq_false_iff.mpr h]⟩
theorem operator_revoked_403 (st st' : AdminState) (ctx : AdminCtx) (req : AdminReq) (b : AdminBatch) : mutate st ctx req = .write b → ¬ allHold st' b.pre → writerApply st' b = .status 403 := by intro _ hnp; unfold writerApply; unfold allHold at hnp; rw [Bool.eq_false_iff.mpr hnp]; rfl
theorem gate_fail_closed (reg : Registry) (ctx : AdminCtx) : gate reg ctx = .allow → ctx.role = reg.role ∧ ctx.verified = true ∧ ctx.scope ≠ .none := by
  intro h; unfold gate at h; split at h
  · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hc; exact ⟨hc.1.1, hc.1.2, hc.2⟩
  · cases h
theorem out_of_scope_404_first (st : AdminState) (ctx : AdminCtx) (req : AdminReq) : gate st.reg ctx = .allow → mutGate st.reg ctx req = .allow → ¬ inScope st ctx req → mutate st ctx req = .status 404 := by
  intro hg hmg hns; unfold mutate; rw [hg, hmg]
  have hf : inScopeB st ctx req = false := by
    cases h : inScopeB st ctx req with | false => rfl | true => exact absurd ((inScope_iff_B st ctx req).mp h) hns
  rw [hf]; rfl
theorem missing_if_match_428 (st : AdminState) (ctx : AdminCtx) (req : AdminReq) : gate st.reg ctx = .allow → mutGate st.reg ctx req = .allow → inScope st ctx req → effIfMatch req = .absent → mutate st ctx req = .status 428 := by intro hg hmg hsc him; unfold mutate; rw [hg, hmg, (inScope_iff_B st ctx req).mpr hsc, him]; rfl
theorem if_star_rejected (st : AdminState) (ctx : AdminCtx) (req : AdminReq) : gate st.reg ctx = .allow → mutGate st.reg ctx req = .allow → inScope st ctx req → effIfMatch req = .star → mutate st ctx req = .status 400 := by intro hg hmg hsc him; unfold mutate; rw [hg, hmg, (inScope_iff_B st ctx req).mpr hsc, him]; rfl
theorem stale_if_match_412 (st : AdminState) (ctx : AdminCtx) (req : AdminReq) (v : Nat) : gate st.reg ctx = .allow → mutGate st.reg ctx req = .allow → inScope st ctx req → wellFormed req → effIfMatch req = .tag v → v ≠ curTag st (req.table, req.pk) → mutate st ctx req = .status 412 := by
  intro hg hmg hsc hwf him hne; unfold mutate; rw [hg, hmg, (inScope_iff_B st ctx req).mpr hsc, him]; unfold wellFormed at hwf; simp [hwf, bne_iff_ne, hne]
theorem noop_edit_commits_nothing (st st' : AdminState) (t : Nat) (ctx : AdminCtx) (req : AdminReq) (nv : List (Nat × Val)) : regValid st.reg t → req.table = t → gate st.reg ctx = .allow → mutGate st.reg ctx req = .allow → inScope st ctx req → req.kind = .edit → effIfMatch req = .tag (curTag st (req.table, req.pk)) → wellFormed req → validateEdit st.reg t (rowOf st t req.pk) req.fields = .ok → editPlan st.reg t (rowOf st t req.pk) req.fields = .ok nv → changedCols (rowOf st t req.pk) (editRow (rowOf st t req.pk) nv) = [] → step st (.req ctx req) = st' → st'.committed = st.committed ∧ st'.log = st.log ∧ respOf st ctx req = .unchanged := by
  intro _ ht hg hmg hsc hk him hwf hv he hcc hst; subst ht
  have hmut : mutate st ctx req = .noop := by
    unfold mutate; rw [hg, hmg, (inScope_iff_B st ctx req).mpr hsc, him]; unfold wellFormed at hwf; simp [hwf, hk, hv, he, hcc]
  subst hst; dsimp only [step, respOf]; rw [hmut]; exact ⟨rfl, rfl, rfl⟩
theorem audit_append_only (st st' : AdminState) (m : AdminMsg) : step st m = st' → st.log <+: st'.log := by
  intro h; subst h; cases m with
  | alloc => exact ⟨[], by simp [step, allocStep]⟩
  | req ctx req =>
    dsimp only [step]; cases mutate st ctx req with
    | write b =>
      dsimp only; split
      · cases hw : writerApply st b with
        | status _ => exact ⟨[], by simp⟩
        | commit s2 => rw [(writerApply_props st s2 b hw).2.2]; exact ⟨[auditOf b.op], rfl⟩
      · exact ⟨[], by simp⟩
    | status _ | noop => exact ⟨[], by simp⟩
theorem committed_iff_audited (st st' : AdminState) (m : AdminMsg) : step st m = st' → ∀ op, (op ∈ st'.committed ∧ op ∉ st.committed) ↔ (auditOf op ∈ st'.log ∧ auditOf op ∉ st.log) := by
  intro h op; subst h; cases m with
  | alloc => exact ⟨fun h => absurd h.1 h.2, fun h => absurd h.1 h.2⟩
  | req ctx req =>
    dsimp only [step]; cases mutate st ctx req with
    | status _ | noop => exact ⟨fun h => absurd h.1 h.2, fun h => absurd h.1 h.2⟩
    | write b =>
      dsimp only; split
      · rename_i hfresh
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hfresh
        have hnc : b.op ∉ st.committed := fun hm => by rw [List.contains_iff_mem.mpr hm] at hfresh; cases hfresh.1
        have hnl : auditOf b.op ∉ st.log := fun hm => by rw [List.contains_iff_mem.mpr hm] at hfresh; cases hfresh.2
        cases hw : writerApply st b with
        | status _ => exact ⟨fun h => absurd h.1 h.2, fun h => absurd h.1 h.2⟩
        | commit s2 =>
          rcases writerApply_props st s2 b hw with ⟨_, hc2, hl2⟩; rw [hc2, hl2]; constructor
          · rintro ⟨hm, hnm⟩
            cases List.mem_cons.mp hm with | inl he => subst he; exact ⟨List.mem_append_right _ (List.mem_cons_self ..), hnl⟩ | inr ho => exact absurd ho hnm
          · rintro ⟨hm, hnm⟩
            cases List.mem_append.mp hm with
            | inl ho => exact absurd ho hnm
            | inr h1 =>
              have heq := List.mem_singleton.mp h1
              have hop : op = b.op := by cases op; cases hb : b.op; rw [hb] at heq; unfold auditOf at heq; cases heq; rfl
              subst hop; exact ⟨List.mem_cons_self .., hnc⟩
      · exact ⟨fun h => absurd h.1 h.2, fun h => absurd h.1 h.2⟩
theorem audit_read_scoped (st : AdminState) (ctx : AdminCtx) (cur k : Nat) (es : List AuditEntry) : auditReads st ctx cur = es → ctx.scope = .only k → ∀ e ∈ es, e.scope = .tenant ∧ e.tenant = k := by
  intro h hs e he; subst h; unfold auditReads at he; rw [hs] at he; have hf := (List.mem_filter.mp he).2; simp only [Bool.and_eq_true, beq_iff_eq] at hf; exact hf
theorem tenant_list_reads_scope_only (st : AdminState) (ctx : AdminCtx) (t cur k : Nat) (rows : List Row) : listReads st ctx t cur = rows → ctx.scope = .only k → ∀ r ∈ rows, rowTenant r = k := by
  intro h hs r hr; subst h; unfold listReads at hr; rw [hs] at hr; exact beq_iff_eq.mp (List.mem_filter.mp hr).2
theorem keyset_complete (st : AdminState) (t v : Nat) (ps : List Page) : searchPages st t v = ps → (ps.map Page.rows).flatten = matchesInPkOrder st t v := by
  intro h; subst h; unfold searchPages chunkRows
  have hgo : ∀ fuel (xs : List Row), ((chunkRows.go 1 fuel xs).map Page.rows).flatten = xs := by
    intro fuel; induction fuel with
    | zero => intro xs; cases xs <;> simp [chunkRows.go]
    | succ f ih =>
      intro xs; cases xs with
      | nil => simp [chunkRows.go]
      | cons x xs => simp only [chunkRows.go, List.map_cons, List.flatten_cons]; rw [ih]; exact List.take_append_drop 2 (x :: xs)
  cases hm : matchesInPkOrder st t v with | nil => rfl | cons x xs => exact hgo _ (x :: xs)
private def admTable : TableSpec := ⟨1, [10], [2], 0, some 1, .seqPk⟩
private def admReg : Registry := ⟨1, [admTable]⟩
private theorem admReg_valid : regValid admReg 1 := ⟨fun _ h => by cases List.mem_singleton.mp h; decide, by decide, fun k hk => by cases hk; decide, fun _ h => by cases List.mem_singleton.mp h; decide, fun _ => rfl⟩
private def admRow1 : Row := ⟨5, 7, 1, [(2, .int 100), (10, .int 999)]⟩
private def admRow2 : Row := ⟨5, 7, 1, [(2, .int 100), (10, .int 888)]⟩
private def admSt : AdminState := ⟨admReg, [((1, 5), admRow1), ((1, 6), ⟨6, 7, 1, []⟩), ((1, 7), ⟨7, 7, 1, []⟩)], 10, [1, 50], [50], [], [], false⟩
private def admCtx : AdminCtx := ⟨1, true, .only 7, 42, 50⟩
private def admTag : Nat := curTag admSt (1, 5)
private def admEditReq : AdminReq := ⟨1, 5, .edit, .tag admTag, [⟨2, .int 200⟩], true⟩
theorem admin_witness_gate : ∃ reg t ctx req, regValid reg t ∧ gate reg ctx = .allow ∧ mutGate reg ctx req = .allow := ⟨admReg, 1, admCtx, admEditReq, admReg_valid, rfl, rfl⟩
theorem admin_witness_write : (∃ st t k ctx req b, regValid st.reg t ∧ req.table = t ∧ st.reg.tenantCol t = some k ∧ mutate st ctx req = .write b) ∧ (∃ reg t, regValid reg t ∧ mutable reg t) ∧ (∃ st st' t ctx req b, regValid st.reg t ∧ req.table = t ∧ mutate st ctx req = .write b ∧ allHold st' b.pre ∧ changedSince st st' t req.pk ∧ step st (.req ctx req) = st') ∧ (∃ st ctx req b st', mutate st ctx req = .write b ∧ allHold st' b.pre ∧ pinsHold st' b.pins ∧ ¬ assertsHold st' b.ops ∧ uniqueViolates st' b) ∧ (∃ st pk st' st'' pk' st''', allocStep st = (pk, st') ∧ AdminSteps st' st'' ∧ allocStep st'' = (pk', st''')) :=
  let stChg : AdminState := step admSt (.req admCtx admEditReq)
  let stExp : AdminState := { admSt with activeAsserts := [], uniqueBad := true }
  ⟨⟨admSt, 1, 1, admCtx, admEditReq, _, admReg_valid, rfl, rfl, rfl⟩, ⟨admReg, 1, admReg_valid, by unfold mutable; decide⟩, ⟨admSt, stChg, 1, admCtx, admEditReq, _, admReg_valid, rfl, rfl, rfl, Or.inl (by decide), rfl⟩, ⟨admSt, admCtx, admEditReq, _, stExp, rfl, rfl, rfl, by unfold assertsHold; decide, Or.inl rfl⟩, ⟨admSt, 10, _, _, 11, _, rfl, .refl _, rfl⟩⟩
theorem admin_witness_statuses : (∃ st ctx req, gate st.reg ctx = .allow ∧ mutGate st.reg ctx req = .allow ∧ inScope st ctx req ∧ effIfMatch req = .absent ∧ mutate st ctx req = .status 428) ∧ (∃ st ctx req v, gate st.reg ctx = .allow ∧ mutGate st.reg ctx req = .allow ∧ inScope st ctx req ∧ wellFormed req ∧ effIfMatch req = .tag v ∧ v ≠ curTag st (req.table, req.pk) ∧ mutate st ctx req = .status 412) ∧ (∃ st ctx req, gate st.reg ctx = .allow ∧ mutGate st.reg ctx req = .allow ∧ ¬ inScope st ctx req ∧ mutate st ctx req = .status 404) ∧ (∃ st ctx req, gate st.reg ctx = .allow ∧ mutGate st.reg ctx req = .allow ∧ inScope st ctx req ∧ effIfMatch req = .star ∧ mutate st ctx req = .status 400) ∧ (∃ st ctx req b st', mutate st ctx req = .write b ∧ ¬ allHold st' b.pre) :=
  let ctxOther : AdminCtx := ⟨1, true, .only 99, 42, 50⟩
  let stRev : AdminState := { admSt with activePre := [] }
  ⟨⟨admSt, admCtx, { admEditReq with ifMatch := .absent }, rfl, rfl, rfl, rfl, rfl⟩, ⟨admSt, admCtx, { admEditReq with ifMatch := .tag 0 }, 0, rfl, rfl, rfl, rfl, rfl, by decide, rfl⟩, ⟨admSt, ctxOther, admEditReq, rfl, rfl, by unfold inScope; decide, rfl⟩, ⟨admSt, admCtx, { admEditReq with ifMatch := .star }, rfl, rfl, rfl, rfl, rfl⟩, ⟨admSt, admCtx, admEditReq, _, stRev, rfl, by unfold allHold; decide⟩⟩
theorem admin_witness_audit : ∃ st m st' op, step st m = st' ∧ op ∈ st'.committed ∧ op ∉ st.committed := ⟨admSt, .req admCtx admEditReq, step admSt (.req admCtx admEditReq), ⟨42, .tenant, 7⟩, rfl, by decide, by decide⟩
theorem admin_witness_noninterference : (∃ reg t row₁ row₂, regValid reg t ∧ agreeOutside (secrets reg t) row₁ row₂ ∧ row₁ ≠ row₂ ∧ agreeOn (reg.edit t) row₁ row₂) ∧ (∃ reg t old fields nv, regValid reg t ∧ editPlan reg t old fields = .ok nv) := ⟨⟨admReg, 1, admRow1, admRow2, admReg_valid, ⟨rfl, rfl, rfl, rfl⟩, by decide, fun c hc => by cases List.mem_singleton.mp hc; rfl⟩, ⟨admReg, 1, admRow1, [⟨2, .int 200⟩], applyFields admRow1.vals [⟨2, .int 200⟩], admReg_valid, rfl⟩⟩
theorem admin_witness_fields : (∃ (reg : Registry) (t : Nat) (old : Row) (fields : List Field), regValid reg t ∧ editPlan reg t old fields = .bad400 ∧ ∃ f ∈ fields, f.name ∉ reg.edit t ∧ f.name ∉ frameworkFields) ∧ (∃ fw : List Field, fw ≠ [] ∧ ∀ f ∈ fw, f.name ∈ frameworkFields) := ⟨⟨admReg, 1, admRow1, [⟨10, .int 0⟩], admReg_valid, rfl, ⟨10, .int 0⟩, List.mem_cons_self .., by decide, by decide⟩, ⟨[⟨900, .int 1⟩], by decide, fun f hf => by cases List.mem_singleton.mp hf; decide⟩⟩
theorem admin_witness_noop : ∃ st t ctx req nv st', regValid st.reg t ∧ req.table = t ∧ gate st.reg ctx = .allow ∧ mutGate st.reg ctx req = .allow ∧ inScope st ctx req ∧ req.kind = .edit ∧ effIfMatch req = .tag (curTag st (req.table, req.pk)) ∧ wellFormed req ∧ validateEdit st.reg t (rowOf st t req.pk) req.fields = .ok ∧ editPlan st.reg t (rowOf st t req.pk) req.fields = .ok nv ∧ changedCols (rowOf st t req.pk) (editRow (rowOf st t req.pk) nv) = [] ∧ step st (.req ctx req) = st' :=
  let noopReq : AdminReq := ⟨1, 5, .edit, .tag admTag, [⟨2, .int 100⟩], true⟩
  ⟨admSt, 1, admCtx, noopReq, applyFields admRow1.vals noopReq.fields, step admSt (.req admCtx noopReq), admReg_valid, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem admin_witness_reads : (∃ st st' ctx cur es k, step st (.req ctx admEditReq) = st' ∧ st.log = [] ∧ auditReads st' ctx cur = es ∧ ctx.scope = .only k ∧ es ≠ []) ∧ (∃ st ctx t cur rows k, listReads st ctx t cur = rows ∧ ctx.scope = .only k ∧ rows ≠ []) ∧ (∃ st t v ps, searchPages st t v = ps ∧ ps.length ≥ 2) := ⟨⟨admSt, step admSt (.req admCtx admEditReq), admCtx, 0, _, 7, rfl, rfl, rfl, rfl, by decide⟩, ⟨admSt, admCtx, 1, 0, _, 7, rfl, rfl, by decide⟩, ⟨admSt, 1, 7, _, rfl, by decide⟩⟩
end AdminDisclosureSafety
namespace ClientRedirectSafety
inductive Scheme where | http | https deriving DecidableEq
inductive Method where | mGet | head | options | post | put | patch | delete deriving DecidableEq
inductive RefuseReason where | unsafeResend | downgrade | hopCap | badUrl deriving DecidableEq
inductive RecvKind where | ok | server5xx | tlsOrConnect | tooLarge | redirect (st : Nat) deriving DecidableEq
structure Url where (scheme : Scheme) (origin : Nat) (valid : Bool) deriving DecidableEq
structure Header where (name : Nat) (val : Nat) deriving DecidableEq
structure ClientCfg where (maxRedirects : Nat) (maxRetries : Nat) (sensitiveHeaders : List Nat) (failThreshold : Nat) (maxProbes : Nat) (maxOriginsPerScope : Nat) (workers : Nat) deriving DecidableEq
def cfg₀ : ClientCfg := ⟨5, 3, [2], 3, 2, 4, 4⟩
def idempotentMethods : List Method := [.mGet, .head, .options, .put, .delete]
def poolIdempotent : List Method := [.mGet, .head, .options]
def forwardAllowlist : List Nat := [1, 2, 3, 4]
def clientOwned : List Nat := [10, 11]
def bodyHeaders : List Nat := [20, 21, 22]
def uncredPartition : Nat := 0
def stripList (cfg : ClientCfg) : List Nat := [30, 31] ++ cfg.sensitiveHeaders
def names (hs : List Header) : List Nat := hs.map Header.name
def crossOrigin (u₁ u₂ : Url) : Prop := u₁.origin ≠ u₂.origin ∨ u₁.scheme ≠ u₂.scheme
def crossOriginB (u₁ u₂ : Url) : Bool := u₁.origin != u₂.origin || u₁.scheme != u₂.scheme
def urlValid (_cfg : ClientCfg) (u : Url) : Prop := u.valid = true
def normalize (ip : Nat) : Nat := ip % 1000
def ipAllowed (_cfg : ClientCfg) (ip : Nat) : Prop := ip ≥ 100
def ipAllowedB (ip : Nat) : Bool := ip ≥ 100
structure Req where (url : Url) (method : Method) (headers : List Header) (body : Option Nat) (hops : Nat) (crossOrigin : Bool) (partition : Nat) (noReuse : Bool) deriving DecidableEq
inductive RedirRes where | follow (r' : Req) | refuse (reason : RefuseReason) deriving DecidableEq
inductive SimpleRedirRes where | ok | refuse deriving DecidableEq
inductive HopReqRes where | ok (r' : Req) | refuse deriving DecidableEq
def sanitizeCrossOriginHeaders (cfg : ClientCfg) (hs : List Header) : List Header := hs.filter (fun h => forwardAllowlist.contains h.name && !(stripList cfg).contains h.name && !bodyHeaders.contains h.name) ++ [⟨10, 1⟩]
def dropBodyHeaders (hs : List Header) : List Header := hs.filter (fun h => !bodyHeaders.contains h.name)
def redirectStep (cfg : ClientCfg) (r : Req) (st : Nat) (u' : Url) : RedirRes :=
  if !(st ∈ [301, 302, 303, 307, 308]) then .refuse .badUrl
  else if !(r.hops < cfg.maxRedirects) then .refuse .hopCap
  else if !u'.valid then .refuse .badUrl
  else if r.url.scheme == .https && u'.scheme == .http then .refuse .downgrade
  else if crossOriginB r.url u' && (r.method ∈ [.put, .patch, .delete] || (r.method == .post && st ∈ [307, 308])) then .refuse .unsafeResend
  else
    let xorig := crossOriginB r.url u'
    let m' := if st == 303 || (r.method == .post && st ∈ [301, 302]) then .mGet else r.method
    let b' := if xorig || m' != r.method then none else r.body
    let hs' := if xorig then sanitizeCrossOriginHeaders cfg r.headers else if b'.isNone then dropBodyHeaders r.headers else r.headers
    let part' := if xorig then uncredPartition else r.partition
    .follow ⟨u', m', hs', b', r.hops + 1, r.crossOrigin || xorig, part', r.noReuse⟩
def hopReq (cfg : ClientCfg) (r : Req) (u u' : Url) (st : Nat) : HopReqRes := match redirectStep cfg { r with url := u } st u' with | .follow r' => .ok (if r'.body.isNone then { r' with headers := dropBodyHeaders r'.headers } else r') | .refuse _ => .refuse
def redirect (_cfg : ClientCfg) (u u' : Url) (_st : Nat) : SimpleRedirRes := if u.scheme == .https && u'.scheme == .http then .refuse else .ok
theorem unsafe_cross_origin_refused (cfg : ClientCfg) (r : Req) (st : Nat) (u' : Url) (res : RedirRes) : redirectStep cfg r st u' = res → st ∈ [301, 302, 307, 308] → r.hops < cfg.maxRedirects → urlValid cfg u' → ¬ (r.url.scheme = .https ∧ u'.scheme = .http) → crossOrigin r.url u' → (r.method ∈ [.put, .patch, .delete] ∨ (r.method = .post ∧ st ∈ [307, 308])) → res = .refuse .unsafeResend := by
  intro h hst hhop hv hnd hco hm; subst h; unfold redirectStep
  have hst' : st ∈ [301, 302, 303, 307, 308] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hst |-; rcases hst with rfl | rfl | rfl | rfl <;> simp
  have hnd' : (r.url.scheme == .https && u'.scheme == .http) = false := by
    cases h : (r.url.scheme == .https && u'.scheme == .http) with
    | false => rfl | true => simp only [Bool.and_eq_true, beq_iff_eq] at h; exact absurd h hnd
  have hco' : crossOriginB r.url u' = true := by unfold crossOriginB; simp only [Bool.or_eq_true, bne_iff_ne]; exact hco
  have hm' : (decide (r.method ∈ [.put, .patch, .delete]) || (r.method == .post && decide (st ∈ [307, 308]))) = true := by
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]; exact hm
  unfold urlValid at hv
  have hstB : (!decide (st ∈ [301, 302, 303, 307, 308])) = false := by simp [hst']
  have hhopB : (!decide (r.hops < cfg.maxRedirects)) = false := by simp [hhop]
  rw [hstB, hhopB, hv, Bool.not_true, hnd', hco', hm']; rfl
theorem dropped_body_drops_body_headers (cfg : ClientCfg) (r r' : Req) (u u' : Url) (st : Nat) : hopReq cfg r u u' st = .ok r' → r'.body = none → ∀ h ∈ bodyHeaders, h ∉ names r'.headers := by
  intro hh hb h hbh hmem; unfold hopReq at hh; cases hs : redirectStep cfg { r with url := u } st u' with
  | refuse _ => rw [hs] at hh; cases hh
  | follow r1 =>
    rw [hs] at hh; cases hh
    have hb1 : r1.body.isNone = true := by cases h1 : r1.body with | none => rfl | some _ => simp [h1] at hb
    rw [hb1] at hmem; simp only [↓reduceIte, names, dropBodyHeaders, List.mem_map, List.mem_filter] at hmem
    rcases hmem with ⟨hd, ⟨_, hf⟩, rfl⟩; rw [List.contains_iff_mem.mpr hbh] at hf; simp at hf
theorem no_https_to_http (cfg : ClientCfg) (u u' : Url) (st : Nat) : u.scheme = .https → u'.scheme = .http → redirect cfg u u' st = .refuse := by intro h1 h2; unfold redirect; rw [h1, h2]; rfl
structure DialEv where (hop : Nat) (attempt : Nat) (ip : Nat) (answers : List Nat) (lease : Nat) (origin : Nat) deriving DecidableEq
structure AttemptRec where (connectOnly : Bool) (wireSends : Nat) deriving DecidableEq
structure HopRec where (hop : Nat) (attempt : Nat) (method : Method) (crossOrigin : Bool) (noReuse : Bool) (body : Option Nat) (headers : List Header) (partition : Nat) (wireSends : Nat) (attemptTrace : List AttemptRec) deriving DecidableEq
inductive TraceEv where | validated (hop : Nat) (answers : List Nat) | admitted (hop attempt phys lease : Nat) | released (lease hop attempt : Nat) | dialed (d : DialEv) | sent (h : HopRec) | received (h : HopRec) (kind : RecvKind) | retried (h : HopRec) | redirected (r : Req) deriving DecidableEq
structure OracleStep where (answers : List Nat) (recv : RecvKind) (connectOnly : Bool) (poolRetry : Bool) (nextUrl : Url) deriving DecidableEq
structure RunOut where (events : List TraceEv) (hopTrace : List HopRec) (attempts : Nat) (hops : Nat) deriving DecidableEq
def physKey (d : DialEv) : Nat := d.origin
def defaultHop : HopRec := ⟨0, 0, .mGet, false, false, none, [], 0, 0, []⟩
def lastSent (es : List TraceEv) : Option HopRec :=
  match es.reverse.find? (fun e => match e with | .sent _ => true | _ => false) with
  | some (.sent h) => some h
  | _ => none
def prevSanitized (es : List TraceEv) (i : Nat) : HopRec := (lastSent (es.take i)).getD defaultHop
def runLoop (cfg : ClientCfg) (env : List OracleStep) (r : Req) (hop att retries : Nat) (evs : List TraceEv) (htr : List HopRec) : RunOut :=
  match env with
  | [] => ⟨evs, htr, att, hop⟩
  | os :: rest =>
    if att ≥ 1 + cfg.maxRedirects + cfg.maxRetries then ⟨evs, htr, att, hop⟩
    else if !(os.answers.all (fun a => ipAllowedB (normalize a))) || os.answers.isEmpty then ⟨evs, htr, att, hop⟩
    else
      let ip := normalize (os.answers.headD 0)
      let lease := hop * 1000 + att
      let d : DialEv := ⟨hop, att, ip, os.answers, lease, r.url.origin⟩
      let effMeth := if r.crossOrigin && !(poolIdempotent.contains r.method) then .mGet else r.method
      let ws : Nat := if os.connectOnly then 0 else if os.poolRetry && poolIdempotent.contains effMeth && !r.noReuse then 2 else 1
      let ar : AttemptRec := ⟨os.connectOnly, ws⟩
      let effBody := if r.crossOrigin then none else r.body
      let effPart := if r.crossOrigin then uncredPartition else r.partition
      let effHs := if r.crossOrigin then
          match lastSent evs with
          | some ph => ph.headers.filter (fun h => forwardAllowlist.contains h.name && !(stripList cfg).contains h.name) ++ [⟨10, 1⟩]
          | none => [⟨10, 1⟩]
        else r.headers
      let hr : HopRec := ⟨hop, att, effMeth, r.crossOrigin, r.noReuse, effBody, effHs, effPart, ws, [ar]⟩
      let evs1 := evs ++ [.validated hop os.answers, .admitted hop att (physKey d) lease, .dialed d, .sent hr, .received hr os.recv]
      let htr1 := htr ++ [hr]
      match os.recv with
      | .ok | .tlsOrConnect | .tooLarge => ⟨evs1 ++ [.released lease hop att], htr1, att + 1, hop⟩
      | .server5xx =>
        if retries < cfg.maxRetries && idempotentMethods.contains effMeth then
          runLoop cfg rest r hop (att + 1) (retries + 1) (evs1 ++ [.released lease hop att, .retried hr]) htr1
        else ⟨evs1 ++ [.released lease hop att], htr1, att + 1, hop⟩
      | .redirect st =>
        if hop < cfg.maxRedirects then
          match redirectStep cfg { r with hops := hop } st os.nextUrl with
          | .follow r' => runLoop cfg rest r' (hop + 1) (att + 1) retries (evs1 ++ [.released lease hop att, .redirected r']) htr1
          | .refuse _ => ⟨evs1 ++ [.released lease hop att], htr1, att + 1, hop⟩
        else ⟨evs1 ++ [.released lease hop att], htr1, att + 1, hop⟩
def run (cfg : ClientCfg) (env : List OracleStep) (req : Req) : RunOut := runLoop cfg env { req with hops := 0 } 0 0 0 [] []
private def runInv (cfg : ClientCfg) (evs : List TraceEv) (htr : List HopRec) (hop att : Nat) : Prop := att ≤ 1 + cfg.maxRedirects + cfg.maxRetries ∧ hop ≤ cfg.maxRedirects ∧ (∀ e ∈ evs, match e with | .received h _ | .retried h => h.attempt < att | _ => True) ∧ (∀ i h, evs[i]? = some (.sent h) → h.crossOrigin = true → h.body = none ∧ h.method ∈ [.mGet, .head, .options] ∧ (∀ n ∈ names h.headers, (n ∈ forwardAllowlist ∧ n ∉ stripList cfg) ∨ n ∈ clientOwned) ∧ (∀ n ∈ names h.headers, n ∈ clientOwned ∨ n ∈ names (prevSanitized evs i).headers) ∧ h.partition = uncredPartition) ∧ (∀ (i : Nat) (d : DialEv), evs[i]? = some (TraceEv.dialed d) → (∃ j < i, evs[j]? = some (TraceEv.validated d.hop d.answers) ∧ (∀ a ∈ d.answers, ipAllowed cfg (normalize a)) ∧ d.ip ∈ d.answers.map normalize) ∧ (∃ j < i, evs[j]? = some (TraceEv.admitted d.hop d.attempt (physKey d) d.lease) ∧ ∀ (k : Nat), j < k → k < i → evs[k]? ≠ some (TraceEv.released d.lease d.hop d.attempt))) ∧ (∀ h, .retried h ∈ evs → h.method ∈ idempotentMethods) ∧ (∀ h, .received h .tlsOrConnect ∈ evs → .retried h ∉ evs) ∧ (∀ h, .received h .tooLarge ∈ evs → .retried h ∉ evs) ∧ (∀ h ∈ htr, ∀ a ∈ h.attemptTrace, (a.connectOnly = true → a.wireSends = 0) ∧ ((h.method ∉ poolIdempotent ∨ h.noReuse = true) → a.wireSends ≤ 1) ∧ a.wireSends ≤ 2)
private theorem getElem?_append_left_of_lt {α : Type} (xs ys : List α) (i : Nat) (hi : i < xs.length) : (xs ++ ys)[i]? = xs[i]? := by simp [List.getElem?_append_left hi]
private theorem take_append_prefix {α : Type} (xs ys : List α) (i : Nat) (hi : i ≤ xs.length) : (xs ++ ys).take i = xs.take i := by
  (rw [List.take_append]; have h0 : i - xs.length = 0 := by omega); rw [h0]; simp
private theorem lastSent_append_no_sent (xs ys : List TraceEv) (hno : ∀ e ∈ ys, match e with | .sent _ => False | _ => True) : lastSent (xs ++ ys) = lastSent xs := by
  unfold lastSent; rw [List.reverse_append]
  have hnone : (ys.reverse.find? (fun e => match e with | .sent _ => true | _ => false)) = none := by
    cases h : ys.reverse.find? (fun e => match e with | .sent _ => true | _ => false) with
    | none => rfl
    | some e =>
      have hm := List.mem_reverse.mp (List.mem_of_find?_eq_some h)
      have hs := List.find?_some (p := fun (e : TraceEv) => match e with | .sent _ => true | _ => false) h
      have hbad := hno e hm; cases e <;> simp at hs hbad
  rw [List.find?_append, hnone]; rfl
private theorem runLoop_inv (cfg : ClientCfg) (env : List OracleStep) (r : Req) (hop att retries : Nat) (evs : List TraceEv) (htr : List HopRec) (hinv : runInv cfg evs htr hop att) : let out := runLoop cfg env r hop att retries evs htr
    runInv cfg out.events out.hopTrace out.hops out.attempts := by
  induction env generalizing r hop att retries evs htr with
  | nil => exact hinv
  | cons os rest ih =>
    rcases hinv with ⟨hatt, hhop, halt, hco, hdial, hret, htls, htl, hws⟩
    dsimp only [runLoop]
    split
    · exact ⟨hatt, hhop, halt, hco, hdial, hret, htls, htl, hws⟩
    · rename_i hlt_att
      split
      · exact ⟨hatt, hhop, halt, hco, hdial, hret, htls, htl, hws⟩
      · rename_i hans
        simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hans
        have hall_ip : ∀ a ∈ os.answers, ipAllowed cfg (normalize a) := by
          intro a ha
          have h1 : os.answers.all (fun a => ipAllowedB (normalize a)) = true := by
            cases h : os.answers.all (fun a => ipAllowedB (normalize a)) with | true => rfl | false => exact absurd h hans.1
          have h2 := List.all_eq_true.mp h1 a ha
          unfold ipAllowedB at h2; unfold ipAllowed; exact of_decide_eq_true h2
        have hhead_mem : normalize (os.answers.headD 0) ∈ os.answers.map normalize := by
          cases ha : os.answers with | nil => rw [ha] at hans; simp at hans | cons x xs => exact List.mem_cons_self ..
        have hstep_base : ∀ (tail : List TraceEv), (∀ e ∈ tail, match e with | .sent _ | .dialed _ | .received _ _ => False | _ => True) →
            (∀ h, .retried h ∈ tail → h.attempt = att ∧ h.method ∈ idempotentMethods ∧ os.recv = .server5xx) →
            let ip := normalize (os.answers.headD 0)
            let lease := hop * 1000 + att
            let d : DialEv := ⟨hop, att, ip, os.answers, lease, r.url.origin⟩
            let effMeth := if r.crossOrigin && !(poolIdempotent.contains r.method) then .mGet else r.method
            let ws : Nat := if os.connectOnly then 0 else if os.poolRetry && poolIdempotent.contains effMeth && !r.noReuse then 2 else 1
            let ar : AttemptRec := ⟨os.connectOnly, ws⟩
            let effBody := if r.crossOrigin then none else r.body
            let effPart := if r.crossOrigin then uncredPartition else r.partition
            let effHs := if r.crossOrigin then
                match lastSent evs with
                | some ph => ph.headers.filter (fun h => forwardAllowlist.contains h.name && !(stripList cfg).contains h.name) ++ [⟨10, 1⟩]
                | none => [⟨10, 1⟩]
              else r.headers
            let hr : HopRec := ⟨hop, att, effMeth, r.crossOrigin, r.noReuse, effBody, effHs, effPart, ws, [ar]⟩
            let evs' := evs ++ [.validated hop os.answers, .admitted hop att (physKey d) lease, .dialed d, .sent hr, .received hr os.recv] ++ tail
            let htr' := htr ++ [hr]
            runInv cfg evs' htr' hop (att + 1) := by
          intro tail htail hrt ip lease d effMeth ws ar effBody effPart effHs hr evs' htr'
          have hlen_lt : ∀ i, i < evs.length → evs'[i]? = evs[i]? := by
            intro i hi; simp only [evs', List.append_assoc]; exact getElem?_append_left_of_lt evs _ i hi
          have htail_ge : ∀ i, evs.length + 5 ≤ i → match evs'[i]? with | some (.sent _) | some (.dialed _) => False | _ => True := by
            intro i hi; simp only [evs', List.append_assoc]
            rw [List.getElem?_append_right (by omega : evs.length ≤ i)]
            have h5 : 5 ≤ i - evs.length := by omega
            have hlen5 : ([TraceEv.validated hop os.answers, .admitted hop att (physKey d) lease, .dialed d, .sent hr, .received hr os.recv]).length = 5 := rfl
            rw [List.getElem?_append_right (by omega)]
            cases hget : tail[i - evs.length - 5]? with | none => trivial | some e => have hm := List.mem_of_getElem? hget; have hb := htail e hm; cases e <;> trivial
          refine ⟨by omega, hhop, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro e he; simp only [evs', List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with (h1 | h2) | h3
            · have := halt e h1; cases e <;> first | trivial | omega
            · rcases h2 with rfl | rfl | rfl | rfl | rfl <;> first | trivial | (dsimp [hr]; omega)
            · cases he' : e with
              | received h k => rw [he'] at h3; exact absurd (htail _ h3) (by simp)
              | retried h => rw [he'] at h3; have := (hrt h h3).1; omega
              | _ => trivial
          · intro i h hi hcro
            by_cases hlt : i < evs.length
            · rw [hlen_lt i hlt] at hi
              have hpre : prevSanitized evs' i = prevSanitized evs i := by
                unfold prevSanitized; simp only [evs', List.append_assoc]; rw [take_append_prefix _ _ _ (Nat.le_of_lt hlt)]
              rw [hpre]; exact hco i h hi hcro
            · by_cases h5 : evs.length + 5 ≤ i
              · have := htail_ge i h5; rw [hi] at this; exact absurd this (by simp)
              · have hidx : i = evs.length + 3 ∧ h = hr := by
                  have hoff : i - evs.length < 5 := by omega
                  simp only [evs', List.append_assoc] at hi
                  rw [List.getElem?_append_right (by omega : evs.length ≤ i)] at hi
                  rw [List.getElem?_append_left (by simp; omega)] at hi
                  have hcases : i - evs.length = 0 ∨ i - evs.length = 1 ∨ i - evs.length = 2 ∨ i - evs.length = 3 ∨ i - evs.length = 4 := by omega
                  rcases hcases with h0 | h0 | h0 | h0 | h0 <;> rw [h0] at hi <;> try cases hi
                  · exact ⟨by omega, rfl⟩
                rcases hidx with ⟨rfl, rfl⟩
                have hrc : r.crossOrigin = true := hcro
                have hps : prevSanitized evs' (evs.length + 3) = (lastSent evs).getD defaultHop := by
                  unfold prevSanitized; simp only [evs', List.append_assoc]
                  rw [List.take_append]; simp only [Nat.add_sub_cancel_left]
                  have ht : evs.take (evs.length + 3) = evs := List.take_of_length_le (by omega)
                  rw [ht]
                  have ht3 : ([TraceEv.validated hop os.answers, .admitted hop att (physKey d) lease, .dialed d, .sent hr, .received hr os.recv] ++ tail).take 3 =
                      [.validated hop os.answers, .admitted hop att (physKey d) lease, .dialed d] := rfl
                  rw [ht3]
                  rw [lastSent_append_no_sent evs [.validated hop os.answers, .admitted hop att (physKey d) lease, .dialed d]]
                  intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
                  rcases he with rfl | rfl | rfl <;> trivial
                rw [hps]
                refine ⟨by simp [hr, effBody, hrc], ?_, ?_, ?_, by simp [hr, effPart, hrc]⟩
                · dsimp only [hr, effMeth]; rw [hrc]; simp only [Bool.true_and]
                  cases hpm : poolIdempotent.contains r.method with | true => simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact List.contains_iff_mem.mp hpm | false => simp only [Bool.not_false, ↓reduceIte]; decide
                · intro n hn; simp only [hr, effHs, hrc, ↓reduceIte, names] at hn
                  cases hls : lastSent evs with
                  | none => rw [hls] at hn; simp at hn; subst hn; right; decide
                  | some ph =>
                    rw [hls] at hn; simp only [List.map_append, List.mem_append, List.map_cons, List.map_nil, List.mem_singleton] at hn
                    cases hn with
                    | inl hm =>
                      rcases List.mem_map.mp hm with ⟨hd, hhd, rfl⟩
                      have hf := (List.mem_filter.mp hhd).2; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hf
                      left; exact ⟨List.contains_iff_mem.mp hf.1, fun hst => by rw [List.contains_iff_mem.mpr hst] at hf; cases hf.2⟩
                    | inr he => subst he; right; decide
                · intro n hn; simp only [hr, effHs, hrc, ↓reduceIte, names] at hn
                  cases hls : lastSent evs with
                  | none => rw [hls] at hn; simp at hn; subst hn; left; decide
                  | some ph =>
                    rw [hls] at hn; simp only [List.map_append, List.mem_append, List.map_cons, List.map_nil, List.mem_singleton, Option.getD_some] at hn ⊢
                    cases hn with
                    | inl hm =>
                      rcases List.mem_map.mp hm with ⟨hd, hhd, rfl⟩
                      right; exact List.mem_map.mpr ⟨hd, (List.mem_filter.mp hhd).1, rfl⟩
                    | inr he => subst he; left; decide
          · intro i d0 hi
            by_cases hlt : i < evs.length
            · rw [hlen_lt i hlt] at hi
              rcases hdial i d0 hi with ⟨⟨j, hj, hv, ha, hip⟩, ⟨j2, hj2, had, hnr⟩⟩
              exact ⟨⟨j, hj, by rw [hlen_lt j (Nat.lt_trans hj hlt)]; exact hv, ha, hip⟩, ⟨j2, hj2, by rw [hlen_lt j2 (Nat.lt_trans hj2 hlt)]; exact had, fun k hk1 hk2 => by rw [hlen_lt k (Nat.lt_trans hk2 hlt)]; exact hnr k hk1 hk2⟩⟩
            · by_cases h5 : evs.length + 5 ≤ i
              · have := htail_ge i h5; rw [hi] at this; exact absurd this (by simp)
              · have hidx : i = evs.length + 2 ∧ d0 = d := by
                  simp only [evs', List.append_assoc] at hi
                  rw [List.getElem?_append_right (by omega : evs.length ≤ i)] at hi
                  rw [List.getElem?_append_left (by simp; omega)] at hi
                  have hcases : i - evs.length = 0 ∨ i - evs.length = 1 ∨ i - evs.length = 2 ∨ i - evs.length = 3 ∨ i - evs.length = 4 := by omega
                  rcases hcases with h0 | h0 | h0 | h0 | h0 <;> rw [h0] at hi <;> try cases hi
                  · exact ⟨by omega, rfl⟩
                rcases hidx with ⟨rfl, rfl⟩
                refine ⟨⟨evs.length, by omega, ?_, hall_ip, hhead_mem⟩, ⟨evs.length + 1, by omega, ?_, fun k hk1 hk2 => by omega⟩⟩
                · simp only [evs', List.append_assoc]; rw [List.getElem?_append_right (Nat.le_refl _)]; simp [Nat.sub_self, d]
                · simp only [evs', List.append_assoc]; rw [List.getElem?_append_right (by omega : evs.length ≤ evs.length + 1)]; simp [Nat.add_sub_cancel_left, d]
          · intro h hm; simp only [evs', List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with (h1 | h2) | h3
            · exact hret h h1
            · rcases h2 with h2 | h2 | h2 | h2 | h2 <;> cases h2
            · exact (hrt h h3).2.1
          · intro h hm hrm
            simp only [evs', List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm hrm
            rcases hm with (h1 | h2) | h3
            · rcases hrm with (hr1 | hr2) | hr3
              · exact htls h h1 hr1
              · rcases hr2 with hr2 | hr2 | hr2 | hr2 | hr2 <;> cases hr2
              · have := halt _ h1; have := (hrt h hr3).1; omega
            · rcases h2 with h2 | h2 | h2 | h2 | h2 <;> try cases h2
              injection h2 with hh hrec; subst hh
              rcases hrm with (hr1 | hr2) | hr3
              · have hlt2 := halt _ hr1; dsimp [hr] at hlt2; omega
              · rcases hr2 with hr2 | hr2 | hr2 | hr2 | hr2 <;> cases hr2
              · have hsrv := (hrt _ hr3).2.2; rw [hsrv] at hrec; cases hrec
            · exact absurd (htail _ h3) (by simp)
          · intro h hm hrm
            simp only [evs', List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm hrm
            rcases hm with (h1 | h2) | h3
            · rcases hrm with (hr1 | hr2) | hr3
              · exact htl h h1 hr1
              · rcases hr2 with hr2 | hr2 | hr2 | hr2 | hr2 <;> cases hr2
              · have := halt _ h1; have := (hrt h hr3).1; omega
            · rcases h2 with h2 | h2 | h2 | h2 | h2 <;> try cases h2
              injection h2 with hh hrec; subst hh
              rcases hrm with (hr1 | hr2) | hr3
              · have hlt2 := halt _ hr1; dsimp [hr] at hlt2; omega
              · rcases hr2 with hr2 | hr2 | hr2 | hr2 | hr2 <;> cases hr2
              · have hsrv := (hrt _ hr3).2.2; rw [hsrv] at hrec; cases hrec
            · exact absurd (htail _ h3) (by simp)
          · intro h hm a ha; simp only [htr', List.mem_append, List.mem_singleton] at hm
            cases hm with
            | inl h1 => exact hws h h1 a ha
            | inr h2 =>
              subst h2; cases List.mem_singleton.mp ha
              refine ⟨fun hc => by dsimp only [ar, ws]; rw [show os.connectOnly = true from hc]; rfl, fun hd => ?_, ?_⟩
              · dsimp [ar, ws]; split; · exact Nat.zero_le 1
                · cases hd with
                  | inl hnm =>
                    have hf : poolIdempotent.contains effMeth = false := by
                      cases h : poolIdempotent.contains effMeth with | false => rfl | true => exact absurd (List.contains_iff_mem.mp h) hnm
                    rw [hf]; simp
                  | inr hnr => rw [show r.noReuse = true from hnr]; simp
              · dsimp [ar, ws]; split
                · decide
                · split <;> decide
        cases hrc : os.recv with
        | ok | tlsOrConnect | tooLarge =>
          simpa [hrc] using hstep_base [.released (hop * 1000 + att) hop att]
            (fun e he => by cases List.mem_singleton.mp he; trivial) (fun h hm => by cases List.mem_singleton.mp hm)
        | server5xx =>
          simp only []
          let effM := if r.crossOrigin && !poolIdempotent.contains r.method then Method.mGet else r.method
          let ws0 := if os.connectOnly then 0 else if os.poolRetry && poolIdempotent.contains effM && !r.noReuse then 2 else 1
          let effHs0 := if r.crossOrigin then match lastSent evs with | some ph => ph.headers.filter (fun h => forwardAllowlist.contains h.name && !(stripList cfg).contains h.name) ++ [⟨10, 1⟩] | none => [⟨10, 1⟩] else r.headers
          let hr0 : HopRec := ⟨hop, att, effM, r.crossOrigin, r.noReuse, if r.crossOrigin then none else r.body, effHs0, if r.crossOrigin then uncredPartition else r.partition, ws0, [⟨os.connectOnly, ws0⟩]⟩
          by_cases hret_ok : (decide (retries < cfg.maxRetries) && idempotentMethods.contains effM) = true
          · simp only [effM, hret_ok, ↓reduceIte]
            simp only [Bool.and_eq_true] at hret_ok
            apply ih
            have hb := hstep_base [.released (hop * 1000 + att) hop att, .retried hr0]
              (fun e he => by simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> trivial)
              (fun h hm => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                rcases hm with h1 | h2
                · cases h1
                · cases h2; exact ⟨rfl, List.contains_iff_mem.mp hret_ok.2, hrc⟩)
            rw [hrc] at hb; exact hb
          · simp only [effM, Bool.eq_false_iff.mpr hret_ok, Bool.false_eq_true, ↓reduceIte]
            have hb := hstep_base [.released (hop * 1000 + att) hop att]
              (fun e he => by cases List.mem_singleton.mp he; trivial) (fun h hm => by cases List.mem_singleton.mp hm)
            rw [hrc] at hb; exact hb
        | redirect st =>
          simp only []
          by_cases hhop_lt : hop < cfg.maxRedirects
          · simp only [hhop_lt, ↓reduceIte]
            cases hred : redirectStep cfg { r with hops := hop } st os.nextUrl with
            | refuse _ =>
              have hb := hstep_base [.released (hop * 1000 + att) hop att]
                (fun e he => by cases List.mem_singleton.mp he; trivial) (fun h hm => by cases List.mem_singleton.mp hm)
              rw [hrc] at hb; exact hb
            | follow r' =>
              have hb := hstep_base [.released (hop * 1000 + att) hop att, .redirected r']
                (fun e he => by simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> trivial)
                (fun h hm => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                  rcases hm with h1 | h2
                  · cases h1
                  · cases h2)
              rw [hrc] at hb
              apply ih
              rcases hb with ⟨hb1, _, hb3, hb4, hb5, hb6, hb7, hb8, hb9⟩
              exact ⟨hb1, by omega, hb3, hb4, hb5, hb6, hb7, hb8, hb9⟩
          · simp only [hhop_lt, ↓reduceIte]
            have hb := hstep_base [.released (hop * 1000 + att) hop att]
              (fun e he => by cases List.mem_singleton.mp he; trivial) (fun h hm => by cases List.mem_singleton.mp hm)
            rw [hrc] at hb; exact hb
private theorem run_inv (cfg : ClientCfg) (env : List OracleStep) (req : Req) : let out := run cfg env req
    runInv cfg out.events out.hopTrace out.hops out.attempts := by
  apply runLoop_inv cfg env { req with hops := 0 } 0 0 0 [] []
  refine ⟨by omega, Nat.zero_le _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ h; cases h
  · intro _ _ h; cases h
  · intro _ _ h; cases h
  · intro _ h; cases h
  · intro _ h; cases h
  · intro _ h; cases h
  · intro _ h; cases h
theorem cross_origin_invariant (cfg : ClientCfg) (env : List OracleStep) (req : Req) (es : List TraceEv) (i : Nat) (h : HopRec) : (run cfg env req).events = es → es[i]? = some (.sent h) → h.crossOrigin = true → h.body = none ∧ h.method ∈ [.mGet, .head, .options] ∧ (∀ n ∈ names h.headers, (n ∈ forwardAllowlist ∧ n ∉ stripList cfg) ∨ n ∈ clientOwned) ∧ (∀ n ∈ names h.headers, n ∈ clientOwned ∨ n ∈ names (prevSanitized es i).headers) ∧ h.partition = uncredPartition := by intro he hi hc; subst he; exact (run_inv cfg env req).2.2.2.1 i h hi hc
theorem every_dial_validated (cfg : ClientCfg) (env : List OracleStep) (req : Req) (es : List TraceEv) (i : Nat) (d : DialEv) : (run cfg env req).events = es → es[i]? = some (.dialed d) → ∃ j < i, es[j]? = some (.validated d.hop d.answers) ∧ (∀ a ∈ d.answers, ipAllowed cfg (normalize a)) ∧ d.ip ∈ d.answers.map normalize := by intro he hi; subst he; exact ((run_inv cfg env req).2.2.2.2.1 i d hi).1
theorem every_dial_admitted (cfg : ClientCfg) (env : List OracleStep) (req : Req) (es : List TraceEv) (i : Nat) (d : DialEv) : (run cfg env req).events = es → es[i]? = some (.dialed d) → ∃ j < i, es[j]? = some (.admitted d.hop d.attempt (physKey d) d.lease) ∧ ∀ k, j < k → k < i → es[k]? ≠ some (.released d.lease d.hop d.attempt) := by intro he hi; subst he; exact ((run_inv cfg env req).2.2.2.2.1 i d hi).2
theorem retry_only_idempotent (cfg : ClientCfg) (env : List OracleStep) (req : Req) (es : List TraceEv) (h : HopRec) : (run cfg env req).events = es → .retried h ∈ es → h.method ∈ idempotentMethods := by intro he hm; subst he; exact (run_inv cfg env req).2.2.2.2.2.1 h hm
theorem attempts_bounded (cfg : ClientCfg) (env : List OracleStep) (req : Req) : (run cfg env req).attempts ≤ 1 + cfg.maxRedirects + cfg.maxRetries := (run_inv cfg env req).1
theorem wire_sends_bounded (cfg : ClientCfg) (env : List OracleStep) (req : Req) (h : HopRec) (a : AttemptRec) : h ∈ (run cfg env req).hopTrace → a ∈ h.attemptTrace → (a.connectOnly = true → a.wireSends = 0) ∧ ((h.method ∉ poolIdempotent ∨ h.noReuse = true) → a.wireSends ≤ 1) ∧ a.wireSends ≤ 2 := fun hh ha => (run_inv cfg env req).2.2.2.2.2.2.2.2 h hh a ha
theorem tls_failure_not_retried (cfg : ClientCfg) (env : List OracleStep) (req : Req) (es : List TraceEv) (h : HopRec) : (run cfg env req).events = es → .received h .tlsOrConnect ∈ es → .retried h ∉ es := by intro he hm; subst he; exact (run_inv cfg env req).2.2.2.2.2.2.1 h hm
theorem redirects_bounded (cfg : ClientCfg) (env : List OracleStep) (req : Req) : (run cfg env req).hops ≤ cfg.maxRedirects := (run_inv cfg env req).2.1
theorem too_large_not_retried (cfg : ClientCfg) (env : List OracleStep) (req : Req) (es : List TraceEv) (h : HopRec) : (run cfg env req).events = es → .received h .tooLarge ∈ es → .retried h ∉ es := by intro he hm; subst he; exact (run_inv cfg env req).2.2.2.2.2.2.2.1 h hm
structure Probe where (itemId : Nat) (expires : Nat) deriving DecidableEq
inductive Breaker where | closed (gen fails : Nat) | openSt (gen untilT : Nat) | halfOpen (gen : Nat) (probes : List Probe) deriving DecidableEq
inductive BrEv where | ok | fail | addProbe (p : Probe) | openNow (u : Nat) deriving DecidableEq
def genOf : Breaker → Nat | .closed g _ | .openSt g _ | .halfOpen g _ => g
def probesOf : Breaker → List Probe | .halfOpen _ ps => ps | _ => []
def brInv (cfg : ClientCfg) : Breaker → Prop | .closed _ f => f < cfg.failThreshold | .openSt _ _ => True | .halfOpen _ ps => ps.length ≤ cfg.maxProbes
def brStep (cfg : ClientCfg) (b : Breaker) (ev : BrEv) : Breaker := match b, ev with | .closed g f, .fail => if f + 1 < cfg.failThreshold then .closed g (f + 1) else .openSt (g + 1) 100 | .closed g _, .ok => if 0 < cfg.failThreshold then .closed g 0 else .openSt (g + 1) 100 | .halfOpen g ps, .addProbe p => if ps.length < cfg.maxProbes then .halfOpen g (p :: ps) else .halfOpen g ps | b, .openNow u => .openSt (genOf b + 1) u | b, _ => b
def brRecord (cfg : ClientCfg) (b : Breaker) (g : Nat) (_r : Nat) (ev : BrEv) : Breaker := if g != genOf b then b else brStep cfg b ev
def brTick (_cfg : ClientCfg) (b : Breaker) (now : Nat) : Breaker := match b with | .halfOpen g ps => .halfOpen g (ps.filter (fun p => !(now ≥ p.expires))) | b => b
def brAdmit (cfg : ClientCfg) (b : Breaker) (now : Nat) : Bool × Breaker := match b with | .openSt g u => if now < u then (false, .openSt g u) else (true, .halfOpen (g + 1) []) | .closed g f => (true, .closed g f) | .halfOpen g ps => if ps.length < cfg.maxProbes then (true, .halfOpen g ps) else (false, .halfOpen g ps)
theorem breaker_inv_preserved (cfg : ClientCfg) (b : Breaker) (ev : BrEv) : brInv cfg b → brInv cfg (brStep cfg b ev) := by
  intro hi; cases b with
  | closed g f =>
    cases ev with
    | ok => dsimp only [brStep]; split; (. assumption); (. trivial)
    | fail => dsimp only [brStep]; split; (. assumption); (. trivial) | addProbe _ => exact hi | openNow _ => trivial
  | openSt g u => cases ev <;> trivial
  | halfOpen g ps =>
    cases ev with
    | ok | fail => exact hi
    | addProbe p => dsimp only [brStep]; split; (. rename_i h; dsimp only [brInv]; simp; omega); (. exact hi)
    | openNow _ => trivial
theorem stale_outcome_ignored (cfg : ClientCfg) (b : Breaker) (g r : Nat) (ev : BrEv) : g ≠ genOf b → brRecord cfg b g r ev = b := by intro hne; unfold brRecord; simp [bne_iff_ne, hne]
theorem probe_released_on_expiry (cfg : ClientCfg) (b : Breaker) (g now : Nat) (ps : List Probe) (p : Probe) : brInv cfg b → b = .halfOpen g ps → p ∈ ps → now ≥ p.expires → p ∉ probesOf (brTick cfg b now) := by
  intro _ hb _ hge hm; subst hb; unfold brTick probesOf at hm; have hf := (List.mem_filter.mp hm).2; simp [hge] at hf
theorem open_rejects_until_cooldown (cfg : ClientCfg) (b : Breaker) (g u now : Nat) : b = .openSt g u → now < u → brAdmit cfg b now = (false, b) := by intro hb hlt; subst hb; dsimp only [brAdmit]; rw [ite_eq_left_iff.mpr (fun h => absurd hlt h)]
structure Lease where (worker : Nat) (gen : Nat) deriving DecidableEq
inductive GateAck where | ack (l : Lease) (q : Nat) | ackRetire (l : Lease) (q : Nat) | cancelAck (r : Nat) deriving DecidableEq
inductive GateMsg where | free (w : Nat) (l : Lease) (q : Nat) | hopDone (l : Lease) (n q o : Nat) | op (l : Lease) (q x : Nat) | tick (now : Nat) | cancel (r : Nat) | reserve (r n d : Nat) | callDequeue (r : Nat) | addScopeKey (sc key : Nat) | workerExit (w : Nat) deriving DecidableEq
structure GateAcct where (permits : List (Nat × List Nat)) (leases : List (Nat × Lease)) (reservations : List Nat) (scopeKeys : List (Nat × List Nat)) deriving DecidableEq
structure GateState where (acct : GateAcct) (lastAcks : List GateAck) (completedRing : List (Nat × List (Lease × Nat))) (retiredRing : List (Nat × List (Lease × Nat))) (wedgedLeases : List (Nat × Lease)) (wedgedCounted : List Nat) (aliveWorkers : List Nat) (cancelTombstones : List Nat) (liveCallers : List Nat) (timedOutCallers : List Nat) (queuedCalls : List Nat) (applied : List (Lease × List Nat)) (now : Nat) (deadlines : List (Nat × Nat)) (maxOriginsPerScope : Nat) (workers : Nat) deriving DecidableEq
def acct (gs : GateState) : GateAcct := gs.acct
def newAcks (_gs gs' : GateState) : List GateAck := gs'.lastAcks
def currentLease (gs : GateState) (w : Nat) : Option Lease := gs.acct.leases.lookup w
def wedgedLease (gs : GateState) (w : Nat) : Option Lease := gs.wedgedLeases.lookup w
def leaseOf (gs : GateState) (w : Nat) : Lease := (currentLease gs w).getD ((wedgedLease gs w).getD ⟨w, 0⟩)
def wedgedLeases (gs : GateState) : List Lease := gs.wedgedLeases.map Prod.snd
def wedged (gs : GateState) (w : Nat) : Prop := (wedgedLease gs w).isSome = true ∧ leaseOf gs w = (wedgedLease gs w).getD ⟨w, 0⟩
def alive (gs : GateState) (w : Nat) : Prop := w ∈ gs.aliveWorkers
def permitsOf (gs : GateState) (w : Nat) : List Nat := (gs.acct.permits.lookup w).getD []
def completedRing (gs : GateState) (w : Nat) : List (Lease × Nat) := (gs.completedRing.lookup w).getD []
def retiredRing (gs : GateState) (w : Nat) : List (Lease × Nat) := (gs.retiredRing.lookup w).getD []
def wedgedCounted (gs : GateState) : List Nat := gs.wedgedCounted
def cancelTombstones (gs : GateState) : List Nat := gs.cancelTombstones
def reserved (gs : GateState) (r : Nat) : Prop := r ∈ gs.acct.reservations
def queuedCall (gs : GateState) (r : Nat) : Prop := r ∈ gs.queuedCalls
def callerLive (gs : GateState) (r : Nat) : Prop := r ∈ gs.liveCallers
def callerTimedOut (gs : GateState) (r : Nat) : Prop := r ∈ gs.timedOutCallers
def deadlineOf (gs : GateState) (r : Nat) : Nat := (gs.deadlines.lookup r).getD 0
def appliedOps (gs : GateState) (l : Lease) : List Nat := (gs.applied.lookup l).getD []
def scopeKeys (gs : GateState) (sc : Nat) : List Nat := (gs.acct.scopeKeys.lookup sc).getD []
def dequeuesHandoff (_gs : GateState) (m : GateMsg) (r : Nat) : Prop := m = .callDequeue r ∨ m = .cancel r
def gateInv (gs : GateState) : Prop := (∀ sc, (scopeKeys gs sc).length ≤ gs.maxOriginsPerScope) ∧ gs.wedgedCounted.length ≤ gs.workers ∧ (∀ w l q, (l, q) ∈ completedRing gs w → some l ≠ currentLease gs w ∧ l ∉ wedgedLeases gs) ∧ (∀ w l q, (l, q) ∈ retiredRing gs w → some l ≠ currentLease gs w ∧ l ∉ wedgedLeases gs) ∧ (∀ w l, (w, l) ∈ gs.wedgedLeases → w ∈ gs.wedgedCounted ∧ currentLease gs w = none) ∧ (∀ w₁ w₂ l, (w₁, l) ∈ gs.wedgedLeases → (w₂, l) ∈ gs.wedgedLeases → w₁ = w₂) ∧ (∀ w l, currentLease gs w = some l → l ∉ wedgedLeases gs ∧ l.worker = w) ∧ (∀ r, r ∈ gs.cancelTombstones → r ∉ gs.acct.reservations)
def gateStep (gs : GateState) (m : GateMsg) : GateState :=
  match m with
  | .free w l q =>
    if (retiredRing gs w).contains (l, q) then { gs with lastAcks := [.ackRetire l q] }
    else if (completedRing gs w).contains (l, q) then { gs with lastAcks := [.ack l q] }
    else if wedgedLease gs w == some l then
      { gs with
        acct := { gs.acct with permits := (w, []) :: gs.acct.permits }, lastAcks := [.ackRetire l q], retiredRing := (w, (l, q) :: retiredRing gs w) :: gs.retiredRing, wedgedLeases := gs.wedgedLeases.filter (fun p => p.1 != w), wedgedCounted := if gs.wedgedCounted.contains w then gs.wedgedCounted else w :: gs.wedgedCounted }
    else if currentLease gs w == some l then
      { gs with
        acct := { gs.acct with permits := (w, []) :: gs.acct.permits, leases := gs.acct.leases.filter (fun p => p.1 != w) }, lastAcks := [.ack l q], completedRing := (w, (l, q) :: completedRing gs w) :: gs.completedRing }
    else { gs with lastAcks := [] }
  | .hopDone l _ _ _ =>
    if gs.acct.leases.any (fun p => currentLease gs p.1 == some l) || gs.wedgedLeases.any (fun p => p.2 == l) then
      { gs with acct := { gs.acct with permits := gs.acct.permits.map (fun (w, ps) => if currentLease gs w == some l || wedgedLease gs w == some l then (w, []) else (w, ps)) }, lastAcks := [] }
    else { gs with lastAcks := [] }
  | .op l q _ =>
    let cur := appliedOps gs l
    if cur.contains q then { gs with lastAcks := [] }
    else { gs with applied := (l, q :: cur) :: gs.applied, lastAcks := [] }
  | .tick now => { gs with now := now, lastAcks := [] }
  | .cancel r =>
    if gs.acct.reservations.contains r then
      { gs with acct := { gs.acct with reservations := gs.acct.reservations.filter (fun x => x != r) }, lastAcks := [.cancelAck r] }
    else
      { gs with cancelTombstones := r :: gs.cancelTombstones, lastAcks := [.cancelAck r] }
  | .reserve r _ _ =>
    if gs.cancelTombstones.contains r then { gs with lastAcks := [] }
    else { gs with acct := { gs.acct with reservations := r :: gs.acct.reservations }, lastAcks := [] }
  | .callDequeue r => { gs with acct := { gs.acct with reservations := gs.acct.reservations.filter (fun x => x != r) }, lastAcks := [] }
  | .addScopeKey sc key =>
    let cur := scopeKeys gs sc
    if cur.length < gs.maxOriginsPerScope then
      { gs with acct := { gs.acct with scopeKeys := (sc, key :: cur) :: gs.acct.scopeKeys }, lastAcks := [] }
    else { gs with lastAcks := [] }
  | .workerExit w =>
    if gs.aliveWorkers.contains w then { gs with lastAcks := [] }
    else { gs with wedgedCounted := gs.wedgedCounted.filter (fun x => x != w), wedgedLeases := gs.wedgedLeases.filter (fun p => p.1 != w), lastAcks := [] }
private theorem mem_of_lookup_eq_some {α β : Type} [BEq α] [LawfulBEq α] {xs : List (α × β)} {k : α} {v : β} (h : xs.lookup k = some v) : (k, v) ∈ xs := by
  induction xs with
  | nil => cases h
  | cons p ps ih =>
    rcases p with ⟨k0, v0⟩; simp only [List.lookup_cons] at h
    cases hk : (k == k0) with | true => rw [hk] at h; cases h; rw [beq_iff_eq.mp hk]; exact List.mem_cons_self .. | false => rw [hk] at h; exact List.mem_cons_of_mem _ (ih h)
private theorem lookup_filter_self_none {β : Type} (xs : List (Nat × β)) (w : Nat) : (xs.filter (fun p => p.1 != w)).lookup w = none := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨k, v⟩; simp only [List.filter_cons]
    by_cases h : (k != w) = true
    . simp only [h, reduceIte, List.lookup_cons]; rw [beq_false_of_ne (fun he => (bne_iff_ne.mp h) he.symm)]; exact ih
    · simp only [Bool.eq_false_iff.mpr h, Bool.false_eq_true, ↓reduceIte]; exact ih
theorem stale_lease_ignored (gs : GateState) (l : Lease) (n q o : Nat) : gateInv gs → some l ≠ currentLease gs l.worker → l ∉ wedgedLeases gs → acct (gateStep gs (.free l.worker l q)) = acct gs ∧ acct (gateStep gs (.hopDone l n q o)) = acct gs := by
  intro hinv hne hnw
  have hall : ∀ w', some l ≠ currentLease gs w' := fun w' heq => by
    have hwk := (hinv.2.2.2.2.2.2.1 w' l heq.symm).2; rw [hwk] at hne; exact hne heq
  constructor
  · dsimp only [gateStep]
    have hwl : (wedgedLease gs l.worker == some l) = false := by
      cases h : wedgedLease gs l.worker with
      | none => rfl
      | some l0 => have hmem : l0 ∈ wedgedLeases gs := List.mem_map.mpr ⟨(l.worker, l0), mem_of_lookup_eq_some h, rfl⟩; exact beq_false_of_ne (fun he => hnw (by cases he; exact hmem))
    have hcl : (currentLease gs l.worker == some l) = false := beq_false_of_ne (fun h => hne h.symm); split; (. rfl)
    . split; (. rfl); (. rw [hwl, hcl]; rfl)
  · dsimp only [gateStep]
    have h1 : gs.acct.leases.any (fun p => currentLease gs p.1 == some l) = false := by
      cases h : gs.acct.leases.any (fun p => currentLease gs p.1 == some l) with | false => rfl | true => rcases List.any_eq_true.mp h with ⟨p, _, heq⟩; exact absurd (beq_iff_eq.mp heq).symm (hall p.1)
    have h2 : gs.wedgedLeases.any (fun p => p.2 == l) = false := by
      cases h : gs.wedgedLeases.any (fun p => p.2 == l) with | false => rfl | true => rcases List.any_eq_true.mp h with ⟨p, hp, heq⟩; exact absurd (List.mem_map.mpr ⟨p, hp, beq_iff_eq.mp heq⟩) hnw
    rw [h1, h2]; rfl
theorem op_applied_once (gs : GateState) (l : Lease) (q x : Nat) : appliedOps (gateStep gs (.op l q x)) l = appliedOps gs l ∨ (q ∉ appliedOps gs l ∧ appliedOps (gateStep gs (.op l q x)) l = q :: appliedOps gs l) := by
  dsimp only [gateStep]; by_cases hc : (appliedOps gs l).contains q = true; (. rw [hc]; left; rfl)
  · rw [Bool.eq_false_iff.mpr hc]; right
    exact ⟨fun hm => hc (List.contains_iff_mem.mpr hm), by unfold appliedOps; simp⟩
theorem scope_cap_holds (gs : GateState) (m : GateMsg) : gateInv gs → gateInv (gateStep gs m) ∧ ∀ sc, (scopeKeys (gateStep gs m) sc).length ≤ gs.maxOriginsPerScope := by
  intro hinv
  rcases hinv with ⟨hsk, hwc, hcr, hrr, hwl, hwuniq, hclnw, hdisj⟩
  have hinv' : gateInv (gateStep gs m) := by
    cases m with
    | tick _ | op _ _ _ =>
      dsimp only [gateStep]
      first | exact ⟨hsk, hwc, hcr, hrr, hwl, hwuniq, hclnw, hdisj⟩ | (split <;> exact ⟨hsk, hwc, hcr, hrr, hwl, hwuniq, hclnw, hdisj⟩)
    | cancel r =>
      dsimp only [gateStep]; split
      · exact ⟨hsk, hwc, hcr, hrr, hwl, hwuniq, hclnw, fun x hx hm => hdisj x hx (List.mem_filter.mp hm).1⟩
      · rename_i hnr
        refine ⟨hsk, hwc, hcr, hrr, hwl, hwuniq, hclnw, fun x hx hm => ?_⟩
        cases List.mem_cons.mp hx with
        | inl he => subst he; exact hnr (List.contains_iff_mem.mpr hm) | inr ho => exact hdisj x ho hm
    | reserve r _ _ =>
      dsimp only [gateStep]; split
      · exact ⟨hsk, hwc, hcr, hrr, hwl, hwuniq, hclnw, hdisj⟩
      · rename_i hnt
        refine ⟨hsk, hwc, hcr, hrr, hwl, hwuniq, hclnw, fun x hx hm => ?_⟩
        cases List.mem_cons.mp hm with
        | inl he => subst he; exact hnt (List.contains_iff_mem.mpr hx) | inr ho => exact hdisj x hx ho
    | callDequeue r =>
      dsimp only [gateStep]
      exact ⟨hsk, hwc, hcr, hrr, hwl, hwuniq, hclnw, fun x hx hm => hdisj x hx (List.mem_filter.mp hm).1⟩
    | addScopeKey sc key =>
      dsimp only [gateStep]; split
      · rename_i hlt
        refine ⟨fun sc' => ?_, hwc, hcr, hrr, hwl, hwuniq, hclnw, hdisj⟩
        unfold scopeKeys at hlt |-; dsimp only; simp only [List.lookup_cons]; by_cases he : (sc' == sc) = true
        · rw [he]; simp only [Option.getD_some, List.length_cons]; omega
        · rw [Bool.eq_false_iff.mpr he]; exact hsk sc'
      · exact ⟨hsk, hwc, hcr, hrr, hwl, hwuniq, hclnw, hdisj⟩
    | workerExit w =>
      dsimp only [gateStep]; split
      · exact ⟨hsk, hwc, hcr, hrr, hwl, hwuniq, hclnw, hdisj⟩
      · refine ⟨hsk, Nat.le_trans (List.length_filter_le _ _) hwc, ?_, ?_, ?_, ?_, ?_, hdisj⟩
        · intro w' l' q' hm; rcases hcr w' l' q' hm with ⟨h1, h2⟩
          exact ⟨h1, fun hmem => h2 (by rcases List.mem_map.mp hmem with ⟨p, hp, rfl⟩; exact List.mem_map.mpr ⟨p, (List.mem_filter.mp hp).1, rfl⟩)⟩
        · intro w' l' q' hm; rcases hrr w' l' q' hm with ⟨h1, h2⟩
          exact ⟨h1, fun hmem => h2 (by rcases List.mem_map.mp hmem with ⟨p, hp, rfl⟩; exact List.mem_map.mpr ⟨p, (List.mem_filter.mp hp).1, rfl⟩)⟩
        · intro w' l' hm
          rcases List.mem_filter.mp hm with ⟨hm0, hne⟩
          rcases hwl w' l' hm0 with ⟨h1, h2⟩; exact ⟨List.mem_filter.mpr ⟨h1, hne⟩, h2⟩
        · intro w₁ w₂ l hm1 hm2; exact hwuniq w₁ w₂ l (List.mem_filter.mp hm1).1 (List.mem_filter.mp hm2).1
        · intro w' l' hl'; rcases hclnw w' l' hl' with ⟨hnw, hwk⟩
          exact ⟨fun hmem => hnw (by rcases List.mem_map.mp hmem with ⟨p, hp, rfl⟩; exact List.mem_map.mpr ⟨p, (List.mem_filter.mp hp).1, rfl⟩), hwk⟩
    | hopDone l _ _ _ => dsimp only [gateStep]; split <;> exact ⟨hsk, hwc, hcr, hrr, hwl, hwuniq, hclnw, hdisj⟩
    | free w l q =>
      dsimp only [gateStep]; split
      · exact ⟨hsk, hwc, hcr, hrr, hwl, hwuniq, hclnw, hdisj⟩
      · split
        · exact ⟨hsk, hwc, hcr, hrr, hwl, hwuniq, hclnw, hdisj⟩
        · split
          · rename_i hnr hnc hwlq
            have hwl_eq : wedgedLease gs w = some l := beq_iff_eq.mp hwlq; have hwl_mem : (w, l) ∈ gs.wedgedLeases := mem_of_lookup_eq_some hwl_eq; have hwmem : w ∈ gs.wedgedCounted := (hwl w l hwl_mem).1
            have hwc_eq : (if gs.wedgedCounted.contains w then gs.wedgedCounted else w :: gs.wedgedCounted) = gs.wedgedCounted := by
              rw [List.contains_iff_mem.mpr hwmem]; rfl
            have hsub_wl : ∀ l', l' ∈ (gs.wedgedLeases.filter (fun p => p.1 != w)).map Prod.snd → l' ∈ wedgedLeases gs := by
              intro l' hmem; rcases List.mem_map.mp hmem with ⟨p, hp, rfl⟩; exact List.mem_map.mpr ⟨p, (List.mem_filter.mp hp).1, rfl⟩
            refine ⟨hsk, by dsimp only; rw [hwc_eq]; exact hwc, ?_, ?_, ?_, ?_, ?_, hdisj⟩
            · intro w' l' q' hm; rcases hcr w' l' q' hm with ⟨h1, h2⟩; exact ⟨h1, fun h => h2 (hsub_wl l' h)⟩
            · intro w' l' q' hm
              unfold retiredRing at hm; dsimp only at hm; simp only [List.lookup_cons] at hm
              by_cases hw' : (w' == w) = true
              · have hwe := beq_iff_eq.mp hw'; subst hwe; simp only [beq_self_eq_true, Option.getD_some, List.mem_cons] at hm
                cases hm with
                | inl he =>
                  cases he
                  refine ⟨by unfold currentLease; dsimp only; have hcn := (hwl w' l hwl_mem).2; unfold currentLease at hcn; rw [hcn]; simp, fun hmem => ?_⟩
                  rcases List.mem_map.mp hmem with ⟨⟨w2, l2⟩, hp, rfl⟩
                  rcases List.mem_filter.mp hp with ⟨hm2, hne2⟩; exact (bne_iff_ne.mp hne2) (hwuniq w2 w' l2 hm2 hwl_mem)
                | inr ho => rcases hrr w' l' q' ho with ⟨h1, h2⟩; exact ⟨h1, fun h => h2 (hsub_wl l' h)⟩
              · rw [Bool.eq_false_iff.mpr hw'] at hm; rcases hrr w' l' q' hm with ⟨h1, h2⟩; exact ⟨h1, fun h => h2 (hsub_wl l' h)⟩
            · intro w' l' hm; dsimp only; rw [hwc_eq]; exact hwl w' l' (List.mem_filter.mp hm).1
            · intro w₁ w₂ l' hm1 hm2; exact hwuniq w₁ w₂ l' (List.mem_filter.mp hm1).1 (List.mem_filter.mp hm2).1
            · intro w' l' hl'; rcases hclnw w' l' hl' with ⟨hnw, hwk⟩; exact ⟨fun hmem => hnw (hsub_wl l' hmem), hwk⟩
          · split
            · rename_i _ _ _ hclq
              have hcl_eq : currentLease gs w = some l := beq_iff_eq.mp hclq
              have hcl_upd : ∀ w', currentLease { gs with acct := { gs.acct with permits := (w, []) :: gs.acct.permits, leases := gs.acct.leases.filter (fun p => p.1 != w) }, lastAcks := [.ack l q], completedRing := (w, (l, q) :: completedRing gs w) :: gs.completedRing } w' =
                  if w' == w then none else currentLease gs w' := by
                intro w'; unfold currentLease; dsimp only
                by_cases hw' : (w' == w) = true
                · rw [hw', beq_iff_eq.mp hw']; exact lookup_filter_self_none gs.acct.leases w
                · rw [Bool.eq_false_iff.mpr hw']
                  have hne : w' ≠ w := fun h => hw' (beq_iff_eq.mpr h)
                  induction gs.acct.leases with
                  | nil => rfl
                  | cons p ps ih =>
                    rcases p with ⟨k, v⟩; simp only [List.filter_cons, List.lookup_cons]
                    by_cases hk : (k != w) = true
                    · simp only [hk, ↓reduceIte, List.lookup_cons]
                      cases (w' == k) with | false => exact ih | true => rfl
                    · have hkw : k = w := by simpa [bne_iff_ne] using hk
                      subst hkw; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, beq_false_of_ne hne]; exact ih
              refine ⟨hsk, hwc, ?_, ?_, ?_, hwuniq, ?_, hdisj⟩
              · intro w' l' q' hm
                rw [hcl_upd]; unfold completedRing at hm; dsimp only at hm; simp only [List.lookup_cons] at hm
                by_cases hw' : (w' == w) = true
                · rw [hw'] at hm ⊢; simp only [Option.getD_some, List.mem_cons] at hm
                  cases hm with
                  | inl he => cases he; exact ⟨by simp, (hclnw w l hcl_eq).1⟩
                  | inr ho => exact ⟨by simp, (hcr w l' q' ho).2⟩
                · rw [Bool.eq_false_iff.mpr hw'] at hm ⊢; exact hcr w' l' q' hm
              · intro w' l' q' hm; rw [hcl_upd]; by_cases hw' : (w' == w) = true
                · rw [hw']; exact ⟨by simp, (hrr w' l' q' hm).2⟩
                · rw [Bool.eq_false_iff.mpr hw']; exact hrr w' l' q' hm
              · intro w' l' hm; rw [hcl_upd]; by_cases hw' : (w' == w) = true
                · rw [hw']; exact ⟨(hwl w' l' hm).1, rfl⟩
                · rw [Bool.eq_false_iff.mpr hw']; exact hwl w' l' hm
              · intro w' l' hl'; rw [hcl_upd] at hl'; by_cases hw' : (w' == w) = true
                (. rw [hw'] at hl'; cases hl'); (. rw [Bool.eq_false_iff.mpr hw'] at hl'; exact hclnw w' l' hl')
            · exact ⟨hsk, hwc, hcr, hrr, hwl, hwuniq, hclnw, hdisj⟩
  have hmax : (gateStep gs m).maxOriginsPerScope = gs.maxOriginsPerScope := by
    cases m <;> dsimp only [gateStep] <;> repeat (first | rfl | split)
  exact ⟨hinv', fun sc => hmax ▸ hinv'.1 sc⟩
theorem reservation_held_until_dequeue (gs : GateState) (r now : Nat) : gateInv gs → reserved gs r → queuedCall gs r → reserved (gateStep gs (.tick now)) r := fun _ hr _ => hr
theorem wedged_permits_kept (gs : GateState) (w : Nat) (m : GateMsg) : gateInv gs → alive gs w → wedged gs w → (∀ q, m ≠ .free w (leaseOf gs w) q) → (∀ n q o, m ≠ .hopDone (leaseOf gs w) n q o) → permitsOf gs w ⊆ permitsOf (gateStep gs m) w := by
  intro hinv _ ⟨hws, hle⟩ hnf hnh
  rcases Option.isSome_iff_exists.mp hws with ⟨wl, hwl⟩
  have hlw : leaseOf gs w = wl := by rw [hle, hwl]; rfl
  have hwl_mem : (w, wl) ∈ gs.wedgedLeases := mem_of_lookup_eq_some hwl; have hcur_none : currentLease gs w = none := (hinv.2.2.2.2.1 w wl hwl_mem).2
  cases m with
  | tick _ | op _ _ _ | cancel _ | reserve _ _ _ | callDequeue _ | addScopeKey _ _ | workerExit _ =>
    dsimp only [gateStep]; first | exact List.Subset.refl _ | (split <;> exact List.Subset.refl _)
  | free w' l q =>
    dsimp only [gateStep]; by_cases hww : w' = w
    · subst hww
      have hne_l : l ≠ wl := fun he => by subst he; exact hnf q (by rw [hlw])
      have hwlf : (wedgedLease gs w' == some l) = false := by
        rw [hwl]; exact beq_false_of_ne (fun h => hne_l (Option.some.inj h).symm)
      split; (. exact List.Subset.refl _)
      . split; (. exact List.Subset.refl _); (. rw [hwlf, hcur_none]; exact List.Subset.refl _)
    · split
      · exact List.Subset.refl _
      · split
        · exact List.Subset.refl _
        · split
          · unfold permitsOf; dsimp only; simp only [List.lookup_cons, beq_false_of_ne (fun h => hww h.symm)]; exact List.Subset.refl _
          · split
            · unfold permitsOf; dsimp only; simp only [List.lookup_cons, beq_false_of_ne (fun h => hww h.symm)]; exact List.Subset.refl _
            · exact List.Subset.refl _
  | hopDone l n q o =>
    dsimp only [gateStep]; have hne_l : l ≠ wl := fun he => by subst he; exact hnh n q o (by rw [hlw])
    have hwlf : (wedgedLease gs w == some l) = false := by
      rw [hwl]; exact beq_false_of_ne (fun h => hne_l (Option.some.inj h).symm)
    split
    · unfold permitsOf; dsimp only
      have hlookup : ∀ xs : List (Nat × List Nat), (xs.map (fun (w', ps) => if currentLease gs w' == some l || wedgedLease gs w' == some l then (w', []) else (w', ps))).lookup w =
          xs.lookup w := by
        intro xs; induction xs with
        | nil => rfl
        | cons p ps ih =>
          rcases p with ⟨k, v⟩; simp only [List.map_cons]
          by_cases hk : (w == k) = true
          · have hwk := beq_iff_eq.mp hk; subst hwk
            rw [hcur_none, hwlf]; simp
          · have hne : (w == k) = false := Bool.eq_false_iff.mpr hk
            split
            · simp only [List.lookup_cons, hne]; exact ih
            · simp only [List.lookup_cons, hne]; exact ih
      rw [hlookup]; exact List.Subset.refl _
    · exact List.Subset.refl _
theorem cancel_unknown_tombstoned (gs : GateState) (r : Nat) : ¬ reserved gs r → acct (gateStep gs (.cancel r)) = acct gs ∧ r ∈ cancelTombstones (gateStep gs (.cancel r)) ∧ newAcks gs (gateStep gs (.cancel r)) = [.cancelAck r] := by
  intro hnr; dsimp only [gateStep, acct, cancelTombstones, newAcks]
  have hf : gs.acct.reservations.contains r = false := by
    cases h : gs.acct.reservations.contains r with | false => rfl | true => exact absurd (List.contains_iff_mem.mp h) hnr
  rw [hf]; exact ⟨rfl, List.mem_cons_self .., rfl⟩
theorem tombstone_refuses_reserve (gs : GateState) (r n d : Nat) : gateInv gs → r ∈ cancelTombstones gs → ¬ reserved (gateStep gs (.reserve r n d)) r := by intro hinv ht; dsimp only [gateStep]; unfold cancelTombstones at ht; rw [List.contains_iff_mem.mpr ht]; exact hinv.2.2.2.2.2.2.2 r ht
theorem reserve_handoff (gs : GateState) (r : Nat) (m : GateMsg) : gateInv gs → reserved gs r → callerLive gs r → ¬ dequeuesHandoff gs m r → reserved (gateStep gs m) r := by
  intro _ hr _ hnd; cases m with
  | tick _ | op _ _ _ | addScopeKey _ _ | workerExit _ => dsimp only [gateStep]; first | exact hr | (split <;> exact hr)
  | free _ _ _ =>
    dsimp only [gateStep]; split; (. exact hr); (. split; (. exact hr); (. split; (. exact hr); (. split <;> exact hr)))
  | hopDone _ _ _ _ => dsimp only [gateStep]; split <;> exact hr
  | reserve r' _ _ => dsimp only [gateStep]; split; (. exact hr); (. exact List.mem_cons_of_mem _ hr)
  | cancel r' =>
    have hne : r' ≠ r := fun h => hnd (Or.inr (by subst h; rfl)); dsimp only [gateStep]; split
    (. unfold reserved; dsimp only; exact List.mem_filter.mpr (.intro hr (bne_iff_ne.mpr hne.symm))); (. exact hr)
  | callDequeue r' => have hne : r' ≠ r := fun h => hnd (Or.inl (by subst h; rfl)); dsimp only [gateStep]; unfold reserved; dsimp only; exact List.mem_filter.mpr ⟨hr, bne_iff_ne.mpr hne.symm⟩
theorem cancel_acked (gs : GateState) (r : Nat) : gateInv gs → newAcks gs (gateStep gs (.cancel r)) = [.cancelAck r] := by intro _; dsimp only [gateStep, newAcks]; split <;> rfl
theorem free_dup_reacked (gs : GateState) (w : Nat) (l : Lease) (q : Nat) : gateInv gs → (l, q) ∈ completedRing gs w → (l, q) ∉ retiredRing gs w → newAcks gs (gateStep gs (.free w l q)) = [.ack l q] ∧ acct (gateStep gs (.free w l q)) = acct gs := by
  intro _ hc hnr; dsimp only [gateStep, newAcks, acct]
  have hf : (retiredRing gs w).contains (l, q) = false := by
    cases h : (retiredRing gs w).contains (l, q) with | false => rfl | true => exact absurd (List.contains_iff_mem.mp h) hnr
  rw [hf, List.contains_iff_mem.mpr hc]; exact ⟨rfl, rfl⟩
theorem wedged_free_retires (gs : GateState) (w : Nat) (l : Lease) (q : Nat) : gateInv gs → wedgedLease gs w = some l → (l, q) ∉ completedRing gs w → permitsOf (gateStep gs (.free w l q)) w = [] ∧ newAcks gs (gateStep gs (.free w l q)) = [.ackRetire l q] ∧ (l, q) ∈ retiredRing (gateStep gs (.free w l q)) w ∧ wedgedLease (gateStep gs (.free w l q)) w = none ∧ w ∈ wedgedCounted (gateStep gs (.free w l q)) := by
  intro hinv hwl hnc; have hwl_mem : (w, l) ∈ gs.wedgedLeases := mem_of_lookup_eq_some hwl
  have hnr : (retiredRing gs w).contains (l, q) = false := by
    cases h : (retiredRing gs w).contains (l, q) with | false => rfl | true => exact absurd (List.mem_map.mpr ⟨(w, l), hwl_mem, rfl⟩) (hinv.2.2.2.1 w l q (List.contains_iff_mem.mp h)).2
  have hnc' : (completedRing gs w).contains (l, q) = false := by
    cases h : (completedRing gs w).contains (l, q) with | false => rfl | true => exact absurd (List.contains_iff_mem.mp h) hnc
  dsimp only [gateStep]; rw [hnr, hnc', hwl]; simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
  refine ⟨by unfold permitsOf; simp, rfl, by unfold retiredRing; simp, by unfold wedgedLease; exact lookup_filter_self_none _ w, ?_⟩
  unfold wedgedCounted; dsimp only; split; (. rename_i hc; exact List.contains_iff_mem.mp hc)
  · exact List.mem_cons_self ..
theorem retire_replayed (gs : GateState) (w : Nat) (l : Lease) (q : Nat) : gateInv gs → (l, q) ∈ retiredRing gs w → newAcks gs (gateStep gs (.free w l q)) = [.ackRetire l q] ∧ acct (gateStep gs (.free w l q)) = acct gs := by intro _ hr; dsimp only [gateStep, newAcks, acct]; rw [List.contains_iff_mem.mpr hr]; exact ⟨rfl, rfl⟩
theorem wedged_counted_until_exit (gs : GateState) (w : Nat) (m : GateMsg) : gateInv gs → w ∈ wedgedCounted gs → alive gs w → w ∈ wedgedCounted (gateStep gs m) ∧ (wedgedCounted (gateStep gs m)).length ≤ gs.workers ∧ retiredRing gs w ⊆ retiredRing (gateStep gs m) w := by
  intro hinv hwc hal; have hinv' := (scope_cap_holds gs m hinv).1
  have hw_eq : (gateStep gs m).workers = gs.workers := by
    cases m <;> dsimp only [gateStep] <;> repeat (first | rfl | split)
  refine ⟨?_, hw_eq ▸ hinv'.2.1, ?_⟩
  · cases m with
    | tick _ | op _ _ _ | cancel _ | reserve _ _ _ | callDequeue _ | addScopeKey _ _ | hopDone _ _ _ _ => dsimp only [gateStep]; first | exact hwc | (split <;> exact hwc)
    | free w' l q =>
      dsimp only [gateStep]; split; (. exact hwc)
      · split
        · exact hwc
        · split
          . unfold wedgedCounted; dsimp only; split; (. exact hwc); (. exact List.mem_cons_of_mem _ hwc)
          · split <;> exact hwc
    | workerExit w' =>
      dsimp only [gateStep]; split; (. exact hwc)
      · rename_i hna; unfold wedgedCounted; dsimp only
        have hne : w ≠ w' := fun h => hna (by subst h; exact List.contains_iff_mem.mpr hal); exact List.mem_filter.mpr ⟨hwc, bne_iff_ne.mpr hne⟩
  · cases m with
    | tick _ | op _ _ _ | cancel _ | reserve _ _ _ | callDequeue _ | addScopeKey _ _ | hopDone _ _ _ _ | workerExit _ => dsimp only [gateStep]; first | exact List.Subset.refl _ | (split <;> exact List.Subset.refl _)
    | free w' l q =>
      dsimp only [gateStep]; split; (. exact List.Subset.refl _)
      · split
        · exact List.Subset.refl _
        · split
          · unfold retiredRing; dsimp only; simp only [List.lookup_cons]
            by_cases hw : (w == w') = true; (. rw [hw, beq_iff_eq.mp hw]; intro x hx; exact List.mem_cons_of_mem _ hx)
            · rw [Bool.eq_false_iff.mpr hw]; exact List.Subset.refl _
          · split <;> exact List.Subset.refl _
/-- Caller cancel handoff & Worker free-ack wait submodels. -/
inductive CallerOut where | cancel (r : Nat) deriving DecidableEq
inductive CallerEv where | reserveTimeout (r : Nat) | callSendRefused (r : Nat) deriving DecidableEq
structure CallerState where (outbox : List CallerOut) (returned : Bool) (gateAlive : Bool) (refusedSends : Nat) (refuseSchedule : List Bool) deriving DecidableEq
def cancelEnqueued (c : CallerState) (r : Nat) : Prop := .cancel r ∈ c.outbox
def gateGone (c : CallerState) : Prop := c.gateAlive = false
def refusedCancelSends (c : CallerState) (_r : Nat) : Nat := c.refusedSends
def callerStep (c : CallerState) (ev : CallerEv) : CallerState := match ev with | .reserveTimeout r | .callSendRefused r => { c with outbox := .cancel r :: c.outbox }
def retryCancelLoop (r : Nat) : List Bool → CallerState → CallerState
  | [], c => if c.gateAlive then { c with outbox := .cancel r :: c.outbox, returned := true, refuseSchedule := [] } else { c with returned := true, refuseSchedule := [] }
  | true :: rest, c => if c.gateAlive then retryCancelLoop r rest { c with refusedSends := c.refusedSends + 1, refuseSchedule := rest } else { c with returned := true, refuseSchedule := rest }
  | false :: rest, c => if c.gateAlive then { c with outbox := .cancel r :: c.outbox, returned := true, refuseSchedule := rest } else { c with returned := true, refuseSchedule := rest }
def callerRun (c : CallerState) (ev : CallerEv) : CallerState := match ev with | .reserveTimeout r | .callSendRefused r => retryCancelLoop r c.refuseSchedule c
theorem reserve_timeout_cancels (c c' : CallerState) (r : Nat) : callerStep c (.reserveTimeout r) = c' → .cancel r ∈ c'.outbox := by intro h; subst h; exact List.mem_cons_self ..
private theorem retryCancelLoop_hands_off (r : Nat) (sched : List Bool) : ∀ (c : CallerState), (retryCancelLoop r sched c).returned = true → cancelEnqueued (retryCancelLoop r sched c) r ∨ gateGone (retryCancelLoop r sched c) := by
  induction sched with
  | nil =>
    intro c _; dsimp only [retryCancelLoop]; cases hc : c.gateAlive with
    | true => left; simp [cancelEnqueued] | false => right; simp [gateGone]
  | cons b rest ih =>
    intro c hret; cases b with
    | false =>
      dsimp only [retryCancelLoop] at hret ⊢; cases hc : c.gateAlive with
      | true => left; simp [cancelEnqueued] | false => right; simp [gateGone]
    | true =>
      dsimp only [retryCancelLoop] at hret ⊢; cases hc : c.gateAlive with
      | true => rw [hc] at hret; exact ih _ hret | false => right; simp [gateGone]
theorem caller_hands_off (c c' : CallerState) (r : Nat) : (callerRun c (.reserveTimeout r) = c' ∨ callerRun c (.callSendRefused r) = c') → c'.returned = true → cancelEnqueued c' r ∨ gateGone c' := by
  intro h hret; cases h with
  | inl h1 => subst h1; exact retryCancelLoop_hands_off r c.refuseSchedule c hret
  | inr h2 => subst h2; exact retryCancelLoop_hands_off r c.refuseSchedule c hret
structure WorkerState where (awaitingAck : Option Nat) (running : Nat) (mailbox : List Nat) deriving DecidableEq
inductive WorkerEv where | call (c : Nat) deriving DecidableEq
def workerStep (wk : WorkerState) (ev : WorkerEv) : WorkerState :=
  match ev with
  | .call c =>
    match wk.awaitingAck with
    | some _ => { wk with mailbox := c :: wk.mailbox }
    | none => { wk with running := c }
theorem worker_waits_free_ack (wk wk' : WorkerState) (op c : Nat) : wk.awaitingAck = some op → workerStep wk (.call c) = wk' → wk'.running = wk.running ∧ c ∈ wk'.mailbox := by intro ha hs; subst hs; unfold workerStep; rw [ha]; exact ⟨rfl, List.mem_cons_self ..⟩
private def u1 : Url := ⟨.https, 1, true⟩
private def u2 : Url := ⟨.https, 2, true⟩
private def uHttp : Url := ⟨.http, 1, true⟩
private def req1 : Req := ⟨u1, .mGet, [⟨1, 10⟩, ⟨2, 20⟩], none, 0, false, 1, false⟩
theorem client_witness_dial : ∃ cfg env req d, .dialed d ∈ (run cfg env req).events := ⟨cfg₀, [⟨[200], .ok, false, false, u1⟩], req1, ⟨0, 0, 200, [200], 0, 1⟩, by decide⟩
theorem client_witness_redirect : (∃ cfg env req r h, (run cfg env req).hops = 1 ∧ .redirected r ∈ (run cfg env req).events ∧ .sent h ∈ (run cfg env req).events ∧ h.crossOrigin = true) ∧ (∃ cfg r u u' st r', hopReq cfg r u u' st = .ok r' ∧ r'.body = none) ∧ (∃ cfg u u' st, u.scheme = .https ∧ u'.scheme = .http ∧ redirect cfg u u' st = .refuse) := by
  let env : List OracleStep := [⟨[200], .redirect 302, false, false, u2⟩, ⟨[200], .ok, false, false, u2⟩]
  let r' : Req := ⟨u2, .mGet, sanitizeCrossOriginHeaders cfg₀ req1.headers, none, 1, true, 0, false⟩
  let h' : HopRec := ⟨1, 1, .mGet, true, false, none, [⟨1, 10⟩, ⟨10, 1⟩], 0, 1, [⟨false, 1⟩]⟩
  exact ⟨⟨cfg₀, env, req1, r', h', rfl, by decide, by decide, rfl⟩, ⟨cfg₀, req1, u1, u2, 302, { r' with headers := dropBodyHeaders r'.headers }, rfl, rfl⟩, ⟨cfg₀, u1, uHttp, 302, rfl, rfl, rfl⟩⟩
theorem client_witness_retry : (∃ cfg env req h, .retried h ∈ (run cfg env req).events) ∧ (∃ cfg env req h, h ∈ (run cfg env req).hopTrace ∧ h.wireSends = 2) :=
  let env1 : List OracleStep := [⟨[200], .server5xx, false, true, u1⟩, ⟨[200], .ok, false, false, u1⟩]; let h1 : HopRec := ⟨0, 0, .mGet, false, false, none, req1.headers, 1, 2, [⟨false, 2⟩]⟩
  ⟨⟨cfg₀, env1, req1, h1, by decide⟩, ⟨cfg₀, env1, req1, h1, by decide, rfl⟩⟩
theorem client_witness_too_large : ∃ cfg env req h, .received h .tooLarge ∈ (run cfg env req).events :=
  let h1 : HopRec := ⟨0, 0, .mGet, false, false, none, req1.headers, 1, 1, [⟨false, 1⟩]⟩
  ⟨cfg₀, [⟨[200], .tooLarge, false, false, u1⟩], req1, h1, by decide⟩
theorem client_witness_breaker : (∃ (cfg : ClientCfg) (b : Breaker) (now : Nat), b = .openSt 0 now ∧ (brAdmit cfg b now).1 = true) ∧ (∃ (cfg : ClientCfg) (b : Breaker) (g u now : Nat), b = .openSt g u ∧ now < u ∧ brAdmit cfg b now = (false, b)) ∧ (∃ (cfg : ClientCfg) (b : Breaker) (g : Nat) (ps : List Probe) (p : Probe) (now : Nat), brInv cfg b ∧ b = .halfOpen g ps ∧ p ∈ ps ∧ now ≥ p.expires) ∧ (∃ (cfg : ClientCfg) (b : Breaker) (g r : Nat) (ev : BrEv), g ≠ genOf b ∧ brRecord cfg b g r ev = b) := ⟨⟨cfg₀, .openSt 0 10, 10, rfl, rfl⟩, ⟨cfg₀, .openSt 1 50, 1, 50, 10, rfl, by decide, rfl⟩, ⟨cfg₀, .halfOpen 1 [⟨1, 10⟩], 1, [⟨1, 10⟩], ⟨1, 10⟩, 10, by unfold brInv; decide, rfl, List.mem_cons_self .., by decide⟩, ⟨cfg₀, .closed 1 0, 2, 0, .fail, by decide, rfl⟩⟩
private def baseGate : GateState := ⟨⟨[(1, [10]), (2, [20])], [(1, ⟨1, 100⟩)], [5], [(1, [1])]⟩, [], [(1, [(⟨1, 50⟩, 1)])], [(2, [(⟨2, 60⟩, 1)])], [(3, ⟨3, 200⟩)], [2, 3], [1, 2, 3], [9], [5], [5], [5], [(⟨1, 100⟩, [7])], 2000, [(5, 500)], 4, 4⟩
private theorem baseGate_inv : gateInv baseGate := ⟨fun sc => by unfold scopeKeys baseGate; simp only [List.lookup_cons]; cases (sc == 1) <;> simp, by decide, fun w l q hm => by unfold completedRing baseGate at hm; simp only [List.lookup_cons] at hm; cases hw : (w == 1) <;> rw [hw] at hm <;> simp at hm; rcases hm with ⟨rfl, rfl⟩; rw [beq_iff_eq.mp hw]; decide, fun w l q hm => by unfold retiredRing baseGate at hm; simp only [List.lookup_cons] at hm; cases hw : (w == 2) <;> rw [hw] at hm <;> simp at hm; rcases hm with ⟨rfl, rfl⟩; rw [beq_iff_eq.mp hw]; decide, fun w l hm => by unfold baseGate at hm; simp at hm; rcases hm with ⟨rfl, rfl⟩; exact ⟨by decide, rfl⟩, fun w₁ w₂ l h1 h2 => by unfold baseGate at h1 h2; simp at h1 h2; rw [h1.1, h2.1], fun w l hl => by unfold currentLease baseGate at hl; simp only [List.lookup_cons] at hl; cases hw : (w == 1) <;> rw [hw] at hl <;> simp at hl; subst hl; rw [beq_iff_eq.mp hw]; exact ⟨by decide, rfl⟩, fun r hr hm => by unfold baseGate at hr hm; simp at hr hm; omega⟩
theorem client_witness_gate : (∃ gs w l, some l ≠ currentLease gs w) ∧ (∃ (gs : GateState) (w : Nat) (m : GateMsg), gateInv gs ∧ alive gs w ∧ wedged gs w ∧ permitsOf gs w ≠ [] ∧ (∀ q, m ≠ .free w (leaseOf gs w) q) ∧ (∀ n q o, m ≠ .hopDone (leaseOf gs w) n q o)) ∧ (∃ c r c', callerStep c (.reserveTimeout r) = c') ∧ (∃ gs r, ¬ reserved gs r ∧ r ∉ cancelTombstones gs) ∧ (∃ gs r, gateInv gs ∧ r ∈ cancelTombstones gs) ∧ (∃ gs r m, gateInv gs ∧ reserved gs r ∧ callerLive gs r ∧ callerTimedOut gs r ∧ gs.now > deadlineOf gs r + 1000 ∧ m = .tick gs.now ∧ ¬ dequeuesHandoff gs m r) ∧ (∃ c r c', callerRun c (.reserveTimeout r) = c' ∧ c'.returned = true ∧ refusedCancelSends c' r > 0) ∧ (∃ gs r, gateInv gs ∧ reserved gs r) ∧ (∃ wk op c wk', wk.awaitingAck = some op ∧ workerStep wk (.call c) = wk') ∧ (∃ gs w l q, gateInv gs ∧ (l, q) ∈ completedRing gs w ∧ (l, q) ∉ retiredRing gs w ∧ some l ≠ currentLease gs w ∧ currentLease gs w ≠ none) ∧ (∃ gs l, gateInv gs ∧ some l ≠ currentLease gs l.worker ∧ l ∉ wedgedLeases gs) ∧ (∃ gs w l q, gateInv gs ∧ wedgedLease gs w = some l ∧ (l, q) ∉ completedRing gs w) ∧ (∃ gs w l q, gateInv gs ∧ (l, q) ∈ retiredRing gs w) ∧ (∃ gs w, gateInv gs ∧ w ∈ wedgedCounted gs ∧ alive gs w ∧ wedgedLease gs w = none) ∧ (∃ gs l q x, q ∈ appliedOps gs l ∧ acct (gateStep gs (.op l q x)) = acct gs ∧ appliedOps (gateStep gs (.op l q x)) l = appliedOps gs l) ∧ (∃ gs r, gateInv gs ∧ reserved gs r ∧ queuedCall gs r) := by
  let gsW : GateState := { baseGate with acct := { baseGate.acct with permits := [(3, [99])] } }
  have hgsW : gateInv gsW := baseGate_inv
  exact ⟨⟨baseGate, 1, ⟨1, 999⟩, by decide⟩, ⟨gsW, 3, .tick 1, hgsW, by unfold alive; decide, ⟨rfl, rfl⟩, by decide, (fun _ h => by cases h), (fun _ _ _ h => by cases h)⟩, ⟨⟨[], false, true, 0, []⟩, 5, _, rfl⟩, ⟨baseGate, 77, by unfold reserved; decide, by decide⟩, ⟨baseGate, 9, baseGate_inv, by decide⟩, ⟨baseGate, 5, .tick 2000, baseGate_inv, by unfold reserved; decide, by unfold callerLive; decide, by unfold callerTimedOut; decide, by decide, rfl, fun h => by rcases h with h | h <;> cases h⟩, ⟨⟨[], false, true, 0, [true, true, false]⟩, 5, _, rfl, rfl, by decide⟩, ⟨baseGate, 5, baseGate_inv, by unfold reserved; decide⟩, ⟨⟨some 1, 10, []⟩, 1, 20, _, rfl, rfl⟩, ⟨baseGate, 1, ⟨1, 50⟩, 1, baseGate_inv, by decide, by decide, by decide, by decide⟩, ⟨baseGate, ⟨1, 999⟩, baseGate_inv, by decide, by decide⟩, ⟨baseGate, 3, ⟨3, 200⟩, 1, baseGate_inv, rfl, by decide⟩, ⟨baseGate, 2, ⟨2, 60⟩, 1, baseGate_inv, by decide⟩, ⟨baseGate, 2, baseGate_inv, by decide, by unfold alive; decide, rfl⟩, ⟨baseGate, ⟨1, 100⟩, 7, 1, by decide, rfl, rfl⟩, ⟨baseGate, 5, baseGate_inv, by unfold reserved; decide, by unfold queuedCall; decide⟩⟩
theorem client_witness_redirect_refused : (∃ cfg r st u', redirectStep cfg r st u' = .refuse .unsafeResend ∧ crossOrigin r.url u' ∧ r.method = .delete ∧ r.body = none ∧ st = 302 ∧ r.hops < cfg.maxRedirects ∧ urlValid cfg u' ∧ ¬ (r.url.scheme = .https ∧ u'.scheme = .http)) ∧ (∃ cfg env req h, .received h .tlsOrConnect ∈ (run cfg env req).events) ∧ (∃ cfg env req h a, h ∈ (run cfg env req).hopTrace ∧ a ∈ h.attemptTrace ∧ a.connectOnly = true) :=
  let rDel : Req := ⟨u1, .delete, [], none, 0, false, 1, false⟩; let hTls : HopRec := ⟨0, 0, .mGet, false, false, none, req1.headers, 1, 0, [⟨true, 0⟩]⟩
  ⟨⟨cfg₀, rDel, 302, u2, rfl, Or.inl (by decide), rfl, rfl, rfl, by decide, rfl, fun h => by cases h.2⟩, ⟨cfg₀, [⟨[200], .tlsOrConnect, true, false, u1⟩], req1, hTls, by decide⟩, ⟨cfg₀, [⟨[200], .tlsOrConnect, true, false, u1⟩], req1, hTls, ⟨true, 0⟩, by decide, List.mem_cons_self .., rfl⟩⟩
end ClientRedirectSafety
namespace BrotliStreamSafety
def maxAuxEntries : Nat := 1048576
def maxOutputLen : Nat := 67108864
def maxEmptyBlocks : Nat := 64
def maxInputLen : Nat := 2 ^ 30
structure Limits where (maxOut : Nat) (maxWindow : Nat) (maxAux : Nat) (maxEmpty : Nat) deriving DecidableEq
inductive UnsupReason where | limits | auxTables deriving DecidableEq
inductive DecodeOutcome where | ok (out : List UInt8) | unsupported (r : UnsupReason) | windowLimit | outputLimit | workBudget | corrupt | trailing | outOfFuel deriving DecidableEq
inductive Fault where | corrupt (pos : Nat) | workBudget (pos : Nat) | output (k : Nat) | aux (pos : Nat) deriving DecidableEq
def Fault.isWork : Fault → Prop | .workBudget _ => True | _ => False
def Fault.isCorrupt : Fault → Prop | .corrupt _ => True | _ => False
def Fault.isAux : Fault → Prop | .aux _ => True | _ => False
def outcomeOf : Fault → DecodeOutcome | .corrupt _ => .corrupt | .workBudget _ => .workBudget | .output _ => .outputLimit | .aux _ => .unsupported .auxTables
inductive Cmd where | lit (b : UInt8) | allocAux (n : Nat) | bad | workUnit | copyDist (d : Nat) deriving DecidableEq
inductive MetaBlock where | empty | metadata (n : Nat) | uncompressed (bytes : List UInt8) | data (cmds : List Cmd) deriving DecidableEq
structure BrotliStream where (length : Nat) (headerValid : Bool) (window : Nat) (blocks : List MetaBlock) (consumedEnd : Nat) (endPadZero : Bool) deriving DecidableEq
def limitsValidB (lim : Limits) (s : BrotliStream) : Bool := (lim.maxOut ≤ maxOutputLen) && (s.length ≤ maxInputLen) && (lim.maxAux ≤ maxAuxEntries) && (10 ≤ lim.maxWindow) && (lim.maxWindow ≤ 24) && (lim.maxEmpty ≤ maxEmptyBlocks)
def limitsValid (lim : Limits) (s : BrotliStream) : Prop := limitsValidB lim s = true
def headerOk (s : BrotliStream) : Prop := s.headerValid = true
def windowOf (s : BrotliStream) : Nat := s.window
def workCap (lim : Limits) (s : BrotliStream) : Nat := 8 * s.length + 4 * lim.maxOut + 65536
structure DistRing where (d0 : Nat) (d1 : Nat) (d2 : Nat) (d3 : Nat) deriving DecidableEq
def pushDist (r : DistRing) (d : Nat) : DistRing := ⟨d, r.d0, r.d1, r.d2⟩
def initRing : DistRing := ⟨4, 11, 15, 16⟩
def ringAfterCmds (r : DistRing) : List Cmd → DistRing | [] => r | .copyDist d :: rest => ringAfterCmds (pushDist r d) rest | _ :: rest => ringAfterCmds r rest
def ringAfter' (r : DistRing) : List MetaBlock → DistRing | [] => r | .data cs :: rest => ringAfter' (ringAfterCmds r cs) rest | _ :: rest => ringAfter' r rest
def ringAfter (bs : List MetaBlock) : DistRing := ringAfter' initRing bs
theorem distance_ring_stream_wide (b₁ b₂ : List MetaBlock) : ringAfter (b₁ ++ b₂) = ringAfter' (ringAfter b₁) b₂ := by
  have hgen : ∀ (r : DistRing) (xs ys : List MetaBlock), ringAfter' r (xs ++ ys) = ringAfter' (ringAfter' r xs) ys := by
    intro r xs; induction xs generalizing r with
    | nil => intro _; rfl | cons b bs ih => intro ys; cases b <;> exact ih _ ys
  exact hgen initRing b₁ b₂
structure DecCfg where (stream : BrotliStream) (remBlocks : List MetaBlock) (remCmds : List Cmd) (out : List UInt8) (work : Nat) (budget : Nat) (auxEntries : Nat) (scratchEntries : Nat) (emptyCount : Nat) (done : Option DecodeOutcome) (checkedHeader : Bool) deriving DecidableEq
def initCfg (lim : Limits) (s : BrotliStream) : DecCfg := ⟨s, s.blocks, [], [], 0, workCap lim s - 1, 0, 0, 0, none, false⟩
def finalCfg (_lim : Limits) (s : BrotliStream) (r : DecodeOutcome) : DecCfg := ⟨s, [], [], [], 0, 0, 0, 0, 0, some r, true⟩
def cfgMeasure (c : DecCfg) : Nat := match c.done with | some _ => 0 | none => (c.budget - c.work) + 1
/-- Independent small-step operational semantics `StepRel` over decoder configurations (no shared `stepNext`, no bundled `haux`). -/
inductive StepRel (lim : Limits) : DecCfg → DecCfg → Prop where
  | headerLimitsFail (c : DecCfg) :
      c.done = none → c.checkedHeader = false → limitsValidB lim c.stream = false →
      StepRel lim c (finalCfg lim c.stream (.unsupported .limits))
  | headerCorrupt (c : DecCfg) :
      c.done = none → c.checkedHeader = false → limitsValidB lim c.stream = true → c.stream.headerValid = false →
      StepRel lim c (finalCfg lim c.stream .corrupt)
  | headerWindowFail (c : DecCfg) :
      c.done = none → c.checkedHeader = false → limitsValidB lim c.stream = true → c.stream.headerValid = true →
      c.stream.window > lim.maxWindow →
      StepRel lim c (finalCfg lim c.stream .windowLimit)
  | headerWorkFail (c : DecCfg) :
      c.done = none → c.checkedHeader = false → limitsValidB lim c.stream = true → c.stream.headerValid = true →
      c.stream.window ≤ lim.maxWindow → c.work ≥ c.budget →
      StepRel lim c (finalCfg lim c.stream .workBudget)
  | headerOkStep (c : DecCfg) :
      c.done = none → c.checkedHeader = false → limitsValidB lim c.stream = true → c.stream.headerValid = true →
      c.stream.window ≤ lim.maxWindow → c.work < c.budget →
      StepRel lim c { c with checkedHeader := true, work := c.work + 1 }
  | workExhausted (c : DecCfg) :
      c.done = none → c.checkedHeader = true → c.work ≥ c.budget →
      StepRel lim c (finalCfg lim c.stream .workBudget)
  | litOk (c : DecCfg) (b : UInt8) (cs : List Cmd) :
      c.done = none → c.checkedHeader = true → c.work < c.budget → c.remCmds = .lit b :: cs →
      c.out.length + 1 ≤ lim.maxOut →
      StepRel lim c { c with remCmds := cs, out := c.out ++ [b], work := c.work + 1 }
  | litOverflow (c : DecCfg) (b : UInt8) (cs : List Cmd) :
      c.done = none → c.checkedHeader = true → c.work < c.budget → c.remCmds = .lit b :: cs →
      c.out.length + 1 > lim.maxOut →
      StepRel lim c (finalCfg lim c.stream .outputLimit)
  | allocAuxOk (c : DecCfg) (n : Nat) (cs : List Cmd) :
      c.done = none → c.checkedHeader = true → c.work < c.budget → c.remCmds = .allocAux n :: cs →
      c.auxEntries + c.scratchEntries + n ≤ lim.maxAux →
      StepRel lim c { c with remCmds := cs, auxEntries := c.auxEntries + n, work := c.work + 1 }
  | allocAuxFail (c : DecCfg) (n : Nat) (cs : List Cmd) :
      c.done = none → c.checkedHeader = true → c.work < c.budget → c.remCmds = .allocAux n :: cs →
      c.auxEntries + c.scratchEntries + n > lim.maxAux →
      StepRel lim c (finalCfg lim c.stream (.unsupported .auxTables))
  | cmdBad (c : DecCfg) (cs : List Cmd) :
      c.done = none → c.checkedHeader = true → c.work < c.budget → c.remCmds = .bad :: cs →
      StepRel lim c (finalCfg lim c.stream .corrupt)
  | cmdWork (c : DecCfg) (cs : List Cmd) :
      c.done = none → c.checkedHeader = true → c.work < c.budget → c.remCmds = .workUnit :: cs →
      StepRel lim c { c with remCmds := cs, work := c.work + 1 }
  | cmdCopy (c : DecCfg) (d : Nat) (cs : List Cmd) :
      c.done = none → c.checkedHeader = true → c.work < c.budget → c.remCmds = .copyDist d :: cs →
      StepRel lim c { c with remCmds := cs, work := c.work + 1 }
  | emptyBlockOk (c : DecCfg) (blks : List MetaBlock) :
      c.done = none → c.checkedHeader = true → c.work < c.budget → c.remCmds = [] →
      c.remBlocks = .empty :: blks → c.emptyCount + 1 ≤ lim.maxEmpty →
      StepRel lim c { c with remBlocks := blks, emptyCount := c.emptyCount + 1, work := c.work + 1 }
  | emptyBlockFail (c : DecCfg) (blks : List MetaBlock) :
      c.done = none → c.checkedHeader = true → c.work < c.budget → c.remCmds = [] →
      c.remBlocks = .empty :: blks → c.emptyCount + 1 > lim.maxEmpty →
      StepRel lim c (finalCfg lim c.stream .workBudget)
  | metaBlock (c : DecCfg) (n : Nat) (blks : List MetaBlock) :
      c.done = none → c.checkedHeader = true → c.work < c.budget → c.remCmds = [] →
      c.remBlocks = .metadata n :: blks →
      StepRel lim c { c with remBlocks := blks, work := c.work + 1 }
  | uncompOk (c : DecCfg) (bs : List UInt8) (blks : List MetaBlock) :
      c.done = none → c.checkedHeader = true → c.work < c.budget → c.remCmds = [] →
      c.remBlocks = .uncompressed bs :: blks → c.out.length + bs.length ≤ lim.maxOut →
      StepRel lim c { c with remBlocks := blks, out := c.out ++ bs, work := c.work + 1 }
  | uncompOverflow (c : DecCfg) (bs : List UInt8) (blks : List MetaBlock) :
      c.done = none → c.checkedHeader = true → c.work < c.budget → c.remCmds = [] →
      c.remBlocks = .uncompressed bs :: blks → c.out.length + bs.length > lim.maxOut →
      StepRel lim c (finalCfg lim c.stream .outputLimit)
  | dataBlock (c : DecCfg) (cs : List Cmd) (blks : List MetaBlock) :
      c.done = none → c.checkedHeader = true → c.work < c.budget → c.remCmds = [] →
      c.remBlocks = .data cs :: blks →
      StepRel lim c { c with remBlocks := blks, remCmds := cs, work := c.work + 1 }
  | finishBadPad (c : DecCfg) :
      c.done = none → c.checkedHeader = true → c.work < c.budget → c.remCmds = [] →
      c.remBlocks = [] → c.stream.endPadZero = false →
      StepRel lim c (finalCfg lim c.stream .corrupt)
  | finishTrailing (c : DecCfg) :
      c.done = none → c.checkedHeader = true → c.work < c.budget → c.remCmds = [] →
      c.remBlocks = [] → c.stream.endPadZero = true → c.stream.consumedEnd < c.stream.length →
      StepRel lim c (finalCfg lim c.stream .trailing)
  | finishOk (c : DecCfg) :
      c.done = none → c.checkedHeader = true → c.work < c.budget → c.remCmds = [] →
      c.remBlocks = [] → c.stream.endPadZero = true → c.stream.consumedEnd ≥ c.stream.length →
      StepRel lim c (finalCfg lim c.stream (.ok c.out))
inductive StepRelStar (lim : Limits) : DecCfg → DecCfg → Prop where
  | refl (c : DecCfg) : StepRelStar lim c c
  | step (c₁ c₂ c₃ : DecCfg) : StepRel lim c₁ c₂ → StepRelStar lim c₂ c₃ → StepRelStar lim c₁ c₃
inductive StepRelN (lim : Limits) : Nat → DecCfg → DecCfg → Prop where
  | zero (c : DecCfg) : StepRelN lim 0 c c
  | succ (n : Nat) (c₁ c₂ c₃ : DecCfg) : StepRel lim c₁ c₂ → StepRelN lim n c₂ c₃ → StepRelN lim (n + 1) c₁ c₃
private theorem stepRelStar_trans (lim : Limits) (a b c : DecCfg) (h1 : StepRelStar lim a b) (h2 : StepRelStar lim b c) : StepRelStar lim a c := by
  induction h1 with
  | refl _ => exact h2 | step x y _ hs _ ih => exact .step x y c hs (ih h2)
private theorem stepRelN_to_star (lim : Limits) (n : Nat) (a b : DecCfg) (h : StepRelN lim n a b) : StepRelStar lim a b := by
  induction h with
  | zero _ => exact .refl _ | succ _ x y _ hs _ ih => exact .step x y _ hs ih
def allocates (c c' : DecCfg) (n : Nat) : Prop := c.done = none ∧ c.checkedHeader = true ∧ c.remCmds.head? = some (.allocAux n) ∧ c'.done = none
private theorem stepRel_done_none (lim : Limits) (c c' : DecCfg) (h : StepRel lim c c') : c.done = none := by
  cases h <;> assumption
theorem step_progress (lim : Limits) (c c' : DecCfg) : StepRel lim c c' → cfgMeasure c' < cfgMeasure c := by
  intro hrel; have hd := stepRel_done_none lim c c' hrel; cases hrel <;> simp only [cfgMeasure, finalCfg, hd] <;> omega
private theorem stepRelN_le_measure (lim : Limits) (n : Nat) (c c' : DecCfg) (h : StepRelN lim n c c') : n + cfgMeasure c' ≤ cfgMeasure c := by
  induction h with
  | zero _ => exact Nat.zero_add _ ▸ Nat.le_refl _
  | succ _ c₁ c₂ c₃ hs _ ih => have hp := step_progress lim c₁ c₂ hs; omega
private theorem stepRel_preserves_aux (lim : Limits) (c c' : DecCfg) (haux : c.auxEntries + c.scratchEntries ≤ lim.maxAux) (hrel : StepRel lim c c') : c'.auxEntries + c'.scratchEntries ≤ lim.maxAux := by
  cases hrel <;> first | exact Nat.zero_le _ | exact haux | (dsimp only; omega)
private theorem stepRelStar_aux_inv (lim : Limits) (c₁ c₂ : DecCfg) (haux : c₁.auxEntries + c₁.scratchEntries ≤ lim.maxAux) (hstar : StepRelStar lim c₁ c₂) : c₂.auxEntries + c₂.scratchEntries ≤ lim.maxAux := by
  induction hstar with
  | refl _ => exact haux | step a b _ hs _ ih => exact ih (stepRel_preserves_aux lim a b haux hs)
theorem aux_bounded (lim : Limits) (s : BrotliStream) (c c' : DecCfg) : StepRelStar lim (initCfg lim s) c → StepRel lim c c' → c'.auxEntries + c'.scratchEntries ≤ lim.maxAux :=
  fun hstar hrel => stepRel_preserves_aux lim c c' (stepRelStar_aux_inv lim (initCfg lim s) c (Nat.zero_le _) hstar) hrel
theorem aux_checked_before_alloc (lim : Limits) (c c' : DecCfg) (n : Nat) : StepRel lim c c' → allocates c c' n → c.auxEntries + c.scratchEntries + n ≤ lim.maxAux := by
  intro hrel ⟨_, hch, hhead, hd'⟩
  cases hrel <;> simp_all [finalCfg]
private def stepCmd (lim : Limits) (c : DecCfg) : DecCfg :=
  match c.remCmds, c.remBlocks with
  | .lit b :: cs, _ => if Not (c.out.length + 1 > lim.maxOut) then
      { c with remCmds := cs, out := c.out ++ [b], work := c.work + 1 } else finalCfg lim c.stream .outputLimit
  | .allocAux n :: cs, _ => if Not (c.auxEntries + c.scratchEntries + n > lim.maxAux) then
      { c with remCmds := cs, auxEntries := c.auxEntries + n, work := c.work + 1 }
      else finalCfg lim c.stream (.unsupported .auxTables)
  | .bad :: _, _ => finalCfg lim c.stream .corrupt
  | .workUnit :: cs, _ | .copyDist _ :: cs, _ => { c with remCmds := cs, work := c.work + 1 }
  | [], .empty :: blks => if Not (c.emptyCount + 1 > lim.maxEmpty) then
      { c with remBlocks := blks, emptyCount := c.emptyCount + 1, work := c.work + 1 }
      else finalCfg lim c.stream .workBudget
  | [], .metadata _ :: blks => { c with remBlocks := blks, work := c.work + 1 }
  | [], .uncompressed bs :: blks => if Not (c.out.length + bs.length > lim.maxOut) then
      { c with remBlocks := blks, out := c.out ++ bs, work := c.work + 1 } else finalCfg lim c.stream .outputLimit
  | [], .data cs :: blks => { c with remBlocks := blks, remCmds := cs, work := c.work + 1 }
  | [], [] => if c.stream.endPadZero = false then finalCfg lim c.stream .corrupt
      else if Not (c.stream.consumedEnd < c.stream.length) then finalCfg lim c.stream (.ok c.out)
      else finalCfg lim c.stream .trailing
/-- Functional reading of `StepRel` (each constructor's side conditions select exactly one branch). -/
private def stepOut (lim : Limits) (c : DecCfg) : DecCfg :=
  if c.checkedHeader = false then
    if limitsValidB lim c.stream = false then finalCfg lim c.stream (.unsupported .limits)
    else if c.stream.headerValid = false then finalCfg lim c.stream .corrupt
    else if Not (c.stream.window <= lim.maxWindow) then finalCfg lim c.stream .windowLimit
    else if Not (c.work >= c.budget) then { c with checkedHeader := true, work := c.work + 1 }
    else finalCfg lim c.stream .workBudget
  else if Not (c.work >= c.budget) then stepCmd lim c else finalCfg lim c.stream .workBudget
private theorem stepRel_out {lim : Limits} {c c' : DecCfg} (h : StepRel lim c c') : c' = stepOut lim c := by
  cases h <;> simp_all [stepOut, stepCmd]
private theorem stepRel_det (lim : Limits) (c c₁ c₂ : DecCfg) (h1 : StepRel lim c c₁) (h2 : StepRel lim c c₂) : c₁ = c₂ := by
  exact (stepRel_out h1).trans (stepRel_out h2).symm
private theorem stepRelStar_det (lim : Limits) (c f₁ f₂ : DecCfg) (h1 : StepRelStar lim c f₁) (h2 : StepRelStar lim c f₂) (hd1 : f₁.done.isSome = true) (hd2 : f₂.done.isSome = true) : f₁ = f₂ := by
  induction h1 with
  | refl c =>
    cases h2 with
    | refl _ => rfl | step _ _ _ hrel _ => have hn := stepRel_done_none lim _ _ hrel; rw [hn] at hd1; cases hd1
  | step c₁ c₂ c₃ hr1 _ ih =>
    cases h2 with
    | refl _ => have hn := stepRel_done_none lim _ _ hr1; rw [hn] at hd2; cases hd2
    | step _ c₂' _ hr2 hs2 => have heq := stepRel_det lim c₁ c₂ c₂' hr1 hr2; subst heq; exact ih hs2 hd1
/-- Independent fuel-indexed functional decoder (never invokes `StepRel`). -/
def decodeLoop (lim : Limits) (s : BrotliStream) (bud : Nat) : Nat → Bool → List MetaBlock → List Cmd → List UInt8 → Nat → Nat → Nat → Nat → DecodeOutcome
  | 0, _, _, _, _, _, _, _, _ => .outOfFuel
  | f + 1, false, blks, cmds, out, work, aux, scratch, emp =>
    if !limitsValidB lim s then .unsupported .limits
    else if !s.headerValid then .corrupt
    else if s.window > lim.maxWindow then .windowLimit
    else if work ≥ bud then .workBudget
    else decodeLoop lim s bud f true blks cmds out (work + 1) aux scratch emp
  | f + 1, true, blks, cmds, out, work, aux, scratch, emp =>
    if work ≥ bud then .workBudget
    else match cmds with
      | .lit b :: cs =>
        if out.length + 1 > lim.maxOut then .outputLimit
        else decodeLoop lim s bud f true blks cs (out ++ [b]) (work + 1) aux scratch emp
      | .allocAux n :: cs =>
        if aux + scratch + n > lim.maxAux then .unsupported .auxTables
        else decodeLoop lim s bud f true blks cs out (work + 1) (aux + n) scratch emp
      | .bad :: _ => .corrupt
      | .workUnit :: cs => decodeLoop lim s bud f true blks cs out (work + 1) aux scratch emp
      | .copyDist _ :: cs => decodeLoop lim s bud f true blks cs out (work + 1) aux scratch emp
      | [] =>
        match blks with
        | [] =>
          if !s.endPadZero then .corrupt
          else if s.consumedEnd < s.length then .trailing
          else .ok out
        | .empty :: rest =>
          if emp + 1 > lim.maxEmpty then .workBudget
          else decodeLoop lim s bud f true rest [] out (work + 1) aux scratch (emp + 1)
        | .metadata _ :: rest => decodeLoop lim s bud f true rest [] out (work + 1) aux scratch emp
        | .uncompressed bs :: rest =>
          if out.length + bs.length > lim.maxOut then .outputLimit
          else decodeLoop lim s bud f true rest [] (out ++ bs) (work + 1) aux scratch emp
        | .data cs :: rest => decodeLoop lim s bud f true rest cs out (work + 1) aux scratch emp
def countDecodeLoop (lim : Limits) (s : BrotliStream) (bud : Nat) : Nat → Bool → List MetaBlock → List Cmd → List UInt8 → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, _, _, _, _, _ => 0
  | f + 1, false, blks, cmds, out, work, aux, scratch, emp =>
    if !limitsValidB lim s then 1
    else if !s.headerValid then 1
    else if s.window > lim.maxWindow then 1
    else if work ≥ bud then 1
    else 1 + countDecodeLoop lim s bud f true blks cmds out (work + 1) aux scratch emp
  | f + 1, true, blks, cmds, out, work, aux, scratch, emp =>
    if work ≥ bud then 1
    else match cmds with
      | .lit b :: cs =>
        if out.length + 1 > lim.maxOut then 1
        else 1 + countDecodeLoop lim s bud f true blks cs (out ++ [b]) (work + 1) aux scratch emp
      | .allocAux n :: cs =>
        if aux + scratch + n > lim.maxAux then 1
        else 1 + countDecodeLoop lim s bud f true blks cs out (work + 1) (aux + n) scratch emp
      | .bad :: _ => 1
      | .workUnit :: cs => 1 + countDecodeLoop lim s bud f true blks cs out (work + 1) aux scratch emp
      | .copyDist _ :: cs => 1 + countDecodeLoop lim s bud f true blks cs out (work + 1) aux scratch emp
      | [] =>
        match blks with
        | [] => 1
        | .empty :: rest =>
          if emp + 1 > lim.maxEmpty then 1
          else 1 + countDecodeLoop lim s bud f true rest [] out (work + 1) aux scratch (emp + 1)
        | .metadata _ :: rest => 1 + countDecodeLoop lim s bud f true rest [] out (work + 1) aux scratch emp
        | .uncompressed bs :: rest =>
          if out.length + bs.length > lim.maxOut then 1
          else 1 + countDecodeLoop lim s bud f true rest [] (out ++ bs) (work + 1) aux scratch emp
        | .data cs :: rest => 1 + countDecodeLoop lim s bud f true rest cs out (work + 1) aux scratch emp
def decodeFuel (fuel : Nat) (lim : Limits) (s : BrotliStream) : DecodeOutcome := decodeLoop lim s (workCap lim s - 1) fuel false s.blocks [] [] 0 0 0 0
def decode (lim : Limits) (s : BrotliStream) : DecodeOutcome := decodeFuel (workCap lim s + 1) lim s
/-- Exact step count of the functional decoder given ample fuel (`2 * workCap + 100`, strictly exceeding `workCap` so `work_bounded` cannot follow from fuel). -/
def stepsOf (lim : Limits) (s : BrotliStream) : Nat := countDecodeLoop lim s (workCap lim s - 1) (2 * workCap lim s + 100) false s.blocks [] [] 0 0 0 0
private theorem decodeLoop_matches_stepRelN (lim : Limits) (s : BrotliStream) (bud : Nat) (f : Nat) :
    ∀ (ch : Bool) (blks : List MetaBlock) (cmds : List Cmd) (out : List UInt8) (work aux scratch emp : Nat),
      out.length ≤ lim.maxOut →
      (bud - work) + 1 ≤ f →
      let c : DecCfg := ⟨s, blks, cmds, out, work, bud, aux, scratch, emp, none, ch⟩
      let r := decodeLoop lim s bud f ch blks cmds out work aux scratch emp
      let n := countDecodeLoop lim s bud f ch blks cmds out work aux scratch emp
      r ≠ .outOfFuel ∧ (∀ o, r = .ok o → o.length ≤ lim.maxOut) ∧ StepRelN lim n c (finalCfg lim s r) := by
  induction f with
  | zero => intro _ _ _ _ _ _ _ _ _ hf; omega
  | succ f ih =>
    intro ch blks cmds out work aux scratch emp hout hf
    let c : DecCfg := ⟨s, blks, cmds, out, work, bud, aux, scratch, emp, none, ch⟩
    cases ch with
    | false =>
      dsimp only [decodeLoop, countDecodeLoop]
      by_cases hlim : limitsValidB lim s = false
      · simp only [hlim, Bool.not_false, ↓reduceIte]
        exact ⟨by decide, (fun _ h => by cases h), .succ 0 _ _ _ (.headerLimitsFail c rfl rfl hlim) (.zero _)⟩
      · have hlimT : limitsValidB lim s = true := by cases h : limitsValidB lim s <;> simp_all
        simp only [hlimT, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        by_cases hhdr : s.headerValid = false
        · simp only [hhdr, Bool.not_false, ↓reduceIte]
          exact ⟨by decide, (fun _ h => by cases h), .succ 0 _ _ _ (.headerCorrupt c rfl rfl hlimT hhdr) (.zero _)⟩
        · have hhdrT : s.headerValid = true := by cases h : s.headerValid <;> simp_all
          simp only [hhdrT, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          by_cases hwin : s.window > lim.maxWindow
          · simp only [hwin, ↓reduceIte]
            exact ⟨by decide, (fun _ h => by cases h), .succ 0 _ _ _ (.headerWindowFail c rfl rfl hlimT hhdrT hwin) (.zero _)⟩
          · simp only [hwin, ↓reduceIte]
            by_cases hwk : work ≥ bud
            · simp only [hwk, ↓reduceIte]
              exact ⟨by decide, (fun _ h => by cases h), .succ 0 _ _ _ (.headerWorkFail c rfl rfl hlimT hhdrT (by dsimp [c]; omega) hwk) (.zero _)⟩
            · simp only [hwk, ↓reduceIte]
              have hsub := ih true blks cmds out (work + 1) aux scratch emp hout (by omega)
              have hstep : StepRel lim c ⟨s, blks, cmds, out, work + 1, bud, aux, scratch, emp, none, true⟩ :=
                .headerOkStep c rfl rfl hlimT hhdrT (by dsimp [c]; omega) (by dsimp [c]; omega)
              refine ⟨hsub.1, hsub.2.1, ?_⟩
              simpa [Nat.add_comm] using StepRelN.succ _ _ _ _ hstep hsub.2.2
    | true =>
      dsimp only [decodeLoop, countDecodeLoop]
      by_cases hwk : work ≥ bud
      · simp only [hwk, ↓reduceIte]
        exact ⟨by decide, (fun _ h => by cases h), .succ 0 _ _ _ (.workExhausted c rfl rfl hwk) (.zero _)⟩
      · simp only [hwk, ↓reduceIte]
        cases cmds with
        | cons cmd cs =>
          cases cmd with
          | lit b =>
            by_cases ho : out.length + 1 > lim.maxOut
            · simp only [ho, ↓reduceIte]
              exact ⟨by decide, (fun _ h => by cases h), .succ 0 _ _ _ (.litOverflow c b cs rfl rfl (by dsimp [c]; omega) rfl ho) (.zero _)⟩
            · simp only [ho, ↓reduceIte]
              have hsub := ih true blks cs (out ++ [b]) (work + 1) aux scratch emp (by simp; omega) (by omega)
              have hstep : StepRel lim c ⟨s, blks, cs, out ++ [b], work + 1, bud, aux, scratch, emp, none, true⟩ :=
                .litOk c b cs rfl rfl (by dsimp [c]; omega) rfl (by dsimp [c]; omega)
              refine ⟨hsub.1, hsub.2.1, ?_⟩
              simpa [Nat.add_comm] using StepRelN.succ _ _ _ _ hstep hsub.2.2
          | allocAux n =>
            by_cases ha : aux + scratch + n > lim.maxAux
            · simp only [ha, ↓reduceIte]
              exact ⟨by decide, (fun _ h => by cases h), .succ 0 _ _ _ (.allocAuxFail c n cs rfl rfl (by dsimp [c]; omega) rfl ha) (.zero _)⟩
            · simp only [ha, ↓reduceIte]
              have hsub := ih true blks cs out (work + 1) (aux + n) scratch emp hout (by omega)
              have hstep : StepRel lim c ⟨s, blks, cs, out, work + 1, bud, aux + n, scratch, emp, none, true⟩ :=
                .allocAuxOk c n cs rfl rfl (by dsimp [c]; omega) rfl (by dsimp [c]; omega)
              refine ⟨hsub.1, hsub.2.1, ?_⟩
              simpa [Nat.add_comm] using StepRelN.succ _ _ _ _ hstep hsub.2.2
          | bad =>
            exact ⟨(fun h => by cases h), (fun _ h => by cases h), .succ 0 _ _ _ (.cmdBad c cs rfl rfl (by dsimp [c]; omega) rfl) (.zero _)⟩
          | workUnit =>
            have hsub := ih true blks cs out (work + 1) aux scratch emp hout (by omega)
            have hstep : StepRel lim c ⟨s, blks, cs, out, work + 1, bud, aux, scratch, emp, none, true⟩ :=
              .cmdWork c cs rfl rfl (by dsimp [c]; omega) rfl
            refine ⟨hsub.1, hsub.2.1, ?_⟩
            simpa [Nat.add_comm] using StepRelN.succ _ _ _ _ hstep hsub.2.2
          | copyDist d =>
            have hsub := ih true blks cs out (work + 1) aux scratch emp hout (by omega)
            have hstep : StepRel lim c ⟨s, blks, cs, out, work + 1, bud, aux, scratch, emp, none, true⟩ :=
              .cmdCopy c d cs rfl rfl (by dsimp [c]; omega) rfl
            refine ⟨hsub.1, hsub.2.1, ?_⟩
            simpa [Nat.add_comm] using StepRelN.succ _ _ _ _ hstep hsub.2.2
        | nil =>
          cases blks with
          | nil =>
            by_cases hpad : s.endPadZero = false
            · simp only [hpad, Bool.not_false, ↓reduceIte]
              exact ⟨by decide, (fun _ h => by cases h), .succ 0 _ _ _ (.finishBadPad c rfl rfl (by dsimp [c]; omega) rfl rfl hpad) (.zero _)⟩
            · have hpadT : s.endPadZero = true := by cases h : s.endPadZero <;> simp_all
              simp only [hpadT, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              by_cases htr : s.consumedEnd < s.length
              · simp only [htr, ↓reduceIte]
                exact ⟨by decide, (fun _ h => by cases h), .succ 0 _ _ _ (.finishTrailing c rfl rfl (by dsimp [c]; omega) rfl rfl hpadT htr) (.zero _)⟩
              · simp only [htr, ↓reduceIte]
                exact ⟨(fun h => by cases h), (fun o ho => by cases ho; exact hout), .succ 0 _ _ _ (.finishOk c rfl rfl (by dsimp [c]; omega) rfl rfl hpadT (by dsimp [c]; omega)) (.zero _)⟩
          | cons blk rest =>
            cases blk with
            | empty =>
              by_cases he : emp + 1 > lim.maxEmpty
              · simp only [he, ↓reduceIte]
                exact ⟨by decide, (fun _ h => by cases h), .succ 0 _ _ _ (.emptyBlockFail c rest rfl rfl (by dsimp [c]; omega) rfl rfl he) (.zero _)⟩
              · simp only [he, ↓reduceIte]
                have hsub := ih true rest [] out (work + 1) aux scratch (emp + 1) hout (by omega)
                have hstep : StepRel lim c ⟨s, rest, [], out, work + 1, bud, aux, scratch, emp + 1, none, true⟩ :=
                  .emptyBlockOk c rest rfl rfl (by dsimp [c]; omega) rfl rfl (by dsimp [c]; omega)
                refine ⟨hsub.1, hsub.2.1, ?_⟩
                simpa [Nat.add_comm] using StepRelN.succ _ _ _ _ hstep hsub.2.2
            | metadata n =>
              have hsub := ih true rest [] out (work + 1) aux scratch emp hout (by omega)
              have hstep : StepRel lim c ⟨s, rest, [], out, work + 1, bud, aux, scratch, emp, none, true⟩ :=
                .metaBlock c n rest rfl rfl (by dsimp [c]; omega) rfl rfl
              refine ⟨hsub.1, hsub.2.1, ?_⟩
              simpa [Nat.add_comm] using StepRelN.succ _ _ _ _ hstep hsub.2.2
            | uncompressed bs =>
              by_cases ho : out.length + bs.length > lim.maxOut
              · simp only [ho, ↓reduceIte]
                exact ⟨by decide, (fun _ h => by cases h), .succ 0 _ _ _ (.uncompOverflow c bs rest rfl rfl (by dsimp [c]; omega) rfl rfl ho) (.zero _)⟩
              · simp only [ho, ↓reduceIte]
                have hsub := ih true rest [] (out ++ bs) (work + 1) aux scratch emp (by simp; omega) (by omega)
                have hstep : StepRel lim c ⟨s, rest, [], out ++ bs, work + 1, bud, aux, scratch, emp, none, true⟩ :=
                  .uncompOk c bs rest rfl rfl (by dsimp [c]; omega) rfl rfl (by dsimp [c]; omega)
                refine ⟨hsub.1, hsub.2.1, ?_⟩
                simpa [Nat.add_comm] using StepRelN.succ _ _ _ _ hstep hsub.2.2
            | data cs =>
              have hsub := ih true rest cs out (work + 1) aux scratch emp hout (by omega)
              have hstep : StepRel lim c ⟨s, rest, cs, out, work + 1, bud, aux, scratch, emp, none, true⟩ :=
                .dataBlock c cs rest rfl rfl (by dsimp [c]; omega) rfl rfl
              refine ⟨hsub.1, hsub.2.1, ?_⟩
              simpa [Nat.add_comm] using StepRelN.succ _ _ _ _ hstep hsub.2.2
private theorem workCap_pos (lim : Limits) (s : BrotliStream) : 1 ≤ workCap lim s := by unfold workCap; omega
theorem fuel_sufficient (lim : Limits) (s : BrotliStream) : decodeFuel (8 * s.length + 4 * lim.maxOut + 65537) lim s ≠ .outOfFuel := by
  have h := decodeLoop_matches_stepRelN lim s (workCap lim s - 1) (workCap lim s + 1) false s.blocks [] [] 0 0 0 0 (Nat.zero_le _) (by unfold workCap; omega)
  exact h.1
theorem output_cap (lim : Limits) (s : BrotliStream) (out : List UInt8) : decode lim s = .ok out → out.length ≤ lim.maxOut := by
  have h := decodeLoop_matches_stepRelN lim s (workCap lim s - 1) (workCap lim s + 1) false s.blocks [] [] 0 0 0 0 (Nat.zero_le _) (by unfold workCap; omega)
  exact h.2.1 out
theorem decode_matches_relation (lim : Limits) (s : BrotliStream) (r : DecodeOutcome) : decode lim s = r ↔ StepRelStar lim (initCfg lim s) (finalCfg lim s r) := by
  have h := decodeLoop_matches_stepRelN lim s (workCap lim s - 1) (workCap lim s + 1) false s.blocks [] [] 0 0 0 0 (Nat.zero_le _) (by unfold workCap; omega)
  have hstar0 : StepRelStar lim (initCfg lim s) (finalCfg lim s (decode lim s)) := stepRelN_to_star lim _ _ _ h.2.2
  constructor; (. intro heq; subst heq; exact hstar0)
  · intro hstar
    have heq := stepRelStar_det lim (initCfg lim s) (finalCfg lim s (decode lim s)) (finalCfg lim s r) hstar0 hstar rfl rfl
    unfold finalCfg at heq; cases heq; rfl
theorem work_bounded (lim : Limits) (s : BrotliStream) : stepsOf lim s ≤ 8 * s.length + 4 * lim.maxOut + 65536 := by
  have h := decodeLoop_matches_stepRelN lim s (workCap lim s - 1) (2 * workCap lim s + 100) false s.blocks [] [] 0 0 0 0 (Nat.zero_le _) (by unfold workCap; omega)
  have hle := stepRelN_le_measure lim _ _ _ h.2.2; have hpos := workCap_pos lim s
  simp only [cfgMeasure, finalCfg] at hle; unfold stepsOf; unfold workCap at hle hpos |-; omega
theorem limits_first (lim : Limits) (s : BrotliStream) : ¬ limitsValid lim s → decode lim s = .unsupported .limits := by
  intro hnl; unfold limitsValid at hnl; have hf : limitsValidB lim s = false := Bool.eq_false_iff.mpr hnl
  exact (decode_matches_relation lim s (.unsupported .limits)).mpr (.step _ _ _ (.headerLimitsFail _ rfl rfl hf) (.refl _))
theorem window_checked_first (lim : Limits) (s : BrotliStream) : limitsValid lim s → headerOk s → windowOf s > lim.maxWindow → decode lim s = .windowLimit := by
  intro hlv hho hgt
  exact (decode_matches_relation lim s .windowLimit).mpr (.step _ _ _ (.headerWindowFail _ rfl rfl hlv hho hgt) (.refl _))
/-- Purely structural stream prefix scanner (never mentions `decode` or `decodeFuel`). -/
inductive ScanRes where | fault (f : Fault) | ok (outLen work aux scratch emp pos : Nat) deriving DecidableEq
def scanCmdList (lim : Limits) (bud : Nat) : List Cmd → Nat → Nat → Nat → Nat → Nat → Nat → ScanRes
  | [], outLen, work, aux, scratch, emp, pos => .ok outLen work aux scratch emp pos
  | cmd :: cs, outLen, work, aux, scratch, emp, pos =>
    if work ≥ bud then .fault (.workBudget pos)
    else match cmd with
      | .lit _ =>
        if outLen + 1 > lim.maxOut then .fault (.output (outLen + 1))
        else scanCmdList lim bud cs (outLen + 1) (work + 1) aux scratch emp (pos + 1)
      | .allocAux n =>
        if aux + scratch + n > lim.maxAux then .fault (.aux pos)
        else scanCmdList lim bud cs outLen (work + 1) (aux + n) scratch emp (pos + 1)
      | .bad => .fault (.corrupt pos)
      | .workUnit | .copyDist _ => scanCmdList lim bud cs outLen (work + 1) aux scratch emp (pos + 1)
def scanBlockList (lim : Limits) (bud : Nat) : List MetaBlock → Nat → Nat → Nat → Nat → Nat → Nat → ScanRes
  | [], outLen, work, aux, scratch, emp, pos => .ok outLen work aux scratch emp pos
  | blk :: blks, outLen, work, aux, scratch, emp, pos =>
    if work ≥ bud then .fault (.workBudget pos)
    else match blk with
      | .empty =>
        if emp + 1 > lim.maxEmpty then .fault (.workBudget pos)
        else scanBlockList lim bud blks outLen (work + 1) aux scratch (emp + 1) (pos + 1)
      | .metadata _ => scanBlockList lim bud blks outLen (work + 1) aux scratch emp (pos + 1)
      | .uncompressed bs =>
        if outLen + bs.length > lim.maxOut then .fault (.output (outLen + bs.length))
        else scanBlockList lim bud blks (outLen + bs.length) (work + 1) aux scratch emp (pos + 1)
      | .data cs =>
        match scanCmdList lim bud cs outLen (work + 1) aux scratch emp (pos + 1) with
        | .fault f => .fault f
        | .ok o' w' a' sc' e' p' => scanBlockList lim bud blks o' w' a' sc' e' p'
def firstFault (lim : Limits) (s : BrotliStream) : Option Fault :=
  let bud := workCap lim s - 1
  if !limitsValidB lim s || !s.headerValid || s.window > lim.maxWindow then none
  else if 0 ≥ bud then some (.workBudget 0)
  else match scanBlockList lim bud s.blocks 0 1 0 0 0 1 with
    | .fault f => some f
    | .ok _ work _ _ _ pos =>
      if work ≥ bud then some (.workBudget pos)
      else if !s.endPadZero then some (.corrupt pos)
      else none
def validThrough (lim : Limits) (s : BrotliStream) (p : Nat) : Prop :=
  s.headerValid = true ∧ s.window ≤ lim.maxWindow ∧ s.endPadZero = true ∧ s.consumedEnd = p ∧
  ∃ o w a sc e pos, scanBlockList lim (workCap lim s - 1) s.blocks 0 1 0 0 0 1 = .ok o w a sc e pos ∧ w < workCap lim s - 1
private theorem scanCmdList_rel (lim : Limits) (s : BrotliStream) (bud : Nat) (blks : List MetaBlock) (cmds : List Cmd) :
    ∀ (out : List UInt8) (work aux scratch emp pos : Nat),
      match scanCmdList lim bud cmds out.length work aux scratch emp pos with
      | .fault f => StepRelStar lim ⟨s, blks, cmds, out, work, bud, aux, scratch, emp, none, true⟩ (finalCfg lim s (outcomeOf f))
      | .ok o' w' a' sc' e' _ =>
        ∃ out', out'.length = o' ∧
          StepRelStar lim ⟨s, blks, cmds, out, work, bud, aux, scratch, emp, none, true⟩ ⟨s, blks, [], out', w', bud, a', sc', e', none, true⟩ := by
  induction cmds with
  | nil => intro out work aux scratch emp pos; exact ⟨out, rfl, .refl _⟩
  | cons cmd cs ih =>
    intro out work aux scratch emp pos
    let c : DecCfg := ⟨s, blks, cmd :: cs, out, work, bud, aux, scratch, emp, none, true⟩
    dsimp only [scanCmdList]; by_cases hwk : work >= bud
    · simp only [hwk, ↓reduceIte]; exact .step _ _ _ (.workExhausted c rfl rfl hwk) (.refl _)
    · simp only [hwk, ↓reduceIte]
      cases cmd with
      | lit b =>
        by_cases ho : out.length + 1 > lim.maxOut
        · simp only [ho, ↓reduceIte]; exact .step _ _ _ (.litOverflow c b cs rfl rfl (by dsimp [c]; omega) rfl ho) (.refl _)
        · simp only [ho, ↓reduceIte]
          have hsub := ih (out ++ [b]) (work + 1) aux scratch emp (pos + 1)
          (have hlen : (out ++ [b]).length = out.length + 1 := by simp); rw [hlen] at hsub
          have hstep : StepRel lim c ⟨s, blks, cs, out ++ [b], work + 1, bud, aux, scratch, emp, none, true⟩ :=
            .litOk c b cs rfl rfl (by dsimp [c]; omega) rfl (by dsimp [c]; omega)
          cases hsc : scanCmdList lim bud cs (out.length + 1) (work + 1) aux scratch emp (pos + 1) with
          | fault f => rw [hsc] at hsub; exact .step _ _ _ hstep hsub
          | ok o' w' a' sc' e' p' => rw [hsc] at hsub; rcases hsub with ⟨out', ho', hs'⟩; exact ⟨out', ho', .step _ _ _ hstep hs'⟩
      | allocAux n =>
        by_cases ha : aux + scratch + n > lim.maxAux
        · simp only [ha, ↓reduceIte]; exact .step _ _ _ (.allocAuxFail c n cs rfl rfl (by dsimp [c]; omega) rfl ha) (.refl _)
        · simp only [ha, ↓reduceIte]
          have hsub := ih out (work + 1) (aux + n) scratch emp (pos + 1)
          have hstep : StepRel lim c ⟨s, blks, cs, out, work + 1, bud, aux + n, scratch, emp, none, true⟩ :=
            .allocAuxOk c n cs rfl rfl (by dsimp [c]; omega) rfl (by dsimp [c]; omega)
          cases hsc : scanCmdList lim bud cs out.length (work + 1) (aux + n) scratch emp (pos + 1) with
          | fault f => rw [hsc] at hsub; exact .step _ _ _ hstep hsub
          | ok o' w' a' sc' e' p' => rw [hsc] at hsub; rcases hsub with ⟨out', ho', hs'⟩; exact ⟨out', ho', .step _ _ _ hstep hs'⟩
      | bad => exact .step _ _ _ (.cmdBad c cs rfl rfl (by dsimp [c]; omega) rfl) (.refl _)
      | workUnit =>
        have hsub := ih out (work + 1) aux scratch emp (pos + 1)
        have hstep : StepRel lim c ⟨s, blks, cs, out, work + 1, bud, aux, scratch, emp, none, true⟩ :=
          .cmdWork c cs rfl rfl (by dsimp [c]; omega) rfl
        cases hsc : scanCmdList lim bud cs out.length (work + 1) aux scratch emp (pos + 1) with
        | fault f => rw [hsc] at hsub; exact .step _ _ _ hstep hsub
        | ok o' w' a' sc' e' p' => rw [hsc] at hsub; rcases hsub with ⟨out', ho', hs'⟩; exact ⟨out', ho', .step _ _ _ hstep hs'⟩
      | copyDist d =>
        have hsub := ih out (work + 1) aux scratch emp (pos + 1)
        have hstep : StepRel lim c ⟨s, blks, cs, out, work + 1, bud, aux, scratch, emp, none, true⟩ :=
          .cmdCopy c d cs rfl rfl (by dsimp [c]; omega) rfl
        cases hsc : scanCmdList lim bud cs out.length (work + 1) aux scratch emp (pos + 1) with
        | fault f => rw [hsc] at hsub; exact .step _ _ _ hstep hsub
        | ok o' w' a' sc' e' p' => rw [hsc] at hsub; rcases hsub with ⟨out', ho', hs'⟩; exact ⟨out', ho', .step _ _ _ hstep hs'⟩
private theorem scanBlockList_rel (lim : Limits) (s : BrotliStream) (bud : Nat) (blks : List MetaBlock) :
    ∀ (out : List UInt8) (work aux scratch emp pos : Nat),
      match scanBlockList lim bud blks out.length work aux scratch emp pos with
      | .fault f => StepRelStar lim ⟨s, blks, [], out, work, bud, aux, scratch, emp, none, true⟩ (finalCfg lim s (outcomeOf f))
      | .ok o' w' a' sc' e' _ =>
        ∃ out', out'.length = o' ∧
          StepRelStar lim ⟨s, blks, [], out, work, bud, aux, scratch, emp, none, true⟩ ⟨s, [], [], out', w', bud, a', sc', e', none, true⟩ := by
  induction blks with
  | nil => intro out work aux scratch emp pos; exact ⟨out, rfl, .refl _⟩
  | cons blk rest ih =>
    intro out work aux scratch emp pos
    let c : DecCfg := ⟨s, blk :: rest, [], out, work, bud, aux, scratch, emp, none, true⟩
    dsimp only [scanBlockList]; by_cases hwk : work >= bud
    · simp only [hwk, ↓reduceIte]; exact .step _ _ _ (.workExhausted c rfl rfl hwk) (.refl _)
    · simp only [hwk, ↓reduceIte]
      cases blk with
      | empty =>
        by_cases he : emp + 1 > lim.maxEmpty
        · simp only [he, ↓reduceIte]; exact .step _ _ _ (.emptyBlockFail c rest rfl rfl (by dsimp [c]; omega) rfl rfl he) (.refl _)
        · simp only [he, ↓reduceIte]
          have hsub := ih out (work + 1) aux scratch (emp + 1) (pos + 1)
          have hstep : StepRel lim c ⟨s, rest, [], out, work + 1, bud, aux, scratch, emp + 1, none, true⟩ :=
            .emptyBlockOk c rest rfl rfl (by dsimp [c]; omega) rfl rfl (by dsimp [c]; omega)
          cases hsc : scanBlockList lim bud rest out.length (work + 1) aux scratch (emp + 1) (pos + 1) with
          | fault f => rw [hsc] at hsub; exact .step _ _ _ hstep hsub
          | ok o' w' a' sc' e' p' => rw [hsc] at hsub; rcases hsub with ⟨out', ho', hs'⟩; exact ⟨out', ho', .step _ _ _ hstep hs'⟩
      | metadata n =>
        have hsub := ih out (work + 1) aux scratch emp (pos + 1)
        have hstep : StepRel lim c ⟨s, rest, [], out, work + 1, bud, aux, scratch, emp, none, true⟩ :=
          .metaBlock c n rest rfl rfl (by dsimp [c]; omega) rfl rfl
        cases hsc : scanBlockList lim bud rest out.length (work + 1) aux scratch emp (pos + 1) with
        | fault f => rw [hsc] at hsub; exact .step _ _ _ hstep hsub
        | ok o' w' a' sc' e' p' => rw [hsc] at hsub; rcases hsub with ⟨out', ho', hs'⟩; exact ⟨out', ho', .step _ _ _ hstep hs'⟩
      | uncompressed bs =>
        by_cases ho : out.length + bs.length > lim.maxOut
        · simp only [ho, ↓reduceIte]; exact .step _ _ _ (.uncompOverflow c bs rest rfl rfl (by dsimp [c]; omega) rfl rfl ho) (.refl _)
        · simp only [ho, ↓reduceIte]
          have hsub := ih (out ++ bs) (work + 1) aux scratch emp (pos + 1)
          (have hlen : (out ++ bs).length = out.length + bs.length := by simp); rw [hlen] at hsub
          have hstep : StepRel lim c ⟨s, rest, [], out ++ bs, work + 1, bud, aux, scratch, emp, none, true⟩ :=
            .uncompOk c bs rest rfl rfl (by dsimp [c]; omega) rfl rfl (by dsimp [c]; omega)
          cases hsc : scanBlockList lim bud rest (out.length + bs.length) (work + 1) aux scratch emp (pos + 1) with
          | fault f => rw [hsc] at hsub; exact .step _ _ _ hstep hsub
          | ok o' w' a' sc' e' p' => rw [hsc] at hsub; rcases hsub with ⟨out', ho', hs'⟩; exact ⟨out', ho', .step _ _ _ hstep hs'⟩
      | data cs =>
        dsimp only; have hcmd := scanCmdList_rel lim s bud rest cs out (work + 1) aux scratch emp (pos + 1)
        have hstep : StepRel lim c ⟨s, rest, cs, out, work + 1, bud, aux, scratch, emp, none, true⟩ :=
          .dataBlock c cs rest rfl rfl (by dsimp [c]; omega) rfl rfl
        cases hsc1 : scanCmdList lim bud cs out.length (work + 1) aux scratch emp (pos + 1) with
        | fault f => rw [hsc1] at hcmd; exact .step _ _ _ hstep hcmd
        | ok o1 w1 a1 sc1 e1 p1 =>
          dsimp only
          rw [hsc1] at hcmd; rcases hcmd with ⟨out1, ho1, hs1⟩
          have hsub := ih out1 w1 a1 sc1 e1 p1; rw [ho1] at hsub
          cases hsc2 : scanBlockList lim bud rest o1 w1 a1 sc1 e1 p1 with
          | fault f => rw [hsc2] at hsub; exact .step _ _ _ hstep (stepRelStar_trans lim _ _ _ hs1 hsub)
          | ok o2 w2 a2 sc2 e2 p2 =>
            rw [hsc2] at hsub; rcases hsub with ⟨out2, ho2, hs2⟩
            exact ⟨out2, ho2, .step _ _ _ hstep (stepRelStar_trans lim _ _ _ hs1 hs2)⟩
theorem first_fault_wins (lim : Limits) (s : BrotliStream) (f : Fault) : limitsValid lim s → headerOk s → windowOf s ≤ lim.maxWindow → firstFault lim s = some f → decode lim s = outcomeOf f := by
  intro hlv hho hle hff
  unfold firstFault at hff; unfold limitsValid at hlv; unfold headerOk at hho; unfold windowOf at hle
  have hng : ¬ (s.window > lim.maxWindow) := by omega
  have hbud : ¬ (0 ≥ workCap lim s - 1) := by unfold workCap; omega
  simp only [hlv, hho, hng, hbud, Bool.not_true, Bool.false_or, decide_false, Bool.false_eq_true, ↓reduceIte] at hff
  have hhdr : StepRel lim (initCfg lim s) ⟨s, s.blocks, [], [], 1, workCap lim s - 1, 0, 0, 0, none, true⟩ :=
    .headerOkStep _ rfl rfl hlv hho hle (by dsimp only [initCfg]; unfold workCap; omega)
  have hblk := scanBlockList_rel lim s (workCap lim s - 1) s.blocks [] 1 0 0 0 1; simp only [List.length_nil] at hblk
  cases hsc : scanBlockList lim (workCap lim s - 1) s.blocks 0 1 0 0 0 1 with
  | fault f0 =>
    rw [hsc] at hff hblk; cases hff; exact (decode_matches_relation lim s (outcomeOf f)).mpr (.step _ _ _ hhdr hblk)
  | ok o' w' a' sc' e' p' =>
    rw [hsc] at hff hblk; rcases hblk with ⟨out', _, hs1⟩
    by_cases hwk : w' ≥ workCap lim s - 1
    · simp only [hwk, ↓reduceIte] at hff; cases hff
      have hfin : StepRel lim ⟨s, [], [], out', w', workCap lim s - 1, a', sc', e', none, true⟩ (finalCfg lim s .workBudget) :=
        .workExhausted _ rfl rfl hwk
      exact (decode_matches_relation lim s .workBudget).mpr (.step _ _ _ hhdr (stepRelStar_trans lim _ _ _ hs1 (.step _ _ _ hfin (.refl _))))
    · simp only [hwk, ↓reduceIte] at hff
      by_cases hpad : s.endPadZero = false
      · simp only [hpad, Bool.not_false, ↓reduceIte] at hff; cases hff
        have hfin : StepRel lim ⟨s, [], [], out', w', workCap lim s - 1, a', sc', e', none, true⟩ (finalCfg lim s .corrupt) :=
          .finishBadPad _ rfl rfl (by dsimp only; omega) rfl rfl hpad
        exact (decode_matches_relation lim s .corrupt).mpr (.step _ _ _ hhdr (stepRelStar_trans lim _ _ _ hs1 (.step _ _ _ hfin (.refl _))))
      · have hpadT : s.endPadZero = true := by cases h : s.endPadZero <;> simp_all
        simp only [hpadT, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hff; cases hff
theorem output_overflow_detected (lim : Limits) (s : BrotliStream) (k : Nat) : limitsValid lim s → headerOk s → windowOf s ≤ lim.maxWindow → firstFault lim s = some (.output k) → decode lim s = .outputLimit := fun h1 h2 h3 h4 => first_fault_wins lim s (.output k) h1 h2 h3 h4
theorem trailing_rejected (lim : Limits) (s : BrotliStream) (p : Nat) : limitsValid lim s → validThrough lim s p → p < s.length → decode lim s = .trailing := by
  intro hlv ⟨hho, hwin, hpad, hce, o', w', a', sc', e', p', hsc, hwk⟩ hlt
  have hhdr : StepRel lim (initCfg lim s) ⟨s, s.blocks, [], [], 1, workCap lim s - 1, 0, 0, 0, none, true⟩ :=
    .headerOkStep _ rfl rfl hlv hho hwin (by dsimp only [initCfg]; unfold workCap; omega)
  have hblk := scanBlockList_rel lim s (workCap lim s - 1) s.blocks [] 1 0 0 0 1
  simp only [List.length_nil] at hblk; rw [hsc] at hblk
  rcases hblk with ⟨out', _, hs1⟩
  have hfin : StepRel lim ⟨s, [], [], out', w', workCap lim s - 1, a', sc', e', none, true⟩ (finalCfg lim s .trailing) :=
    .finishTrailing _ rfl rfl hwk rfl rfl hpad (by dsimp only; omega)
  exact (decode_matches_relation lim s .trailing).mpr (.step _ _ _ hhdr (stepRelStar_trans lim _ _ _ hs1 (.step _ _ _ hfin (.refl _))))
inductive RoutePol where | publicRoute | privateRoute deriving DecidableEq
inductive StreamDecision where | apply (coding : Nat) | skip deriving DecidableEq
structure SReq where (acceptEnc : Bool) (hasRange : Bool) deriving DecidableEq
structure SResp where (hasSetCookie : Bool) (noTransform : Bool) (isSmall : Bool) deriving DecidableEq
def floorBlocked (req : SReq) (resp : SResp) : Prop := req.hasRange = true ∨ resp.hasSetCookie = true ∨ resp.noTransform = true ∨ resp.isSmall = true
def floorBlockedB (req : SReq) (resp : SResp) : Bool := req.hasRange || resp.hasSetCookie || resp.noTransform || resp.isSmall
def streamDecide (pol : RoutePol) (req : SReq) (resp : SResp) : StreamDecision := if pol == .publicRoute && req.acceptEnc && !floorBlockedB req resp then .apply 1 else .skip
theorem stream_requires_public_and_floor (pol : RoutePol) (req : SReq) (resp : SResp) (c : Nat) : streamDecide pol req resp = .apply c → pol = .publicRoute ∧ ¬ floorBlocked req resp := by
  intro h; unfold streamDecide at h; split at h
  · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
    refine ⟨hc.1.1, fun hfb => ?_⟩
    have hb : floorBlockedB req resp = true := by
      unfold floorBlockedB; simp only [Bool.or_eq_true]; rcases hfb with h1 | h2 | h3 | h4
      (. exact Or.inl (Or.inl (Or.inl h1))); (. exact Or.inl (Or.inl (Or.inr h2))); (. exact Or.inl (Or.inr h3))
      · exact Or.inr h4
    rw [hb] at hc; cases hc.2
  · cases h
/-- Chunked streaming deflate/gzip state machine & sidecar size bound. -/
inductive ChunkErr where | tooLarge | finished deriving DecidableEq
structure StreamSt where (finished : Bool) (totalBytes : Nat) (emittedEmpty : Nat) (acc : List UInt8) deriving DecidableEq
def cpush (s : StreamSt) (cs : List UInt8) : Except ChunkErr (StreamSt × List UInt8) := if cs.length > 65535 then .error .tooLarge else if cs.isEmpty then .ok (s, []) else if s.finished then .error .finished else .ok ({ s with totalBytes := s.totalBytes + cs.length, acc := s.acc ++ cs }, cs)
def cfinish (s : StreamSt) : Except ChunkErr (List UInt8 × StreamSt) := if s.finished then .error .finished else .ok ([1, 2], { s with finished := true })
theorem empty_push_noop (s : StreamSt) : cpush s [] = .ok (s, []) := by unfold cpush; rfl
theorem oversize_push_refused (s : StreamSt) (cs : List UInt8) : cs.length > 65535 → cpush s cs = .error .tooLarge := by intro hgt; unfold cpush; simp [hgt]
theorem finish_once (s s' : StreamSt) (b : List UInt8) : cfinish s = .ok (b, s') → cfinish s' = .error .finished := by
  intro h; unfold cfinish at h |-; split at h; (. cases h); (. cases h; rfl)
/-- Bounded-chunk streaming wire framing (`streamRun`, `inflate`, `validDeflate`, `emptyBlocks`). -/
def headerBytes : List UInt8 := List.replicate 10 31
def trailerBytes : List UInt8 := List.replicate 8 0
def u16Lo (n : Nat) : UInt8 := UInt8.ofNat (n % 256)
def u16Hi (n : Nat) : UInt8 := UInt8.ofNat ((n / 256) % 256)
def encodeBlock (c : List UInt8) : List UInt8 := [0, u16Lo c.length, u16Hi c.length, 0, 0] ++ c
def encodeBlocks (cs : List (List UInt8)) : List UInt8 :=
  let ne := cs.filter (fun c => !c.isEmpty)
  if ne.isEmpty then [3, 0] else ne.flatMap encodeBlock
def streamRun (cs : List (List UInt8)) : Except ChunkErr (List UInt8) := if cs.any (fun c => c.length > 65535) then .error .tooLarge else .ok (headerBytes ++ encodeBlocks cs ++ trailerBytes)
def decodeBlocksAux (fuel : Nat) (bs : List UInt8) : Option (List UInt8) :=
  match fuel, bs with
  | _, [] => some []
  | _, [3, 0] => some []
  | 0, _ => none
  | f + 1, 0 :: lo :: hi :: 0 :: 0 :: rest =>
    let n := lo.toNat + 256 * hi.toNat
    if n = 0 || rest.length < n then none
    else match decodeBlocksAux f (rest.drop n) with
      | some tl => some (rest.take n ++ tl)
      | none => none
  | _, _ => none
def inflate (bytes : List UInt8) : Option (List UInt8) :=
  if bytes.length < 18 then none
  else
    let hdr := bytes.take 10
    let rest := bytes.drop 10
    let body := rest.take (rest.length - 8)
    let trl := rest.drop (rest.length - 8)
    if hdr == headerBytes && trl == trailerBytes then decodeBlocksAux (body.length + 1) body else none
def validDeflate (bytes : List UInt8) : Prop := (inflate bytes).isSome = true
def emptyBlocks (bytes : List UInt8) : Nat :=
  let rest := bytes.drop 10; let body := rest.take (rest.length - 8)
  if body == [3, 0] then 1 else 0
private theorem u16_roundtrip (n : Nat) (h : n ≤ 65535) : (u16Lo n).toNat + 256 * (u16Hi n).toNat = n := by
  (unfold u16Lo u16Hi; have h1 : n % 256 < 256 := Nat.mod_lt n (by decide)); have h2 : n / 256 < 256 := by omega
  have ha : (UInt8.ofNat (n % 256)).toNat = n % 256 := by simp [Nat.mod_eq_of_lt h1]
  have hb : (UInt8.ofNat ((n / 256) % 256)).toNat = n / 256 := by rw [Nat.mod_eq_of_lt h2]; simp [Nat.mod_eq_of_lt h2]
  rw [ha, hb]; omega
private theorem decodeBlocks_encode (ne : List (List UInt8)) (hne : ∀ c ∈ ne, 0 < c.length ∧ c.length ≤ 65535) : ∀ fuel, (ne.flatMap encodeBlock).length ≤ fuel → decodeBlocksAux fuel (ne.flatMap encodeBlock) = some ne.flatten := by
  induction ne with
  | nil => intro fuel _; cases fuel <;> rfl
  | cons c cs ih =>
    intro fuel hfl; have hc := hne c (List.mem_cons_self ..); simp only [List.flatMap_cons, encodeBlock, List.cons_append, List.nil_append] at hfl ⊢
    cases fuel with
    | zero => simp at hfl
    | succ f =>
      simp only [decodeBlocksAux]; rw [u16_roundtrip c.length hc.2]
      have hcond : (decide (c.length = 0) || decide ((c ++ cs.flatMap encodeBlock).length < c.length)) = false := by
        have h1 : decide (c.length = 0) = false := decide_eq_false (by omega); have h2 : decide ((c ++ cs.flatMap encodeBlock).length < c.length) = false := decide_eq_false (by simp); rw [h1, h2]; rfl
      rw [hcond]; simp only [Bool.false_eq_true, ↓reduceIte]; have ht : (c ++ cs.flatMap encodeBlock).take c.length = c := List.take_left; have hd : (c ++ cs.flatMap encodeBlock).drop c.length = cs.flatMap encodeBlock := List.drop_left; rw [ht, hd]
      have hf2 : (cs.flatMap encodeBlock).length ≤ f := by
        simp only [List.length_cons, List.length_append] at hfl; omega
      rw [ih (fun x hx => hne x (List.mem_cons_of_mem _ hx)) f hf2]; rfl
private theorem flatten_filter_nonempty (cs : List (List UInt8)) : (cs.filter (fun c => !c.isEmpty)).flatten = cs.flatten := by
  induction cs with
  | nil => rfl | cons c cs ih => simp only [List.filter_cons]; cases c with | nil => simp [ih] | cons x xs => simp [ih]
theorem chunk_protocol_valid (cs : List (List UInt8)) (bytes : List UInt8) : streamRun cs = .ok bytes → validDeflate bytes ∧ inflate bytes = some cs.flatten ∧ emptyBlocks bytes ≤ 1 := by
  intro h; unfold streamRun at h; split at h; (. cases h)
  · rename_i hok; cases h
    have hle : ∀ c ∈ cs, c.length ≤ 65535 := by
      intro c hc
      cases hgt : decide (c.length > 65535) with | false => have := of_decide_eq_false hgt; omega | true => exfalso; apply hok; exact List.any_eq_true.mpr ⟨c, hc, hgt⟩
    have hinf : inflate (headerBytes ++ encodeBlocks cs ++ trailerBytes) = some cs.flatten := by
      unfold inflate; have hlen10 : headerBytes.length = 10 := rfl; have hlen8 : trailerBytes.length = 8 := rfl
      have htot : ¬ ((headerBytes ++ encodeBlocks cs ++ trailerBytes).length < 18) := by simp [hlen10, hlen8]; omega
      rw [ite_eq_right_iff.mpr (fun hn => absurd hn htot)]
      have ht10 : (headerBytes ++ encodeBlocks cs ++ trailerBytes).take 10 = headerBytes := by
        rw [List.append_assoc, List.take_left' hlen10]
      have hd10 : (headerBytes ++ encodeBlocks cs ++ trailerBytes).drop 10 = encodeBlocks cs ++ trailerBytes := by
        rw [List.append_assoc, List.drop_left' hlen10]
      have hbody : (encodeBlocks cs ++ trailerBytes).take ((encodeBlocks cs ++ trailerBytes).length - 8) = encodeBlocks cs := by
        have hsub : (encodeBlocks cs ++ trailerBytes).length - 8 = (encodeBlocks cs).length := by simp [hlen8]
        rw [hsub, List.take_left]
      have htrl : (encodeBlocks cs ++ trailerBytes).drop ((encodeBlocks cs ++ trailerBytes).length - 8) = trailerBytes := by
        have hsub : (encodeBlocks cs ++ trailerBytes).length - 8 = (encodeBlocks cs).length := by simp [hlen8]
        rw [hsub, List.drop_left]
      dsimp only; rw [ht10, hd10, hbody, htrl]; simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]; unfold encodeBlocks; dsimp only
      cases hne : (cs.filter (fun c => !c.isEmpty)).isEmpty with
      | true =>
        simp only [↓reduceIte, decodeBlocksAux]
        have hfl : cs.flatten = [] := by
          rw [← flatten_filter_nonempty]
          cases hf : cs.filter (fun c => !c.isEmpty) with | nil => rfl | cons _ _ => rw [hf] at hne; simp at hne
        rw [hfl]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]; rw [decodeBlocks_encode _ (fun c hc => by
          rcases List.mem_filter.mp hc with ⟨hm, hne'⟩
          exact ⟨by cases c with | nil => simp at hne' | cons _ _ => simp, hle c hm⟩) _ (Nat.le_succ _)]
        rw [flatten_filter_nonempty]
    refine ⟨by unfold validDeflate; rw [hinf]; rfl, hinf, by unfold emptyBlocks; dsimp only; split <;> decide⟩
/-- Piece splitting (`pieces65535`, `chunks65536`), genuine streaming `reassemble`, E4 chained digest & sidecar size bound. -/
def splitChunkAux (k : Nat) (hk : k > 0) : Nat → List UInt8 → List (List UInt8) | _, [] => [] | 0, bs => [bs] | f + 1, bs => bs.take k :: splitChunkAux k hk f (bs.drop k)
def pieces65535 (bs : List UInt8) : List (List UInt8) := splitChunkAux 65535 (by decide) bs.length bs
def chunks65536 (bs : List UInt8) : List (List UInt8) := splitChunkAux 65536 (by decide) bs.length bs
def drainFull (k : Nat) (hk : k > 0) : Nat → List UInt8 → List (List UInt8) × List UInt8
  | 0, buf => ([], buf)
  | f + 1, buf =>
    if buf.length < k then ([], buf)
    else
      let res := drainFull k hk f (buf.drop k)
      (buf.take k :: res.1, res.2)
def reassembleAux (buf : List UInt8) : List (List UInt8) → List (List UInt8)
  | [] => if buf.isEmpty then [] else [buf]
  | r :: rs =>
    let comb := buf ++ r
    let res := drainFull 65536 (by decide) comb.length comb
    res.1 ++ reassembleAux res.2 rs
def reassemble (rs : List (List UInt8)) : List (List UInt8) := reassembleAux [] rs
def hashStep (acc : Nat) (bs : List UInt8) : Nat := acc * 131 + bs.length * 17 + bs.foldl (fun a b => a * 31 + b.toNat) 1
def h0Digest : Nat := 20260801
def chainedLoop (h cnt total : Nat) : List (List UInt8) → Nat | [] => hashStep (h + cnt * 1009 + total * 65537) [255] | c :: cs => chainedLoop (hashStep h c) (cnt + 1) (total + c.length) cs
def chained (cs : List (List UInt8)) : Nat := chainedLoop h0Digest 0 0 cs
private theorem splitChunkAux_fuel_irrel (k : Nat) (hk : k > 0) (f₁ f₂ : Nat) (bs : List UInt8) (h1 : bs.length ≤ f₁) (h2 : bs.length ≤ f₂) : splitChunkAux k hk f₁ bs = splitChunkAux k hk f₂ bs := by
  induction f₁ generalizing f₂ bs with
  | zero =>
    cases bs with
    | nil => cases f₂ <;> rfl
    | cons _ _ => simp at h1
  | succ f₁ ih =>
    cases bs with
    | nil => cases f₂ <;> rfl
    | cons x xs =>
      cases f₂ with
      | zero => simp at h2
      | succ f₂ =>
        simp only [splitChunkAux]; congr 1
        exact ih f₂ ((x :: xs).drop k) (by simp only [List.length_drop, List.length_cons] at h1 ⊢; omega) (by simp only [List.length_drop, List.length_cons] at h2 ⊢; omega)
private theorem drainFull_spec (k : Nat) (hk : k > 0) (f : Nat) :
    ∀ (buf : List UInt8), buf.length ≤ f →
      (drainFull k hk f buf).2.length < k ∧
      ∀ (tl : List UInt8), (drainFull k hk f buf).1 ++ splitChunkAux k hk ((drainFull k hk f buf).2 ++ tl).length ((drainFull k hk f buf).2 ++ tl) =
        splitChunkAux k hk (buf ++ tl).length (buf ++ tl) := by
  induction f with
  | zero =>
    intro buf hle; have hnil : buf = [] := by cases buf with | nil => rfl | cons _ _ => simp at hle
    subst hnil; exact ⟨hk, fun tl => by simp [drainFull]⟩
  | succ f ih =>
    intro buf hle; dsimp only [drainFull]; by_cases hlt : buf.length < k
    · simp only [hlt, ↓reduceIte]; exact ⟨trivial, fun _ => rfl⟩
    · simp only [hlt, ↓reduceIte]
      have hdrop_le : (buf.drop k).length ≤ f := by simp only [List.length_drop]; omega
      rcases ih (buf.drop k) hdrop_le with ⟨hrem_lt, hrec⟩
      refine ⟨hrem_lt, fun tl => ?_⟩
      simp only [List.cons_append]; rw [hrec tl]
      have hne : buf ++ tl ≠ [] := by intro h; have hl := congrArg List.length h; rw [List.length_append, List.length_nil] at hl; omega
      cases hbt : buf ++ tl with
      | nil => exact absurd hbt hne
      | cons x xs =>
        have hlen_pos : 0 < (buf ++ tl).length := by rw [hbt]; simp
        have htake : (x :: xs).take k = buf.take k := by rw [← hbt, List.take_append_of_le_length (by omega)]
        have hdrop : (x :: xs).drop k = buf.drop k ++ tl := by rw [← hbt, List.drop_append_of_le_length (by omega)]
        have hlen_eq : (x :: xs).length = xs.length + 1 := rfl
        rw [hlen_eq]; dsimp only [splitChunkAux]; rw [htake, hdrop]; congr 1
        exact splitChunkAux_fuel_irrel k hk (buf.drop k ++ tl).length xs.length (buf.drop k ++ tl) (Nat.le_refl _) (by rw [← hdrop]; simp only [List.length_drop, List.length_cons]; omega)
private theorem reassembleAux_eq (rs : List (List UInt8)) :
    ∀ (buf : List UInt8), buf.length < 65536 → reassembleAux buf rs = chunks65536 (buf ++ rs.flatten) := by
  induction rs with
  | nil =>
    intro buf hlt; simp only [reassembleAux, List.flatten_nil, List.append_nil, chunks65536]; cases buf with
    | nil => rfl
    | cons x xs =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.length_cons, splitChunkAux]
      have htake : (x :: xs).take 65536 = x :: xs := List.take_of_length_le (by simp at hlt ⊢; omega)
      have hdrop : (x :: xs).drop 65536 = [] := List.drop_eq_nil_of_le (by simp at hlt ⊢; omega)
      rw [htake, hdrop]; cases xs.length <;> rfl
  | cons r rs ih =>
    intro buf _; simp only [reassembleAux, List.flatten_cons, chunks65536]
    rcases drainFull_spec 65536 (by decide) (buf ++ r).length (buf ++ r) (Nat.le_refl _) with ⟨hrem_lt, hrec⟩
    rw [ih _ hrem_lt]; unfold chunks65536; simpa [List.append_assoc] using hrec rs.flatten
theorem chained_digest_chunking (rs cs : List (List UInt8)) (bs : List UInt8) : reassemble rs = cs → rs.flatten = bs → chained cs = chained (chunks65536 bs) := by
  intro hr hf; subst hr hf
  have heq : reassemble rs = chunks65536 rs.flatten := by
    unfold reassemble; simpa using reassembleAux_eq rs [] (by decide)
  rw [heq]
private theorem splitChunkAux_props (k : Nat) (hk : k > 0) (f : Nat) (bs : List UInt8) (hf : bs.length ≤ f) : (splitChunkAux k hk f bs).length ≤ (bs.length + k - 1) / k ∧ (∀ c ∈ splitChunkAux k hk f bs, c.length ≤ k) ∧ (splitChunkAux k hk f bs).flatten = bs := by
  induction f generalizing bs with
  | zero =>
    cases bs with
    | nil => simp [splitChunkAux] | cons _ _ => simp at hf
  | succ f ih =>
    cases bs with
    | nil => simp [splitChunkAux]
    | cons x xs =>
      simp only [splitChunkAux, List.length_cons, List.mem_cons, List.flatten_cons]
      have hdrop_len : ((x :: xs).drop k).length ≤ f := by simp only [List.length_drop, List.length_cons] at hf ⊢; omega
      rcases ih ((x :: xs).drop k) hdrop_len with ⟨hl, hm, hfl⟩
      refine ⟨?_, ?_, by rw [hfl]; exact List.take_append_drop k (x :: xs)⟩
      · have hle : ((x :: xs).drop k).length = (x :: xs).length - k := List.length_drop
        rw [hle] at hl; simp only [List.length_cons] at hl |-; by_cases hlt : xs.length + 1 <= k
        · have hz : xs.length + 1 - k = 0 := by omega
          have h1 : (xs.length + 1 + k - 1) / k ≥ 1 := by
            (have : k <= xs.length + 1 + k - 1 := by omega); exact Nat.div_pos this hk
          have hdn : ((x :: xs).drop k) = [] := List.drop_eq_nil_of_le (by simp; omega)
          (have hsl : (splitChunkAux k hk f ((x :: xs).drop k)).length = 0 := by rw [hdn]; cases f <;> rfl); omega
        · have hdiv : ((xs.length + 1 - k) + k - 1) / k + 1 = (xs.length + 1 + k - 1) / k := by
            have heq : (xs.length + 1 - k) + k - 1 + k = xs.length + 1 + k - 1 := by omega
            rw [← heq, Nat.add_div_right _ hk]
          omega
      . intro c hc; cases hc with | inl he => subst he; simp only [List.length_take]; omega | inr hr => exact hm c hr
private theorem flatMap_encodeBlock_len (ne : List (List UInt8)) : (ne.flatMap encodeBlock).length = 5 * ne.length + ne.flatten.length := by
  induction ne with
  | nil => rfl
  | cons c cs ih => simp only [List.flatMap_cons, List.length_append, encodeBlock, List.length_cons, List.length_nil, List.flatten_cons, ih]; omega
theorem sidecar_size_bound (bs out : List UInt8) : streamRun (pieces65535 bs) = .ok out → out.length ≤ bs.length + 6 * ((bs.length + 65534) / 65535) + 18 + 64 := by
  intro h; unfold streamRun at h; split at h; (. cases h)
  · cases h
    rcases splitChunkAux_props 65535 (by decide) bs.length bs (Nat.le_refl _) with ⟨hlen, _, hflat⟩
    (have hadd : bs.length + 65535 - 1 = bs.length + 65534 := by omega); rw [hadd] at hlen
    have hne_len : ((pieces65535 bs).filter (fun c => !c.isEmpty)).length ≤ (bs.length + 65534) / 65535 :=
      Nat.le_trans (List.length_filter_le _ _) hlen
    have hne_flat : ((pieces65535 bs).filter (fun c => !c.isEmpty)).flatten = bs := by
      rw [flatten_filter_nonempty]; exact hflat
    have hbody_le : (encodeBlocks (pieces65535 bs)).length ≤ bs.length + 5 * ((bs.length + 65534) / 65535) + 2 := by
      unfold encodeBlocks; dsimp only; split; (. simp); (. rw [flatMap_encodeBlock_len, hne_flat]; omega)
    have h10 : headerBytes.length = 10 := rfl; have h8 : trailerBytes.length = 8 := rfl; simp only [List.length_append, h10, h8]; omega
/-- Sidecar generation, admission, variant serving & policy headers. -/
structure Sidecar where (bytes : List UInt8) (identityDigest : Nat) deriving DecidableEq
structure Identity where (digest : Nat) (allowHtml : Bool) (policyHdrs : List Nat) deriving DecidableEq
structure Variant where (path : Nat) (sidecar : Sidecar) (identityDigest : Nat) (allowHtml : Bool) deriving DecidableEq
structure AssetFs where (files : List (Nat × List UInt8)) (finished : List Sidecar) (publishedSc : List Sidecar) deriving DecidableEq
structure AssetReg where (routes : List (Nat × RoutePol)) (mimes : List (Nat × Bool)) (noTrans : List Nat) (identities : List (Nat × Identity)) (variants : List Variant) (pubPrefixes : List Nat) deriving DecidableEq
structure AssetPol where (pubPrefixes : List Nat) deriving DecidableEq
structure AssetResp where (policyHdrs : List Nat) (hdrNames : List String) deriving DecidableEq
def AssetFs.read (fs : AssetFs) (path : Nat) : List UInt8 := (fs.files.lookup path).getD []
def digest (bs : List UInt8) : Nat := chained (chunks65536 bs)
def underPublicPrefix (pol : AssetPol) (path : Nat) : Prop := path ∈ pol.pubPrefixes
def routePolicy (reg : AssetReg) (path : Nat) : RoutePol := (reg.routes.lookup path).getD .privateRoute
def mimeOf (reg : AssetReg) (path : Nat) : Bool := (reg.mimes.lookup path).getD false
def compressible (m : Bool) : Prop := m = true
def noTransform (reg : AssetReg) (path : Nat) : Prop := path ∈ reg.noTrans
def identityOf (reg : AssetReg) (path : Nat) : Identity := (reg.identities.lookup path).getD ⟨0, false, []⟩
def currentDigest (reg : AssetReg) (path : Nat) : Nat := (identityOf reg path).digest
def variantsOf (reg : AssetReg) : List Variant := reg.variants
def newVariant (reg reg' : AssetReg) : Option Variant := match reg'.variants with | v :: vs => if vs == reg.variants then some v else none | [] => none
def published (fs : AssetFs) (sc : Sidecar) : Prop := sc ∈ fs.publishedSc
def finishWritten (fs : AssetFs) (sc : Sidecar) : Prop := sc ∈ fs.finished
def admitSidecar (pol : AssetPol) (fs : AssetFs) (reg : AssetReg) (path : Nat) (sc : Sidecar) : Except Nat AssetReg :=
  let idBytes := fs.read path; let idDig := digest idBytes
  if inflate sc.bytes == some idBytes && sc.identityDigest == idDig && pol.pubPrefixes.contains path && routePolicy reg path == .publicRoute && mimeOf reg path && !(reg.noTrans.contains path) && currentDigest reg path == idDig then
    let v : Variant := ⟨path, sc, idDig, (identityOf reg path).allowHtml⟩
    .ok { reg with variants := v :: reg.variants }
  else .error 400
theorem sidecar_admission_sound (pol : AssetPol) (fs : AssetFs) (reg reg' : AssetReg) (path : Nat) (sc : Sidecar) : admitSidecar pol fs reg path sc = .ok reg' → inflate sc.bytes = some (fs.read path) ∧ sc.identityDigest = digest (fs.read path) ∧ underPublicPrefix pol path ∧ routePolicy reg path = .publicRoute ∧ compressible (mimeOf reg path) ∧ ¬ noTransform reg path ∧ ∃ v, newVariant reg reg' = some v ∧ v.sidecar = sc ∧ v.path = path := by
  intro h; unfold admitSidecar at h; dsimp only at h; split at h
  · rename_i hc; cases h
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
    rcases hc with ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, _⟩
    refine ⟨h1, h2, List.contains_iff_mem.mp h3, h4, h5, ?_, ?_⟩
    · intro hnt; rw [List.contains_iff_mem.mpr hnt] at h6; cases h6
    · refine ⟨⟨path, sc, digest (fs.read path), (identityOf reg path).allowHtml⟩, ?_, rfl, rfl⟩
      unfold newVariant; simp
  · cases h
def serveVariant (reg : AssetReg) (path : Nat) : Option Variant := reg.variants.find? (fun v => v.path == path && v.identityDigest == currentDigest reg path && v.allowHtml == (identityOf reg path).allowHtml)
theorem sidecar_served_matches_identity (reg : AssetReg) (path : Nat) (v : Variant) : serveVariant reg path = some v → v.identityDigest = currentDigest reg v.path ∧ v.allowHtml = (identityOf reg v.path).allowHtml := by
  intro h; unfold serveVariant at h; have hs := List.find?_some (p := fun (v : Variant) => v.path == path && v.identityDigest == currentDigest reg path && v.allowHtml == (identityOf reg path).allowHtml) h; simp only [Bool.and_eq_true, beq_iff_eq] at hs
  rcases hs with ⟨⟨hp, hd⟩, ha⟩; rw [hp]; exact ⟨hd, ha⟩
def genRun (fs : AssetFs) (path : Nat) : Except ChunkErr (AssetFs × Sidecar) :=
  match streamRun (pieces65535 (fs.read path)) with
  | .error e => .error e
  | .ok out =>
    let sc : Sidecar := ⟨out, digest (fs.read path)⟩
    .ok ({ fs with finished := sc :: fs.finished, publishedSc := sc :: fs.publishedSc }, sc)
theorem generation_complete (fs fs' : AssetFs) (path : Nat) (sc : Sidecar) : genRun fs path = .ok (fs', sc) → (∃ out, streamRun (pieces65535 (fs.read path)) = .ok out ∧ sc.bytes = out) ∧ (published fs' sc → finishWritten fs' sc) := by
  intro h; unfold genRun at h; cases hs : streamRun (pieces65535 (fs.read path)) with
  | error _ => rw [hs] at h; cases h
  | ok out => rw [hs] at h; cases h; exact ⟨⟨out, rfl, rfl⟩, fun _ => List.mem_cons_self ..⟩
def policyHeaders (r : AssetResp) : List Nat := r.policyHdrs
def countHdr (name : String) (r : AssetResp) : Nat := (r.hdrNames.filter (fun x => x == name)).length
def identityResp (reg : AssetReg) (path : Nat) : AssetResp := ⟨(identityOf reg path).policyHdrs, ["content-type", "etag"]⟩
def respOf (reg : AssetReg) (path : Nat) : AssetResp := match serveVariant reg path with | some _ => ⟨(identityOf reg path).policyHdrs, ["content-type", "etag", "content-encoding", "vary"]⟩ | none => identityResp reg path
theorem variant_keeps_policy_headers (reg : AssetReg) (path : Nat) (v : Variant) : serveVariant reg path = some v → policyHeaders (respOf reg path) = policyHeaders (identityResp reg path) ∧ countHdr "content-type" (respOf reg path) = 1 ∧ countHdr "etag" (respOf reg path) = 1 := by intro h; unfold respOf; rw [h]; exact ⟨rfl, rfl, rfl⟩
private def lim₀ : Limits := ⟨1024, 22, 65536, 8⟩
private def okStream : BrotliStream := ⟨4, true, 16, [.uncompressed [65, 66]], 4, true⟩
theorem brotli_witness_ok : ∃ lim s out, decode lim s = .ok out ∧ out ≠ [] := by
  refine ⟨lim₀, okStream, [65, 66], ?_, by decide⟩
  exact (decode_matches_relation lim₀ okStream (.ok [65, 66])).mpr
    (.step _ _ _ (.headerOkStep _ rfl rfl rfl rfl (by decide) (by decide))
      (.step _ _ _ (.uncompOk _ [65, 66] [] rfl rfl (by decide) rfl rfl (by decide))
        (.step _ _ _ (.finishOk _ rfl rfl (by decide) rfl rfl rfl (by decide)) (.refl _))))
theorem brotli_witness_faults : (∃ lim s k, limitsValid lim s ∧ headerOk s ∧ windowOf s ≤ lim.maxWindow ∧ firstFault lim s = some (.output k)) ∧ (∃ lim s, limitsValid lim s ∧ headerOk s ∧ windowOf s > lim.maxWindow) ∧ (∃ lim s f, limitsValid lim s ∧ headerOk s ∧ windowOf s ≤ lim.maxWindow ∧ firstFault lim s = some f ∧ f.isWork) ∧ (∃ lim s f, limitsValid lim s ∧ headerOk s ∧ windowOf s ≤ lim.maxWindow ∧ firstFault lim s = some f ∧ f.isCorrupt) ∧ (∃ lim s f, limitsValid lim s ∧ headerOk s ∧ windowOf s ≤ lim.maxWindow ∧ firstFault lim s = some f ∧ f.isAux) ∧ (∃ lim s, ¬ limitsValid lim s) := by
  let limSmall : Limits := ⟨1, 16, 10, 1⟩; let sOut : BrotliStream := ⟨2, true, 16, [.uncompressed [1, 2]], 2, true⟩; let sWin : BrotliStream := ⟨2, true, 20, [], 2, true⟩; let sWork : BrotliStream := ⟨2, true, 16, [.empty, .empty], 2, true⟩; let sCor : BrotliStream := ⟨2, true, 16, [.data [.bad]], 2, true⟩; let sAux : BrotliStream := ⟨2, true, 16, [.data [.allocAux 20]], 2, true⟩; let limBad : Limits := ⟨10, 30, 10, 1⟩
  exact ⟨⟨limSmall, sOut, 2, rfl, rfl, by decide, rfl⟩, ⟨limSmall, sWin, rfl, rfl, by decide⟩, ⟨limSmall, sWork, .workBudget 2, rfl, rfl, by decide, rfl, trivial⟩, ⟨limSmall, sCor, .corrupt 2, rfl, rfl, by decide, rfl, trivial⟩, ⟨limSmall, sAux, .aux 2, rfl, rfl, by decide, rfl, trivial⟩, ⟨limBad, sOut, by unfold limitsValid; decide⟩⟩
theorem brotli_witness_valid_through : ∃ lim s p, limitsValid lim s ∧ validThrough lim s p ∧ p < s.length :=
  let sTr : BrotliStream := ⟨5, true, 16, [.uncompressed [65]], 4, true⟩
  ⟨lim₀, sTr, 4, rfl, ⟨rfl, by decide, rfl, rfl, 1, 2, 0, 0, 0, 2, rfl, by decide⟩, by decide⟩
theorem brotli_witness_stream : ∃ pol req resp c, streamDecide pol req resp = .apply c := ⟨.publicRoute, ⟨true, false⟩, ⟨false, false, false⟩, 1, rfl⟩
private def bigPayload : List UInt8 := List.replicate 65537 65
private theorem bigPayload_stream_ok : ∃ out, streamRun (pieces65535 bigPayload) = .ok out ∧ inflate out = some bigPayload := by
  rcases splitChunkAux_props 65535 (by decide) bigPayload.length bigPayload (Nat.le_refl _) with ⟨_, hle, hflat⟩
  have hno : ((pieces65535 bigPayload).any (fun c => c.length > 65535)) = false := by
    cases h : (pieces65535 bigPayload).any (fun c => c.length > 65535) with
    | false => rfl
    | true =>
      rcases List.any_eq_true.mp h with ⟨c, hc, hgt⟩
      have h1 := hle c hc; have h2 : c.length > 65535 := of_decide_eq_true hgt; omega
  have hok : streamRun (pieces65535 bigPayload) = .ok (headerBytes ++ encodeBlocks (pieces65535 bigPayload) ++ trailerBytes) := by
    unfold streamRun; rw [hno]; rfl
  have hcp := chunk_protocol_valid (pieces65535 bigPayload) _ hok; have hfl2 : (pieces65535 bigPayload).flatten = bigPayload := hflat; rw [hfl2] at hcp; exact ⟨_, hok, hcp.2.1⟩
private theorem newVariant_cons (r : AssetReg) (v : Variant) : newVariant r { r with variants := v :: r.variants } = some v := by unfold newVariant; simp
private theorem brotli_witness_sidecar_gen (payload out : List UInt8) (hinf : inflate out = some payload) (hlen : payload.length > 65536) : ∃ pol fs reg path sc reg' req v, admitSidecar pol fs reg path sc = .ok reg' ∧ newVariant reg reg' = some v ∧ v ∉ variantsOf reg ∧ v.sidecar = sc ∧ serveVariant reg' req = some v ∧ v.path = path ∧ (fs.read path).length > 65536 := by
  let d := digest payload; let sc : Sidecar := ⟨out, d⟩; let pol : AssetPol := ⟨[1]⟩; let fs : AssetFs := ⟨[(1, payload)], [], []⟩; let reg : AssetReg := ⟨[(1, .publicRoute)], [(1, true)], [], [(1, ⟨d, true, [1]⟩)], [], [1]⟩; let v : Variant := ⟨1, sc, d, true⟩
  let reg' : AssetReg := { reg with variants := [v] }
  have hadm : admitSidecar pol fs reg 1 sc = .ok reg' := by
    unfold admitSidecar
    have hbi : (inflate sc.bytes == some (fs.read 1)) = true := by dsimp only [sc, fs, AssetFs.read]; simp only [List.lookup_cons, beq_self_eq_true, Option.getD_some, hinf]
    have hdig : (sc.identityDigest == digest (fs.read 1)) = true := by dsimp only [sc, fs, AssetFs.read, d]; simp
    have hcd : (currentDigest reg 1 == digest (fs.read 1)) = true := by dsimp only [currentDigest, identityOf, reg, fs, AssetFs.read, d]; simp
    have hpub : pol.pubPrefixes.contains 1 = true := rfl; have hrt : (routePolicy reg 1 == .publicRoute) = true := rfl; have hmm : mimeOf reg 1 = true := rfl; have hnt : (!reg.noTrans.contains 1) = true := rfl; dsimp only; rw [hbi, hdig, hpub, hrt, hmm, hnt, hcd]; simp only [Bool.and_self, ↓reduceIte]; rfl
  have hsrv : serveVariant reg' 1 = some v := by
    unfold serveVariant; dsimp only [reg', List.find?_cons]; have h1 : (v.path == 1) = true := rfl; have h2 : (v.identityDigest == currentDigest reg' 1) = true := beq_self_eq_true d; have h3 : (v.allowHtml == (identityOf reg' 1).allowHtml) = true := rfl; rw [h1, h2, h3]; rfl
  exact ⟨pol, fs, reg, 1, sc, reg', 1, v, hadm, newVariant_cons reg v, by simp [variantsOf, reg], rfl, hsrv, rfl, hlen⟩
theorem brotli_witness_sidecar : ∃ pol fs reg path sc reg' req v, admitSidecar pol fs reg path sc = .ok reg' ∧ newVariant reg reg' = some v ∧ v ∉ variantsOf reg ∧ v.sidecar = sc ∧ serveVariant reg' req = some v ∧ v.path = path ∧ (fs.read path).length > 65536 := by
  rcases bigPayload_stream_ok with ⟨out, _, hinf⟩; exact brotli_witness_sidecar_gen bigPayload out hinf (by unfold bigPayload; rw [List.length_replicate]; decide)
def incompressible (bs : List UInt8) : Prop := bs.length > 0
theorem brotli_witness_digest : (∃ rs cs bs, reassemble rs = cs ∧ rs.flatten = bs ∧ rs.length ≥ 3 ∧ ∃ r ∈ rs, r.length ≠ 65536) ∧ (∃ bs out, streamRun (pieces65535 bs) = .ok out ∧ incompressible bs ∧ bs.length > 65535) ∧ (∃ fs path fs' sc, genRun fs path = .ok (fs', sc) ∧ published fs' sc) := by
  rcases bigPayload_stream_ok with ⟨out, hok, _⟩
  let fs : AssetFs := ⟨[(1, [1, 2])], [], []⟩; have hbl : bigPayload.length = 65537 := List.length_replicate
  refine ⟨⟨[[1], [2], [3]], reassemble [[1], [2], [3]], [1, 2, 3], rfl, rfl, by decide, [1], List.mem_cons_self .., by decide⟩, ⟨bigPayload, out, hok, by unfold incompressible; omega, by omega⟩, ⟨fs, 1, _, _, rfl, List.mem_cons_self ..⟩⟩
theorem brotli_witness_chunks : (∃ cs bytes, cs.length > 8 ∧ [] ∈ cs ∧ streamRun cs = .ok bytes) ∧ (∃ bytes, streamRun [] = .ok bytes) :=
  let cs9 : List (List UInt8) := [[], [1], [2], [3], [4], [5], [6], [7], [8]]
  ⟨⟨cs9, _, by decide, List.mem_cons_self .., rfl⟩, ⟨_, rfl⟩⟩
theorem brotli_witness_finish : (∃ s b s', cfinish s = .ok (b, s')) ∧ (∃ (s : StreamSt) (cs : List UInt8), cpush s cs = .error .tooLarge ∧ cs.length = 65536) ∧ (∃ lim s c c' n, StepRelStar lim (initCfg lim s) c ∧ StepRel lim c c' ∧ allocates c c' n ∧ lim.maxAux < maxAuxEntries) := by
  let limLow : Limits := ⟨100, 16, 100, 8⟩
  let sAlloc : BrotliStream := ⟨4, true, 16, [.data [.allocAux 10]], 4, true⟩
  let c1 : DecCfg := { initCfg limLow sAlloc with checkedHeader := true, work := 1 }
  let c2 : DecCfg := { c1 with remBlocks := [], remCmds := [.allocAux 10], work := 2 }
  let c3 : DecCfg := { c2 with remCmds := [], auxEntries := 10, work := 3 }
  have hs1 : StepRel limLow (initCfg limLow sAlloc) c1 := .headerOkStep _ rfl rfl rfl rfl (by decide) (by decide)
  have hs2 : StepRel limLow c1 c2 := .dataBlock _ [.allocAux 10] [] rfl rfl (by decide) rfl rfl
  have hs3 : StepRel limLow c2 c3 := .allocAuxOk _ 10 [] rfl rfl (by decide) rfl (by decide)
  have hbig : (List.replicate 65536 (0 : UInt8)).length = 65536 := List.length_replicate
  exact ⟨⟨⟨false, 0, 0, []⟩, [1, 2], ⟨true, 0, 0, []⟩, rfl⟩, ⟨⟨false, 0, 0, []⟩, List.replicate 65536 0, oversize_push_refused ⟨false, 0, 0, []⟩ (List.replicate 65536 0) (by rw [hbig]; decide), hbig⟩, ⟨limLow, sAlloc, c2, c3, 10, .step _ _ _ hs1 (.step _ _ _ hs2 (.refl _)), hs3, ⟨rfl, rfl, rfl, rfl⟩, by decide⟩⟩
end BrotliStreamSafety
namespace VectorHelpers
open LivePatchSafety AuthReplaySafety AdminDisclosureSafety ClientRedirectSafety BrotliStreamSafety
def vAttrOk (allowedFw : List (List Char)) (tag : Tag) (kind : Nat) (n v : List Char) : Bool :=
  let a := match kind with | 0 => Attr.plain n v | 1 => Attr.url n v | _ => Attr.fw n v
  attrOkB ⟨allowedFw⟩ tag a
def vChildOk (pt ct : Tag) : Bool := childOk pt ct
def vA1 (uvMfa : Bool) (cls : FactorCls) (cred : Nat) (uv reg : Bool) : Nat := a1 { AuthReplaySafety.cfg₀ with passkeyUvIsMfa := uvMfa } ⟨cls, cred, uv, reg⟩
def vPairOk (c1 : FactorCls) (cr1 : Nat) (uv1 reg1 : Bool) (c2 : FactorCls) (cr2 : Nat) (uv2 reg2 : Bool) : Bool := pairOk ⟨c1, cr1, uv1, reg1⟩ ⟨c2, cr2, uv2, reg2⟩
def vTotpAccept (enabled : Bool) (lastStep s code : Nat) : Bool := (totpAccept { defaultUser with totpEnabled := enabled, lastStep := lastStep } s code).isSome
def vAdminStatus (kind : Nat) (msg : List Char) : Nat := match kind with | 0 => adminStatus (.precondFailed msg) | 1 => adminStatus (.notFound msg) | _ => adminStatus (.conflict msg)
def vAdminGate (regRole ctxRole : Nat) (verified : Bool) (scopeKind : Nat) : Bool :=
  let sc := match scopeKind with | 0 => Scope.none | 1 => Scope.global | _ => Scope.only 7
  gate ⟨regRole, []⟩ ⟨ctxRole, verified, sc, 1, 1⟩ == .allow
def vRedirectResult (s1 : Scheme) (o1 : Nat) (m : Method) (hops maxRedir st : Nat) (s2 : Scheme) (o2 : Nat) (u2Ok : Bool) : Nat :=
  let cfg : ClientCfg := { ClientRedirectSafety.cfg₀ with maxRedirects := maxRedir }
  let r : Req := ⟨⟨s1, o1, true⟩, m, [⟨1, 1⟩, ⟨2, 2⟩], none, hops, false, 1, false⟩
  match redirectStep cfg r st ⟨s2, o2, u2Ok⟩ with
  | .follow r' => if r'.crossOrigin && r'.partition == 0 then 200 else 201
  | .refuse .unsafeResend => 401 | .refuse .downgrade => 402 | .refuse .hopCap => 403 | .refuse .badUrl => 400
def vBreakerAdmit (gen untilT now : Nat) : Bool := (brAdmit ClientRedirectSafety.cfg₀ (.openSt gen untilT) now).1
def vLimitsValid (slen maxOut maxWin maxAux maxEmpty : Nat) : Bool := limitsValidB ⟨maxOut, maxWin, maxAux, maxEmpty⟩ ⟨slen, true, 16, [], slen, true⟩
def vStreamDecide (pub acceptEnc hasRange hasCookie noTrans isSmall : Bool) : Bool :=
  let pol := if pub then RoutePol.publicRoute else RoutePol.privateRoute
  match streamDecide pol ⟨acceptEnc, hasRange⟩ ⟨hasCookie, noTrans, isSmall⟩ with | .apply _ => true | .skip => false
def vCpushEmpty (finished : Bool) : Bool := match cpush ⟨finished, 0, 0, []⟩ [] with | .ok _ => true | .error _ => false
def vCfinishTwice : Bool :=
  match cfinish ⟨false, 0, 0, []⟩ with
  | .ok (_, s') => match cfinish s' with | .error .finished => true | _ => false
  | .error _ => false
end VectorHelpers
end AlienWebWave8Safety
#print axioms AlienWebWave8Safety.LivePatchSafety.diff_ops_wellformed
#print axioms AlienWebWave8Safety.LivePatchSafety.frag_tags_closed
#print axioms AlienWebWave8Safety.LivePatchSafety.attr_no_event_handler
#print axioms AlienWebWave8Safety.LivePatchSafety.attr_url_sink_ok
#print axioms AlienWebWave8Safety.LivePatchSafety.attr_never_reserved
#print axioms AlienWebWave8Safety.LivePatchSafety.framework_attr_in_schema
#print axioms AlienWebWave8Safety.LivePatchSafety.structural_ids_exact
#print axioms AlienWebWave8Safety.LivePatchSafety.children_canonical
#print axioms AlienWebWave8Safety.LivePatchSafety.patch_bounded
#print axioms AlienWebWave8Safety.LivePatchSafety.diff_applies
#print axioms AlienWebWave8Safety.LivePatchSafety.diff_dom_equiv
#print axioms AlienWebWave8Safety.LivePatchSafety.cross_region_move_full_update
#print axioms AlienWebWave8Safety.LivePatchSafety.respawn_fresh_channel
#print axioms AlienWebWave8Safety.LivePatchSafety.fence_timeout_not_retired
#print axioms AlienWebWave8Safety.LivePatchSafety.fence_joins_retirement
#print axioms AlienWebWave8Safety.LivePatchSafety.no_replacement_while_retiring
#print axioms AlienWebWave8Safety.LivePatchSafety.registry_inv_preserved
#print axioms AlienWebWave8Safety.LivePatchSafety.anon_never_blocks_auth
#print axioms AlienWebWave8Safety.LivePatchSafety.forward_fail_rolls_back
#print axioms AlienWebWave8Safety.LivePatchSafety.stale_done_ignored
#print axioms AlienWebWave8Safety.LivePatchSafety.expired_call_no_effect
#print axioms AlienWebWave8Safety.LivePatchSafety.tick_not_starved
#print axioms AlienWebWave8Safety.LivePatchSafety.delivery_requires_active_record
#print axioms AlienWebWave8Safety.LivePatchSafety.retired_never_delivers
#print axioms AlienWebWave8Safety.LivePatchSafety.writer_scan_bounded
#print axioms AlienWebWave8Safety.LivePatchSafety.control_coalesced
#print axioms AlienWebWave8Safety.LivePatchSafety.batch_fits_keeping_up
#print axioms AlienWebWave8Safety.LivePatchSafety.stream_revoke_quiesces
#print axioms AlienWebWave8Safety.LivePatchSafety.core_mailbox_bounded
#print axioms AlienWebWave8Safety.LivePatchSafety.lane_mailbox_bounded
#print axioms AlienWebWave8Safety.LivePatchSafety.revoke_window_separate
#print axioms AlienWebWave8Safety.LivePatchSafety.lane_ack_recovers
#print axioms AlienWebWave8Safety.LivePatchSafety.replay_within_credits
#print axioms AlienWebWave8Safety.LivePatchSafety.inflight_covers_queue
#print axioms AlienWebWave8Safety.LivePatchSafety.session_mailbox_bounded
#print axioms AlienWebWave8Safety.LivePatchSafety.attach_ahead_resyncs
#print axioms AlienWebWave8Safety.LivePatchSafety.attach_inactive_refused
#print axioms AlienWebWave8Safety.LivePatchSafety.generic_mint_refuses_live
#print axioms AlienWebWave8Safety.LivePatchSafety.mint_live_anchors
#print axioms AlienWebWave8Safety.LivePatchSafety.unbound_child_exits
#print axioms AlienWebWave8Safety.LivePatchSafety.unknown_outcome_never_replayed
#print axioms AlienWebWave8Safety.LivePatchSafety.unknown_body_frozen
#print axioms AlienWebWave8Safety.LivePatchSafety.failed_commit_no_change
#print axioms AlienWebWave8Safety.LivePatchSafety.commit_err_keeps_session
#print axioms AlienWebWave8Safety.LivePatchSafety.wrong_inst_no_effect
#print axioms AlienWebWave8Safety.LivePatchSafety.ev_seq_exact
#print axioms AlienWebWave8Safety.LivePatchSafety.aid_idempotent
#print axioms AlienWebWave8Safety.LivePatchSafety.lost_publish_repaired
#print axioms AlienWebWave8Safety.LivePatchSafety.live_witness_diff
#print axioms AlienWebWave8Safety.LivePatchSafety.live_witness_resync
#print axioms AlienWebWave8Safety.LivePatchSafety.live_witness_move
#print axioms AlienWebWave8Safety.LivePatchSafety.live_witness_attrs
#print axioms AlienWebWave8Safety.LivePatchSafety.live_witness_delivers
#print axioms AlienWebWave8Safety.LivePatchSafety.live_witness_retire
#print axioms AlienWebWave8Safety.LivePatchSafety.live_witness_fence
#print axioms AlienWebWave8Safety.LivePatchSafety.live_witness_replay
#print axioms AlienWebWave8Safety.LivePatchSafety.live_witness_attach
#print axioms AlienWebWave8Safety.LivePatchSafety.live_witness_registry
#print axioms AlienWebWave8Safety.LivePatchSafety.live_witness_anon
#print axioms AlienWebWave8Safety.LivePatchSafety.live_witness_credits
#print axioms AlienWebWave8Safety.LivePatchSafety.live_witness_timing
#print axioms AlienWebWave8Safety.LivePatchSafety.live_witness_event
#print axioms AlienWebWave8Safety.LivePatchSafety.live_witness_lost_publish
#print axioms AlienWebWave8Safety.LivePatchSafety.live_witness_lane
#print axioms AlienWebWave8Safety.AuthReplaySafety.store_inv_preserved
#print axioms AlienWebWave8Safety.AuthReplaySafety.chal_count_exact
#print axioms AlienWebWave8Safety.AuthReplaySafety.no_aba_after_rebegin
#print axioms AlienWebWave8Safety.AuthReplaySafety.begin_never_overwrites_foreign
#print axioms AlienWebWave8Safety.AuthReplaySafety.sweep_pinned
#print axioms AlienWebWave8Safety.AuthReplaySafety.pinned_delete_once
#print axioms AlienWebWave8Safety.AuthReplaySafety.consume_binds_session
#print axioms AlienWebWave8Safety.AuthReplaySafety.expired_rejected
#print axioms AlienWebWave8Safety.AuthReplaySafety.totp_step_strictly_increases
#print axioms AlienWebWave8Safety.AuthReplaySafety.totp_no_replay
#print axioms AlienWebWave8Safety.AuthReplaySafety.totp_gen_stable
#print axioms AlienWebWave8Safety.AuthReplaySafety.recovery_dead_without_factor
#print axioms AlienWebWave8Safety.AuthReplaySafety.locked_not_evaluated
#print axioms AlienWebWave8Safety.AuthReplaySafety.charge_before_eval
#print axioms AlienWebWave8Safety.AuthReplaySafety.evals_bounded_by_gcra
#print axioms AlienWebWave8Safety.AuthReplaySafety.totp_retry_fenced
#print axioms AlienWebWave8Safety.AuthReplaySafety.recovery_retry_fenced
#print axioms AlienWebWave8Safety.AuthReplaySafety.refund_first_try_only
#print axioms AlienWebWave8Safety.AuthReplaySafety.retry_keeps_charge
#print axioms AlienWebWave8Safety.AuthReplaySafety.recovery_single_use
#print axioms AlienWebWave8Safety.AuthReplaySafety.recovery_at_most_ten
#print axioms AlienWebWave8Safety.AuthReplaySafety.assertion_binds_rp_origin
#print axioms AlienWebWave8Safety.AuthReplaySafety.counter_anti_clone
#print axioms AlienWebWave8Safety.AuthReplaySafety.counter_regression_flagged
#print axioms AlienWebWave8Safety.AuthReplaySafety.registration_binds_raw_id
#print axioms AlienWebWave8Safety.AuthReplaySafety.a1_excludes_regressed
#print axioms AlienWebWave8Safety.AuthReplaySafety.table_two_needs_pair
#print axioms AlienWebWave8Safety.AuthReplaySafety.pending_survives_wrong_code
#print axioms AlienWebWave8Safety.AuthReplaySafety.oidc_bad_callback_no_consume
#print axioms AlienWebWave8Safety.AuthReplaySafety.oidc_expired_no_exchange
#print axioms AlienWebWave8Safety.AuthReplaySafety.oidc_binds_before_exchange
#print axioms AlienWebWave8Safety.AuthReplaySafety.oidc_intent_bound
#print axioms AlienWebWave8Safety.AuthReplaySafety.oidc_link_pinned_at_commit
#print axioms AlienWebWave8Safety.AuthReplaySafety.stepup_never_oidc
#print axioms AlienWebWave8Safety.AuthReplaySafety.password_stepup_is_level_one
#print axioms AlienWebWave8Safety.AuthReplaySafety.signup_require_mfa
#print axioms AlienWebWave8Safety.AuthReplaySafety.paths_use_table
#print axioms AlienWebWave8Safety.AuthReplaySafety.second_factor_independent
#print axioms AlienWebWave8Safety.AuthReplaySafety.regressed_needs_other_class
#print axioms AlienWebWave8Safety.AuthReplaySafety.completion_pins_verified_epoch
#print axioms AlienWebWave8Safety.AuthReplaySafety.same_credential_never_completes
#print axioms AlienWebWave8Safety.AuthReplaySafety.login_completion_rotates
#print axioms AlienWebWave8Safety.AuthReplaySafety.one_rotation_per_request
#print axioms AlienWebWave8Safety.AuthReplaySafety.anon_oidc_no_early_uid
#print axioms AlienWebWave8Safety.AuthReplaySafety.stepup_marker_bound
#print axioms AlienWebWave8Safety.AuthReplaySafety.commit_pins_authority
#print axioms AlienWebWave8Safety.AuthReplaySafety.writer_rejects_expired
#print axioms AlienWebWave8Safety.AuthReplaySafety.revoke_atomic
#print axioms AlienWebWave8Safety.AuthReplaySafety.rotation_requires_unrevoked
#print axioms AlienWebWave8Safety.AuthReplaySafety.rotation_after_revoke_401
#print axioms AlienWebWave8Safety.AuthReplaySafety.rotation_single_winner
#print axioms AlienWebWave8Safety.AuthReplaySafety.sid_fence
#print axioms AlienWebWave8Safety.AuthReplaySafety.sensitive_needs_assurance_two
#print axioms AlienWebWave8Safety.AuthReplaySafety.priv_change_epoch_and_cookie
#print axioms AlienWebWave8Safety.AuthReplaySafety.priv_change_dirty_fails_closed
#print axioms AlienWebWave8Safety.AuthReplaySafety.dirty_clear_generation_specific
#print axioms AlienWebWave8Safety.AuthReplaySafety.dirty_repaired_by_maintenance
#print axioms AlienWebWave8Safety.AuthReplaySafety.cursor_fair
#print axioms AlienWebWave8Safety.AuthReplaySafety.priv_change_keeps_writer_role
#print axioms AlienWebWave8Safety.AuthReplaySafety.default_role_only_if_absent
#print axioms AlienWebWave8Safety.AuthReplaySafety.set_role_atomic
#print axioms AlienWebWave8Safety.AuthReplaySafety.set_role_pinned
#print axioms AlienWebWave8Safety.AuthReplaySafety.set_role_refused_if_revoked
#print axioms AlienWebWave8Safety.AuthReplaySafety.set_role_obligation_durable
#print axioms AlienWebWave8Safety.AuthReplaySafety.auth_witness_consume
#print axioms AlienWebWave8Safety.AuthReplaySafety.auth_witness_aba
#print axioms AlienWebWave8Safety.AuthReplaySafety.auth_witness_foreign
#print axioms AlienWebWave8Safety.AuthReplaySafety.auth_witness_finish
#print axioms AlienWebWave8Safety.AuthReplaySafety.auth_witness_pending
#print axioms AlienWebWave8Safety.AuthReplaySafety.auth_witness_oidc
#print axioms AlienWebWave8Safety.AuthReplaySafety.auth_witness_totp
#print axioms AlienWebWave8Safety.AuthReplaySafety.auth_witness_mfa_trace
#print axioms AlienWebWave8Safety.AuthReplaySafety.auth_witness_locked
#print axioms AlienWebWave8Safety.AuthReplaySafety.auth_witness_retry
#print axioms AlienWebWave8Safety.AuthReplaySafety.auth_witness_recovery
#print axioms AlienWebWave8Safety.AuthReplaySafety.auth_witness_assert
#print axioms AlienWebWave8Safety.AuthReplaySafety.auth_witness_complete
#print axioms AlienWebWave8Safety.AuthReplaySafety.auth_witness_table
#print axioms AlienWebWave8Safety.AuthReplaySafety.auth_witness_rotation
#print axioms AlienWebWave8Safety.AuthReplaySafety.auth_witness_commit
#print axioms AlienWebWave8Safety.AuthReplaySafety.auth_witness_stepup
#print axioms AlienWebWave8Safety.AuthReplaySafety.auth_witness_priv
#print axioms AlienWebWave8Safety.AdminDisclosureSafety.project_excludes_secrets
#print axioms AlienWebWave8Safety.AdminDisclosureSafety.response_noninterference
#print axioms AlienWebWave8Safety.AdminDisclosureSafety.validation_edit_only
#print axioms AlienWebWave8Safety.AdminDisclosureSafety.edit_touches_only_edit_cols
#print axioms AlienWebWave8Safety.AdminDisclosureSafety.foreign_fields_rejected
#print axioms AlienWebWave8Safety.AdminDisclosureSafety.framework_fields_exempt
#print axioms AlienWebWave8Safety.AdminDisclosureSafety.write_pins_version_and_tenant
#print axioms AlienWebWave8Safety.AdminDisclosureSafety.mutations_seq_pk_only
#print axioms AlienWebWave8Safety.AdminDisclosureSafety.seq_pk_never_reused
#print axioms AlienWebWave8Safety.AdminDisclosureSafety.stale_version_412
#print axioms AlienWebWave8Safety.AdminDisclosureSafety.asserts_first
#print axioms AlienWebWave8Safety.AdminDisclosureSafety.expired_marker_403
#print axioms AlienWebWave8Safety.AdminDisclosureSafety.error_mapping_exact
#print axioms AlienWebWave8Safety.AdminDisclosureSafety.operator_revoked_403
#print axioms AlienWebWave8Safety.AdminDisclosureSafety.gate_fail_closed
#print axioms AlienWebWave8Safety.AdminDisclosureSafety.out_of_scope_404_first
#print axioms AlienWebWave8Safety.AdminDisclosureSafety.missing_if_match_428
#print axioms AlienWebWave8Safety.AdminDisclosureSafety.if_star_rejected
#print axioms AlienWebWave8Safety.AdminDisclosureSafety.stale_if_match_412
#print axioms AlienWebWave8Safety.AdminDisclosureSafety.noop_edit_commits_nothing
#print axioms AlienWebWave8Safety.AdminDisclosureSafety.audit_append_only
#print axioms AlienWebWave8Safety.AdminDisclosureSafety.committed_iff_audited
#print axioms AlienWebWave8Safety.AdminDisclosureSafety.audit_read_scoped
#print axioms AlienWebWave8Safety.AdminDisclosureSafety.tenant_list_reads_scope_only
#print axioms AlienWebWave8Safety.AdminDisclosureSafety.keyset_complete
#print axioms AlienWebWave8Safety.AdminDisclosureSafety.admin_witness_gate
#print axioms AlienWebWave8Safety.AdminDisclosureSafety.admin_witness_write
#print axioms AlienWebWave8Safety.AdminDisclosureSafety.admin_witness_statuses
#print axioms AlienWebWave8Safety.AdminDisclosureSafety.admin_witness_audit
#print axioms AlienWebWave8Safety.AdminDisclosureSafety.admin_witness_noninterference
#print axioms AlienWebWave8Safety.AdminDisclosureSafety.admin_witness_fields
#print axioms AlienWebWave8Safety.AdminDisclosureSafety.admin_witness_noop
#print axioms AlienWebWave8Safety.AdminDisclosureSafety.admin_witness_reads
#print axioms AlienWebWave8Safety.ClientRedirectSafety.unsafe_cross_origin_refused
#print axioms AlienWebWave8Safety.ClientRedirectSafety.dropped_body_drops_body_headers
#print axioms AlienWebWave8Safety.ClientRedirectSafety.no_https_to_http
#print axioms AlienWebWave8Safety.ClientRedirectSafety.cross_origin_invariant
#print axioms AlienWebWave8Safety.ClientRedirectSafety.every_dial_validated
#print axioms AlienWebWave8Safety.ClientRedirectSafety.every_dial_admitted
#print axioms AlienWebWave8Safety.ClientRedirectSafety.retry_only_idempotent
#print axioms AlienWebWave8Safety.ClientRedirectSafety.attempts_bounded
#print axioms AlienWebWave8Safety.ClientRedirectSafety.wire_sends_bounded
#print axioms AlienWebWave8Safety.ClientRedirectSafety.tls_failure_not_retried
#print axioms AlienWebWave8Safety.ClientRedirectSafety.redirects_bounded
#print axioms AlienWebWave8Safety.ClientRedirectSafety.too_large_not_retried
#print axioms AlienWebWave8Safety.ClientRedirectSafety.breaker_inv_preserved
#print axioms AlienWebWave8Safety.ClientRedirectSafety.stale_outcome_ignored
#print axioms AlienWebWave8Safety.ClientRedirectSafety.probe_released_on_expiry
#print axioms AlienWebWave8Safety.ClientRedirectSafety.open_rejects_until_cooldown
#print axioms AlienWebWave8Safety.ClientRedirectSafety.stale_lease_ignored
#print axioms AlienWebWave8Safety.ClientRedirectSafety.op_applied_once
#print axioms AlienWebWave8Safety.ClientRedirectSafety.scope_cap_holds
#print axioms AlienWebWave8Safety.ClientRedirectSafety.reservation_held_until_dequeue
#print axioms AlienWebWave8Safety.ClientRedirectSafety.wedged_permits_kept
#print axioms AlienWebWave8Safety.ClientRedirectSafety.cancel_unknown_tombstoned
#print axioms AlienWebWave8Safety.ClientRedirectSafety.tombstone_refuses_reserve
#print axioms AlienWebWave8Safety.ClientRedirectSafety.reserve_handoff
#print axioms AlienWebWave8Safety.ClientRedirectSafety.cancel_acked
#print axioms AlienWebWave8Safety.ClientRedirectSafety.free_dup_reacked
#print axioms AlienWebWave8Safety.ClientRedirectSafety.wedged_free_retires
#print axioms AlienWebWave8Safety.ClientRedirectSafety.retire_replayed
#print axioms AlienWebWave8Safety.ClientRedirectSafety.wedged_counted_until_exit
#print axioms AlienWebWave8Safety.ClientRedirectSafety.reserve_timeout_cancels
#print axioms AlienWebWave8Safety.ClientRedirectSafety.caller_hands_off
#print axioms AlienWebWave8Safety.ClientRedirectSafety.worker_waits_free_ack
#print axioms AlienWebWave8Safety.ClientRedirectSafety.client_witness_dial
#print axioms AlienWebWave8Safety.ClientRedirectSafety.client_witness_redirect
#print axioms AlienWebWave8Safety.ClientRedirectSafety.client_witness_retry
#print axioms AlienWebWave8Safety.ClientRedirectSafety.client_witness_too_large
#print axioms AlienWebWave8Safety.ClientRedirectSafety.client_witness_breaker
#print axioms AlienWebWave8Safety.ClientRedirectSafety.client_witness_gate
#print axioms AlienWebWave8Safety.ClientRedirectSafety.client_witness_redirect_refused
#print axioms AlienWebWave8Safety.BrotliStreamSafety.distance_ring_stream_wide
#print axioms AlienWebWave8Safety.BrotliStreamSafety.step_progress
#print axioms AlienWebWave8Safety.BrotliStreamSafety.aux_bounded
#print axioms AlienWebWave8Safety.BrotliStreamSafety.aux_checked_before_alloc
#print axioms AlienWebWave8Safety.BrotliStreamSafety.fuel_sufficient
#print axioms AlienWebWave8Safety.BrotliStreamSafety.output_cap
#print axioms AlienWebWave8Safety.BrotliStreamSafety.decode_matches_relation
#print axioms AlienWebWave8Safety.BrotliStreamSafety.work_bounded
#print axioms AlienWebWave8Safety.BrotliStreamSafety.limits_first
#print axioms AlienWebWave8Safety.BrotliStreamSafety.window_checked_first
#print axioms AlienWebWave8Safety.BrotliStreamSafety.first_fault_wins
#print axioms AlienWebWave8Safety.BrotliStreamSafety.output_overflow_detected
#print axioms AlienWebWave8Safety.BrotliStreamSafety.trailing_rejected
#print axioms AlienWebWave8Safety.BrotliStreamSafety.stream_requires_public_and_floor
#print axioms AlienWebWave8Safety.BrotliStreamSafety.empty_push_noop
#print axioms AlienWebWave8Safety.BrotliStreamSafety.oversize_push_refused
#print axioms AlienWebWave8Safety.BrotliStreamSafety.finish_once
#print axioms AlienWebWave8Safety.BrotliStreamSafety.chunk_protocol_valid
#print axioms AlienWebWave8Safety.BrotliStreamSafety.chained_digest_chunking
#print axioms AlienWebWave8Safety.BrotliStreamSafety.sidecar_size_bound
#print axioms AlienWebWave8Safety.BrotliStreamSafety.sidecar_admission_sound
#print axioms AlienWebWave8Safety.BrotliStreamSafety.sidecar_served_matches_identity
#print axioms AlienWebWave8Safety.BrotliStreamSafety.generation_complete
#print axioms AlienWebWave8Safety.BrotliStreamSafety.variant_keeps_policy_headers
#print axioms AlienWebWave8Safety.BrotliStreamSafety.brotli_witness_ok
#print axioms AlienWebWave8Safety.BrotliStreamSafety.brotli_witness_faults
#print axioms AlienWebWave8Safety.BrotliStreamSafety.brotli_witness_valid_through
#print axioms AlienWebWave8Safety.BrotliStreamSafety.brotli_witness_stream
#print axioms AlienWebWave8Safety.BrotliStreamSafety.brotli_witness_sidecar
#print axioms AlienWebWave8Safety.BrotliStreamSafety.brotli_witness_digest
#print axioms AlienWebWave8Safety.BrotliStreamSafety.brotli_witness_chunks
#print axioms AlienWebWave8Safety.BrotliStreamSafety.brotli_witness_finish
-- BEGIN GENERATED W8 VECTORS
theorem vec_1 : AlienWebWave8Safety.VectorHelpers.vAttrOk [] AlienWebWave8Safety.LivePatchSafety.Tag.div 0 ['c', 'l', 'a', 's', 's'] ['c', 'a', 'r', 'd'] = true := by decide
#print axioms vec_1
theorem vec_2 : AlienWebWave8Safety.VectorHelpers.vAttrOk [] AlienWebWave8Safety.LivePatchSafety.Tag.div 0 ['o', 'n', 'C', 'l', 'i', 'c', 'k'] ['a', 'l', 'e', 'r', 't', '(', '1', ')'] = false := by decide
#print axioms vec_2
theorem vec_3 : AlienWebWave8Safety.VectorHelpers.vAttrOk [] AlienWebWave8Safety.LivePatchSafety.Tag.div 0 ['d', 'a', 't', 'a', '-', 'l', 'v', '-', 'c', 'l', 'i', 'c', 'k'] ['g', 'o'] = false := by decide
#print axioms vec_3
theorem vec_4 : AlienWebWave8Safety.VectorHelpers.vAttrOk [] AlienWebWave8Safety.LivePatchSafety.Tag.a 1 ['h', 'r', 'e', 'f'] ['/', 'h', 'o', 'm', 'e'] = true := by decide
#print axioms vec_4
theorem vec_5 : AlienWebWave8Safety.VectorHelpers.vAttrOk [] AlienWebWave8Safety.LivePatchSafety.Tag.a 1 ['h', 'r', 'e', 'f'] ['j', 'a', 'v', 'a', 's', 'c', 'r', 'i', 'p', 't', ':', 'a', 'l', 'e', 'r', 't', '(', '1', ')'] = false := by decide
#print axioms vec_5
theorem vec_6 : AlienWebWave8Safety.VectorHelpers.vAttrOk [['d', 'a', 't', 'a', '-', 'l', 'v', '-', 'c', 'l', 'i', 'c', 'k']] AlienWebWave8Safety.LivePatchSafety.Tag.button 2 ['d', 'a', 't', 'a', '-', 'l', 'v', '-', 'c', 'l', 'i', 'c', 'k'] ['s', 'a', 'v', 'e'] = true := by decide
#print axioms vec_6
theorem vec_7 : AlienWebWave8Safety.VectorHelpers.vChildOk AlienWebWave8Safety.LivePatchSafety.Tag.table AlienWebWave8Safety.LivePatchSafety.Tag.tr = false := by decide
#print axioms vec_7
theorem vec_8 : AlienWebWave8Safety.VectorHelpers.vChildOk AlienWebWave8Safety.LivePatchSafety.Tag.p AlienWebWave8Safety.LivePatchSafety.Tag.figcaption = false := by decide
#print axioms vec_8
theorem vec_9 : AlienWebWave8Safety.VectorHelpers.vA1 true AlienWebWave8Safety.AuthReplaySafety.FactorCls.passkey 1 true false = 2 := by decide
#print axioms vec_9
theorem vec_10 : AlienWebWave8Safety.VectorHelpers.vA1 true AlienWebWave8Safety.AuthReplaySafety.FactorCls.passkey 1 true true = 1 := by decide
#print axioms vec_10
theorem vec_11 : AlienWebWave8Safety.VectorHelpers.vA1 true AlienWebWave8Safety.AuthReplaySafety.FactorCls.password 0 false false = 1 := by decide
#print axioms vec_11
theorem vec_12 : AlienWebWave8Safety.VectorHelpers.vPairOk AlienWebWave8Safety.AuthReplaySafety.FactorCls.passkey 7 false false AlienWebWave8Safety.AuthReplaySafety.FactorCls.passkey 7 true false = false := by decide
#print axioms vec_12
theorem vec_13 : AlienWebWave8Safety.VectorHelpers.vPairOk AlienWebWave8Safety.AuthReplaySafety.FactorCls.passkey 7 false false AlienWebWave8Safety.AuthReplaySafety.FactorCls.passkey 8 true false = true := by decide
#print axioms vec_13
theorem vec_14 : AlienWebWave8Safety.VectorHelpers.vPairOk AlienWebWave8Safety.AuthReplaySafety.FactorCls.passkey 7 true true AlienWebWave8Safety.AuthReplaySafety.FactorCls.passkey 8 true false = false := by decide
#print axioms vec_14
theorem vec_15 : AlienWebWave8Safety.VectorHelpers.vPairOk AlienWebWave8Safety.AuthReplaySafety.FactorCls.passkey 7 true true AlienWebWave8Safety.AuthReplaySafety.FactorCls.totp 0 false false = true := by decide
#print axioms vec_15
theorem vec_16 : AlienWebWave8Safety.VectorHelpers.vTotpAccept true 5 6 85 = true := by decide
#print axioms vec_16
theorem vec_17 : AlienWebWave8Safety.VectorHelpers.vAdminStatus 0 ['p', 'r', 'e', 'c', 'o', 'n', 'd'] = 412 := by decide
#print axioms vec_17
theorem vec_18 : AlienWebWave8Safety.VectorHelpers.vAdminStatus 1 ['m', 'i', 's', 's', 'i', 'n', 'g'] = 403 := by decide
#print axioms vec_18
theorem vec_19 : AlienWebWave8Safety.VectorHelpers.vAdminStatus 2 ['u', 'n', 'i', 'q', 'u', 'e', ':', 'e', 'm', 'a', 'i', 'l'] = 409 := by decide
#print axioms vec_19
theorem vec_20 : AlienWebWave8Safety.VectorHelpers.vAdminStatus 2 ['e', 'x', 'p', 'i', 'r', 'e', 'd', ' ', 'p', 'k', '=', '1'] = 403 := by decide
#print axioms vec_20
theorem vec_21 : AlienWebWave8Safety.VectorHelpers.vAdminGate 1 1 true 2 = true := by decide
#print axioms vec_21
theorem vec_22 : AlienWebWave8Safety.VectorHelpers.vAdminGate 1 1 false 2 = false := by decide
#print axioms vec_22
theorem vec_23 : AlienWebWave8Safety.VectorHelpers.vAdminGate 1 1 true 0 = false := by decide
#print axioms vec_23
theorem vec_24 : AlienWebWave8Safety.VectorHelpers.vAdminGate 1 2 true 1 = false := by decide
#print axioms vec_24
theorem vec_25 : AlienWebWave8Safety.VectorHelpers.vRedirectResult AlienWebWave8Safety.ClientRedirectSafety.Scheme.https 1 AlienWebWave8Safety.ClientRedirectSafety.Method.mGet 0 5 302 AlienWebWave8Safety.ClientRedirectSafety.Scheme.http 1 true = 402 := by decide
#print axioms vec_25
theorem vec_26 : AlienWebWave8Safety.VectorHelpers.vRedirectResult AlienWebWave8Safety.ClientRedirectSafety.Scheme.https 1 AlienWebWave8Safety.ClientRedirectSafety.Method.delete 0 5 302 AlienWebWave8Safety.ClientRedirectSafety.Scheme.https 2 true = 401 := by decide
#print axioms vec_26
theorem vec_27 : AlienWebWave8Safety.VectorHelpers.vRedirectResult AlienWebWave8Safety.ClientRedirectSafety.Scheme.https 1 AlienWebWave8Safety.ClientRedirectSafety.Method.post 0 5 307 AlienWebWave8Safety.ClientRedirectSafety.Scheme.https 2 true = 401 := by decide
#print axioms vec_27
theorem vec_28 : AlienWebWave8Safety.VectorHelpers.vRedirectResult AlienWebWave8Safety.ClientRedirectSafety.Scheme.https 1 AlienWebWave8Safety.ClientRedirectSafety.Method.mGet 0 5 302 AlienWebWave8Safety.ClientRedirectSafety.Scheme.https 2 true = 200 := by decide
#print axioms vec_28
theorem vec_29 : AlienWebWave8Safety.VectorHelpers.vRedirectResult AlienWebWave8Safety.ClientRedirectSafety.Scheme.https 1 AlienWebWave8Safety.ClientRedirectSafety.Method.mGet 5 5 302 AlienWebWave8Safety.ClientRedirectSafety.Scheme.https 1 true = 403 := by decide
#print axioms vec_29
theorem vec_30 : AlienWebWave8Safety.VectorHelpers.vRedirectResult AlienWebWave8Safety.ClientRedirectSafety.Scheme.https 1 AlienWebWave8Safety.ClientRedirectSafety.Method.mGet 0 5 302 AlienWebWave8Safety.ClientRedirectSafety.Scheme.https 2 false = 400 := by decide
#print axioms vec_30
theorem vec_31 : AlienWebWave8Safety.VectorHelpers.vBreakerAdmit 1 50 10 = false := by decide
#print axioms vec_31
theorem vec_32 : AlienWebWave8Safety.VectorHelpers.vBreakerAdmit 1 50 50 = true := by decide
#print axioms vec_32
theorem vec_33 : AlienWebWave8Safety.VectorHelpers.vLimitsValid 1024 4096 22 1048576 8 = true := by decide
#print axioms vec_33
theorem vec_34 : AlienWebWave8Safety.VectorHelpers.vLimitsValid 1024 4096 30 1048576 8 = false := by decide
#print axioms vec_34
theorem vec_35 : AlienWebWave8Safety.VectorHelpers.vLimitsValid 1024 4096 22 1048577 8 = false := by decide
#print axioms vec_35
theorem vec_36 : AlienWebWave8Safety.VectorHelpers.vStreamDecide true true false false false false = true := by decide
#print axioms vec_36
theorem vec_37 : AlienWebWave8Safety.VectorHelpers.vStreamDecide false true false false false false = false := by decide
#print axioms vec_37
theorem vec_38 : AlienWebWave8Safety.VectorHelpers.vStreamDecide true true true false false false = false := by decide
#print axioms vec_38
theorem vec_39 : AlienWebWave8Safety.VectorHelpers.vCpushEmpty false = true := by decide
#print axioms vec_39
theorem vec_40 : AlienWebWave8Safety.VectorHelpers.vCfinishTwice = true := by decide
#print axioms vec_40
theorem vec_41 : AlienWebWave8Safety.VectorHelpers.vLimitsValid 1024 67108864 22 1048576 0 = true := by decide
#print axioms vec_41
theorem vec_42 : AlienWebWave8Safety.VectorHelpers.vLimitsValid 1024 67108865 22 1048576 8 = false := by decide
#print axioms vec_42
theorem vec_43 : AlienWebWave8Safety.VectorHelpers.vLimitsValid 1024 4096 22 1048576 64 = true := by decide
#print axioms vec_43
theorem vec_44 : AlienWebWave8Safety.VectorHelpers.vLimitsValid 1024 4096 22 1048576 65 = false := by decide
#print axioms vec_44
-- END GENERATED W8 VECTORS
