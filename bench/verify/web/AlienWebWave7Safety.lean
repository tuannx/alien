/- AlienWeb + AlienMVC Wave 7 safety models for docs/ALIEN-WEB-WAVE7-DESIGN.md §7 (W7-M1 .. W7-M4).
   Init only (no Mathlib), 0 sorry, 0 admit, 0 custom axioms, zero explicit `#print axioms`
   (the proof runner appends synthetic `#print axioms _root_.<t>` for every public theorem,
   including every generated `vec_<n>` theorem). These are abstract executable models of the
   pure decision cores, linked to the implementation by `tests/web/w7_vectors.sexp`. -/
namespace AlienWebWave7Safety
/-! ## W7-M1. BREACH-safe compression, canonical Vary, single-owner preconditions & bounded request decoding -/
namespace BreachCompressionSoundness
/-- Tokens are explicit character lists so `by decide` reduces in the kernel (§7.1). -/
abbrev Tok := List Char
/-- ASCII-only lowercase on a single character. -/
def lowerC (c : Char) : Char :=
  if 'A' ≤ c ∧ c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c
/-- Structurally recursive ASCII case folding on tokens. -/
def lowerL : Tok → Tok
  | [] => []
  | c :: cs => lowerC c :: lowerL cs
/-- ASCII case-insensitive token equality. -/
def tokEqCI (a b : Tok) : Bool := lowerL a == lowerL b
/-- Route-level compression policy (`public` is a Lean 4 keyword, so `publicRoute`). -/
inductive Policy where
  | never
  | publicRoute
  | explicitNoSecrets
  deriving DecidableEq
/-- Request method split matching §3.4: a body-bearing HEAD is decided like GET, while a
    bodyless HEAD is never compressed and never given a generated tag. -/
inductive Meth where
  | mGet
  | headWithBody
  | headBodyless
  | other
  deriving DecidableEq
/-- Response body source matching `WebResp` (§3.4). -/
inductive BodySource where
  | bytes
  | htmlSingle
  | htmlDeferred
  | empty
  | assetId
  deriving DecidableEq
/-- Supported content codings in fixed server preference order `br > zstd > gzip > deflate > identity`. -/
inductive Coding where
  | br
  | zstd
  | gzip
  | deflate
  | identity
  deriving DecidableEq
/-- Fixed server preference rank (higher is preferred). -/
def codingRank : Coding → Nat
  | .br => 4
  | .zstd => 3
  | .gzip => 2
  | .deflate => 1
  | .identity => 0
/-- Method-qualified route key (`RouteKey` in `web.http_cond`). -/
structure RouteKey where
  method : Tok
  pattern : Tok
  deriving DecidableEq
/-- One classified route binding (`CompressRoute` in `web.compress_core`). -/
structure CompressRoute where
  prefixTok : Tok
  policy : Policy
  audited : List RouteKey
  deriving DecidableEq
/-- Validated route classification set, including `head-certified` and `session-routes`. -/
structure CompressRouteSet where
  routes : List CompressRoute
  headCertified : List RouteKey
  sessionRoutes : List RouteKey
  deriving DecidableEq
/-- Segment-boundary path prefix match (`web.http_cond/path-prefix-match-p`):
    `/` matches any path starting with `/`; otherwise `path == pfx` or `path` starts with `pfx ++ ['/']`. -/
def pathPrefixMatch (pfx path : Tok) : Bool :=
  if pfx == ['/'] then
    path.head? == some '/'
  else
    path == pfx || (pfx.isPrefixOf path && (path.drop pfx.length).head? == some '/')
private theorem isPrefixOf_eq_true_iff {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (p s : List α), p.isPrefixOf s = true ↔ ∃ rest, s = p ++ rest
  | [], s => by simp [List.isPrefixOf]
  | a :: ps, [] => by simp [List.isPrefixOf]
  | a :: ps, b :: ss => by
    simp only [List.isPrefixOf, Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨rfl, h⟩
      rcases (isPrefixOf_eq_true_iff ps ss).mp h with ⟨rest, rfl⟩
      exact ⟨rest, rfl⟩
    · rintro ⟨rest, h⟩
      injection h with h1 h2
      subst h1
      exact ⟨rfl, (isPrefixOf_eq_true_iff ps ss).mpr ⟨rest, h2⟩⟩
/-- Segment-boundary guarantee: a non-root prefix matches only itself or a `/`-delimited child path
    (so `/public` never matches `/public-admin`). -/
theorem prefix_match_segment_boundary (pfx path : Tok)
    (hnonroot : pfx ≠ ['/']) (hm : pathPrefixMatch pfx path = true) :
    path = pfx ∨ ∃ rest, path = pfx ++ '/' :: rest := by
  unfold pathPrefixMatch at hm
  have hne : (pfx == ['/']) = false := beq_false_of_ne hnonroot
  rw [hne] at hm; simp only [Bool.false_eq_true, reduceIte, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at hm
  rcases hm with rfl | ⟨hp, hdrop⟩
  · exact Or.inl rfl
  · rcases (isPrefixOf_eq_true_iff pfx path).mp hp with ⟨tail, rfl⟩
    rw [List.drop_left] at hdrop; cases tail with
    | nil => simp at hdrop
    | cons c cs => simp only [List.head?_cons, Option.some.injEq] at hdrop; subst hdrop; exact Or.inr (.intro cs rfl)
/-- Longest matching route binding for `path`, if any. -/
def bestRouteAux : List CompressRoute → Tok → Option CompressRoute → Option CompressRoute
  | [], _, best => best
  | r :: rs, path, best =>
    if pathPrefixMatch r.prefixTok path then
      match best with
      | none => bestRouteAux rs path (some r)
      | some b =>
        if r.prefixTok.length > b.prefixTok.length then
          bestRouteAux rs path (some r)
        else
          bestRouteAux rs path (some b)
    else
      bestRouteAux rs path best
def bestRoute (rs : List CompressRoute) (path : Tok) : Option CompressRoute :=
  bestRouteAux rs path none
private theorem bestRouteAux_none_of_no_match (rs : List CompressRoute) (path : Tok)
    (h : ∀ r ∈ rs, pathPrefixMatch r.prefixTok path = false) :
    bestRouteAux rs path none = none := by
  induction rs with
  | nil => rfl
  | cons r rest ih =>
    have hr := h r (List.mem_cons_self ..); simp only [bestRouteAux, hr, Bool.false_eq_true, reduceIte]
    exact ih (fun r' hr' => h r' (List.mem_cons_of_mem _ hr'))
private theorem bestRouteAux_mem (rs : List CompressRoute) (path : Tok) (best : Option CompressRoute)
    (r : CompressRoute) (h : bestRouteAux rs path best = some r) :
    (best = some r) ∨ (r ∈ rs ∧ pathPrefixMatch r.prefixTok path = true) := by
  induction rs generalizing best with
  | nil => simp only [bestRouteAux] at h; exact Or.inl h
  | cons x xs ih =>
    simp only [bestRouteAux] at h; cases hx : pathPrefixMatch x.prefixTok path with
    | false =>
      rw [hx] at h; simp only [Bool.false_eq_true, reduceIte] at h
      rcases ih best h with hb | ⟨hmem, hm⟩
      (. exact Or.inl hb); (. exact Or.inr (.intro (List.mem_cons_of_mem _ hmem) hm))
    | true =>
      rw [hx] at h; simp only [reduceIte] at h; cases best with
      | none =>
        rcases ih (some x) h with hb | ⟨hmem, hm⟩
        . injection hb with hb'; subst hb'; exact Or.inr (.intro (List.mem_cons_self ..) hx)
        · exact Or.inr ⟨List.mem_cons_of_mem _ hmem, hm⟩
      | some b =>
        by_cases hlen : x.prefixTok.length > b.prefixTok.length
        · simp only [hlen, ↓reduceIte] at h
          rcases ih (some x) h with hb | ⟨hmem, hm⟩
          . injection hb with hb'; subst hb'; exact Or.inr (.intro (List.mem_cons_self ..) hx)
          · exact Or.inr ⟨List.mem_cons_of_mem _ hmem, hm⟩
        · simp only [hlen, ↓reduceIte] at h
          rcases ih (some b) h with hb | ⟨hmem, hm⟩
          (. exact Or.inl hb); (. exact Or.inr (.intro (List.mem_cons_of_mem _ hmem) hm))
/-- Effective route policy for `(path, route)` from a validated route set (§3.2). -/
def routePolicy (rs : CompressRouteSet) (path : Tok) (route : Option RouteKey) : Policy :=
  match bestRoute rs.routes path with
  | none => .never
  | some r =>
    match route with
    | none => r.policy
    | some rk => if r.audited.contains rk then r.policy else .never
/-- Core response attributes entering the BREACH floor and eligibility gate (§7.4). -/
structure Resp where
  legacySensitive : Bool
  markerFound : Bool
  proxyAuth : Bool
  noTransform : Bool
  deferredHtml : Bool
  ccPrivate : Bool
  ccNoStore : Bool
  isHtml : Bool
  meth : Meth
  bodylessStatus : Bool
  hasRange : Bool
  preEncoded : Bool
  compressibleMime : Bool
  len : Nat
  deriving DecidableEq
/-- Tier 1 non-overridable BREACH floor (§3.2). -/
def floorBlocked (r : Resp) : Bool :=
  r.legacySensitive || r.markerFound || r.proxyAuth || r.noTransform || r.deferredHtml
/-- Tier 2 sensitivity markers, overridable only by `explicitNoSecrets`. -/
def tier2 (r : Resp) : Bool :=
  r.ccPrivate || r.ccNoStore
/-- True iff the request method is a body-bearing `GET` or `HEAD`. -/
def bodyBearing (m : Meth) : Bool :=
  m == .mGet || m == .headWithBody
/-- Steps 5..8 of `compress-decide`: method, status, range, existing coding, MIME, length bounds. -/
def rest (minB maxB : Nat) (r : Resp) : Bool :=
  bodyBearing r.meth && !r.bodylessStatus && !r.hasRange && !r.preEncoded && r.compressibleMime &&
  decide (minB ≤ r.len) && decide (r.len ≤ maxB)
/-- Eligibility predicate (steps 1..8 of `compress-decide`, §7.4). -/
def eligible (pol : Policy) (minB maxB : Nat) (r : Resp) : Bool :=
  match pol with
  | .never => false
  | .publicRoute => !floorBlocked r && !tier2 r && rest minB maxB r
  | .explicitNoSecrets => !floorBlocked r && !r.isHtml && rest minB maxB r
/-- Request-time policy with `extraBlocked` floor override from an earlier pre-filter form (§3.4). -/
def effectivePolicy (rs : CompressRouteSet) (path : Tok) (route : Option RouteKey)
    (extraBlocked : Bool) : Policy :=
  if extraBlocked then .never else routePolicy rs path route
theorem legacy_sensitive_never_compressed (pol : Policy) (minB maxB : Nat) (r : Resp)
    (h : r.legacySensitive = true) : eligible pol minB maxB r = false := by
  cases pol <;> simp [eligible, floorBlocked, h]
theorem floor_never_compressed (pol : Policy) (minB maxB : Nat) (r : Resp)
    (h : floorBlocked r = true) : eligible pol minB maxB r = false := by cases pol <;> simp [eligible, h]
theorem tier2_requires_optin (pol : Policy) (minB maxB : Nat) (r : Resp)
    (ht2 : tier2 r = true) (hno : pol ≠ .explicitNoSecrets) :
    eligible pol minB maxB r = false := by
  cases pol with
  | never => rfl | publicRoute => simp [eligible, ht2] | explicitNoSecrets => exact absurd rfl hno
theorem never_policy_never_compresses (minB maxB : Nat) (r : Resp) :
    eligible .never minB maxB r = false := rfl
theorem unbound_route_never_compressed (rs : CompressRouteSet) (path : Tok) (route : Option RouteKey)
    (extraBlocked : Bool) (minB maxB : Nat) (r : Resp)
    (hunbound : ∀ cr ∈ rs.routes, pathPrefixMatch cr.prefixTok path = false) :
    eligible (effectivePolicy rs path route extraBlocked) minB maxB r = false := by
  unfold effectivePolicy; cases extraBlocked with
  | true => rfl | false => unfold routePolicy bestRoute; rw [bestRouteAux_none_of_no_match rs.routes path hunbound]; rfl
theorem unaudited_route_never_compressed (rs : CompressRouteSet) (path : Tok) (rk : RouteKey)
    (extraBlocked : Bool) (minB maxB : Nat) (r : Resp)
    (hunaud : ∀ cr ∈ rs.routes, pathPrefixMatch cr.prefixTok path = true → rk ∉ cr.audited) :
    eligible (effectivePolicy rs path (some rk) extraBlocked) minB maxB r = false := by
  unfold effectivePolicy; cases extraBlocked with
  | true => rfl
  | false =>
    unfold routePolicy; cases hb : bestRoute rs.routes path with
    | none => rfl
    | some cr =>
      have hmem := bestRouteAux_mem rs.routes path none cr hb
      rcases hmem with hnil | ⟨hcr, hm⟩
      · cases hnil
      · have hnotmem := hunaud cr hcr hm
        have hcont : cr.audited.contains rk = false := by
          cases hc : cr.audited.contains rk with
          | false => rfl | true => exact absurd (List.mem_of_elem_eq_true hc) hnotmem
        dsimp only; rw [hcont]; rfl
theorem extra_blocked_never_compressed (rs : CompressRouteSet) (path : Tok) (route : Option RouteKey)
    (minB maxB : Nat) (r : Resp) :
    eligible (effectivePolicy rs path route true) minB maxB r = false := rfl
theorem html_only_under_public (pol : Policy) (minB maxB : Nat) (r : Resp)
    (hhtml : r.isHtml = true) (hno : pol ≠ .publicRoute) :
    eligible pol minB maxB r = false := by
  cases pol with
  | never => rfl | publicRoute => exact absurd rfl hno | explicitNoSecrets => simp [eligible, hhtml]
theorem range_never_compressed (pol : Policy) (minB maxB : Nat) (r : Resp)
    (hrange : r.hasRange = true) : eligible pol minB maxB r = false := by cases pol <;> simp [eligible, rest, hrange]
theorem head_with_body_same_as_get (pol : Policy) (minB maxB : Nat) (r : Resp) :
    eligible pol minB maxB { r with meth := .headWithBody } =
    eligible pol minB maxB { r with meth := .mGet } := by
  cases pol <;> simp [eligible, floorBlocked, tier2, rest, bodyBearing]
theorem head_bodyless_never_compressed (pol : Policy) (minB maxB : Nat) (r : Resp)
    (h : r.meth = .headBodyless) : eligible pol minB maxB r = false := by
  cases pol <;> simp [eligible, rest, bodyBearing, h]
/-! ### Canonical `Vary` merge (§3.3) -/
/-- Keep the first occurrence of each token under ASCII case folding. -/
def dedupCI : List Tok → List Tok → List Tok
  | [], _ => []
  | t :: ts, seen =>
    if seen.contains (lowerL t) then dedupCI ts seen else t :: dedupCI ts (lowerL t :: seen)
def starTok : Tok := ['*']
def acceptEncodingTok : Tok :=
  ['A', 'c', 'c', 'e', 'p', 't', '-', 'E', 'n', 'c', 'o', 'd', 'i', 'n', 'g']
/-- Canonical `Vary` merge: `*` subsumes all tokens; otherwise deduplicate case-insensitively
    keeping first occurrence order. -/
def varyMerge (ts add : List Tok) : List Tok :=
  if ts.contains starTok then [starTok] else dedupCI (ts ++ add) []
private theorem mem_dedupCI_not_seen (xs seen : List Tok) (x : Tok)
    (h : x ∈ dedupCI xs seen) : lowerL x ∉ seen := by
  induction xs generalizing seen with
  | nil => simp [dedupCI] at h
  | cons t ts ih =>
    unfold dedupCI at h; cases hc : seen.contains (lowerL t) with
    | true => rw [hc] at h; simp only [reduceIte] at h; exact ih seen h
    | false =>
      rw [hc] at h; simp only [Bool.false_eq_true, reduceIte, List.mem_cons] at h; rcases h with rfl | htail
      . intro hmem; have : seen.contains (lowerL x) = true := List.elem_eq_true_of_mem hmem; rw [this] at hc; cases hc
      . have hnot := ih (lowerL t :: seen) htail; intro hmem; exact hnot (List.mem_cons_of_mem _ hmem)
private theorem dedupCI_nodup (xs seen : List Tok) :
    ((dedupCI xs seen).map lowerL).Nodup := by
  induction xs generalizing seen with
  | nil => simp [dedupCI]
  | cons t ts ih =>
    unfold dedupCI; cases hc : seen.contains (lowerL t) with
    | true => simp only [reduceIte]; exact ih seen
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.nodup_cons]
      refine (.intro ?_ (ih (lowerL t :: seen))); intro hmem
      rcases List.mem_map.mp hmem with ⟨x, hx, hxeq⟩
      have hnot := mem_dedupCI_not_seen ts (lowerL t :: seen) x hx; rw [hxeq] at hnot
      exact hnot (List.mem_cons_self ..)
theorem vary_merge_no_dup (ts add : List Tok) :
    ((varyMerge ts add).map lowerL).Nodup := by
  unfold varyMerge; cases ts.contains starTok with
  | true => simp | false => exact dedupCI_nodup (ts ++ add) []
private theorem dedupCI_covers (xs seen : List Tok) (t : Tok) (ht : t ∈ xs) :
    lowerL t ∈ seen ∨ ∃ u ∈ dedupCI xs seen, lowerL u = lowerL t := by
  induction xs generalizing seen with
  | nil => cases ht
  | cons x rest ih =>
    simp only [List.mem_cons] at ht; unfold dedupCI; cases hc : seen.contains (lowerL x) with
    | true =>
      simp only [↓reduceIte]
      rcases ht with rfl | hrest; (. exact Or.inl (List.mem_of_elem_eq_true hc)); (. exact ih seen hrest)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rcases ht with rfl | hrest; (. exact Or.inr (.intro t (.intro (List.mem_cons_self ..) rfl)))
      · rcases ih (lowerL x :: seen) hrest with hseen | ⟨u, hu, heq⟩
        · simp only [List.mem_cons] at hseen
          rcases hseen with heqx | hseen'; (. exact Or.inr (.intro x (.intro (List.mem_cons_self ..) heqx.symm)))
          · exact Or.inl hseen'
        · exact Or.inr ⟨u, List.mem_cons_of_mem _ hu, heq⟩
/-- Every input token (from `ts` or `add`) is preserved case-insensitively unless the output is `[*]`. -/
theorem vary_merge_no_drop (ts add : List Tok) (t : Tok) (ht : t ∈ ts ∨ t ∈ add)
    (hnostar : varyMerge ts add ≠ [starTok]) :
    ∃ u ∈ varyMerge ts add, lowerL u = lowerL t := by
  unfold varyMerge at hnostar |-; cases hc : ts.contains starTok with
  | true => rw [hc] at hnostar; simp at hnostar
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hmem : t ∈ ts ++ add := List.mem_append.mpr ht
    rcases dedupCI_covers (ts ++ add) [] t hmem with hnil | hfound; (. cases hnil); (. exact hfound)
/-- Output is `[*]` iff an input token of `ts` is `*` (when adding `Accept-Encoding`). -/
theorem vary_star_canonical (ts : List Tok) :
    varyMerge ts [acceptEncodingTok] = [starTok] ↔ ts.contains starTok = true := by
  unfold varyMerge; constructor
  · intro h
    cases hc : ts.contains starTok with
    | true => rfl
    | false =>
      rw [hc] at h; simp only [Bool.false_eq_true, reduceIte] at h
      have hcov := dedupCI_covers (ts ++ [acceptEncodingTok]) [] acceptEncodingTok
        (List.mem_append_right ts (List.mem_cons_self ..))
      rcases hcov with hnil | ⟨u, hu, heq⟩
      · cases hnil
      · rw [h] at hu
        simp only [List.mem_singleton] at hu; subst hu
        have : lowerL starTok ≠ lowerL acceptEncodingTok := by decide
        exact absurd heq this
  . intro h; rw [h]; rfl
/-! ### `Accept-Encoding` negotiation (§3.1) -/
/-- Minimum explicit quality (0..1000) for a coding across all listed members (lowest duplicate wins). -/
def minExplicitQ (ae : List (Coding × Nat)) (c : Coding) : Option Nat :=
  ae.foldl (fun acc p =>
    if p.1 == c then
      match acc with
      | none => some p.2
      | some cur => some (min cur p.2)
    else acc) none
/-- Effective quality of a coding under §3.1: explicit lowest q, else `*` q, else `1` for `identity`
    and `0` for other codings. -/
def effQ (ae : List (Coding × Nat)) (wildcardQ : Option Nat) (c : Coding) : Nat :=
  match minExplicitQ ae c with
  | some q => q
  | none =>
    match wildcardQ with
    | some wq => wq
    | none => if c == .identity then 1 else 0
/-- Candidate comparison: higher effective q wins; ties break by `codingRank`. -/
def betterCoding (ae : List (Coding × Nat)) (wildcardQ : Option Nat) (a b : Coding) : Bool :=
  let qa := effQ ae wildcardQ a
  let qb := effQ ae wildcardQ b
  (qa > qb) || (qa == qb && codingRank a > codingRank b)
/-- Pick the best coding with `effQ > 0` from `cands`, starting with `best`. -/
def pickBest (ae : List (Coding × Nat)) (wildcardQ : Option Nat) :
    List Coding → Option Coding → Option Coding
  | [], best => best
  | c :: cs, best =>
    if effQ ae wildcardQ c > 0 then
      match best with
      | none => pickBest ae wildcardQ cs (some c)
      | some b =>
        if betterCoding ae wildcardQ c b then
          pickBest ae wildcardQ cs (some c)
        else
          pickBest ae wildcardQ cs (some b)
    else
      pickBest ae wildcardQ cs best
/-- RFC 9110 §12.5.3 negotiation with Wave 7's intentional identity fallback (§3.1). -/
def aeNegotiate (ae : List (Coding × Nat)) (wildcardQ : Option Nat)
    (offered : List Coding) (oversize : Bool) : Coding :=
  if oversize || (ae.isEmpty && wildcardQ.isNone) then
    .identity
  else
    match pickBest ae wildcardQ (offered ++ [.identity]) none with
    | some c => c
    | none => .identity
private theorem pickBest_sound (ae : List (Coding × Nat)) (wq : Option Nat)
    (cs : List Coding) (best : Option Coding) (c : Coding)
    (h : pickBest ae wq cs best = some c) :
    (best = some c) ∨ (c ∈ cs ∧ effQ ae wq c > 0) := by
  induction cs generalizing best with
  | nil => simp only [pickBest] at h; exact Or.inl h
  | cons x xs ih =>
    simp only [pickBest] at h; by_cases hq : effQ ae wq x > 0
    · simp only [hq, ↓reduceIte] at h
      cases best with
      | none =>
        rcases ih (some x) h with hb | ⟨hmem, hpos⟩
        . injection hb with hb'; subst hb'; exact Or.inr (.intro (List.mem_cons_self ..) hq)
        · exact Or.inr ⟨List.mem_cons_of_mem _ hmem, hpos⟩
      | some b =>
        by_cases hbet : betterCoding ae wq x b = true
        · simp only [hbet, ↓reduceIte] at h
          rcases ih (some x) h with hb | ⟨hmem, hpos⟩
          . injection hb with hb'; subst hb'; exact Or.inr (.intro (List.mem_cons_self ..) hq)
          · exact Or.inr ⟨List.mem_cons_of_mem _ hmem, hpos⟩
        · simp only [hbet, Bool.false_eq_true, ↓reduceIte] at h
          rcases ih (some b) h with hb | ⟨hmem, hpos⟩
          (. exact Or.inl hb); (. exact Or.inr (.intro (List.mem_cons_of_mem _ hmem) hpos))
    · simp only [hq, ↓reduceIte] at h
      rcases ih best h with hb | ⟨hmem, hpos⟩
      (. exact Or.inl hb); (. exact Or.inr (.intro (List.mem_cons_of_mem _ hmem) hpos))
/-- Any non-identity coding chosen by `aeNegotiate` was offered and had strictly positive effective q. -/
theorem compressed_coding_accepted (ae : List (Coding × Nat)) (wq : Option Nat)
    (offered : List Coding) (oversize : Bool) (c : Coding)
    (hc : aeNegotiate ae wq offered oversize = c) (hne : c ≠ .identity) :
    c ∈ offered ∧ effQ ae wq c > 0 := by
  unfold aeNegotiate at hc; cases ho : (oversize || (ae.isEmpty && wq.isNone)) with
  | true => rw [ho] at hc; simp only [reduceIte] at hc; exact absurd hc.symm hne
  | false =>
    rw [ho] at hc; simp only [Bool.false_eq_true, reduceIte] at hc
    cases hp : pickBest ae wq (offered ++ [.identity]) none with
    | none => rw [hp] at hc; exact absurd hc.symm hne
    | some x =>
      rw [hp] at hc; subst hc
      rcases pickBest_sound ae wq (offered ++ [.identity]) none x hp with hnil | ⟨hmem, hpos⟩
      · cases hnil
      · simp only [List.mem_append, List.mem_singleton] at hmem
        rcases hmem with hoff | hid; (. exact (.intro hoff hpos)); (. exact absurd hid hne)
private theorem pickBest_none_of_zero (ae : List (Coding × Nat)) (wq : Option Nat) (cs : List Coding)
    (hz : ∀ c ∈ cs, effQ ae wq c = 0) :
    pickBest ae wq cs none = none := by
  induction cs with
  | nil => rfl
  | cons x xs ih =>
    have hx := hz x (List.mem_cons_self ..); simp only [pickBest, hx, Nat.lt_irrefl, reduceIte]
    exact ih (fun c hc => hz c (List.mem_cons_of_mem _ hc))
/-- Intentional identity fallback: when every offered coding and identity have effective q = 0,
    Wave 7 falls back to `identity` rather than emitting `406` (§3.1). -/
theorem identity_fallback_policy (ae : List (Coding × Nat)) (wq : Option Nat)
    (offered : List Coding) (oversize : Bool)
    (hall0 : ∀ c ∈ offered, effQ ae wq c = 0) (hid0 : effQ ae wq .identity = 0) :
    aeNegotiate ae wq offered oversize = .identity := by
  unfold aeNegotiate; cases (oversize || (ae.isEmpty && wq.isNone)) with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hzero : ∀ c ∈ offered ++ [.identity], effQ ae wq c = 0 := by
      intro c hc; simp only [List.mem_append, List.mem_singleton] at hc; rcases hc with ho | rfl; (. exact hall0 c ho)
      · exact hid0
    have hnone := pickBest_none_of_zero ae wq (offered ++ [.identity]) hzero; rw [hnone]
/-! ### Single-owner representation selection, `HEAD` split, and conditional evaluation (§3.4) -/
/-- Entity-tag representation shared by W7-M1 and W7-M3. -/
structure Etag where
  weak : Bool
  val : Tok
  deriving DecidableEq
/-- Weaken a strong tag to `W/"x"`; leave a weak tag unchanged. -/
def weakenTag (t : Etag) : Etag := { t with weak := true }
/-- Strong comparison (RFC 9110 §8.8.3.2): neither weak, opaque tokens equal. -/
def strongMatch (a b : Etag) : Bool := !a.weak && !b.weak && (a.val == b.val)
/-- Weak comparison (RFC 9110 §8.8.3.2): opaque tokens equal regardless of weakness. -/
def weakMatch (a b : Etag) : Bool := a.val == b.val
/-- Parsed `If-Match` / `If-None-Match` header value (§4.2). -/
inductive IfList where
  | absent
  | star
  | tags (ts : List Etag)
  | malformed
  deriving DecidableEq
/-- Current representation state for conditional evaluation (§4.2). -/
inductive CondState where
  | absent
  | present (tag : Option Etag)
  deriving DecidableEq
/-- Outcome of `condEval` (§4.2). -/
inductive CondOutcome where
  | proceed
  | notModified
  | preconditionFailed
  | badRequest
  deriving DecidableEq
/-- Safe-method test for `condEval`. -/
def isSafeMeth (m : Meth) : Bool := m == .mGet || m == .headWithBody || m == .headBodyless
/-- RFC 9110 §13.2.2 conditional evaluator (`web.http_cond/cond-eval`). -/
def condEval (m : Meth) (ifMatch ifNoneMatch : IfList) (st : CondState) : CondOutcome :=
  let imOk :=
    match ifMatch with
    | .absent => true
    | .star => match st with | .present _ => true | .absent => false
    | .tags ts =>
      match st with
      | .present (some cur) => ts.any (fun t => strongMatch t cur)
      | _ => false
    | .malformed => false
  if !imOk then
    .preconditionFailed
  else
    match ifNoneMatch with
    | .absent => .proceed
    | .malformed => if isSafeMeth m then .proceed else .badRequest
    | .star =>
      match st with
      | .present _ => if isSafeMeth m then .notModified else .preconditionFailed
      | .absent => .proceed
    | .tags ts =>
      match st with
      | .present (some cur) =>
        if ts.any (fun t => weakMatch t cur) then
          if isSafeMeth m then .notModified else .preconditionFailed
        else .proceed
      | _ => .proceed
/-- Validator generation policy (`EtagGen`). -/
inductive EtagGenMode where
  | genStrong
  | genWeakFast
  deriving DecidableEq
/-- Validator mode for compressed responses (`EtagMode`). -/
inductive EtagMode where
  | weaken
  | variantHash
  deriving DecidableEq
/-- Decision output of `compressDecide` (never encodes; `encodeCalls = 0`). -/
inductive DecideOut where
  | skip (eligible : Bool)
  | apply (coding : Coding)
  deriving DecidableEq
/-- Pure decision step (`compress-decide`): steps 1..9 without encoding. -/
def compressDecide (pol : Policy) (minB maxB : Nat) (r : Resp)
    (ae : List (Coding × Nat)) (wq : Option Nat) (offered : List Coding)
    (aeOversize : Bool) : DecideOut × Nat :=
  if !eligible pol minB maxB r then
    (.skip false, 0)
  else
    let c := aeNegotiate ae wq offered aeOversize
    if c == .identity then (.skip true, 0) else (.apply c, 0)
theorem decide_never_encodes (pol : Policy) (minB maxB : Nat) (r : Resp)
    (ae : List (Coding × Nat)) (wq : Option Nat) (offered : List Coding) (aeOversize : Bool) :
    (compressDecide pol minB maxB r ae wq offered aeOversize).2 = 0 := by
  unfold compressDecide; cases (!eligible pol minB maxB r) with
  | true => rfl | false => dsimp only; cases (aeNegotiate ae wq offered aeOversize == .identity) <;> rfl
/-- ETag generation scope (§3.4): generates only on `2xx` other than `204`, for `bytes` or
    `htmlSingle` within `maxBytes`. Never tags `empty`, `assetId`, `204`, or non-`2xx`. -/
def cgenTag (cgen : Option EtagGenMode) (status : Nat) (src : BodySource)
    (bodyLen maxBytes : Nat) (strongTag weakTag : Etag) : Option Etag :=
  match cgen with
  | none => none
  | some mode =>
    if 200 ≤ status && status < 300 && status != 204 &&
       (src == .bytes || src == .htmlSingle) && bodyLen ≤ maxBytes then
      match mode with
      | .genStrong => some strongTag
      | .genWeakFast => some weakTag
    else
      none
theorem cgen_scope (cgen : Option EtagGenMode) (status : Nat) (src : BodySource)
    (bodyLen maxBytes : Nat) (strongTag weakTag : Etag)
    (hout : src = .empty ∨ src = .assetId ∨ status = 204 ∨ ¬(200 ≤ status ∧ status < 300)) :
    cgenTag cgen status src bodyLen maxBytes strongTag weakTag = none := by
  unfold cgenTag; cases cgen with
  | none => rfl
  | some mode =>
    rcases hout with rfl | rfl | rfl | hst; (. simp); (. simp); (. simp)
    · have hcond : (decide (200 ≤ status) && decide (status < 300)) = false := by
        cases h1 : decide (200 ≤ status) with
        | false => rfl
        | true =>
          cases h2 : decide (status < 300) with
          | false => rfl | true => exact absurd (.intro (of_decide_eq_true h1) (of_decide_eq_true h2)) hst
      simp [hcond]
/-- Route-level certification predicate for bodyless `HEAD` tag retention (§3.4): depends ONLY
    on the validated route set, path, and matched route (never on `extraBlocked` or response facts). -/
def headBodylessKeepTag (rs : CompressRouteSet) (path : Tok) (route : Option RouteKey) : Bool :=
  match route with
  | none => false
  | some rk => rs.headCertified.contains rk && (routePolicy rs path (some rk) == .never)
/-- Inputs to the single-owner `compressSelect` model (§3.4). -/
structure SelectInput where
  rs : CompressRouteSet
  path : Tok
  route : Option RouteKey
  extraBlocked : Bool
  minB : Nat
  maxB : Nat
  cgenMaxBytes : Nat
  etagMode : EtagMode
  cgen : Option EtagGenMode
  ae : List (Coding × Nat)
  wq : Option Nat
  offered : List Coding
  aeOversize : Bool
  ifMatch : IfList
  ifNoneMatch : IfList
  status : Nat
  bodySource : BodySource
  resp : Resp
  handlerTag : Option Etag
  genStrongTag : Etag
  genWeakTag : Etag
  variantTag : Etag
  encodeSmaller : Bool
  hasSetCookie : Bool
  cacheControls : List Tok
  cookies : List Tok
  varyHeaders : List Tok
  deriving DecidableEq
/-- Output of `compressSelect` (§3.4). -/
structure SelectResult where
  status : Nat
  coding : Option Coding
  etag : Option Etag
  vary : List Tok
  evaluatedCond : Bool
  condTag : Option Etag
  cacheControls : List Tok
  cookies : List Tok
  encodeCalls : Nat
  generatedTag : Bool
  deriving DecidableEq
/-- Whether `compressSelect` owns the request (`GET` or `HEAD`, no `Range` / `If-Range`). -/
def ownedRequest (m : Meth) (hasRange : Bool) : Bool :=
  isSafeMeth m && !hasRange
/-- Apply conditional evaluation outcome to a prepared 2xx response. -/
def applyCondOutcome (inp : SelectInput) (selTag : Option Etag) (outVary : List Tok)
    (finalCoding : Option Coding) (finalCalls preCalls : Nat) (genFlag : Bool) : SelectResult :=
  if 200 ≤ inp.status && inp.status < 300 then
    match condEval inp.resp.meth inp.ifMatch inp.ifNoneMatch (.present selTag) with
    | .notModified =>
      if inp.hasSetCookie then
        { status := inp.status, coding := finalCoding, etag := selTag, vary := outVary,
          evaluatedCond := true, condTag := selTag,
          cacheControls := inp.cacheControls, cookies := inp.cookies,
          encodeCalls := finalCalls, generatedTag := genFlag }
      else
        { status := 304, coding := none, etag := selTag, vary := outVary,
          evaluatedCond := true, condTag := selTag,
          cacheControls := inp.cacheControls, cookies := [],
          encodeCalls := preCalls, generatedTag := genFlag }
    | .preconditionFailed =>
      { status := 412, coding := none, etag := none, vary := [],
        evaluatedCond := true, condTag := selTag,
        cacheControls := inp.cacheControls, cookies := inp.cookies,
        encodeCalls := preCalls, generatedTag := genFlag }
    | _ =>
      { status := inp.status, coding := finalCoding, etag := selTag, vary := outVary,
        evaluatedCond := true, condTag := selTag,
        cacheControls := inp.cacheControls, cookies := inp.cookies,
        encodeCalls := finalCalls, generatedTag := genFlag }
  else
    { status := inp.status, coding := finalCoding, etag := selTag, vary := outVary,
      evaluatedCond := false, condTag := none,
      cacheControls := inp.cacheControls, cookies := inp.cookies,
      encodeCalls := finalCalls, generatedTag := genFlag }
/-- Step 3 of `compress-select`: bodyless HEAD. -/
def selectHeadBodyless (inp : SelectInput) : SelectResult :=
  let keep := headBodylessKeepTag inp.rs inp.path inp.route
  let keptTag := if keep then inp.handlerTag else none
  let routePol := routePolicy inp.rs inp.path inp.route
  let outVary := if routePol == .never then inp.varyHeaders else varyMerge inp.varyHeaders [acceptEncodingTok]
  match keptTag with
  | none =>
    { status := inp.status, coding := none, etag := none, vary := outVary,
      evaluatedCond := false, condTag := none,
      cacheControls := inp.cacheControls, cookies := inp.cookies,
      encodeCalls := 0, generatedTag := false }
  | some t =>
    applyCondOutcome inp (some t) outVary none 0 0 false
/-- Step 2 of `compress-select`: body-bearing GET or HEAD. -/
def selectBodyBearing (inp : SelectInput) : SelectResult :=
  let pol := effectivePolicy inp.rs inp.path inp.route inp.extraBlocked
  let dec := (compressDecide pol inp.minB inp.maxB inp.resp inp.ae inp.wq inp.offered inp.aeOversize).1
  let isElig := match dec with | .skip e => e | .apply _ => true
  let outVary := if isElig then varyMerge inp.varyHeaders [acceptEncodingTok] else inp.varyHeaders
  let generated :=
    match inp.handlerTag with
    | some _ => none
    | none => cgenTag inp.cgen inp.status inp.bodySource inp.resp.len inp.cgenMaxBytes inp.genStrongTag inp.genWeakTag
  let baseTag := match inp.handlerTag with | some t => some t | none => generated
  let genFlag := inp.handlerTag.isNone && generated.isSome
  let (selTag, selCoding, preCalls) : Option Etag × Option Coding × Nat :=
    match inp.etagMode with
    | .weaken => (if isElig then baseTag.map weakenTag else baseTag, none, 0)
    | .variantHash =>
      match dec with
      | .apply c => if inp.encodeSmaller then (some inp.variantTag, some c, 1) else (baseTag, none, 1)
      | .skip _ => (baseTag, none, 0)
  let (finalCoding, finalCalls) : Option Coding × Nat :=
    match inp.etagMode, dec with
    | .weaken, .apply c => if inp.encodeSmaller then (some c, 1) else (none, 1)
    | _, _ => (selCoding, preCalls)
  applyCondOutcome inp selTag outVary finalCoding finalCalls preCalls genFlag
/-- Complete single-owner `compress-select` model matching §3.4 steps 1..4. -/
def compressSelect (inp : SelectInput) : SelectResult :=
  if inp.resp.meth == .headBodyless then selectHeadBodyless inp else selectBodyBearing inp
theorem head_bodyless_no_generated_tag (inp : SelectInput)
    (h : inp.resp.meth = .headBodyless) :
    (compressSelect inp).generatedTag = false := by
  unfold compressSelect selectHeadBodyless; simp only [h, beq_self_eq_true, reduceIte]
  cases (if headBodylessKeepTag inp.rs inp.path inp.route = true then inp.handlerTag else none) with
  | none => rfl
  | some t =>
    unfold applyCondOutcome; cases (decide (200 <= inp.status) && decide (inp.status < 300)) with
    | false => rfl
    | true =>
      simp only [reduceIte]; cases condEval inp.resp.meth inp.ifMatch inp.ifNoneMatch (.present (some t)) with
      | notModified => cases inp.hasSetCookie <;> rfl | preconditionFailed => rfl | proceed => rfl | badRequest => rfl
theorem head_bodyless_tag_kept_iff_certified_never (inp : SelectInput) (t : Etag)
    (hm : inp.resp.meth = .headBodyless) (htag : inp.handlerTag = some t)
    (hno412 : condEval .headBodyless inp.ifMatch inp.ifNoneMatch (.present (some t)) ≠ .preconditionFailed) :
    (compressSelect inp).etag = some t ↔
      ∃ rk, inp.route = some rk ∧
            inp.rs.headCertified.contains rk = true ∧
            routePolicy inp.rs inp.path (some rk) = .never := by
  unfold compressSelect selectHeadBodyless; simp only [hm, beq_self_eq_true, reduceIte, htag]
  cases hkeep : headBodylessKeepTag inp.rs inp.path inp.route with
  | false =>
    simp only [Bool.false_eq_true, reduceIte]; constructor; (. intro h; cases h)
    · rintro ⟨rk, hrk, hcert, hpol⟩
      unfold headBodylessKeepTag at hkeep; rw [hrk] at hkeep; dsimp only at hkeep; rw [hcert, hpol] at hkeep
      cases hkeep
  | true =>
    simp only [↓reduceIte]
    have hex : ∃ rk, inp.route = some rk ∧
        inp.rs.headCertified.contains rk = true ∧
        routePolicy inp.rs inp.path (some rk) = .never := by
      unfold headBodylessKeepTag at hkeep
      cases hrk : inp.route with
      | none => rw [hrk] at hkeep; cases hkeep
      | some rk =>
        rw [hrk] at hkeep
        simp only [Bool.and_eq_true, beq_iff_eq] at hkeep
        exact ⟨rk, rfl, hkeep.1, hkeep.2⟩
    constructor; (. intro _; exact hex)
    · intro _
      unfold applyCondOutcome; rw [hm]; cases (decide (200 <= inp.status) && decide (inp.status < 300)) with
      | false => rfl
      | true =>
        simp only [reduceIte]; cases hce : condEval .headBodyless inp.ifMatch inp.ifNoneMatch (.present (some t)) with
        | proceed => rfl | badRequest => rfl | preconditionFailed => exact absurd hce hno412
        | notModified => cases inp.hasSetCookie <;> rfl
theorem head_bodyless_unverified_no_conditional (inp : SelectInput)
    (hm : inp.resp.meth = .headBodyless)
    (hunv : headBodylessKeepTag inp.rs inp.path inp.route = false ∨ inp.handlerTag = none) :
    (compressSelect inp).evaluatedCond = false ∧
    (compressSelect inp).status = inp.status ∧
    (compressSelect inp).coding = none := by
  unfold compressSelect selectHeadBodyless; simp only [hm, beq_self_eq_true, reduceIte]
  rcases hunv with hk | ht; (. simp [hk]); (. cases headBodylessKeepTag inp.rs inp.path inp.route <;> simp [ht])
private theorem applyCondOutcome_coding_none (inp : SelectInput) (selTag : Option Etag) (outVary : List Tok)
    (finalCalls preCalls : Nat) (genFlag : Bool) :
    (applyCondOutcome inp selTag outVary none finalCalls preCalls genFlag).coding = none := by
  unfold applyCondOutcome; cases (decide (200 <= inp.status) && decide (inp.status < 300)) with
  | false => rfl
  | true =>
    cases condEval inp.resp.meth inp.ifMatch inp.ifNoneMatch (.present selTag) with
    | notModified => cases inp.hasSetCookie <;> rfl | preconditionFailed => rfl | proceed => rfl | badRequest => rfl
private theorem applyCondOutcome_coding_some_vary (inp : SelectInput) (selTag : Option Etag) (outVary : List Tok)
    (finalCoding : Option Coding) (finalCalls preCalls : Nat) (genFlag : Bool) (c : Coding)
    (hc : (applyCondOutcome inp selTag outVary finalCoding finalCalls preCalls genFlag).coding = some c) :
    finalCoding = some c ∧ (applyCondOutcome inp selTag outVary finalCoding finalCalls preCalls genFlag).vary = outVary := by
  unfold applyCondOutcome at hc |-; revert hc; cases (decide (200 <= inp.status) && decide (inp.status < 300)) with
  | false => intro hc; exact (.intro hc rfl)
  | true =>
    simp only [reduceIte]; cases condEval inp.resp.meth inp.ifMatch inp.ifNoneMatch (.present selTag) with
    | notModified =>
      cases inp.hasSetCookie with
      | true => intro hc; exact ⟨hc, rfl⟩
      | false => intro hc; cases hc
    | preconditionFailed => intro hc; cases hc
    | proceed => intro hc; exact ⟨hc, rfl⟩
    | badRequest => intro hc; exact ⟨hc, rfl⟩
theorem compressed_vary_covers_ae (inp : SelectInput) (c : Coding)
    (hcod : (compressSelect inp).coding = some c) :
    (compressSelect inp).vary = [starTok] ∨
    ∃ u ∈ (compressSelect inp).vary, lowerL u = lowerL acceptEncodingTok := by
  unfold compressSelect at hcod |-; revert hcod; cases (inp.resp.meth == .headBodyless) with
  | true =>
    simp only [reduceIte]; unfold selectHeadBodyless; intro hcod; dsimp only at hcod; revert hcod
    cases (if headBodylessKeepTag inp.rs inp.path inp.route = true then inp.handlerTag else none) with
    | none => intro hcod; cases hcod | some t => intro hcod; rw [applyCondOutcome_coding_none] at hcod; cases hcod
  | false =>
    simp only [Bool.false_eq_true, reduceIte]; unfold selectBodyBearing; intro hcod
    have (.intro hfc hvary) := applyCondOutcome_coding_some_vary _ _ _ _ _ _ _ c hcod; rw [hvary]
    cases hdec : (compressDecide (effectivePolicy inp.rs inp.path inp.route inp.extraBlocked)
        inp.minB inp.maxB inp.resp inp.ae inp.wq inp.offered inp.aeOversize).1 with
    | skip e =>
      rw [hdec] at hfc; cases hm : inp.etagMode with
      | weaken => rw [hm] at hfc; cases hfc | variantHash => rw [hm] at hfc; cases hfc
    | apply c' =>
      dsimp only; by_cases hs : varyMerge inp.varyHeaders [acceptEncodingTok] = [starTok]; (. exact Or.inl hs)
      · exact Or.inr (vary_merge_no_drop inp.varyHeaders [acceptEncodingTok] acceptEncodingTok
          (Or.inr (List.mem_cons_self ..)) hs)
private theorem applyCondOutcome_eval_2xx (inp : SelectInput) (selTag : Option Etag) (outVary : List Tok)
    (finalCoding : Option Coding) (finalCalls preCalls : Nat) (genFlag : Bool)
    (h2xx : 200 ≤ inp.status ∧ inp.status < 300) :
    (applyCondOutcome inp selTag outVary finalCoding finalCalls preCalls genFlag).evaluatedCond = true := by
  have h2b : (decide (200 <= inp.status) && decide (inp.status < 300)) = true := by simp [h2xx.1, h2xx.2]
  unfold applyCondOutcome; simp only [h2b, reduceIte]
  cases condEval inp.resp.meth inp.ifMatch inp.ifNoneMatch (.present selTag) with
  | notModified => cases inp.hasSetCookie <;> rfl | preconditionFailed => rfl | proceed => rfl | badRequest => rfl
/-- Single-owner evaluation: a 2xx body-bearing response is always evaluated whatever `cgen` is;
    a 2xx bodyless `HEAD` is evaluated iff it kept a certified handler tag. -/
theorem single_owner_evaluates (inp : SelectInput)
    (h2xx : 200 ≤ inp.status ∧ inp.status < 300) :
    (inp.resp.meth ≠ .headBodyless → (compressSelect inp).evaluatedCond = true) ∧
    (inp.resp.meth = .headBodyless →
      ((compressSelect inp).evaluatedCond = true ↔
        headBodylessKeepTag inp.rs inp.path inp.route = true ∧ inp.handlerTag.isSome = true)) := by
  constructor
  · intro hne
    unfold compressSelect; have hnb : (inp.resp.meth == .headBodyless) = false := beq_false_of_ne hne
    simp only [hnb, Bool.false_eq_true, reduceIte]; exact applyCondOutcome_eval_2xx _ _ _ _ _ _ _ h2xx
  · intro hm
    unfold compressSelect selectHeadBodyless; simp only [hm, beq_self_eq_true, reduceIte]
    cases hkeep : headBodylessKeepTag inp.rs inp.path inp.route with
    | false => simp
    | true =>
      cases htag : inp.handlerTag with
      | none => simp
      | some t =>
        simp only [↓reduceIte, Option.isSome_some, and_self, iff_true]
        exact applyCondOutcome_eval_2xx _ _ _ _ _ _ _ h2xx
/-- When conditional evaluation runs on a body-bearing 2xx response and yields a non-412 result,
    `condTag` equals the selected representation's `etag`. -/
theorem cond_uses_selected_tag (inp : SelectInput)
    (h2xx : 200 ≤ inp.status ∧ inp.status < 300)
    (hne : inp.resp.meth ≠ .headBodyless)
    (hno412 : (compressSelect inp).status ≠ 412) :
    (compressSelect inp).evaluatedCond = true ∧
    (compressSelect inp).condTag = (compressSelect inp).etag := by
  have h2b : (decide (200 <= inp.status) && decide (inp.status < 300)) = true := by simp [h2xx.1, h2xx.2]
  have hnb : (inp.resp.meth == .headBodyless) = false := beq_false_of_ne hne
  unfold compressSelect selectBodyBearing at hno412 |-; simp only [hnb, Bool.false_eq_true, reduceIte] at hno412 |-
  unfold applyCondOutcome at hno412 |-; simp only [h2b, reduceIte] at hno412 |-
  cases hce : condEval inp.resp.meth inp.ifMatch inp.ifNoneMatch _ with
  | notModified =>
    cases inp.hasSetCookie <;> exact ⟨rfl, rfl⟩
  | preconditionFailed => rw [hce] at hno412; exact absurd rfl hno412 | proceed => exact (.intro rfl rfl)
  | badRequest => exact ⟨rfl, rfl⟩
/-- `If-None-Match: *` on a present untagged 2xx `GET` (without `Set-Cookie` or `If-Match`) gives `304`. -/
theorem inm_star_untagged_304 (inp : SelectInput)
    (hm : inp.resp.meth = .mGet)
    (h2xx : 200 ≤ inp.status ∧ inp.status < 300)
    (him : inp.ifMatch = .absent) (hinm : inp.ifNoneMatch = .star)
    (hnocookie : inp.hasSetCookie = false)
    (htag : inp.handlerTag = none) (hcgen : inp.cgen = none) :
    (compressSelect inp).status = 304 := by
  have h2b : (decide (200 <= inp.status) && decide (inp.status < 300)) = true := by simp [h2xx.1, h2xx.2]
  unfold compressSelect selectBodyBearing applyCondOutcome
  simp [hm, h2b, him, hinm, hnocookie, htag, hcgen, condEval, isSafeMeth]
private theorem applyCondOutcome_tag_indep (inp : SelectInput) (selTag : Option Etag) (outVary : List Tok)
    (fc1 fc2 : Option Coding) (c1 c2 pc : Nat) (gf : Bool) (s1 s2 : Bool) :
    let r1 := applyCondOutcome { inp with encodeSmaller := s1 } selTag outVary fc1 c1 pc gf
    let r2 := applyCondOutcome { inp with encodeSmaller := s2 } selTag outVary fc2 c2 pc gf
    r1.etag = r2.etag ∧ r1.condTag = r2.condTag := by
  dsimp only
  unfold applyCondOutcome
  cases (decide (200 ≤ inp.status) && decide (inp.status < 300)) with
  | false => exact ⟨rfl, rfl⟩
  | true =>
    cases condEval inp.resp.meth inp.ifMatch inp.ifNoneMatch (.present selTag) with
    | notModified => cases inp.hasSetCookie <;> exact ⟨rfl, rfl⟩
    | preconditionFailed => exact ⟨rfl, rfl⟩
    | proceed => exact ⟨rfl, rfl⟩
    | badRequest => exact ⟨rfl, rfl⟩
/-- In `EtagWeaken` mode, the selected tag of an eligible body-bearing response does not depend
    on whether encoding succeeds (`encodeSmaller`). -/
theorem weaken_tag_independent_of_outcome (inp : SelectInput) (s1 s2 : Bool)
    (hmode : inp.etagMode = .weaken) (hne : inp.resp.meth ≠ .headBodyless) :
    let r1 := compressSelect { inp with encodeSmaller := s1 }
    let r2 := compressSelect { inp with encodeSmaller := s2 }
    r1.etag = r2.etag ∧ r1.condTag = r2.condTag := by
  have hnb : (inp.resp.meth == .headBodyless) = false := beq_false_of_ne hne
  dsimp only
  unfold compressSelect selectBodyBearing
  simp only [hnb, Bool.false_eq_true, ↓reduceIte, hmode]
  exact applyCondOutcome_tag_indep inp _ _ _ _ _ _ _ _ s1 s2
private theorem applyCondOutcome_no_304_cookie (inp : SelectInput) (selTag : Option Etag) (outVary : List Tok)
    (fc : Option Coding) (fcCalls preCalls : Nat) (gf : Bool)
    (hsc : inp.hasSetCookie = true) (hnot304 : inp.status ≠ 304) :
    (applyCondOutcome inp selTag outVary fc fcCalls preCalls gf).status ≠ 304 := by
  unfold applyCondOutcome; cases (decide (200 <= inp.status) && decide (inp.status < 300)) with
  | false => exact hnot304
  | true =>
    simp only [reduceIte]; cases condEval inp.resp.meth inp.ifMatch inp.ifNoneMatch (.present selTag) with
    | notModified => simp [hsc, hnot304] | preconditionFailed => intro h; cases h | proceed => exact hnot304
    | badRequest => exact hnot304
/-- A response carrying `Set-Cookie` is never turned into a `304` (when the input status is not already 304). -/
theorem no_304_with_set_cookie (inp : SelectInput)
    (hsc : inp.hasSetCookie = true) (hnot304 : inp.status ≠ 304) :
    (compressSelect inp).status ≠ 304 := by
  unfold compressSelect; cases (inp.resp.meth == .headBodyless) with
  | false => simp only [Bool.false_eq_true, reduceIte]; exact applyCondOutcome_no_304_cookie inp _ _ _ _ _ _ hsc hnot304
  | true =>
    simp only [reduceIte]; unfold selectHeadBodyless; dsimp only
    cases (if headBodylessKeepTag inp.rs inp.path inp.route = true then inp.handlerTag else none) with
    | none => exact hnot304 | some t => exact applyCondOutcome_no_304_cookie inp (some t) _ none 0 0 false hsc hnot304
private theorem applyCondOutcome_412_preserves (inp : SelectInput) (selTag : Option Etag) (outVary : List Tok)
    (fc : Option Coding) (fcCalls preCalls : Nat) (gf : Bool)
    (hne412 : inp.status ≠ 412)
    (h412 : (applyCondOutcome inp selTag outVary fc fcCalls preCalls gf).status = 412) :
    (applyCondOutcome inp selTag outVary fc fcCalls preCalls gf).cacheControls = inp.cacheControls ∧
    (applyCondOutcome inp selTag outVary fc fcCalls preCalls gf).cookies = inp.cookies ∧
    (applyCondOutcome inp selTag outVary fc fcCalls preCalls gf).coding = none := by
  unfold applyCondOutcome at h412 |-; cases h2 : (decide (200 <= inp.status) && decide (inp.status < 300)) with
  | false => simp only [h2, Bool.false_eq_true, reduceIte] at h412; exact absurd h412 hne412
  | true =>
    simp only [h2, ↓reduceIte] at h412 ⊢
    cases hce : condEval inp.resp.meth inp.ifMatch inp.ifNoneMatch (.present selTag) with
    | notModified =>
      simp only [hce] at h412; cases hsc : inp.hasSetCookie with
      | true => simp only [hsc, ↓reduceIte] at h412; exact absurd h412 hne412
      | false => simp only [hsc, Bool.false_eq_true, ↓reduceIte] at h412; cases h412
    | preconditionFailed => exact ⟨rfl, rfl, rfl⟩
    | proceed => simp only [hce] at h412; exact absurd h412 hne412
    | badRequest => simp only [hce] at h412; exact absurd h412 hne412
/-- A `412` outcome keeps every `Cache-Control` and `Set-Cookie` line of the original response
    and carries no `Content-Encoding`. -/
theorem precondition_failed_keeps_cache_control_and_cookies (inp : SelectInput)
    (h2xx : 200 ≤ inp.status ∧ inp.status < 300)
    (h412 : (compressSelect inp).status = 412) :
    (compressSelect inp).cacheControls = inp.cacheControls ∧
    (compressSelect inp).cookies = inp.cookies ∧
    (compressSelect inp).coding = none := by
  have hne412 : inp.status ≠ 412 := by omega
  unfold compressSelect at h412 |-; cases hm : (inp.resp.meth == .headBodyless) with
  | false =>
    simp only [hm, Bool.false_eq_true, ↓reduceIte] at h412 ⊢
    exact applyCondOutcome_412_preserves inp _ _ _ _ _ _ hne412 h412
  | true =>
    simp only [hm, reduceIte] at h412 |-; unfold selectHeadBodyless at h412 |-; dsimp only at h412 |-
    cases hkt : (if headBodylessKeepTag inp.rs inp.path inp.route = true then inp.handlerTag else none) with
    | none => simp only [hkt] at h412; exact absurd h412 hne412
    | some t =>
      simp only [hkt] at h412 |-; exact applyCondOutcome_412_preserves inp (some t) _ none 0 0 false hne412 h412
private theorem applyCondOutcome_cond_no_encoding (inp : SelectInput) (selTag : Option Etag) (outVary : List Tok)
    (fc : Option Coding) (fcCalls preCalls : Nat) (gf : Bool)
    (hne304 : inp.status ≠ 304) (hne412 : inp.status ≠ 412)
    (hcond : (applyCondOutcome inp selTag outVary fc fcCalls preCalls gf).status = 304 ∨
             (applyCondOutcome inp selTag outVary fc fcCalls preCalls gf).status = 412) :
    (applyCondOutcome inp selTag outVary fc fcCalls preCalls gf).coding = none := by
  unfold applyCondOutcome at hcond |-; cases h2 : (decide (200 <= inp.status) && decide (inp.status < 300)) with
  | false =>
    simp only [h2, Bool.false_eq_true, ↓reduceIte] at hcond
    rcases hcond with h | h; (. exact absurd h hne304); (. exact absurd h hne412)
  | true =>
    simp only [h2, ↓reduceIte] at hcond ⊢
    cases hce : condEval inp.resp.meth inp.ifMatch inp.ifNoneMatch (.present selTag) with
    | notModified =>
      simp only [hce] at hcond |-; cases hsc : inp.hasSetCookie with
      | true =>
        simp only [hsc, ↓reduceIte] at hcond
        rcases hcond with h | h; (. exact absurd h hne304); (. exact absurd h hne412)
      | false => simp only [Bool.false_eq_true, ↓reduceIte]
    | preconditionFailed => rfl
    | proceed => simp only [hce] at hcond; rcases hcond with h | h; (. exact absurd h hne304); (. exact absurd h hne412)
    | badRequest =>
      simp only [hce] at hcond; rcases hcond with h | h; (. exact absurd h hne304); (. exact absurd h hne412)
/-- Neither a `304` nor a `412` conditional outcome ever carries `Content-Encoding`. -/
theorem conditional_outcome_never_encoded (inp : SelectInput)
    (h2xx : 200 ≤ inp.status ∧ inp.status < 300)
    (hcond : (compressSelect inp).status = 304 ∨ (compressSelect inp).status = 412) :
    (compressSelect inp).coding = none := by
  have hne304 : inp.status ≠ 304 := by omega
  have hne412 : inp.status ≠ 412 := by omega
  unfold compressSelect at hcond |-; cases hm : (inp.resp.meth == .headBodyless) with
  | false =>
    simp only [hm, Bool.false_eq_true, ↓reduceIte] at hcond ⊢
    exact applyCondOutcome_cond_no_encoding inp _ _ _ _ _ _ hne304 hne412 hcond
  | true =>
    simp only [hm, reduceIte] at hcond |-; unfold selectHeadBodyless at hcond |-; dsimp only at hcond |-
    cases hkt : (if headBodylessKeepTag inp.rs inp.path inp.route = true then inp.handlerTag else none) with
    | none => rfl
    | some t =>
      simp only [hkt] at hcond ⊢
      exact applyCondOutcome_cond_no_encoding inp (some t) _ none 0 0 false hne304 hne412 hcond
/-! ### Bounded request body decoding (`web.compress_req`, §3.6) -/
/-- Validated request-decoding configuration. -/
structure ReqDecodeCfg where
  maxCompressedBytes : Nat
  maxDecodedBytes : Nat
  maxRatio : Nat
  allow : List Coding
  hMaxCompLo : 1 ≤ maxCompressedBytes
  hMaxCompHi : maxCompressedBytes ≤ 1048576
  hMaxDecLo : 64 ≤ maxDecodedBytes
  hMaxDecHi : maxDecodedBytes ≤ 4194304
  hMaxRatioLo : 1 ≤ maxRatio
  hMaxRatioHi : maxRatio ≤ 1024
/-- Typed request decode errors (§3.6). -/
inductive ReqDecodeErr where
  | inputTooLarge
  | outputLimit
  | workBudget
  | corrupt
  | trailing
  | unsupported
  deriving DecidableEq
/-- Outcome of `reqDecode` (§3.6). -/
inductive ReqDecodeOutcome where
  | pass
  | decoded (outLen : Nat)
  | reject (status : Nat) (err : ReqDecodeErr)
  deriving DecidableEq
def identityTok : Tok := ['i', 'd', 'e', 'n', 't', 'i', 't', 'y']
def gzipTok : Tok := ['g', 'z', 'i', 'p']
def xGzipTok : Tok := ['x', '-', 'g', 'z', 'i', 'p']
def deflateTok : Tok := ['d', 'e', 'f', 'l', 'a', 't', 'e']
def zstdTok : Tok := ['z', 's', 't', 'd']
/-- Parse one `Content-Encoding` token (case-insensitive, `x-gzip` -> `gzip`). -/
def parseContentCoding (t : Tok) : Option Coding :=
  let l := lowerL t
  if l == gzipTok || l == xGzipTok then some .gzip
  else if l == deflateTok then some .deflate
  else if l == zstdTok then some .zstd
  else if l == identityTok then some .identity
  else none
/-- Collect non-identity `Content-Encoding` tokens across all field lines (independent of line splitting). -/
def collectCodingTokens (lines : List (List Tok)) : List Tok :=
  lines.flatten.filter (fun t => !tokEqCI t identityTok)
/-- Ratio-bounded output cap (§3.6 step 7). -/
def decodeCap (cfg : ReqDecodeCfg) (bodyLen : Nat) : Nat :=
  max 64 (min cfg.maxDecodedBytes (cfg.maxRatio * bodyLen))
/-- Pure request decoding model matching §3.6 steps 1..9.
    `decoder` models the budgeted decoder returning `some outLen` (with `outLen ≤ cap`) or `none`. -/
def reqDecode (cfg : ReqDecodeCfg) (lines : List (List Tok)) (bodyLen : Nat)
    (decoder : Coding → Nat → Option Nat) : ReqDecodeOutcome :=
  let toks := collectCodingTokens lines
  match toks with
  | [] => .pass
  | [tok] =>
    match parseContentCoding tok with
    | some c =>
      if !cfg.allow.contains c then
        .reject 415 .unsupported
      else if bodyLen == 0 then
        .reject 400 .corrupt
      else if bodyLen > cfg.maxCompressedBytes then
        .reject 413 .inputTooLarge
      else
        let cap := decodeCap cfg bodyLen
        match decoder c cap with
        | some outLen =>
          if outLen ≤ cap then .decoded outLen else .reject 413 .outputLimit
        | none => .reject 400 .corrupt
    | none => .reject 415 .unsupported
  | _ :: _ :: _ => .reject 415 .unsupported
theorem token_count_gt1_rejected (cfg : ReqDecodeCfg) (lines : List (List Tok)) (bodyLen : Nat)
    (decoder : Coding → Nat → Option Nat)
    (hgt : (collectCodingTokens lines).length > 1) :
    reqDecode cfg lines bodyLen decoder = .reject 415 .unsupported := by
  unfold reqDecode; cases ht : collectCodingTokens lines with
  | nil => rw [ht] at hgt; simp at hgt
  | cons a rest =>
    cases rest with
    | nil => rw [ht] at hgt; simp at hgt | cons b bs => rfl
theorem unknown_rejected_415 (cfg : ReqDecodeCfg) (lines : List (List Tok)) (tok : Tok)
    (bodyLen : Nat) (decoder : Coding → Nat → Option Nat)
    (ht : collectCodingTokens lines = [tok])
    (hunk : parseContentCoding tok = none ∨ ∃ c, parseContentCoding tok = some c ∧ cfg.allow.contains c = false) :
    reqDecode cfg lines bodyLen decoder = .reject 415 .unsupported := by
  unfold reqDecode; rw [ht]; dsimp only
  rcases hunk with hnone | ⟨c, hsome, hnot⟩
  (. rw [hnone]); (. rw [hsome]; dsimp only; rw [hnot]; rfl)
theorem empty_encoded_body_rejected (cfg : ReqDecodeCfg) (lines : List (List Tok)) (tok : Tok)
    (c : Coding) (decoder : Coding → Nat → Option Nat)
    (ht : collectCodingTokens lines = [tok])
    (hp : parseContentCoding tok = some c) (hall : cfg.allow.contains c = true) :
    reqDecode cfg lines 0 decoder = .reject 400 .corrupt := by
  unfold reqDecode; rw [ht]; dsimp only; rw [hp]; dsimp only; rw [hall]; rfl
theorem input_cap_checked_first (cfg : ReqDecodeCfg) (lines : List (List Tok)) (tok : Tok)
    (c : Coding) (bodyLen : Nat) (decoder : Coding → Nat → Option Nat)
    (ht : collectCodingTokens lines = [tok])
    (hp : parseContentCoding tok = some c) (hall : cfg.allow.contains c = true)
    (hover : bodyLen > cfg.maxCompressedBytes) :
    reqDecode cfg lines bodyLen decoder = .reject 413 .inputTooLarge := by
  have hpos : (bodyLen == 0) = false := by
    have h1 := cfg.hMaxCompLo
    have : bodyLen ≠ 0 := by omega
    exact beq_false_of_ne this
  unfold reqDecode; rw [ht]; dsimp only; rw [hp]; dsimp only; rw [hall, hpos]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hover]
theorem ratio_cap_le_2_30 (cfg : ReqDecodeCfg) (bodyLen : Nat)
    (hle : bodyLen ≤ cfg.maxCompressedBytes) :
    cfg.maxRatio * bodyLen ≤ 2 ^ 30 ∧
    64 ≤ decodeCap cfg bodyLen ∧
    decodeCap cfg bodyLen ≤ cfg.maxDecodedBytes := by
  have h1 := cfg.hMaxRatioHi; have h2 := cfg.hMaxCompHi; have h3 := cfg.hMaxDecLo
  have hmul : cfg.maxRatio * bodyLen ≤ 1024 * 1048576 := Nat.mul_le_mul h1 (Nat.le_trans hle h2)
  (refine (.intro (by omega) (.intro ?_ ?_))); (. unfold decodeCap; omega); (. unfold decodeCap; omega)
theorem identity_only_passes (cfg : ReqDecodeCfg) (lines : List (List Tok)) (bodyLen : Nat)
    (decoder : Coding → Nat → Option Nat)
    (hid : ∀ line ∈ lines, ∀ t ∈ line, tokEqCI t identityTok = true) :
    reqDecode cfg lines bodyLen decoder = .pass := by
  have hempty : collectCodingTokens lines = [] := by
    unfold collectCodingTokens; rw [List.filter_eq_nil_iff]; intro t ht
    rcases List.mem_flatten.mp ht with ⟨line, hline, htline⟩
    simp [hid line hline t htline]
  unfold reqDecode; rw [hempty]
theorem decoded_within_cap (cfg : ReqDecodeCfg) (lines : List (List Tok)) (bodyLen outLen : Nat)
    (decoder : Coding → Nat → Option Nat)
    (hdec : reqDecode cfg lines bodyLen decoder = .decoded outLen) :
    outLen ≤ decodeCap cfg bodyLen ∧ outLen ≤ cfg.maxDecodedBytes := by
  unfold reqDecode at hdec; cases ht : collectCodingTokens lines with
  | nil => rw [ht] at hdec; cases hdec
  | cons tok rest =>
    cases rest with
    | cons _ _ => rw [ht] at hdec; cases hdec
    | nil =>
      rw [ht] at hdec; dsimp only at hdec; cases hp : parseContentCoding tok with
      | none => rw [hp] at hdec; cases hdec
      | some c =>
        rw [hp] at hdec; dsimp only at hdec; cases ha : cfg.allow.contains c with
        | false => rw [ha] at hdec; cases hdec
        | true =>
          rw [ha] at hdec; simp only [Bool.not_true, Bool.false_eq_true, reduceIte] at hdec
          cases hb0 : (bodyLen == 0) with
          | true => rw [hb0] at hdec; cases hdec
          | false =>
            rw [hb0] at hdec; simp only [Bool.false_eq_true, reduceIte] at hdec
            by_cases hover : bodyLen > cfg.maxCompressedBytes; (. simp only [hover, reduceIte] at hdec; cases hdec)
            · simp only [hover, ↓reduceIte] at hdec
              cases hres : decoder c (decodeCap cfg bodyLen) with
              | none => rw [hres] at hdec; cases hdec
              | some n =>
                rw [hres] at hdec; dsimp only at hdec; by_cases hle : n <= decodeCap cfg bodyLen
                · simp only [hle, ↓reduceIte, ReqDecodeOutcome.decoded.injEq] at hdec
                  subst hdec
                  have hcap : decodeCap cfg bodyLen ≤ cfg.maxDecodedBytes := by
                    have := cfg.hMaxDecLo; unfold decodeCap; omega
                  exact ⟨hle, Nat.le_trans hle hcap⟩
                · simp only [hle, ↓reduceIte] at hdec; cases hdec
/-! ### Non-vacuity witnesses for W7-M1 -/
theorem compress_witness :
    ∃ (r : Resp), eligible .publicRoute 64 4096 r = true ∧
      aeNegotiate [(.gzip, 1000)] none [.gzip] false = .gzip := by
  refine ⟨{
    legacySensitive := false, markerFound := false, proxyAuth := false,
    noTransform := false, deferredHtml := false, ccPrivate := false,
    ccNoStore := false, isHtml := false, meth := .mGet, bodylessStatus := false,
    hasRange := false, preEncoded := false, compressibleMime := true, len := 1024
  }, by decide, by decide⟩
theorem decode_witness :
    ∃ (cfg : ReqDecodeCfg),
      reqDecode cfg [[gzipTok]] 100 (fun _ cap => some (min 500 cap)) = .decoded 500 := by
  refine ⟨{
    maxCompressedBytes := 262144, maxDecodedBytes := 1048576, maxRatio := 100,
    allow := [.gzip, .deflate, .zstd],
    hMaxCompLo := by decide, hMaxCompHi := by decide,
    hMaxDecLo := by decide, hMaxDecHi := by decide,
    hMaxRatioLo := by decide, hMaxRatioHi := by decide
  }, by decide⟩
end BreachCompressionSoundness
/-! ## W7-M2. Exact-integer GCRA, signed 61-bit bounds, multi-partition tenant tables & domination -/
namespace GcraRateLimitSoundness
open BreachCompressionSoundness (Tok lowerL)
/-- Validated GCRA parameters (`GcraParams`, §4.6). -/
structure Params where
  T : Int
  B : Int
  hT : 0 < T
  hB : 0 < B
  htau : T * B ≤ 2 ^ 52
/-- Burst tolerance `tau = T * B` in nanoseconds. -/
def tau (p : Params) : Int := p.T * p.B
/-- Input validity predicate checked before any arithmetic (§4.6). -/
def valid (p : Params) (tat now c : Int) : Prop :=
  0 ≤ now ∧ now < 2 ^ 59 ∧ 1 ≤ c ∧ c ≤ p.B ∧ 0 ≤ tat ∧ tat ≤ now + tau p
/-- Output of `gcra` (`GcraOutcome` / `GcraDecision`). -/
inductive Out where
  | invalid
  | allow (nt : Int)
  | deny
  deriving DecidableEq
/-- Full GCRA decision fields including `remaining`, `resetS`, and `retryAfterS` (§4.6). -/
structure FullDecision where
  allowed : Bool
  newTat : Int
  limit : Int
  remaining : Int
  resetS : Int
  retryAfterS : Int
  deriving DecidableEq
/-- Ceiling division of non-negative integer `x` by positive `d`: `(x + d - 1) / d`. -/
def ceilDivInt (x d : Int) : Int := (x + d - 1) / d
/-- Validation happens before any arithmetic, exactly as in `gcra-decide` (§7.4). -/
def gcra (p : Params) (tat now c : Int) : Out :=
  if 0 ≤ now ∧ now < 2 ^ 59 ∧ 1 ≤ c ∧ c ≤ p.B ∧ 0 ≤ tat ∧ tat ≤ now + tau p then
    if max tat now + c * p.T - now ≤ tau p then .allow (max tat now + c * p.T) else .deny
  else .invalid
/-- Full decision builder matching §4.6 (`reset-s` defined uniformly on both branches,
    `retry-after-s ≥ 1` on denial). -/
def gcraFull (p : Params) (tat now c : Int) : Option FullDecision :=
  match gcra p tat now c with
  | .invalid => none
  | .allow nt =>
    let rem := (tau p - (nt - now)) / p.T
    let resetS := ceilDivInt (nt - now) 1000000000
    some ⟨true, nt, p.B, rem, resetS, 0⟩
  | .deny =>
    let base := max tat now
    let nt := base + c * p.T
    let rem := (tau p - (base - now)) / p.T
    let resetS := ceilDivInt (base - now) 1000000000
    let retry := max 1 (ceilDivInt (nt - now - tau p) 1000000000)
    some ⟨false, tat, p.B, rem, resetS, retry⟩
/-- Stored TAT after a decision: only an admission changes it (§7.4). -/
def stored (p : Params) (tat now c : Int) : Int :=
  match gcra p tat now c with
  | .allow nt => nt
  | _ => tat
private theorem ite_pos {α : Type} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := by simp [h]
private theorem ite_neg {α : Type} {p : Prop} [Decidable p] {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by simp [h]
private theorem gcra_allow_inv (p : Params) (tat now c nt : Int)
    (h : gcra p tat now c = .allow nt) :
    valid p tat now c ∧ max tat now + c * p.T - now ≤ tau p ∧ nt = max tat now + c * p.T := by
  unfold gcra at h; split at h
  · rename_i hv
    split at h; (. rename_i hle; injection h with heq; exact (.intro hv (.intro hle heq.symm))); (. cases h)
  · cases h
theorem invalid_inputs_rejected (p : Params) (tat now c : Int) (h : ¬ valid p tat now c) :
    gcra p tat now c = .invalid := by unfold valid at h; unfold gcra; exact ite_neg h
theorem invalid_is_noop (p : Params) (tat now c : Int) (h : gcra p tat now c = .invalid) :
    stored p tat now c = tat := by unfold stored; rw [h]
theorem deny_is_noop (p : Params) (tat now c : Int) (h : gcra p tat now c = .deny) :
    stored p tat now c = tat := by unfold stored; rw [h]
theorem tat_monotone (p : Params) (tat now c : Int) :
    tat ≤ stored p tat now c := by
  unfold stored; cases hg : gcra p tat now c with
  | invalid => exact Int.le_refl tat | deny => exact Int.le_refl tat
  | allow nt =>
    dsimp only; have (.intro hv (.intro _ hnt)) := gcra_allow_inv p tat now c nt hg; have hc1 : 1 <= c := hv.2.2.1
    (have h1 : 0 < c * p.T := Int.mul_pos (by omega) p.hT); omega
theorem admit_iff_within_tau (p : Params) (tat now c : Int) (hv : valid p tat now c) :
    (∃ nt, gcra p tat now c = .allow nt) ↔ max tat now + c * p.T - now ≤ tau p := by
  unfold valid at hv; unfold gcra; rw [ite_pos hv]; by_cases hle : max tat now + c * p.T - now <= tau p
  · rw [ite_pos hle]
    exact ⟨fun _ => hle, fun _ => ⟨_, rfl⟩⟩
  · rw [ite_neg hle]
    exact ⟨fun ⟨_, h⟩ => (by cases h), fun h => absurd h hle⟩
theorem retry_after_positive (p : Params) (tat now c : Int) (d : FullDecision)
    (hfull : gcraFull p tat now c = some d) (hdeny : d.allowed = false) :
    1 ≤ d.retryAfterS := by
  unfold gcraFull at hfull; cases hg : gcra p tat now c with
  | invalid => rw [hg] at hfull; cases hfull
  | allow nt => rw [hg] at hfull; injection hfull with h1; rw [<- h1] at hdeny; cases hdeny
  | deny => rw [hg] at hfull; injection hfull with h1; rw [<- h1]; exact Int.le_max_left 1 _
theorem reset_defined_on_both_branches (p : Params) (tat now c : Int) (hv : valid p tat now c) :
    ∃ d, gcraFull p tat now c = some d ∧ 0 ≤ d.resetS ∧
      d.resetS = ceilDivInt (max d.newTat now - now) 1000000000 := by
  unfold gcraFull; cases hg : gcra p tat now c with
  | invalid =>
    exfalso; unfold valid at hv; unfold gcra at hg; rw [ite_pos hv] at hg
    by_cases hle : max tat now + c * p.T - now <= tau p; (. rw [ite_pos hle] at hg; cases hg)
    · rw [ite_neg hle] at hg; cases hg
  | allow nt =>
    have (.intro hv' (.intro _ hnt)) := gcra_allow_inv p tat now c nt hg; have hc1 : 1 <= c := hv'.2.2.1
    (have hpos : 0 < c * p.T := Int.mul_pos (by omega) p.hT); have hge : now <= nt := by omega
    have hmax : max nt now = nt := Int.max_eq_left hge; refine (.intro _ (.intro rfl (.intro ?_ ?_)))
    (. unfold ceilDivInt; exact Int.ediv_nonneg (by omega) (by decide)); (. simp [hmax])
  | deny =>
    (have hle : 0 <= max tat now - now := by omega); refine (.intro _ (.intro rfl (.intro ?_ rfl))); unfold ceilDivInt
    exact Int.ediv_nonneg (by omega) (by decide)
/-- Literal equality needs a valid cost: an idle key always admits a cost in `[1, B]` (§7.4). -/
theorem idle_evict_lossless (p : Params) (tat now c : Int)
    (hidle : 0 ≤ tat ∧ tat ≤ now) (hnow : 0 ≤ now ∧ now < 2 ^ 59) (hc : 1 ≤ c ∧ c ≤ p.B) :
    gcra p tat now c = gcra p now now c := by
  have htau0 : 0 ≤ tau p := Int.mul_nonneg (Int.le_of_lt p.hT) (Int.le_of_lt p.hB)
  have hv1 : 0 ≤ now ∧ now < 2 ^ 59 ∧ 1 ≤ c ∧ c ≤ p.B ∧ 0 ≤ tat ∧ tat ≤ now + tau p := by omega
  have hv2 : 0 ≤ now ∧ now < 2 ^ 59 ∧ 1 ≤ c ∧ c ≤ p.B ∧ 0 ≤ now ∧ now ≤ now + tau p := by omega
  have hmax : max tat now = now := Int.max_eq_right hidle.2
  have hmax2 : max now now = now := Int.max_eq_left (Int.le_refl now); unfold gcra
  rw [ite_pos hv1, ite_pos hv2, hmax, hmax2]
/-- Parameter range soundness from validated `RatePolicy` fields (§4.6). -/
theorem params_in_range (limit periodMs burst : Int)
    (hlimLo : 1 ≤ limit) (hlimHi : limit ≤ 1000000)
    (hperLo : 1 ≤ periodMs) (hperHi : periodMs ≤ 86400000)
    (hburLo : 1 ≤ burst) (hburHi : burst ≤ 1000000)
    (htauChk : ceilDivInt (periodMs * 1000000) limit ≤ (2 ^ 52 : Int) / burst) :
    let tNs := ceilDivInt (periodMs * 1000000) limit
    0 < tNs ∧ tNs ≤ 86400000000000 ∧ tNs * burst ≤ 2 ^ 52 := by
  dsimp only [ceilDivInt] at htauChk ⊢
  have hnumLo : 1000000 ≤ periodMs * 1000000 := by omega
  have hnumHi : periodMs * 1000000 ≤ 86400000000000 := by omega
  have htPos : 0 < (periodMs * 1000000 + limit - 1) / limit := by
    have hge : limit ≤ periodMs * 1000000 + limit - 1 := by omega
    have h1 := Int.ediv_le_ediv (by omega : (0 : Int) < limit) hge
    rw [Int.ediv_self (by omega : limit ≠ 0)] at h1
    omega
  have htHi : (periodMs * 1000000 + limit - 1) / limit ≤ 86400000000000 := by
    have hmul1 : (86400000000000 : Int) * 1 ≤ 86400000000000 * limit :=
      Int.mul_le_mul_of_nonneg_left hlimLo (by decide)
    have hle : periodMs * 1000000 + limit - 1 < (86400000000000 + 1) * limit := by
      rw [Int.add_mul]
      omega
    have hdiv := Int.ediv_lt_of_lt_mul (by omega : (0 : Int) < limit) hle
    omega
  have htauLe : ((periodMs * 1000000 + limit - 1) / limit) * burst ≤ 2 ^ 52 := by
    have hmul := Int.mul_le_mul_of_nonneg_right htauChk (by omega : (0 : Int) ≤ burst)
    have hmod := Int.emod_nonneg (2 ^ 52 : Int) (by omega : burst ≠ 0)
    have hed := Int.mul_ediv_add_emod (2 ^ 52 : Int) burst
    have hcomm : burst * ((2 ^ 52 : Int) / burst) = ((2 ^ 52 : Int) / burst) * burst := Int.mul_comm _ _
    omega
  exact ⟨htPos, htHi, htauLe⟩
/-- Every intermediate of `gcra-decide` stays inside its stated signed bounds and inside `[-2^60, 2^60)` (§7.4). -/
theorem intermediates_in_range (p : Params) (tat now c : Int) (hv : valid p tat now c) :
    0 ≤ max tat now - now ∧ max tat now - now ≤ 2 ^ 52 ∧
    0 < max tat now + c * p.T ∧ max tat now + c * p.T < 2 ^ 60 ∧
    0 < max tat now + c * p.T - now ∧ max tat now + c * p.T - now ≤ 2 ^ 53 ∧
    -(2 ^ 52) ≤ tau p - (max tat now + c * p.T - now) := by
  rcases hv with ⟨hnow0, hnowHi, hc1, hcB, htat0, htatHi⟩
  have hT := p.hT; have hB := p.hB; have htau := p.htau; unfold tau at htatHi |-
  have hcTpos : 0 < c * p.T := Int.mul_pos (by omega) hT
  have hcTle : c * p.T ≤ p.T * p.B := by
    have h1 := Int.mul_le_mul_of_nonneg_right hcB (Int.le_of_lt hT); rw [Int.mul_comm p.B p.T] at h1; exact h1
  have hbaseLo : now ≤ max tat now := Int.le_max_right tat now
  (have hbaseHi : max tat now <= now + p.T * p.B := by exact Int.max_le.mpr (.intro htatHi (by omega))); omega
/-- A 7-byte big-endian hash prefix is always in `[0, 2^56)` (non-negative 61-bit fixnum). -/
def hashPrefix7 (b0 b1 b2 b3 b4 b5 b6 : UInt8) : Nat :=
  (((((b0.toNat * 256 + b1.toNat) * 256 + b2.toNat) * 256 + b3.toNat) * 256 + b4.toNat) * 256 + b5.toNat) * 256 + b6.toNat
theorem hash_prefix_in_range (b0 b1 b2 b3 b4 b5 b6 : UInt8) :
    hashPrefix7 b0 b1 b2 b3 b4 b5 b6 < 2 ^ 56 := by
  have h0 := b0.toNat_lt; have h1 := b1.toNat_lt; have h2 := b2.toNat_lt; have h3 := b3.toNat_lt; have h4 := b4.toNat_lt
  have h5 := b5.toNat_lt; have h6 := b6.toNat_lt; unfold hashPrefix7; omega
/-! ### Reference GCRA trace and burst/rate bounds -/
structure Op (K : Type) where
  key : K
  now : Int
  cost : Int
  deriving DecidableEq
/-- Stored TAT of the isolated reference GCRA after a list of requests of one key (§7.4). -/
def refTat {K : Type} (p : Params) : Int → List (Op K) → Int
  | tat, [] => tat
  | tat, o :: os => refTat p (stored p tat o.now o.cost) os
/-- Total cost admitted by the isolated reference GCRA across `os`. -/
def refAdmitCost {K : Type} (p : Params) : Int → List (Op K) → Int
  | _, [] => 0
  | tat, o :: os =>
    match gcra p tat o.now o.cost with
    | .allow nt => o.cost + refAdmitCost p nt os
    | _ => refAdmitCost p tat os
private theorem refTat_ge_cost {K : Type} (p : Params) (t0 : Int) :
    ∀ (tat : Int) (os : List (Op K)),
      (∀ o ∈ os, t0 ≤ o.now) →
      max tat t0 + refAdmitCost p tat os * p.T ≤ max (refTat p tat os) t0
  | tat, [], _ => by simp [refAdmitCost, refTat]
  | tat, o :: os, hall => by
    have ho : t0 ≤ o.now := hall o (List.mem_cons_self ..)
    have hrest : ∀ x ∈ os, t0 ≤ x.now := fun x hx => hall x (List.mem_cons_of_mem _ hx)
    simp only [refAdmitCost, refTat, stored]
    cases hg : gcra p tat o.now o.cost with
    | invalid => exact refTat_ge_cost p t0 tat os hrest
    | deny => exact refTat_ge_cost p t0 tat os hrest
    | allow nt =>
      have hval : 1 ≤ o.cost ∧ nt = max tat o.now + o.cost * p.T := by
        unfold gcra at hg
        split at hg
        · rename_i hv
          split at hg
          · injection hg with hnt
            exact ⟨hv.2.2.1, hnt.symm⟩
          · cases hg
        · cases hg
      have hpos : 0 < o.cost * p.T := Int.mul_pos (by omega) p.hT
      have hntGe : max tat t0 + o.cost * p.T ≤ max nt t0 := by omega
      have ih := refTat_ge_cost p t0 nt os hrest
      have hmul : (o.cost + refAdmitCost p nt os) * p.T = o.cost * p.T + refAdmitCost p nt os * p.T :=
        Int.add_mul _ _ _
      dsimp only
      omega
private theorem refTat_le_ub {K : Type} (p : Params) (t1 : Int) :
    ∀ (tat : Int) (os : List (Op K)),
      tat ≤ t1 + tau p →
      (∀ o ∈ os, o.now ≤ t1) →
      refTat p tat os ≤ t1 + tau p
  | tat, [], htat, _ => htat
  | tat, o :: os, htat, hall => by
    have ho : o.now ≤ t1 := hall o (List.mem_cons_self ..)
    have hrest : ∀ x ∈ os, x.now ≤ t1 := fun x hx => hall x (List.mem_cons_of_mem _ hx)
    simp only [refTat, stored]
    cases hg : gcra p tat o.now o.cost with
    | invalid => exact refTat_le_ub p t1 tat os htat hrest
    | deny => exact refTat_le_ub p t1 tat os htat hrest
    | allow nt =>
      have hntLe : nt ≤ o.now + tau p := by
        unfold gcra at hg
        split at hg
        · split at hg
          · rename_i hle
            injection hg with hnt
            omega
          · cases hg
        · cases hg
      exact refTat_le_ub p t1 nt os (by omega) hrest
/-- Over any window `[t0, t1]` with `tat0 ≤ t1 + tau p`, total admitted cost obeys
    `admittedCost * T ≤ (t1 - t0) + tau p`. -/
theorem admitted_cost_bounded {K : Type} (p : Params) (tat0 t0 t1 : Int) (os : List (Op K))
    (hwin : t0 ≤ t1) (htat : tat0 ≤ t1 + tau p)
    (hall : ∀ o ∈ os, t0 ≤ o.now ∧ o.now ≤ t1) :
    refAdmitCost p tat0 os * p.T ≤ (t1 - t0) + tau p := by
  have hge := refTat_ge_cost p t0 tat0 os (fun o ho => (hall o ho).1)
  have hle := refTat_le_ub p t1 tat0 os htat (fun o ho => (hall o ho).2)
  have htau0 : 0 ≤ tau p := Int.mul_nonneg (Int.le_of_lt p.hT) (Int.le_of_lt p.hB)
  have hmaxLe : max (refTat p tat0 os) t0 ≤ t1 + tau p := Int.max_le.mpr ⟨hle, by omega⟩
  have hbase : t0 <= max tat0 t0 := Int.le_max_right tat0 t0; omega
/-- Repeating `n` unit-cost requests at time `now` starting from `tat`. -/
def repeatUnit {K : Type} (k : K) (now : Int) : Nat → List (Op K)
  | 0 => []
  | n + 1 => ⟨k, now, 1⟩ :: repeatUnit k now n
private theorem fresh_burst_step {K : Type} (p : Params) (k : K) (now : Int)
    (hnow : 0 ≤ now ∧ now < 2 ^ 59) :
    ∀ (m n : Nat),
      (m + n : Int) ≤ p.B →
      refTat p (now + (m : Int) * p.T) (repeatUnit k now n) = now + ((m + n : Nat) : Int) * p.T ∧
      refAdmitCost p (now + (m : Int) * p.T) (repeatUnit k now n) = (n : Int)
  | m, 0, _ => by simp [repeatUnit, refTat, refAdmitCost]
  | m, n + 1, hle => by
    have hT := p.hT
    have hB := p.hB
    have hmt0 : 0 ≤ (m : Int) * p.T := Int.mul_nonneg (Int.natCast_nonneg m) (Int.le_of_lt hT)
    have hmtLe : (m : Int) * p.T ≤ ((m : Int) + 1) * p.T := by
      rw [Int.add_mul]; omega
    have hm1le : ((m : Int) + 1) * p.T ≤ tau p := by
      unfold tau
      have h1 : (m : Int) + 1 ≤ p.B := by omega
      have h2 := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hT)
      rw [Int.mul_comm p.B p.T] at h2
      exact h2
    have htatLe : now + (m : Int) * p.T ≤ now + tau p := by omega
    have hmax : max (now + (m : Int) * p.T) now = now + (m : Int) * p.T := Int.max_eq_left (by omega)
    have hgc : gcra p (now + (m : Int) * p.T) now 1 = .allow (now + ((m + 1 : Nat) : Int) * p.T) := by
      have hv : 0 ≤ now ∧ now < 2 ^ 59 ∧ (1 : Int) ≤ 1 ∧ (1 : Int) ≤ p.B ∧
          0 ≤ now + (m : Int) * p.T ∧ now + (m : Int) * p.T ≤ now + tau p := by omega
      unfold gcra
      rw [ite_pos hv, hmax]
      have hstep : now + (m : Int) * p.T + 1 * p.T = now + ((m + 1 : Nat) : Int) * p.T := by
        rw [Int.natCast_add, Int.add_mul]; omega
      rw [hstep]
      have hcheck : now + ((m + 1 : Nat) : Int) * p.T - now ≤ tau p := by
        have hcast : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
        rw [hcast]; omega
      rw [ite_pos hcheck]
    simp only [repeatUnit, refTat, refAdmitCost, stored, hgc]
    have ih := fresh_burst_step p k now hnow (m + 1) n (by omega)
    refine ⟨?_, ?_⟩
    · rw [ih.1]
      have : ((m + 1 + n : Nat) : Int) = ((m + (n + 1) : Nat) : Int) := by omega
      rw [this]
    · rw [ih.2]; omega
/-- Starting from idle (`0 ≤ tat ≤ now`), a full burst of `B` unit-cost requests is admitted
    exactly, and the `(B + 1)`-st request at the same instant is denied. -/
theorem fresh_burst_exact {K : Type} (p : Params) (k : K) (tat now : Int)
    (hidle : 0 ≤ tat ∧ tat ≤ now) (hnow : 0 ≤ now ∧ now < 2 ^ 59) :
    let bNat := p.B.toNat
    refAdmitCost p tat (repeatUnit k now bNat) = p.B ∧
    gcra p (refTat p tat (repeatUnit k now bNat)) now 1 = .deny := by
  have hB := p.hB
  have hT := p.hT
  have hbEq : (p.B.toNat : Int) = p.B := Int.toNat_of_nonneg (Int.le_of_lt hB)
  have hbPos : 1 ≤ p.B.toNat := by omega
  cases hb : p.B.toNat with
  | zero => omega
  | succ m =>
    have hmEq : ((m + 1 : Nat) : Int) = p.B := by omega
    have hfirst : gcra p tat now 1 = gcra p now now 1 :=
      idle_evict_lossless p tat now 1 hidle hnow ⟨Int.le_refl 1, by omega⟩
    have htau1 : p.T ≤ tau p := by
      unfold tau
      have := Int.mul_le_mul_of_nonneg_left (by omega : (1 : Int) ≤ p.B) (Int.le_of_lt hT)
      omega
    have hallow1 : gcra p now now 1 = .allow (now + 1 * p.T) := by
      have hv : 0 ≤ now ∧ now < 2 ^ 59 ∧ (1 : Int) ≤ 1 ∧ (1 : Int) ≤ p.B ∧
          0 ≤ now ∧ now ≤ now + tau p := by omega
      unfold gcra
      rw [ite_pos hv, Int.max_eq_left (Int.le_refl now), ite_pos (by omega)]
    have hstepRest := fresh_burst_step p k now hnow 1 m (by omega)
    dsimp only
    simp only [repeatUnit, refAdmitCost, refTat, stored, hfirst, hallow1]
    have h1eq : now + 1 * p.T = now + ((1 : Nat) : Int) * p.T := by simp
    rw [h1eq, hstepRest.1, hstepRest.2]
    refine ⟨by omega, ?_⟩
    have hfullTat : now + ((1 + m : Nat) : Int) * p.T = now + tau p := by
      unfold tau
      have : ((1 + m : Nat) : Int) = p.B := by omega
      rw [this, Int.mul_comm]
    rw [hfullTat]
    have htau0 : 0 ≤ tau p := Int.mul_nonneg (Int.le_of_lt hT) (Int.le_of_lt hB)
    have hv : 0 ≤ now ∧ now < 2 ^ 59 ∧ (1 : Int) ≤ 1 ∧ (1 : Int) ≤ p.B ∧
        0 ≤ now + tau p ∧ now + tau p ≤ now + tau p := by omega
    have hmax : max (now + tau p) now = now + tau p := Int.max_eq_left (by omega)
    unfold gcra
    rw [ite_pos hv, hmax, ite_neg (by omega)]
/-! ### Multi-partition, tenant-aware key table & domination (§4.7, §7.4) -/
/-- One policy's table on one shard (§7.4). -/
structure Table (K T : Type) where
  hw : Int
  res : List (K × Int)
  part : K → Bool
  tenant : K → Option T
  partCap : Bool → Nat
  tenantCap : Nat
  ovf : Bool → Nat → Int
  idx : K → Nat
/-- Partition count (`partSize`, §7.4). -/
def partSize {K T : Type} (t : Table K T) (b : Bool) : Nat :=
  (t.res.filter (fun e => t.part e.1 == b)).length
/-- Principal-partition tenant count (`tenantCount`, §7.4). -/
def tenantCount {K T : Type} [DecidableEq T] (t : Table K T) (a : T) : Nat :=
  (t.res.filter (fun e => t.part e.1 && t.tenant e.1 == some a)).length
/-- Both admission tests of §4.7 step 5, evaluated after reclamation (§7.4). -/
def canStore {K T : Type} [DecidableEq T] (t : Table K T) (k : K) : Bool :=
  decide (partSize t (t.part k) < t.partCap (t.part k)) &&
  (match t.part k, t.tenant k with
   | true, some a => decide (tenantCount t a < t.tenantCap)
   | _, _ => true)
/-- Effective TAT: what every future decision on `k` depends on, including overflow history (§7.4). -/
def eff {K T : Type} [DecidableEq K] (t : Table K T) (k : K) (now : Int) : Int :=
  match t.res.lookup k with
  | some tat => max tat now
  | none => max (t.ovf (t.part k) (t.idx k)) now
/-- Reclaim idle keys (`e.2 ≤ now`) in partition `b`, never touching live keys (`e.2 > now`). -/
def reclaimPart {K T : Type} (t : Table K T) (b : Bool) (now : Int) : Table K T :=
  { t with res := t.res.filter (fun e => !(t.part e.1 == b && decide (e.2 ≤ now))) }
/-- Update a resident key's TAT in place (preserving partition/tenant counts and key uniqueness). -/
def updateRes {K : Type} [DecidableEq K] (k : K) (nt : Int) : List (K × Int) → List (K × Int)
  | [] => []
  | e :: es => if e.1 == k then (k, nt) :: updateRes k nt es else e :: updateRes k nt es
/-- Update one overflow bucket. -/
def updateOvf (ovf : Bool → Nat → Int) (b : Bool) (i : Nat) (nt : Int) : Bool → Nat → Int :=
  fun b' i' => if b' == b && i' == i then nt else ovf b' i'
/-- Store an admitted absent key into a resident slot (reclaiming idle keys first if needed)
    or into its keyed overflow bucket (§4.7 step 5). -/
def storeAbsent {K T : Type} [DecidableEq T] (t1 : Table K T) (k : K) (nt now : Int) : Table K T :=
  if canStore t1 k then
    { t1 with res := (k, nt) :: t1.res }
  else
    let t2 := reclaimPart t1 (t1.part k) now
    if canStore t2 k then
      { t2 with res := (k, nt) :: t2.res }
    else
      { t2 with ovf := updateOvf t2.ovf (t1.part k) (t1.idx k) nt }
/-- One table step following §4.7 steps 1..5 (§7.4). -/
def check {K T : Type} [DecidableEq K] [DecidableEq T] (p : Params) (t : Table K T) (o : Op K) :
    Table K T × Bool :=
  if 0 ≤ o.now ∧ o.now < 2 ^ 59 ∧ 1 ≤ o.cost ∧ o.cost ≤ p.B then
    let now := max o.now t.hw
    let t1 : Table K T := { t with hw := now }
    match t.res.lookup o.key with
    | some tat =>
      match gcra p tat now o.cost with
      | .allow nt => ({ t1 with res := updateRes o.key nt t1.res }, true)
      | _ => (t1, false)
    | none =>
      match gcra p (t.ovf (t.part o.key) (t.idx o.key)) now o.cost with
      | .allow nt => (storeAbsent t1 o.key nt now, true)
      | _ => (t1, false)
  else
    (t, false)
/-- Execute a trace of operations on one policy's shard table (§7.4). -/
def run {K T : Type} [DecidableEq K] [DecidableEq T] (p : Params) (t : Table K T) (ops : List (Op K)) :
    Table K T :=
  ops.foldl (fun acc o => (check p acc o).1) t
/-- Idle effective-TAT equivalence: an idle resident key (`tat ≤ now`) has the same effective TAT
    as an absent key whose overflow bucket is `≤ now`. -/
theorem idle_eff_equiv {K T : Type} [DecidableEq K] (t : Table K T) (k : K) (tat now : Int)
    (hres : t.res.lookup k = some tat) (hidle : tat ≤ now)
    (hovf : t.ovf (t.part k) (t.idx k) ≤ now) :
    eff t k now = max (t.ovf (t.part k) (t.idx k)) now := by
  unfold eff; rw [hres]; dsimp only; rw [Int.max_eq_right hidle, Int.max_eq_right hovf]
private theorem updateRes_filter_length {K : Type} [DecidableEq K] (k : K) (nt : Int)
    (P : K → Bool) (xs : List (K × Int)) :
    ((updateRes k nt xs).filter (fun e => P e.1)).length =
    (xs.filter (fun e => P e.1)).length := by
  induction xs with
  | nil => rfl
  | cons e es ih =>
    unfold updateRes; cases he : (e.1 == k) with
    | false => simp only [Bool.false_eq_true, reduceIte, List.filter_cons]; cases P e.1 <;> simp [ih]
    | true =>
      have hkeq : e.1 = k := eq_of_beq he; simp only [reduceIte, List.filter_cons, hkeq]; cases P k <;> simp [ih]
private theorem filter_filter_length_le {α : Type} (p q : α → Bool) (xs : List α) :
    ((xs.filter p).filter q).length ≤ (xs.filter q).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.filter_cons, List.filter_cons]; cases p x with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases q x <;> simp only [↓reduceIte, Bool.false_eq_true, List.length_cons] <;> omega
    | true =>
      simp only [↓reduceIte, List.filter_cons]
      cases q x <;> simp only [↓reduceIte, Bool.false_eq_true, List.length_cons] <;> omega
private theorem partSize_reclaim_le {K T : Type} (t : Table K T) (b b' : Bool) (now : Int) :
    partSize (reclaimPart t b now) b' ≤ partSize t b' :=
  filter_filter_length_le _ _ t.res
private theorem tenantCount_reclaim_le {K T : Type} [DecidableEq T] (t : Table K T) (b : Bool)
    (now : Int) (a : T) :
    tenantCount (reclaimPart t b now) a ≤ tenantCount t a :=
  filter_filter_length_le _ _ t.res
private theorem storeAbsent_fields {K T : Type} [DecidableEq T] (t1 : Table K T) (k : K) (nt now : Int) :
    (storeAbsent t1 k nt now).hw = t1.hw ∧
    (storeAbsent t1 k nt now).part = t1.part ∧
    (storeAbsent t1 k nt now).tenant = t1.tenant ∧
    (storeAbsent t1 k nt now).partCap = t1.partCap ∧
    (storeAbsent t1 k nt now).tenantCap = t1.tenantCap ∧
    (storeAbsent t1 k nt now).idx = t1.idx := by
  unfold storeAbsent; cases canStore t1 k with
  | true => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | false =>
    dsimp only
    cases canStore (reclaimPart t1 (t1.part k) now) k <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem partSize_cons_le {K T : Type} [DecidableEq T] (t : Table K T) (k : K) (nt : Int)
    (h0 : ∀ b, partSize t b ≤ t.partCap b) (hc : canStore t k = true) :
    ∀ b, partSize { t with res := (k, nt) :: t.res } b ≤ t.partCap b := by
  intro b; unfold canStore at hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; unfold partSize at hc |-
  dsimp only; rw [List.filter_cons]; cases hb : (t.part k == b) with
  | false => exact h0 b | true => have hbeq : t.part k = b := eq_of_beq hb; rw [<- hbeq]; exact hc.1
private theorem storeAbsent_partSize {K T : Type} [DecidableEq T] (t1 : Table K T) (k : K) (nt now : Int)
    (h0 : ∀ b, partSize t1 b ≤ t1.partCap b) :
    ∀ b, partSize (storeAbsent t1 k nt now) b ≤ t1.partCap b := by
  unfold storeAbsent; cases hc1 : canStore t1 k with
  | true => simp only [reduceIte]; exact partSize_cons_le t1 k nt h0 hc1
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have ht2 : ∀ b, partSize (reclaimPart t1 (t1.part k) now) b ≤ (reclaimPart t1 (t1.part k) now).partCap b :=
      fun b => Nat.le_trans (partSize_reclaim_le t1 (t1.part k) b now) (h0 b)
    cases hc2 : canStore (reclaimPart t1 (t1.part k) now) k with
    | true => simp only [reduceIte]; exact partSize_cons_le (reclaimPart t1 (t1.part k) now) k nt ht2 hc2
    | false => simp only [Bool.false_eq_true, reduceIte]; exact ht2
private theorem partSize_step {K T : Type} [DecidableEq K] [DecidableEq T]
    (p : Params) (t : Table K T) (o : Op K)
    (h0 : ∀ b, partSize t b ≤ t.partCap b) :
    ∀ b, partSize (check p t o).1 b ≤ (check p t o).1.partCap b := by
  unfold check; by_cases hval : 0 <= o.now /\ o.now < 2 ^ 59 /\ 1 <= o.cost /\ o.cost <= p.B
  · rw [ite_pos hval]
    dsimp only; cases t.res.lookup o.key with
    | some tat =>
      dsimp only; cases gcra p tat (max o.now t.hw) o.cost with
      | allow nt =>
        intro b; unfold partSize; dsimp only
        rw [updateRes_filter_length o.key nt (fun x => t.part x == b) t.res]; exact h0 b
      | invalid => exact h0 | deny => exact h0
    | none =>
      dsimp only; cases gcra p (t.ovf (t.part o.key) (t.idx o.key)) (max o.now t.hw) o.cost with
      | invalid => exact h0 | deny => exact h0
      | allow nt =>
        intro b; dsimp only; rw [(storeAbsent_fields { t with hw := max o.now t.hw } o.key nt (max o.now t.hw)).2.2.2.1]
        exact storeAbsent_partSize { t with hw := max o.now t.hw } o.key nt (max o.now t.hw) h0 b
  · rw [ite_neg hval]; exact h0
private theorem check_caps_eq {K T : Type} [DecidableEq K] [DecidableEq T]
    (p : Params) (t : Table K T) (o : Op K) :
    (check p t o).1.partCap = t.partCap ∧ (check p t o).1.tenantCap = t.tenantCap := by
  unfold check; by_cases hval : 0 <= o.now /\ o.now < 2 ^ 59 /\ 1 <= o.cost /\ o.cost <= p.B
  · rw [ite_pos hval]; dsimp only
    cases t.res.lookup o.key with
    | some tat => dsimp only; cases gcra p tat (max o.now t.hw) o.cost <;> exact ⟨rfl, rfl⟩
    | none =>
      dsimp only; cases gcra p (t.ovf (t.part o.key) (t.idx o.key)) (max o.now t.hw) o.cost with
      | invalid => exact (.intro rfl rfl) | deny => exact (.intro rfl rfl)
      | allow nt =>
        have hf := storeAbsent_fields { t with hw := max o.now t.hw } o.key nt (max o.now t.hw)
        exact ⟨hf.2.2.2.1, hf.2.2.2.2.1⟩
  · rw [ite_neg hval]; exact ⟨rfl, rfl⟩
theorem partition_bounded {K T : Type} [DecidableEq K] [DecidableEq T] (p : Params) (t : Table K T)
    (ops : List (Op K)) (h0 : ∀ b, partSize t b ≤ t.partCap b) :
    ∀ b, partSize (run p t ops) b ≤ t.partCap b := by
  induction ops generalizing t with
  | nil => exact h0
  | cons o os ih =>
    unfold run; simp only [List.foldl_cons]; have hstep := partSize_step p t o h0; rw [<- (check_caps_eq p t o).1]
    exact ih (check p t o).1 hstep
private theorem filter_bool_partition {α : Type} (f : α → Bool) (xs : List α) :
    (xs.filter (fun x => f x == true)).length + (xs.filter (fun x => f x == false)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filter_cons, List.filter_cons, List.length_cons]; cases hx : f x with
    | true =>
      have h1 : (true == true) = true := rfl; have h2 : (true == false) = false := rfl
      rw [h1, h2]; simp only [↓reduceIte, Bool.false_eq_true, List.length_cons]; omega
    | false =>
      have h1 : (false == true) = false := rfl; have h2 : (false == false) = true := rfl
      rw [h1, h2]; simp only [↓reduceIte, Bool.false_eq_true, List.length_cons]; omega
theorem table_size_bounded {K T : Type} [DecidableEq K] [DecidableEq T] (p : Params) (t : Table K T)
    (ops : List (Op K)) (h0 : ∀ b, partSize t b ≤ t.partCap b) :
    (run p t ops).res.length ≤ t.partCap true + t.partCap false := by
  have hb := partition_bounded p t ops h0
  have hsum := filter_bool_partition (fun e : K × Int => (run p t ops).part e.1) (run p t ops).res
  have ht := hb true; have hf := hb false; unfold partSize at ht hf; omega
private theorem tenantCount_cons_le {K T : Type} [DecidableEq T] (t : Table K T) (k : K) (nt : Int)
    (h0 : ∀ a, tenantCount t a ≤ t.tenantCap) (hc : canStore t k = true) :
    ∀ a, tenantCount { t with res := (k, nt) :: t.res } a ≤ t.tenantCap := by
  intro a; unfold canStore at hc; simp only [Bool.and_eq_true] at hc; unfold tenantCount; dsimp only
  rw [List.filter_cons]; cases hp : t.part k with
  | false => exact h0 a
  | true =>
    cases ht : t.tenant k with
    | none => have : (none == some a) = false := rfl; simp only [Bool.true_and, this]; exact h0 a
    | some a' =>
      cases ha : (some a' == some a) with
      | false => simp only [Bool.and_false]; exact h0 a
      | true =>
        (have haeq : a' = a := by have := eq_of_beq ha; injection this); subst haeq; have htc := hc.2
        rw [hp, ht] at htc; dsimp only at htc; simp only [decide_eq_true_eq] at htc
        simp only [Bool.and_self, reduceIte, List.length_cons]; exact htc
private theorem storeAbsent_tenantCount {K T : Type} [DecidableEq T] (t1 : Table K T) (k : K) (nt now : Int)
    (h0 : ∀ a, tenantCount t1 a ≤ t1.tenantCap) :
    ∀ a, tenantCount (storeAbsent t1 k nt now) a ≤ t1.tenantCap := by
  unfold storeAbsent; cases hc1 : canStore t1 k with
  | true => simp only [reduceIte]; exact tenantCount_cons_le t1 k nt h0 hc1
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have ht2 : ∀ a, tenantCount (reclaimPart t1 (t1.part k) now) a ≤ (reclaimPart t1 (t1.part k) now).tenantCap :=
      fun a => Nat.le_trans (tenantCount_reclaim_le t1 (t1.part k) now a) (h0 a)
    cases hc2 : canStore (reclaimPart t1 (t1.part k) now) k with
    | true => simp only [reduceIte]; exact tenantCount_cons_le (reclaimPart t1 (t1.part k) now) k nt ht2 hc2
    | false => simp only [Bool.false_eq_true, reduceIte]; exact ht2
private theorem tenantCount_step {K T : Type} [DecidableEq K] [DecidableEq T]
    (p : Params) (t : Table K T) (o : Op K)
    (h0 : ∀ a, tenantCount t a ≤ t.tenantCap) :
    ∀ a, tenantCount (check p t o).1 a ≤ (check p t o).1.tenantCap := by
  unfold check; by_cases hval : 0 <= o.now /\ o.now < 2 ^ 59 /\ 1 <= o.cost /\ o.cost <= p.B
  · rw [ite_pos hval]; dsimp only
    cases t.res.lookup o.key with
    | some tat =>
      dsimp only; cases gcra p tat (max o.now t.hw) o.cost with
      | allow nt =>
        intro a; unfold tenantCount; dsimp only
        rw [updateRes_filter_length o.key nt (fun x => t.part x && t.tenant x == some a) t.res]; exact h0 a
      | invalid => exact h0 | deny => exact h0
    | none =>
      dsimp only; cases gcra p (t.ovf (t.part o.key) (t.idx o.key)) (max o.now t.hw) o.cost with
      | invalid => exact h0 | deny => exact h0
      | allow nt =>
        intro a; dsimp only
        rw [(storeAbsent_fields { t with hw := max o.now t.hw } o.key nt (max o.now t.hw)).2.2.2.2.1]
        exact storeAbsent_tenantCount { t with hw := max o.now t.hw } o.key nt (max o.now t.hw) h0 a
  · rw [ite_neg hval]; exact h0
theorem tenant_cap_bounded {K T : Type} [DecidableEq K] [DecidableEq T] (p : Params) (t : Table K T)
    (ops : List (Op K)) (h0 : ∀ a, tenantCount t a ≤ t.tenantCap) :
    ∀ a, tenantCount (run p t ops) a ≤ t.tenantCap := by
  induction ops generalizing t with
  | nil => exact h0
  | cons o os ih =>
    unfold run; simp only [List.foldl_cons]; have hstep := tenantCount_step p t o h0; rw [<- (check_caps_eq p t o).2]
    exact ih (check p t o).1 hstep
/-- Table invariant: every resident entry and every overflow bucket satisfies `0 ≤ tat ≤ hw + tau p`,
    and `0 ≤ hw < 2^59`. -/
def TableInv {K T : Type} (p : Params) (t : Table K T) : Prop :=
  0 ≤ t.hw ∧ t.hw < 2 ^ 59 ∧
  (∀ e ∈ t.res, 0 ≤ e.2 ∧ e.2 ≤ t.hw + tau p) ∧
  (∀ b i, 0 ≤ t.ovf b i ∧ t.ovf b i ≤ t.hw + tau p)
private theorem updateRes_mem {K : Type} [DecidableEq K] (k : K) (nt : Int)
    (xs : List (K × Int)) (e : K × Int) (h : e ∈ updateRes k nt xs) :
    e ∈ xs ∨ e = (k, nt) := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    unfold updateRes at h; cases he : (x.1 == k) with
    | false =>
      rw [he] at h; simp only [Bool.false_eq_true, reduceIte, List.mem_cons] at h
      rcases h with rfl | htail; (. exact Or.inl (List.mem_cons_self ..))
      . rcases ih htail with hm | heq; (. exact Or.inl (List.mem_cons_of_mem _ hm)); (. exact Or.inr heq)
    | true =>
      rw [he] at h; simp only [reduceIte, List.mem_cons] at h; rcases h with rfl | htail; (. exact Or.inr rfl)
      . rcases ih htail with hm | heq; (. exact Or.inl (List.mem_cons_of_mem _ hm)); (. exact Or.inr heq)
private theorem storeAbsent_inv {K T : Type} [DecidableEq T]
    (p : Params) (t1 : Table K T) (k : K) (nt now : Int)
    (hinv : TableInv p t1) (hnt : 0 ≤ nt ∧ nt ≤ t1.hw + tau p) :
    TableInv p (storeAbsent t1 k nt now) := by
  rcases hinv with ⟨hhw0, hhwHi, hres, hovf⟩
  unfold storeAbsent; cases canStore t1 k with
  | true =>
    simp only [↓reduceIte]
    refine (.intro hhw0 (.intro hhwHi (.intro ?_ hovf))); intro e he; simp only [List.mem_cons] at he
    rcases he with rfl | hm; (. exact hnt); (. exact hres e hm)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hrecRes : ∀ e ∈ (reclaimPart t1 (t1.part k) now).res, 0 ≤ e.2 ∧ e.2 ≤ t1.hw + tau p :=
      fun e he => hres e (List.mem_filter.mp he).1
    cases canStore (reclaimPart t1 (t1.part k) now) k with
    | true =>
      simp only [↓reduceIte]
      refine (.intro hhw0 (.intro hhwHi (.intro ?_ hovf))); intro e he; simp only [List.mem_cons] at he
      rcases he with rfl | hm; (. exact hnt); (. exact hrecRes e hm)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine (.intro hhw0 (.intro hhwHi (.intro hrecRes ?_))); intro b i; dsimp only [reclaimPart, updateOvf]
      cases (b == t1.part k && i == t1.idx k) with
      | true => exact hnt | false => exact hovf b i
theorem table_inv_preserved {K T : Type} [DecidableEq K] [DecidableEq T]
    (p : Params) (t : Table K T) (o : Op K) (hinv : TableInv p t) :
    TableInv p (check p t o).1 ∧
    ((o.now < 0 ∨ o.now ≥ 2 ^ 59) → (check p t o).1 = t) := by
  rcases hinv with ⟨hhw0, hhwHi, hres, hovf⟩
  refine ⟨?_, ?_⟩
  · unfold check
    by_cases hval : 0 ≤ o.now ∧ o.now < 2 ^ 59 ∧ 1 ≤ o.cost ∧ o.cost ≤ p.B
    · rw [ite_pos hval]; dsimp only
      let now := max o.now t.hw; (have hnow0 : 0 <= now := by omega); have hnowHi : now < 2 ^ 59 := by omega
      have hhwLe : t.hw ≤ now := Int.le_max_right o.now t.hw
      have hres' : ∀ e ∈ t.res, 0 ≤ e.2 ∧ e.2 ≤ now + tau p := fun e he => by
        have := hres e he; omega
      have hovf' : forall b i, 0 <= t.ovf b i /\ t.ovf b i <= now + tau p := fun b i => by have := hovf b i; omega
      have hinv1 : TableInv p { t with hw := now } := ⟨hnow0, hnowHi, hres', hovf'⟩
      cases t.res.lookup o.key with
      | some tat =>
        dsimp only; cases hg : gcra p tat now o.cost with
        | invalid => exact hinv1 | deny => exact hinv1
        | allow nt =>
          have ⟨_, hle, hntEq⟩ := gcra_allow_inv p tat now o.cost nt hg
          have hpos : 0 < o.cost * p.T := Int.mul_pos (by omega) p.hT
          (have hnt : 0 <= nt /\ nt <= now + tau p := by omega); refine (.intro hnow0 (.intro hnowHi (.intro ?_ hovf')))
          intro e he; rcases updateRes_mem o.key nt t.res e he with hm | rfl; (. exact hres' e hm); (. exact hnt)
      | none =>
        dsimp only; cases hg : gcra p (t.ovf (t.part o.key) (t.idx o.key)) now o.cost with
        | invalid => exact hinv1 | deny => exact hinv1
        | allow nt =>
          have ⟨_, hle, hntEq⟩ := gcra_allow_inv p (t.ovf (t.part o.key) (t.idx o.key)) now o.cost nt hg
          have hpos : 0 < o.cost * p.T := Int.mul_pos (by omega) p.hT
          have hnt : 0 ≤ nt ∧ nt ≤ now + tau p := by omega
          exact storeAbsent_inv p { t with hw := now } o.key nt now hinv1 hnt
    · rw [ite_neg hval]; exact ⟨hhw0, hhwHi, hres, hovf⟩
  . intro hbad; unfold check; rw [ite_neg (by omega)]
/-- Round 2 counterexample theorem: if tenant `a` is already at `tenantCap` in the principal
    partition, reclaiming idle keys of OTHER tenants (`tenant ≠ some a`) never makes `canStore`
    true for a key of tenant `a`, so `tenantCount` for `a` stays bounded and the key overflows. -/
theorem reclaim_other_tenant_no_admit {K T : Type} [DecidableEq T]
    (t : Table K T) (k : K) (a : T) (now : Int)
    (hp : t.part k = true) (ht : t.tenant k = some a)
    (hatCap : t.tenantCap ≤ tenantCount t a)
    (hliveA : ∀ e ∈ t.res, t.part e.1 = true → t.tenant e.1 = some a → now < e.2) :
    canStore (reclaimPart t true now) k = false := by
  have hkeep : tenantCount (reclaimPart t true now) a = tenantCount t a := by
    unfold tenantCount reclaimPart; dsimp only
    have hfilt : ∀ xs : List (K × Int),
        (∀ e ∈ xs, t.part e.1 = true → t.tenant e.1 = some a → now < e.2) →
        ((xs.filter (fun e => !(t.part e.1 == true && decide (e.2 ≤ now)))).filter
          (fun e => t.part e.1 && t.tenant e.1 == some a)) =
        xs.filter (fun e => t.part e.1 && t.tenant e.1 == some a) := by
      intro xs
      induction xs with
      | nil => intro _; rfl
      | cons e es ih =>
        intro hall
        have he := hall e (List.mem_cons_self ..)
        have ih' := ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))
        rw [List.filter_cons, List.filter_cons]
        cases hpe : t.part e.1 with
        | false =>
          have hcond : (!(false == true && decide (e.2 ≤ now))) = true := rfl
          rw [hcond]; simp only [↓reduceIte, List.filter_cons, hpe, Bool.false_and, Bool.false_eq_true]
          exact ih'
        | true =>
          cases hte : (t.tenant e.1 == some a) with
          | true =>
            have hta : t.tenant e.1 = some a := eq_of_beq hte
            have hgt : now < e.2 := he hpe hta
            have hnotle : decide (e.2 ≤ now) = false := decide_eq_false (by omega)
            rw [hnotle]
            simp only [beq_self_eq_true, Bool.true_and, Bool.and_false, Bool.not_false,
              ↓reduceIte, List.filter_cons, hpe, hte]
            exact congrArg (e :: ·) ih'
          | false =>
            cases hd : decide (e.2 ≤ now) with
            | false =>
              have hcond : (!(true == true && false)) = true := rfl
              rw [hcond]
              simp only [↓reduceIte, List.filter_cons, hpe, hte, Bool.and_false, Bool.false_eq_true]
              exact ih'
            | true =>
              have hcond : (!(true == true && true)) = false := rfl
              rw [hcond]
              simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_false]
              exact ih'
    rw [hfilt t.res hliveA]
  unfold canStore; have hpart : (reclaimPart t true now).part k = true := hp
  have hten : (reclaimPart t true now).tenant k = some a := ht
  have hcap : (reclaimPart t true now).tenantCap = t.tenantCap := rfl; rw [hpart, hten]; dsimp only; rw [hkeep, hcap]
  have hnotlt : decide (tenantCount t a < t.tenantCap) = false := decide_eq_false (by omega)
  simp only [hnotlt, Bool.and_false]
private theorem lookup_updateRes_ne {K : Type} [DecidableEq K] (k1 k2 : K) (nt : Int)
    (hne : k1 ≠ k2) (xs : List (K × Int)) :
    (updateRes k1 nt xs).lookup k2 = xs.lookup k2 := by
  induction xs with
  | nil => rfl
  | cons e es ih =>
    unfold updateRes; cases he : (e.1 == k1) with
    | false =>
      simp only [Bool.false_eq_true, reduceIte, List.lookup]; cases (k2 == e.1) with
      | true => rfl | false => exact ih
    | true =>
      have hkeq : e.1 = k1 := eq_of_beq he; have hne2 : (k2 == k1) = false := beq_false_of_ne hne.symm
      (have hne3 : (k2 == e.1) = false := by rw [hkeq]; exact hne2); simp only [reduceIte, List.lookup, hne2, hne3]
      exact ih
private theorem lookup_filter_of_keep {K : Type} [DecidableEq K] (k : K) (v : Int)
    (P : K × Int → Bool) (xs : List (K × Int))
    (hlook : xs.lookup k = some v) (hkeep : P (k, v) = true) :
    (xs.filter P).lookup k = some v := by
  induction xs with
  | nil => cases hlook
  | cons e es ih =>
    unfold List.lookup at hlook; cases he : (k == e.1) with
    | true =>
      rw [he] at hlook; dsimp only at hlook; injection hlook with hv; have hkeq : e.1 = k := (eq_of_beq he).symm
      have heeq : e = (k, v) := Prod.ext hkeq hv; rw [heeq, List.filter_cons, hkeep]; simp
    | false =>
      rw [he] at hlook; dsimp only at hlook; rw [List.filter_cons]; cases P e with
      | false => exact ih hlook | true => simp [List.lookup, he, ih hlook]
private theorem storeAbsent_lookup_live_ne {K T : Type} [DecidableEq K] [DecidableEq T]
    (t1 : Table K T) (ko k : K) (tatk nt now : Int)
    (hres : t1.res.lookup k = some tatk) (hlive : now < tatk) (hne : ko ≠ k) :
    (storeAbsent t1 ko nt now).res.lookup k = some tatk := by
  have hne' : (k == ko) = false := beq_false_of_ne hne.symm; unfold storeAbsent; cases canStore t1 ko with
  | true => simp [List.lookup, hne', hres]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hkeep : (!(t1.part k == t1.part ko && decide (tatk ≤ now))) = true := by
      (have hnotle : decide (tatk <= now) = false := decide_eq_false (by omega)); simp [hnotle]
    have hrec : (reclaimPart t1 (t1.part ko) now).res.lookup k = some tatk :=
      lookup_filter_of_keep k tatk _ t1.res hres hkeep
    cases canStore (reclaimPart t1 (t1.part ko) now) ko with
    | true => simp [List.lookup, hne', hrec] | false => exact hrec
/-- A live resident key (`max o.now t.hw < tatk`) is never evicted by a single step on another key. -/
theorem live_resident_never_evicted {K T : Type} [DecidableEq K] [DecidableEq T]
    (p : Params) (t : Table K T) (k : K) (tatk : Int) (o : Op K)
    (hres : t.res.lookup k = some tatk) (hlive : max o.now t.hw < tatk) (hne : o.key ≠ k) :
    (check p t o).1.res.lookup k = some tatk := by
  unfold check; by_cases hval : 0 <= o.now /\ o.now < 2 ^ 59 /\ 1 <= o.cost /\ o.cost <= p.B
  · rw [ite_pos hval]; dsimp only
    cases t.res.lookup o.key with
    | some tat =>
      dsimp only; cases gcra p tat (max o.now t.hw) o.cost with
      | invalid => exact hres | deny => exact hres
      | allow nt => dsimp only; rw [lookup_updateRes_ne o.key k nt hne t.res]; exact hres
    | none =>
      dsimp only; cases gcra p (t.ovf (t.part o.key) (t.idx o.key)) (max o.now t.hw) o.cost with
      | invalid => exact hres | deny => exact hres
      | allow nt =>
        exact storeAbsent_lookup_live_ne { t with hw := max o.now t.hw } o.key k tatk nt (max o.now t.hw) hres hlive hne
  · rw [ite_neg hval]; exact hres
private theorem check_hw_val {K T : Type} [DecidableEq K] [DecidableEq T]
    (p : Params) (t : Table K T) (o : Op K) :
    (check p t o).1.hw = t.hw ∨ (check p t o).1.hw = max o.now t.hw := by
  unfold check; by_cases hval : 0 <= o.now /\ o.now < 2 ^ 59 /\ 1 <= o.cost /\ o.cost <= p.B
  · rw [ite_pos hval]; dsimp only
    cases t.res.lookup o.key with
    | some tat => dsimp only; cases gcra p tat (max o.now t.hw) o.cost <;> exact Or.inr rfl
    | none =>
      dsimp only; cases gcra p (t.ovf (t.part o.key) (t.idx o.key)) (max o.now t.hw) o.cost with
      | invalid => exact Or.inr rfl | deny => exact Or.inr rfl
      | allow nt => exact Or.inr (storeAbsent_fields { t with hw := max o.now t.hw } o.key nt (max o.now t.hw)).1
  · rw [ite_neg hval]; exact Or.inl rfl
/-- Spray resistance: any sequence of checks on keys other than `k` at times `< tatk`
    leaves a live resident key `k` resident with its exact `tatk` (§7.4). -/
theorem spray_preserves_live_keys {K T : Type} [DecidableEq K] [DecidableEq T] (p : Params) (t : Table K T)
    (k : K) (tatk : Int) (ops : List (Op K))
    (hres : t.res.lookup k = some tatk) (hlive : t.hw < tatk)
    (hother : ∀ o ∈ ops, o.key ≠ k) (htime : ∀ o ∈ ops, o.now < tatk) :
    (run p t ops).res.lookup k = some tatk := by
  induction ops generalizing t with
  | nil => exact hres
  | cons o os ih =>
    unfold run; simp only [List.foldl_cons]; have hoNe := hother o (List.mem_cons_self ..)
    have hoTime := htime o (List.mem_cons_self ..)
    have hres1 := live_resident_never_evicted p t k tatk o hres (Int.max_lt.mpr ⟨hoTime, hlive⟩) hoNe
    have hhw1 : (check p t o).1.hw < tatk := by
      rcases check_hw_val p t o with h1 | h2; (. rw [h1]; exact hlive)
      · rw [h2]; exact Int.max_lt.mpr ⟨hoTime, hlive⟩
    exact ih (check p t o).1 hres1 hhw1
      (fun x hx => hother x (List.mem_cons_of_mem _ hx))
      (fun x hx => htime x (List.mem_cons_of_mem _ hx))
/-- Per-policy isolated table map (`PolicyId → Table K T`): an operation on `pid1` leaves
    every other policy `pid2 ≠ pid1` completely untouched. -/
def policyCheck {P K T : Type} [DecidableEq P] [DecidableEq K] [DecidableEq T]
    (paramsOf : P → Params) (tables : P → Table K T) (pid : P) (o : Op K) :
    (P → Table K T) × Bool :=
  let r := check (paramsOf pid) (tables pid) o
  (fun q => if q == pid then r.1 else tables q, r.2)
theorem policies_isolated {P K T : Type} [DecidableEq P] [DecidableEq K] [DecidableEq T]
    (paramsOf : P → Params) (tables : P → Table K T) (pid1 pid2 : P) (o : Op K)
    (hne : pid1 ≠ pid2) :
    (policyCheck paramsOf tables pid1 o).1 pid2 = tables pid2 := by
  unfold policyCheck; have hnb : (pid2 == pid1) = false := beq_false_of_ne hne.symm; simp [hnb]
/-! ### Effective-TAT domination & residency-independent cost bound (§4.7, §7.4) -/
/-- Admitted requests of `k` recorded at the shard time `max o.now t.hw` (§7.4). -/
def admittedOf {K T : Type} [DecidableEq K] [DecidableEq T] (p : Params) (t : Table K T) (k : K) :
    List (Op K) → List (Op K)
  | [] => []
  | o :: os =>
    let r := check p t o
    let o' : Op K := { o with now := max o.now t.hw }
    if o.key = k ∧ r.2 = true then o' :: admittedOf p r.1 k os else admittedOf p r.1 k os
private theorem check_hw_mono {K T : Type} [DecidableEq K] [DecidableEq T]
    (p : Params) (t : Table K T) (o : Op K) :
    t.hw ≤ (check p t o).1.hw := by
  rcases check_hw_val p t o with h1 | h2; (. rw [h1]; exact Int.le_refl _); (. rw [h2]; exact Int.le_max_right _ _)
private theorem lookup_updateRes_self {K : Type} [DecidableEq K] (k : K) (nt : Int)
    (xs : List (K × Int)) (v : Int) (h : xs.lookup k = some v) :
    (updateRes k nt xs).lookup k = some nt := by
  induction xs with
  | nil => cases h
  | cons e es ih =>
    unfold List.lookup at h; unfold updateRes; cases he : (e.1 == k) with
    | true => simp only [reduceIte, List.lookup, beq_self_eq_true]
    | false =>
      have hne : (k == e.1) = false := by
        cases hke : (k == e.1) with
        | false => rfl | true => have h1 : k = e.1 := eq_of_beq hke; rw [h1, beq_self_eq_true] at he; cases he
      rw [hne] at h; dsimp only at h; simp only [Bool.false_eq_true, reduceIte, List.lookup, hne]; exact ih h
private theorem lookup_filter_none {K : Type} [DecidableEq K] (k : K) (P : K × Int → Bool)
    (xs : List (K × Int)) (h : xs.lookup k = none) :
    (xs.filter P).lookup k = none := by
  induction xs with
  | nil => rfl
  | cons e es ih =>
    unfold List.lookup at h; cases he : (k == e.1) with
    | true => rw [he] at h; cases h
    | false =>
      rw [he] at h; dsimp only at h; rw [List.filter_cons]; cases P e with
      | false => exact ih h | true => simp [List.lookup, he, ih h]
private theorem storeAbsent_eff_self {K T : Type} [DecidableEq K] [DecidableEq T]
    (t1 : Table K T) (k : K) (nt now x : Int) (hlook : t1.res.lookup k = none) :
    eff (storeAbsent t1 k nt now) k x = max nt x := by
  unfold storeAbsent; cases canStore t1 k with
  | true => simp only [reduceIte]; unfold eff; simp [List.lookup]
  | false =>
    simp only [Bool.false_eq_true, reduceIte]; cases canStore (reclaimPart t1 (t1.part k) now) k with
    | true => simp only [reduceIte]; unfold eff; simp [List.lookup]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hnone : (reclaimPart t1 (t1.part k) now).res.lookup k = none := lookup_filter_none k _ t1.res hlook
      unfold eff; dsimp only; rw [hnone]; dsimp only [reclaimPart, updateOvf]; simp
private theorem reclaimPart_eff_ge {K T : Type} [DecidableEq K]
    (t1 : Table K T) (b : Bool) (k : K) (now y : Int) (hy : now ≤ y) :
    eff t1 k y ≤ eff (reclaimPart t1 b now) k y := by
  unfold eff; dsimp only [reclaimPart]; cases hk : t1.res.lookup k with
  | none => dsimp only; rw [lookup_filter_none k _ t1.res hk]; exact Int.le_refl _
  | some tatk =>
    dsimp only; by_cases hlive : now < tatk
    · have hkeep : (!(t1.part k == b && decide (tatk ≤ now))) = true := by
        (have : decide (tatk <= now) = false := decide_eq_false (by omega)); simp [this]
      rw [lookup_filter_of_keep k tatk _ t1.res hk hkeep]; exact Int.le_refl _
    · have hle : tatk ≤ y := by omega
      rw [Int.max_eq_right hle]; cases ((t1.res.filter _).lookup k) <;> exact Int.le_max_right _ _
private theorem storeAbsent_eff_ne {K T : Type} [DecidableEq K] [DecidableEq T]
    (t1 : Table K T) (ko k : K) (nt now x : Int)
    (hne : ko ≠ k) (hx : now ≤ x) (hntGe : t1.ovf (t1.part ko) (t1.idx ko) ≤ nt) :
    eff t1 k x ≤ eff (storeAbsent t1 ko nt now) k x := by
  have hne' : (k == ko) = false := beq_false_of_ne hne.symm; unfold storeAbsent; cases canStore t1 ko with
  | true => simp only [reduceIte]; unfold eff; simp [List.lookup, hne']
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hrec := reclaimPart_eff_ge t1 (t1.part ko) k now x hx; cases canStore (reclaimPart t1 (t1.part ko) now) ko with
    | true =>
      simp only [↓reduceIte]
      have hcons : eff { reclaimPart t1 (t1.part ko) now with
          res := (ko, nt) :: (reclaimPart t1 (t1.part ko) now).res } k x =
          eff (reclaimPart t1 (t1.part ko) now) k x := by
        unfold eff; simp [List.lookup, hne']
      rw [hcons]; exact hrec
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hovf : eff (reclaimPart t1 (t1.part ko) now) k x ≤
          eff { reclaimPart t1 (t1.part ko) now with
                ovf := updateOvf (reclaimPart t1 (t1.part ko) now).ovf (t1.part ko) (t1.idx ko) nt } k x := by
        unfold eff; dsimp only
        cases (reclaimPart t1 (t1.part ko) now).res.lookup k with
        | some _ => exact Int.le_refl _
        | none =>
          dsimp only [reclaimPart, updateOvf]
          cases hcond : (t1.part k == t1.part ko && t1.idx k == t1.idx ko) with
          | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact Int.le_refl _
          | true =>
            simp only [↓reduceIte]
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            rw [hcond.1, hcond.2]
            omega
      exact Int.le_trans hrec hovf
private theorem check_eff_step {K T : Type} [DecidableEq K] [DecidableEq T]
    (p : Params) (t : Table K T) (k : K) (o : Op K) (r : Int)
    (hdom : ∀ x, t.hw ≤ x → max r x ≤ eff t k x) :
    let res := check p t o
    let r' := if o.key = k ∧ res.2 = true then stored p r (max o.now t.hw) o.cost else r
    ∀ x, res.1.hw ≤ x → max r' x ≤ eff res.1 k x := by
  dsimp only
  unfold check
  by_cases hval : 0 ≤ o.now ∧ o.now < 2 ^ 59 ∧ 1 ≤ o.cost ∧ o.cost ≤ p.B
  · rw [ite_pos hval]; dsimp only
    let now := max o.now t.hw
    have hhwNow : t.hw ≤ now := Int.le_max_right o.now t.hw
    have hdomNow : max r now ≤ eff t k now := hdom now hhwNow
    cases hlook : t.res.lookup o.key with
    | some tat =>
      dsimp only
      rcases (⟨_, rfl⟩ : ∃ out, gcra p tat (max o.now t.hw) o.cost = out) with ⟨out, hg⟩
      cases out with
      | invalid =>
        simp only [hg, Bool.false_eq_true, and_false, ↓reduceIte]
        intro x hx; exact hdom x (Int.le_trans hhwNow hx)
      | deny =>
        simp only [hg, Bool.false_eq_true, and_false, ↓reduceIte]
        intro x hx; exact hdom x (Int.le_trans hhwNow hx)
      | allow nt =>
        simp only [hg]
        have ⟨_, _, hntEq⟩ := gcra_allow_inv p tat now o.cost nt hg
        have hpos : 0 < o.cost * p.T := Int.mul_pos (by omega) p.hT
        intro x hx
        by_cases hkeq : o.key = k
        · subst hkeq
          simp only [true_and, ↓reduceIte]
          have heffOld : eff t o.key now = max tat now := by unfold eff; rw [hlook]
          have heffNew : eff { t with hw := now, res := updateRes o.key nt t.res } o.key x = max nt x := by
            unfold eff; dsimp only; rw [lookup_updateRes_self o.key nt t.res tat hlook]
          rw [heffNew]
          have hr'Le : stored p r (max o.now t.hw) o.cost ≤ nt := by
            unfold stored
            cases hgr : gcra p r (max o.now t.hw) o.cost with
            | invalid => dsimp only; omega
            | deny => dsimp only; omega
            | allow ntR =>
              dsimp only
              have ⟨_, _, hntREq⟩ := gcra_allow_inv p r (max o.now t.hw) o.cost ntR hgr
              omega
          omega
        · simp only [hkeq, false_and, ↓reduceIte]
          have heffNew : eff { t with hw := now, res := updateRes o.key nt t.res } k x = eff t k x := by
            unfold eff; dsimp only; rw [lookup_updateRes_ne o.key k nt hkeq t.res]
          rw [heffNew]
          exact hdom x (Int.le_trans hhwNow hx)
    | none =>
      dsimp only
      rcases (⟨_, rfl⟩ : ∃ out, gcra p (t.ovf (t.part o.key) (t.idx o.key)) (max o.now t.hw) o.cost = out) with ⟨out, hg⟩
      cases out with
      | invalid =>
        simp only [hg, Bool.false_eq_true, and_false, ↓reduceIte]
        intro x hx; exact hdom x (Int.le_trans hhwNow hx)
      | deny =>
        simp only [hg, Bool.false_eq_true, and_false, ↓reduceIte]
        intro x hx; exact hdom x (Int.le_trans hhwNow hx)
      | allow nt =>
        simp only [hg]
        have ⟨_, _, hntEq⟩ := gcra_allow_inv p (t.ovf (t.part o.key) (t.idx o.key)) now o.cost nt hg
        have hpos : 0 < o.cost * p.T := Int.mul_pos (by omega) p.hT
        have hhwS : (storeAbsent { t with hw := now } o.key nt now).hw = now :=
          (storeAbsent_fields { t with hw := now } o.key nt now).1
        intro x hx
        rw [hhwS] at hx
        by_cases hkeq : o.key = k
        · subst hkeq
          simp only [true_and, ↓reduceIte]
          have heffOld : eff t o.key now = max (t.ovf (t.part o.key) (t.idx o.key)) now := by
            unfold eff; rw [hlook]
          have hr'Le : stored p r (max o.now t.hw) o.cost ≤ nt := by
            unfold stored
            cases hgr : gcra p r (max o.now t.hw) o.cost with
            | invalid => dsimp only; omega
            | deny => dsimp only; omega
            | allow ntR =>
              dsimp only
              have ⟨_, _, hntREq⟩ := gcra_allow_inv p r (max o.now t.hw) o.cost ntR hgr
              omega
          rw [storeAbsent_eff_self { t with hw := now } o.key nt now x hlook]
          omega
        · simp only [hkeq, false_and, ↓reduceIte]
          have hntGe : ({ t with hw := now }.ovf ({ t with hw := now }.part o.key) ({ t with hw := now }.idx o.key)) ≤ nt := by
            dsimp only; omega
          have hstep := storeAbsent_eff_ne { t with hw := now } o.key k nt now x hkeq hx hntGe
          exact Int.le_trans (hdom x (Int.le_trans hhwNow hx)) hstep
  · rw [ite_neg hval]
    intro x hx
    simp only [Bool.false_eq_true, and_false, ↓reduceIte]
    exact hdom x hx
private theorem decision_tat_dominates_gen {K T : Type} [DecidableEq K] [DecidableEq T]
    (p : Params) (k : K) :
    ∀ (pre : List (Op K)) (t : Table K T) (r : Int),
      (∀ x, t.hw ≤ x → max r x ≤ eff t k x) →
      ∀ now, (run p t pre).hw ≤ now →
      max (refTat p r (admittedOf p t k pre)) now ≤ eff (run p t pre) k now
  | [], t, r, hdom, now, hnow => hdom now hnow
  | o :: os, t, r, hdom, now, hnow => by
    unfold run at hnow ⊢
    unfold admittedOf
    simp only [List.foldl_cons] at hnow ⊢
    have hstep := check_eff_step p t k o r hdom
    dsimp only at hstep
    by_cases hadm : o.key = k ∧ (check p t o).2 = true
    · rw [ite_pos hadm] at hstep ⊢
      exact decision_tat_dominates_gen p k os (check p t o).1
        (stored p r (max o.now t.hw) o.cost) hstep now hnow
    · rw [ite_neg hadm] at hstep ⊢
      exact decision_tat_dominates_gen p k os (check p t o).1 r hstep now hnow
private theorem lookup_mem {K : Type} [DecidableEq K] (k : K) (v : Int) (xs : List (K × Int))
    (h : xs.lookup k = some v) : (k, v) ∈ xs := by
  induction xs with
  | nil => cases h
  | cons e es ih =>
    unfold List.lookup at h; cases he : (k == e.1) with
    | true =>
      rw [he] at h; dsimp only at h; injection h with hv; have heq : (k, v) = e := Prod.ext (eq_of_beq he) hv.symm
      rw [heq]; exact List.mem_cons_self ..
    | false => rw [he] at h; dsimp only at h; exact List.mem_cons_of_mem _ (ih h)
/-- Domination on EFFECTIVE TATs at the same shard time (`eff` is `max stored now`, §7.4). -/
theorem decision_tat_dominates {K T : Type} [DecidableEq K] [DecidableEq T] (p : Params) (t0 : Table K T)
    (k : K) (pre : List (Op K)) (now : Int)
    (hnow : (run p t0 pre).hw ≤ now) (hovf : ∀ b i, 0 ≤ t0.ovf b i) (hres : ∀ e ∈ t0.res, 0 ≤ e.2) :
    max (refTat p 0 (admittedOf p t0 k pre)) now ≤ eff (run p t0 pre) k now := by
  have hdom0 : ∀ x, t0.hw ≤ x → max 0 x ≤ eff t0 k x := by
    intro x _; unfold eff; cases hl : t0.res.lookup k with
    | none => dsimp only; have h0 := hovf (t0.part k) (t0.idx k); omega
    | some tat => dsimp only; have h0 := hres (k, tat) (lookup_mem k tat t0.res hl); omega
  exact decision_tat_dominates_gen p k pre t0 0 hdom0 now hnow
/-- Sum of `Op.cost` over a list of operations. -/
def sumCost {K : Type} : List (Op K) → Int
  | [] => 0
  | o :: os => o.cost + sumCost os
private theorem admittedOf_all_admitted_by_ref {K T : Type} [DecidableEq K] [DecidableEq T]
    (p : Params) (k : K) :
    ∀ (pre : List (Op K)) (t : Table K T) (r : Int),
      TableInv p t →
      0 ≤ r →
      (∀ x, t.hw ≤ x → max r x ≤ eff t k x) →
      sumCost (admittedOf p t k pre) = refAdmitCost p r (admittedOf p t k pre)
  | [], _, _, _, _, _ => rfl
  | o :: os, t, r, hinv, hr0, hdom => by
    unfold admittedOf
    dsimp only
    have hinv1 := (table_inv_preserved p t o hinv).1
    have hstep := check_eff_step p t k o r hdom
    dsimp only at hstep
    by_cases hadm : o.key = k ∧ (check p t o).2 = true
    · rw [ite_pos hadm] at hstep ⊢
      simp only [sumCost, refAdmitCost]
      rcases hadm with ⟨hkeq, htrue⟩
      let now := max o.now t.hw
      have htableAdm : 0 ≤ now ∧ now < 2 ^ 59 ∧ 1 ≤ o.cost ∧ o.cost ≤ p.B ∧
          eff t k now + o.cost * p.T - now ≤ tau p := by
        unfold check at htrue
        by_cases hval : 0 ≤ o.now ∧ o.now < 2 ^ 59 ∧ 1 ≤ o.cost ∧ o.cost ≤ p.B
        · rw [ite_pos hval] at htrue; dsimp only at htrue
          have hnow0 : 0 ≤ now := by omega
          have hnowHi : now < 2 ^ 59 := by have := hinv.2.1; omega
          subst hkeq
          unfold eff
          cases hl : t.res.lookup o.key with
          | some tat =>
            rw [hl] at htrue; dsimp only at htrue ⊢
            cases hg : gcra p tat now o.cost with
            | invalid => rw [hg] at htrue; cases htrue
            | deny => rw [hg] at htrue; cases htrue
            | allow nt =>
              have ⟨_, hle, _⟩ := gcra_allow_inv p tat now o.cost nt hg
              exact ⟨hnow0, hnowHi, hval.2.2.1, hval.2.2.2, hle⟩
          | none =>
            rw [hl] at htrue; dsimp only at htrue ⊢
            cases hg : gcra p (t.ovf (t.part o.key) (t.idx o.key)) now o.cost with
            | invalid => rw [hg] at htrue; cases htrue
            | deny => rw [hg] at htrue; cases htrue
            | allow nt =>
              have ⟨_, hle, _⟩ := gcra_allow_inv p (t.ovf (t.part o.key) (t.idx o.key)) now o.cost nt hg
              exact ⟨hnow0, hnowHi, hval.2.2.1, hval.2.2.2, hle⟩
        · rw [ite_neg hval] at htrue; cases htrue
      have hdomNow : max r now ≤ eff t k now := hdom now (Int.le_max_right o.now t.hw)
      have hpos : 0 < o.cost * p.T := Int.mul_pos (by omega) p.hT
      have htau0 : 0 ≤ tau p := Int.mul_nonneg (Int.le_of_lt p.hT) (Int.le_of_lt p.hB)
      have hrLe : r ≤ now + tau p := by omega
      have hrefAllow : gcra p r now o.cost = .allow (max r now + o.cost * p.T) := by
        have hv : 0 ≤ now ∧ now < 2 ^ 59 ∧ 1 ≤ o.cost ∧ o.cost ≤ p.B ∧ 0 ≤ r ∧ r ≤ now + tau p := by omega
        unfold gcra
        rw [ite_pos hv, ite_pos (by omega)]
      rw [hrefAllow]
      have hr10 : 0 ≤ max r now + o.cost * p.T := by omega
      have hstored : stored p r now o.cost = max r now + o.cost * p.T := by
        unfold stored; rw [hrefAllow]
      rw [hstored] at hstep
      have ih := admittedOf_all_admitted_by_ref p k os (check p t o).1 (max r now + o.cost * p.T)
        hinv1 hr10 hstep
      rw [ih]
    · rw [ite_neg hadm] at hstep ⊢
      exact admittedOf_all_admitted_by_ref p k os (check p t o).1 r hinv1 hr0 hstep
private theorem admittedOf_times_in_window {K T : Type} [DecidableEq K] [DecidableEq T]
    (p : Params) (k : K) (t0 t1 : Int) :
    ∀ (pre : List (Op K)) (t : Table K T),
      t0 ≤ t.hw → t.hw ≤ t1 →
      (∀ o ∈ pre, o.now ≤ t1) →
      ∀ o' ∈ admittedOf p t k pre, t0 ≤ o'.now ∧ o'.now ≤ t1
  | [], _, _, _, _, _, hmem => by cases hmem
  | o :: os, t, hlo, hhi, hall, o', hmem => by
    have ho : o.now ≤ t1 := hall o (List.mem_cons_self ..)
    have hrest : ∀ x ∈ os, x.now ≤ t1 := fun x hx => hall x (List.mem_cons_of_mem _ hx)
    have hlo1 : t0 ≤ (check p t o).1.hw := Int.le_trans hlo (check_hw_mono p t o)
    have hhi1 : (check p t o).1.hw ≤ t1 := by
      rcases check_hw_val p t o with h1 | h2
      · rw [h1]; exact hhi
      · rw [h2]; exact Int.max_le.mpr ⟨ho, hhi⟩
    unfold admittedOf at hmem
    dsimp only at hmem
    split at hmem
    · simp only [List.mem_cons] at hmem
      rcases hmem with rfl | htail
      · exact ⟨Int.le_trans hlo (Int.le_max_right o.now t.hw), Int.max_le.mpr ⟨ho, hhi⟩⟩
      · exact admittedOf_times_in_window p k t0 t1 os (check p t o).1 hlo1 hhi1 hrest o' htail
    · exact admittedOf_times_in_window p k t0 t1 os (check p t o).1 hlo1 hhi1 hrest o' hmem
/-- Per-key cost bound across ANY sequence of resident, evicted, and overflowed transitions (§4.7). -/
theorem admitted_cost_bounded_any_residency {K T : Type} [DecidableEq K] [DecidableEq T]
    (p : Params) (t0 : Table K T) (k : K) (pre : List (Op K)) (winStart winEnd : Int)
    (hinv : TableInv p t0) (hwin : winStart ≤ winEnd)
    (hhwLo : winStart ≤ t0.hw) (hhwHi : t0.hw ≤ winEnd)
    (htimes : ∀ o ∈ pre, o.now ≤ winEnd) :
    sumCost (admittedOf p t0 k pre) * p.T ≤ (winEnd - winStart) + tau p := by
  have hdom0 : ∀ x, t0.hw ≤ x → max 0 x ≤ eff t0 k x := by
    intro x _; unfold eff; cases hl : t0.res.lookup k with
    | none => dsimp only; have := (hinv.2.2.2 (t0.part k) (t0.idx k)).1; omega
    | some tat => dsimp only; have := (hinv.2.2.1 (k, tat) (lookup_mem k tat t0.res hl)).1; omega
  rw [admittedOf_all_admitted_by_ref p k pre t0 0 hinv (Int.le_refl 0) hdom0]
  have htau0 : 0 ≤ tau p := Int.mul_nonneg (Int.le_of_lt p.hT) (Int.le_of_lt p.hB)
  have h0Le : (0 : Int) ≤ winEnd + tau p := by have := hinv.1; omega
  exact admitted_cost_bounded p 0 winStart winEnd (admittedOf p t0 k pre) hwin h0Le
    (admittedOf_times_in_window p k winStart winEnd pre t0 hhwLo hhwHi htimes)
/-! ### Sharding bounds (§4.7) -/
theorem shard_caps_sum_le (cap shards : Nat) : shards * (cap / shards) ≤ cap := by
  rw [Nat.mul_comm]; exact Nat.div_mul_le_self cap shards
/-- Per-shard partition shares from `m = cap / shards` and `pct` (§4.7). -/
def shardPrincipalCap (cap shards pct : Nat) : Nat :=
  let m := cap / shards
  max 1 (min (m - 1) (m * pct / 100))
def shardNetworkCap (cap shards pct : Nat) : Nat :=
  cap / shards - shardPrincipalCap cap shards pct
theorem shard_partition_min_one (cap shards pct : Nat)
    (hsh : 0 < shards) (hcap : 2 * shards ≤ cap) :
    1 ≤ shardPrincipalCap cap shards pct ∧
    1 ≤ shardNetworkCap cap shards pct ∧
    shardPrincipalCap cap shards pct + shardNetworkCap cap shards pct = cap / shards := by
  have hm : 2 ≤ cap / shards := by
    have h1 := Nat.div_le_div_right (c := shards) hcap; rw [Nat.mul_div_cancel 2 hsh] at h1; exact h1
  unfold shardNetworkCap shardPrincipalCap; dsimp only; omega
theorem tenant_shards_sum_le (tenantCap shards : Nat) : shards * (tenantCap / shards) ≤ tenantCap :=
  shard_caps_sum_le tenantCap shards
/-! ### Key derivation, domain separation & canonical framing (§4.8) -/
inductive RateKeyClass where
  | keyPrincipal
  | keyNetwork
  | keyAnonymous
  deriving DecidableEq
inductive RateKeyMode where
  | principalFirst
  | networkFirst
  deriving DecidableEq
structure RateSubject where
  tenant : Tok
  principal : Tok
  principalVerified : Bool
  peerAddrValid : Bool
  clientIpValid : Bool
  clientTrusted : Bool
  deriving DecidableEq
/-- Class derivation matching §4.8: empty/invalid `peerAddr` yields NO network identity
    even if `clientTrusted` is asserted. -/
def deriveKeyClass (mode : RateKeyMode) (s : RateSubject) : RateKeyClass :=
  let hasPrin := s.principalVerified && !s.principal.isEmpty
  let hasNet := s.peerAddrValid
  match mode with
  | .principalFirst =>
    if hasPrin then .keyPrincipal
    else if hasNet then .keyNetwork
    else .keyAnonymous
  | .networkFirst =>
    if hasNet then .keyNetwork
    else if hasPrin then .keyPrincipal
    else .keyAnonymous
theorem empty_peer_never_network_key (mode : RateKeyMode) (s : RateSubject)
    (hnoPeer : s.peerAddrValid = false) :
    deriveKeyClass mode s ≠ .keyNetwork := by
  unfold deriveKeyClass; cases mode <;> simp [hnoPeer] <;> split <;> decide
/-- Raw (`r:<v>`) and hashed (`h:<hex>`) principal encodings are disjoint (§4.8). -/
def encodePrincipalRaw (v : Tok) : Tok := ['r', ':'] ++ v
def encodePrincipalHashed (h : Tok) : Tok := ['h', ':'] ++ h
theorem raw_hashed_disjoint (v h : Tok) :
    encodePrincipalRaw v ≠ encodePrincipalHashed h := by
  unfold encodePrincipalRaw encodePrincipalHashed; intro heq; cases heq
/-- Canonical decimal encoding of a `Nat` as ASCII digit bytes (`'0'..'9'`, never containing `':' = 58`). -/
def natToDecBytesAux : Nat → Nat → List UInt8
  | 0, _ => []
  | fuel + 1, n =>
    if n < 10 then [UInt8.ofNat (48 + n)]
    else natToDecBytesAux fuel (n / 10) ++ [UInt8.ofNat (48 + n % 10)]
def natToDecBytes (n : Nat) : List UInt8 :=
  natToDecBytesAux (n + 1) n
private theorem natToDecBytesAux_eq (f1 f2 n : Nat) (h1 : n < f1) (h2 : n < f2) :
    natToDecBytesAux f1 n = natToDecBytesAux f2 n := by
  induction f1 generalizing f2 n with
  | zero => omega
  | succ k1 ih =>
    cases f2 with
    | zero => omega
    | succ k2 =>
      unfold natToDecBytesAux; by_cases hlt : n < 10; (. simp [hlt])
      · simp only [hlt, ↓reduceIte]
        (have hd1 : n / 10 < k1 := by omega); (have hd2 : n / 10 < k2 := by omega); rw [ih k2 (n / 10) hd1 hd2]
private theorem u8_digit_toNat : ∀ (d : Nat), d < 10 → (UInt8.ofNat (48 + d)).toNat = 48 + d
  | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl
  | 5, _ => rfl | 6, _ => rfl | 7, _ => rfl | 8, _ => rfl | 9, _ => rfl
  | _ + 10, h => by omega
private theorem natToDecBytes_no_colon_aux : ∀ (f n : Nat), (58 : UInt8) ∉ natToDecBytesAux f n
  | 0, _ => by simp [natToDecBytesAux]
  | f + 1, n => by
    unfold natToDecBytesAux
    split
    · rename_i hlt
      simp only [List.mem_singleton]
      intro h
      have hval := congrArg UInt8.toNat h
      rw [u8_digit_toNat n hlt] at hval
      have h58 : (58 : UInt8).toNat = 58 := rfl
      omega
    · simp only [List.mem_append, List.mem_singleton]
      rintro (hl | hr)
      · exact natToDecBytes_no_colon_aux f (n / 10) hl
      · have hval := congrArg UInt8.toNat hr
        rw [u8_digit_toNat (n % 10) (Nat.mod_lt n (by decide))] at hval
        have h58 : (58 : UInt8).toNat = 58 := rfl
        omega
theorem natToDecBytes_no_colon (n : Nat) : (58 : UInt8) ∉ natToDecBytes n :=
  natToDecBytes_no_colon_aux (n + 1) n
/-- Parse a non-empty canonical decimal byte list back to `Nat` (for injectivity proof). -/
def decBytesToNat (acc : Nat) : List UInt8 → Nat
  | [] => acc
  | b :: bs => decBytesToNat (acc * 10 + (b.toNat - 48)) bs
private theorem decBytesToNat_append (acc : Nat) (xs ys : List UInt8) :
    decBytesToNat acc (xs ++ ys) = decBytesToNat (decBytesToNat acc xs) ys := by
  induction xs generalizing acc with
  | nil => rfl | cons b bs ih => exact ih _
private theorem decBytesToNat_natToDecBytesAux :
    ∀ (f n : Nat), n < f → decBytesToNat 0 (natToDecBytesAux f n) = n
  | 0, _, h => by omega
  | f + 1, n, h => by
    unfold natToDecBytesAux
    by_cases hlt : n < 10
    · rw [ite_pos hlt]
      unfold decBytesToNat
      rw [u8_digit_toNat n hlt]
      unfold decBytesToNat
      omega
    · rw [ite_neg hlt]
      rw [decBytesToNat_append, decBytesToNat_natToDecBytesAux f (n / 10) (by omega)]
      unfold decBytesToNat
      rw [u8_digit_toNat (n % 10) (Nat.mod_lt n (by decide))]
      unfold decBytesToNat
      omega
theorem natToDecBytes_inj (a b : Nat) (h : natToDecBytes a = natToDecBytes b) : a = b := by
  have ha := decBytesToNat_natToDecBytesAux (a + 1) a (Nat.lt_succ_self a)
  have hb := decBytesToNat_natToDecBytesAux (b + 1) b (Nat.lt_succ_self b); unfold natToDecBytes at h; rw [h] at ha
  omega
/-- Length-prefixed byte framing `<decimal-len>:<bytes>`. -/
def frameBytes (bs : List UInt8) : List UInt8 :=
  natToDecBytes bs.length ++ [58] ++ bs
private theorem split_before_sep {α : Type} (sep : α) :
    ∀ (a b r1 r2 : List α),
      sep ∉ a → sep ∉ b →
      a ++ sep :: r1 = b ++ sep :: r2 →
      a = b ∧ r1 = r2
  | [], [], _, _, _, _, h => by injection h with _ h2; exact ⟨rfl, h2⟩
  | [], y :: ys, _, _, _, hb, h => by
    injection h with h1 _
    subst h1
    exact absurd (List.mem_cons_self ..) hb
  | x :: xs, [], _, _, ha, _, h => by
    injection h with h1 _
    subst h1
    exact absurd (List.mem_cons_self ..) ha
  | x :: xs, y :: ys, r1, r2, ha, hb, h => by
    injection h with h1 h2
    subst h1
    have ⟨hxs, hr⟩ := split_before_sep sep xs ys r1 r2
      (fun hm => ha (List.mem_cons_of_mem _ hm))
      (fun hm => hb (List.mem_cons_of_mem _ hm)) h2
    exact ⟨congrArg (x :: ·) hxs, hr⟩
theorem frameBytes_prefix_inj (a b r1 r2 : List UInt8)
    (h : frameBytes a ++ r1 = frameBytes b ++ r2) :
    a = b ∧ r1 = r2 := by
  unfold frameBytes at h; simp only [List.append_assoc, List.cons_append, List.nil_append] at h
  have ⟨hd, htail⟩ := split_before_sep 58 (natToDecBytes a.length) (natToDecBytes b.length)
    (a ++ r1) (b ++ r2) (natToDecBytes_no_colon a.length) (natToDecBytes_no_colon b.length) h
  have hlen : a.length = b.length := natToDecBytes_inj a.length b.length hd; exact List.append_inj htail hlen
/-- Frame a list of byte components by concatenating their `frameBytes`. -/
def frameList : List (List UInt8) → List UInt8
  | [] => []
  | x :: xs => frameBytes x ++ frameList xs
theorem frameList_inj : ∀ (xs ys : List (List UInt8)), frameList xs = frameList ys → xs = ys
  | [], [], _ => rfl
  | [], y :: ys, h => by
    unfold frameList frameBytes at h
    cases natToDecBytes y.length <;> simp at h
  | x :: xs, [], h => by
    unfold frameList frameBytes at h
    cases natToDecBytes x.length <;> simp at h
  | x :: xs, y :: ys, h => by
    unfold frameList at h
    have ⟨hxy, hrest⟩ := frameBytes_prefix_inj x y (frameList xs) (frameList ys) h
    rw [hxy, frameList_inj xs ys hrest]
/-- Structured `RateKey` with byte components (§4.8). -/
structure RateKey where
  cls : RateKeyClass
  tenant : List UInt8
  ident : List UInt8
  policyId : List UInt8
  deriving DecidableEq
def classTagBytes : RateKeyClass → List UInt8
  | .keyPrincipal => [112] -- 'p'
  | .keyNetwork => [110]   -- 'n'
  | .keyAnonymous => [97]  -- 'a'
def rateKeyEncode (k : RateKey) : List UInt8 :=
  frameList [classTagBytes k.cls, k.tenant, k.ident, k.policyId]
theorem rate_key_encode_injective (k1 k2 : RateKey)
    (h : rateKeyEncode k1 = rateKeyEncode k2) : k1 = k2 := by
  have hl := frameList_inj _ _ h; injection hl with hc h1; injection h1 with ht h2; injection h2 with hi h3
  injection h3 with hp _
  have hcls : k1.cls = k2.cls := by
    cases c1 : k1.cls <;> cases c2 : k2.cls <;> simp [classTagBytes, c1, c2] at hc <;> rfl
  cases k1; cases k2; simp only at hcls ht hi hp; subst hcls; subst ht; subst hi; subst hp; rfl
/-- Canonical id validation for `rate-key-make` (§4.8):
    - `tenant.length ≤ 128`, `1 ≤ policyId.length ≤ 64`
    - `keyPrincipal`: `r:<1..256 B>` or `h:<64 hex>` (length `≤ 258`)
    - `keyNetwork`: `n4:<...>` or `n6:<...>` (length `≤ 258`)
    - `keyAnonymous`: exactly `a:` (2 bytes). -/
def isLowerHexByte (b : UInt8) : Bool :=
  (48 ≤ b.toNat && b.toNat ≤ 57) || (97 ≤ b.toNat && b.toNat ≤ 102)
def isPolicyIdByte (b : UInt8) : Bool :=
  (97 ≤ b.toNat && b.toNat ≤ 122) || (48 ≤ b.toNat && b.toNat ≤ 57) ||
  b.toNat == 95 || b.toNat == 45
def canonicalIdForClass (cls : RateKeyClass) (ident : List UInt8) : Bool :=
  match cls with
  | .keyPrincipal =>
    match ident with
    | 114 :: 58 :: rest => 1 ≤ rest.length && rest.length ≤ 256
    | 104 :: 58 :: rest => rest.length == 64 && rest.all isLowerHexByte
    | _ => false
  | .keyNetwork =>
    match ident with
    | 110 :: 52 :: 58 :: rest => 1 ≤ rest.length && rest.length ≤ 255
    | 110 :: 54 :: 58 :: rest => 1 ≤ rest.length && rest.length ≤ 255
    | _ => false
  | .keyAnonymous => ident == [97, 58]
def rateKeyMake (cls : RateKeyClass) (tenant ident policyId : List UInt8) : Option RateKey :=
  if tenant.length ≤ 128 &&
     1 ≤ policyId.length && policyId.length ≤ 64 && policyId.all isPolicyIdByte &&
     canonicalIdForClass cls ident then
    some ⟨cls, tenant, ident, policyId⟩
  else
    none
theorem rate_key_make_canonical (cls : RateKeyClass) (tenant ident policyId : List UInt8) (k : RateKey)
    (h : rateKeyMake cls tenant ident policyId = some k) :
    k.tenant.length ≤ 128 ∧ k.ident.length ≤ 258 ∧
    1 ≤ k.policyId.length ∧ k.policyId.length ≤ 64 ∧
    canonicalIdForClass k.cls k.ident = true := by
  unfold rateKeyMake at h; split at h
  · rename_i hcond
    injection h with hk; subst hk; simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨hten, hp1⟩, hp64⟩, _⟩, hcan⟩
    have hidLen : ident.length ≤ 258 := by
      unfold canonicalIdForClass at hcan; cases cls with
      | keyPrincipal =>
        cases ident with
        | nil => cases hcan
        | cons b0 r0 =>
          cases r0 with
          | nil => simp at hcan
          | cons b1 r1 =>
            by_cases h1 : b0 = 114 ∧ b1 = 58
            · rcases h1 with ⟨rfl, rfl⟩
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hcan; simp; omega
            · by_cases h2 : b0 = 104 ∧ b1 = 58
              · rcases h2 with ⟨rfl, rfl⟩
                simp only [Bool.and_eq_true, beq_iff_eq] at hcan; simp; omega
              · have hfalse : (match b0 :: b1 :: r1 with
                    | 114 :: 58 :: rest => decide (1 ≤ rest.length) && decide (rest.length ≤ 256)
                    | 104 :: 58 :: rest => (rest.length == 64) && rest.all isLowerHexByte | _ => false) = false := by
                  split
                  · rename_i heq; injection heq with e0 e1; injection e1 with e2 _; exact absurd ⟨e0, e2⟩ h1
                  · rename_i heq; injection heq with e0 e1; injection e1 with e2 _; exact absurd ⟨e0, e2⟩ h2
                  · rfl
                rw [hfalse] at hcan; cases hcan
      | keyNetwork =>
        cases ident with
        | nil => cases hcan
        | cons b0 r0 =>
          cases r0 with
          | nil => simp at hcan
          | cons b1 r1 =>
            cases r1 with
            | nil => simp at hcan
            | cons b2 r2 =>
              by_cases h1 : b0 = 110 ∧ b1 = 52 ∧ b2 = 58
              · rcases h1 with ⟨rfl, rfl, rfl⟩
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hcan; simp; omega
              · by_cases h2 : b0 = 110 ∧ b1 = 54 ∧ b2 = 58
                · rcases h2 with ⟨rfl, rfl, rfl⟩
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcan; simp; omega
                · have hfalse : (match b0 :: b1 :: b2 :: r2 with
                      | 110 :: 52 :: 58 :: rest => decide (1 ≤ rest.length) && decide (rest.length ≤ 255)
                      | 110 :: 54 :: 58 :: rest => decide (1 ≤ rest.length) && decide (rest.length ≤ 255)
                      | _ => false) = false := by
                    split
                    · rename_i heq; injection heq with e0 e1; injection e1 with e2 e3; injection e3 with e4 _
                      exact absurd ⟨e0, e2, e4⟩ h1
                    · rename_i heq; injection heq with e0 e1; injection e1 with e2 e3; injection e3 with e4 _
                      exact absurd ⟨e0, e2, e4⟩ h2
                    · rfl
                  rw [hfalse] at hcan; cases hcan
      | keyAnonymous => have heq : ident = [97, 58] := eq_of_beq hcan; rw [heq]; decide
    exact ⟨hten, hidLen, hp1, hp64, hcan⟩
  · cases h
/-! ### Non-vacuity witness for W7-M2 -/
def sampleParams : Params :=
  { T := 1000, B := 3, hT := by decide, hB := by decide, htau := by decide }
theorem gcra_witness :
    gcra sampleParams 0 1000 1 = .allow 2000 ∧
    gcra sampleParams 3000 1000 2 = .deny ∧
    gcra sampleParams 0 1000 4 = .invalid := by exact (.intro (by decide) (.intro (by decide) (by decide)))
end GcraRateLimitSoundness
/-! ## W7-M3. S3-FIFO + TTL bounded cache, logical retained-byte accounting, key framing & conditional HTTP -/
namespace BoundedCacheEvictionSoundness
open BreachCompressionSoundness (Tok lowerL Etag strongMatch weakMatch IfList CondState CondOutcome Meth condEval)
open GcraRateLimitSoundness (natToDecBytesAux natToDecBytes decBytesToNat frameBytes frameList frameBytes_prefix_inj frameList_inj)
/-- Cache overhead constants matching §4.1. -/
def ENTRY_OVERHEAD : Nat := 64
def GHOST_OVERHEAD : Nat := 48
def SLOT_OVERHEAD : Nat := 32
def NS_OVERHEAD : Nat := 48
def MAX_NOW_NS : Int := 2 ^ 59
/-- Validated cache configuration (`CacheCfg`, §4.1). -/
structure CacheCfg where
  maxEntries : Nat
  maxBytes : Nat
  maxValueBytes : Nat
  maxKeyBytes : Nat
  smallPct : Nat
  ghostEntries : Nat
  maxTtlMs : Nat
  hMaxEntries : 1 ≤ maxEntries
  hMaxBytes : 4096 ≤ maxBytes
  hMaxVal : 1 ≤ maxValueBytes
  hMaxKey : 1 ≤ maxKeyBytes
  hSmallLo : 1 ≤ smallPct
  hSmallHi : smallPct ≤ 50
  hGhostLe : ghostEntries ≤ maxEntries
  hMaxTtl : 1 ≤ maxTtlMs
  hFit : 2 * maxKeyBytes + maxValueBytes + ENTRY_OVERHEAD + NS_OVERHEAD ≤ maxBytes - maxBytes / 8
def ghostReserve (cfg : CacheCfg) : Nat := cfg.maxBytes / 8
inductive QKind where
  | small
  | main
  deriving DecidableEq
/-- Structured cache key `(tenant, ns, key)` over raw byte lists (§4.1). -/
structure CacheKey where
  tenant : List UInt8
  ns : List UInt8
  key : List UInt8
  deriving DecidableEq
/-- Canonical decimal length-prefixed framing `<len t>:<t><len ns>:<ns><len k>:<k>` (§4.1). -/
def cacheKeyEncode (k : CacheKey) : List UInt8 :=
  frameList [k.tenant, k.ns, k.key]
/-- Framed `(tenant, ns)` namespace prefix. -/
def nsPrefixBytes (tenant ns : List UInt8) : List UInt8 :=
  frameList [tenant, ns]
theorem key_encode_injective (k1 k2 : CacheKey)
    (h : cacheKeyEncode k1 = cacheKeyEncode k2) : k1 = k2 := by
  have hl := frameList_inj _ _ h; injection hl with ht h1; injection h1 with hns h2; injection h2 with hk _
  cases k1; cases k2; simp only at ht hns hk; subst ht; subst hns; subst hk; rfl
/-- Exact canonical inverse of `frameBytes` on a prefix: parses canonical decimal length
    (rejecting leading zeros on multi-digit numbers), a `':'`, and exactly that many bytes. -/
def isAsciiDigit (b : UInt8) : Bool := 48 ≤ b.toNat && b.toNat ≤ 57
def parseDecNatAux (acc : Nat) : List UInt8 → Option (Nat × List UInt8)
  | [] => none
  | b :: bs =>
    if b == 58 then some (acc, bs)
    else if isAsciiDigit b then parseDecNatAux (acc * 10 + (b.toNat - 48)) bs
    else none
def parseFrameOne : List UInt8 → Option (List UInt8 × List UInt8)
  | [] => none
  | b :: bs =>
    if !isAsciiDigit b then none
    else if b == 48 then
      match bs with
      | 58 :: rest => some ([], rest)
      | _ => none
    else
      match parseDecNatAux (b.toNat - 48) bs with
      | none => none
      | some (n, rest) =>
        if n ≤ rest.length then some (rest.take n, rest.drop n) else none
/-- Exact inverse `cache-key-decode` for `cache-key-encode` (§4.1). -/
def cacheKeyDecode (bs : List UInt8) : Option CacheKey :=
  match parseFrameOne bs with
  | none => none
  | some (t, r1) =>
    match parseFrameOne r1 with
    | none => none
    | some (ns, r2) =>
      match parseFrameOne r2 with
      | none => none
      | some (k, []) => some ⟨t, ns, k⟩
      | some (_, _ :: _) => none
private theorem w3_u8_digit_toNat : ∀ (d : Nat), d < 10 → (UInt8.ofNat (48 + d)).toNat = 48 + d
  | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl
  | 5, _ => rfl | 6, _ => rfl | 7, _ => rfl | 8, _ => rfl | 9, _ => rfl
  | _ + 10, h => by omega
private theorem w3_natToDecBytesAux_eq (f1 f2 n : Nat) (h1 : n < f1) (h2 : n < f2) :
    natToDecBytesAux f1 n = natToDecBytesAux f2 n := by
  induction f1 generalizing f2 n with
  | zero => omega
  | succ k1 ih =>
    cases f2 with
    | zero => omega
    | succ k2 =>
      unfold natToDecBytesAux; by_cases hlt : n < 10; (. simp [hlt])
      . simp only [hlt, reduceIte]; rw [ih k2 (n / 10) (by omega) (by omega)]
private theorem w3_natToDecBytesAux_digits :
    ∀ (f n : Nat) (b : UInt8), b ∈ natToDecBytesAux f n → isAsciiDigit b = true
  | 0, _, _, h => by simp [natToDecBytesAux] at h
  | f + 1, n, b, h => by
    unfold natToDecBytesAux at h
    by_cases hlt : n < 10
    · simp only [hlt, ↓reduceIte, List.mem_singleton] at h
      subst h
      unfold isAsciiDigit
      rw [w3_u8_digit_toNat n hlt]
      simp [show 48 ≤ 48 + n by omega, show 48 + n ≤ 57 by omega]
    · simp only [hlt, ↓reduceIte, List.mem_append, List.mem_singleton] at h
      rcases h with hl | hr
      · exact w3_natToDecBytesAux_digits f (n / 10) b hl
      · subst hr
        unfold isAsciiDigit
        rw [w3_u8_digit_toNat (n % 10) (Nat.mod_lt n (by decide))]
        simp [show 48 ≤ 48 + n % 10 by omega, show 48 + n % 10 ≤ 57 by omega]
private theorem w3_natToDecBytesAux_head_pos :
    ∀ (f n : Nat), 0 < n → n < f →
      ∃ b bs, natToDecBytesAux f n = b :: bs ∧ 49 ≤ b.toNat ∧ b.toNat ≤ 57
  | 0, _, _, hf => by omega
  | f + 1, n, hpos, hf => by
    unfold natToDecBytesAux
    by_cases hlt : n < 10
    · simp only [hlt, ↓reduceIte]
      refine ⟨UInt8.ofNat (48 + n), [], rfl, ?_, ?_⟩
      · rw [w3_u8_digit_toNat n hlt]; omega
      · rw [w3_u8_digit_toNat n hlt]; omega
    · simp only [hlt, ↓reduceIte]
      obtain ⟨b, bs, heq, hlo, hhi⟩ :=
        w3_natToDecBytesAux_head_pos f (n / 10) (by omega) (by omega)
      rw [heq]
      exact ⟨b, bs ++ [UInt8.ofNat (48 + n % 10)], rfl, hlo, hhi⟩
private theorem w3_decBytesToNat_append (acc : Nat) (xs ys : List UInt8) :
    decBytesToNat acc (xs ++ ys) = decBytesToNat (decBytesToNat acc xs) ys := by
  induction xs generalizing acc with
  | nil => rfl | cons b bs ih => exact ih _
private theorem w3_decBytesToNat_natToDecBytesAux :
    ∀ (f n : Nat), n < f → decBytesToNat 0 (natToDecBytesAux f n) = n
  | 0, _, h => by omega
  | f + 1, n, h => by
    unfold natToDecBytesAux
    by_cases hlt : n < 10
    · simp only [hlt, ↓reduceIte]
      unfold decBytesToNat
      rw [w3_u8_digit_toNat n hlt]
      unfold decBytesToNat
      omega
    · simp only [hlt, ↓reduceIte]
      rw [w3_decBytesToNat_append, w3_decBytesToNat_natToDecBytesAux f (n / 10) (by omega)]
      unfold decBytesToNat
      rw [w3_u8_digit_toNat (n % 10) (Nat.mod_lt n (by decide))]
      unfold decBytesToNat
      omega
private theorem parseDecNatAux_digits (ds rest : List UInt8) (acc : Nat)
    (hdig : ∀ b ∈ ds, isAsciiDigit b = true) :
    parseDecNatAux acc (ds ++ 58 :: rest) = some (decBytesToNat acc ds, rest) := by
  induction ds generalizing acc with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.cons_append]; unfold parseDecNatAux
    have hb : isAsciiDigit b = true := hdig b (List.mem_cons_self ..)
    have hnb58 : (b == 58) = false := by
      unfold isAsciiDigit at hb; simp only [Bool.and_eq_true, decide_eq_true_eq] at hb; apply beq_false_of_ne; intro heq
      have hv : b.toNat = (58 : UInt8).toNat := congrArg UInt8.toNat heq; have h58 : (58 : UInt8).toNat = 58 := rfl
      omega
    rw [hnb58]; simp only [Bool.false_eq_true, reduceIte, hb]
    exact ih (acc * 10 + (b.toNat - 48)) (fun x hx => hdig x (List.mem_cons_of_mem _ hx))
private theorem parseFrameOne_frameBytes (xs rest : List UInt8) :
    parseFrameOne (frameBytes xs ++ rest) = some (xs, rest) := by
  unfold frameBytes; simp only [List.append_assoc, List.cons_append, List.nil_append]; cases hlen : xs.length with
  | zero => have hnil : xs = [] := List.eq_nil_of_length_eq_zero hlen; subst hnil; rfl
  | succ m =>
    have hpos : 0 < m + 1 := Nat.succ_pos m; have hlt : m + 1 < m + 2 := Nat.lt_succ_self (m + 1)
    obtain ⟨b, bs, hdec, hlo, hhi⟩ := w3_natToDecBytesAux_head_pos (m + 2) (m + 1) hpos hlt
    have hnd : natToDecBytes (m + 1) = b :: bs := hdec; rw [hnd]; simp only [List.cons_append]; unfold parseFrameOne
    have hdigB : isAsciiDigit b = true := by
      unfold isAsciiDigit; simp [show 48 <= b.toNat by omega, show b.toNat <= 57 by omega]
    have hne48 : (b == 48) = false := by
      apply beq_false_of_ne; intro heq; have hv : b.toNat = (48 : UInt8).toNat := congrArg UInt8.toNat heq
      have h48 : (48 : UInt8).toNat = 48 := rfl; omega
    have hdigBs : ∀ x ∈ bs, isAsciiDigit x = true := fun x hx => by
      have hm : x ∈ natToDecBytesAux (m + 2) (m + 1) := by rw [hdec]; exact List.mem_cons_of_mem _ hx
      exact w3_natToDecBytesAux_digits (m + 2) (m + 1) x hm
    simp only [hdigB, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hne48]
    rw [parseDecNatAux_digits bs (xs ++ rest) (b.toNat - 48) hdigBs]
    have hval : decBytesToNat (b.toNat - 48) bs = m + 1 := by
      have h0 := w3_decBytesToNat_natToDecBytesAux (m + 2) (m + 1) hlt; rw [hdec] at h0; unfold decBytesToNat at h0
      simpa using h0
    rw [hval]; have hle : m + 1 <= (xs ++ rest).length := by rw [List.length_append, hlen]; omega
    simp only [hle, ↓reduceIte, Option.some.injEq, Prod.mk.injEq]
    constructor; (. rw [<- hlen, List.take_left]); (. rw [<- hlen, List.drop_left])
/-- The codec round-trips every raw byte triple, including all keys that pass the put size checks. -/
theorem cacheKeyDecode_encode (k : CacheKey) :
    cacheKeyDecode (cacheKeyEncode k) = some k := by
  unfold cacheKeyDecode cacheKeyEncode; simp only [frameList, List.append_nil]; rw [parseFrameOne_frameBytes]
  simp only []; rw [parseFrameOne_frameBytes]; simp only []
  have h3 : frameBytes k.key = frameBytes k.key ++ [] := (List.append_nil _).symm; rw [h3, parseFrameOne_frameBytes]
private theorem natToDecBytes_append_digit (acc d : Nat) (hacc : 1 ≤ acc) (hd : d < 10) :
    natToDecBytes (acc * 10 + d) = natToDecBytes acc ++ [UInt8.ofNat (48 + d)] := by
  unfold natToDecBytes; (conv => lhs; unfold natToDecBytesAux); have hge : Not (acc * 10 + d < 10) := by omega
  simp only [hge, ↓reduceIte]
  (have hdiv : (acc * 10 + d) / 10 = acc := by omega); have hmod : (acc * 10 + d) % 10 = d := by omega
  rw [hdiv, hmod]; congr 1; exact w3_natToDecBytesAux_eq (acc * 10 + d) (acc + 1) acc (by omega) (Nat.lt_succ_self acc)
private theorem u8_ofNat_toNat_digit (b : UInt8) (hd : isAsciiDigit b = true) :
    UInt8.ofNat (48 + (b.toNat - 48)) = b := by
  unfold isAsciiDigit at hd; simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
  (have heq : 48 + (b.toNat - 48) = b.toNat := by omega); rw [heq, UInt8.ofNat_toNat]
private theorem parseDecNatAux_canonical :
    ∀ (ds : List UInt8) (acc n : Nat) (rest : List UInt8),
      1 ≤ acc →
      parseDecNatAux acc ds = some (n, rest) →
      natToDecBytes n ++ 58 :: rest = natToDecBytes acc ++ ds
  | [], _, _, _, _, h => by simp [parseDecNatAux] at h
  | b :: bs, acc, n, rest, hacc, h => by
    unfold parseDecNatAux at h
    cases hb58 : (b == 58) with
    | true =>
      rw [hb58] at h
      simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have hbEq : b = 58 := eq_of_beq hb58
      rw [hbEq]
    | false =>
      rw [hb58] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases hdig : isAsciiDigit b with
      | false => rw [hdig] at h; simp at h
      | true =>
        rw [hdig] at h
        simp only [↓reduceIte] at h
        have hdLt : b.toNat - 48 < 10 := by
          unfold isAsciiDigit at hdig
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hdig
          omega
        have ih := parseDecNatAux_canonical bs (acc * 10 + (b.toNat - 48)) n rest (by omega) h
        rw [ih, natToDecBytes_append_digit acc (b.toNat - 48) hacc hdLt,
            u8_ofNat_toNat_digit b hdig]
        simp [List.append_assoc]
private theorem parseFrameOne_canonical (bs xs rest : List UInt8)
    (h : parseFrameOne bs = some (xs, rest)) :
    frameBytes xs ++ rest = bs := by
  cases bs with
  | nil => simp [parseFrameOne] at h
  | cons b tail =>
    unfold parseFrameOne at h; cases hdig : isAsciiDigit b with
    | false => simp [hdig] at h
    | true =>
      simp only [hdig, Bool.not_true, Bool.false_eq_true, reduceIte] at h; cases hb48 : (b == 48) with
      | true =>
        rw [hb48] at h; simp only [reduceIte] at h; cases tail with
        | nil => cases h
        | cons c cs =>
          split at h
          · rename_i r heq
            injection heq with hc58 hcs; subst hc58; subst hcs; simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            have hb48Eq : b = 48 := eq_of_beq hb48; subst hb48Eq; rfl
          · cases h
      | false =>
        rw [hb48] at h; simp only [Bool.false_eq_true, reduceIte] at h
        cases hp : parseDecNatAux (b.toNat - 48) tail with
        | none => rw [hp] at h; cases h
        | some p =>
          rw [hp] at h
          rcases p with ⟨n, r⟩
          dsimp only at h; by_cases hle : n <= r.length
          · simp only [hle, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            have hdigB : 48 ≤ b.toNat ∧ b.toNat ≤ 57 := by
              unfold isAsciiDigit at hdig; simp only [Bool.and_eq_true, decide_eq_true_eq] at hdig; exact hdig
            have hbNe48 : b.toNat ≠ 48 := by
              intro heq
              have hbEq : b = 48 := by
                have : UInt8.ofNat b.toNat = UInt8.ofNat 48 := congrArg UInt8.ofNat heq
                simpa [UInt8.ofNat_toNat] using this
              rw [hbEq, beq_self_eq_true] at hb48; cases hb48
            (have haccPos : 1 <= b.toNat - 48 := by omega); have haccLt : b.toNat - 48 < 10 := by omega
            have hcan := parseDecNatAux_canonical tail (b.toNat - 48) n r haccPos hp
            have hsingle : natToDecBytes (b.toNat - 48) = [b] := by
              unfold natToDecBytes natToDecBytesAux; simp only [haccLt, reduceIte]; rw [u8_ofNat_toNat_digit b hdig]
            rw [hsingle] at hcan; unfold frameBytes
            rw [List.length_take, Nat.min_eq_left hle, List.append_assoc, List.take_append_drop]; simpa using hcan
          · simp [hle] at h
/-- Canonicality of `cacheKeyDecode`: any byte sequence that decodes to `k` is identical to
    `cacheKeyEncode k` (no leading zeros, no trailing bytes, no alternate encodings). -/
theorem cacheKeyDecode_canonical (bs : List UInt8) (k : CacheKey)
    (h : cacheKeyDecode bs = some k) : cacheKeyEncode k = bs := by
  unfold cacheKeyDecode at h; cases h1 : parseFrameOne bs with
  | none => rw [h1] at h; cases h
  | some p1 =>
    rcases p1 with ⟨t, r1⟩
    rw [h1] at h; simp only [] at h; cases h2 : parseFrameOne r1 with
    | none => rw [h2] at h; cases h
    | some p2 =>
      rcases p2 with ⟨ns, r2⟩
      rw [h2] at h; simp only [] at h; cases h3 : parseFrameOne r2 with
      | none => rw [h3] at h; cases h
      | some p3 =>
        rcases p3 with ⟨ky, r3⟩
        rw [h3] at h; cases r3 with
        | cons _ _ => cases h
        | nil =>
          injection h with hk; subst hk; have c1 := parseFrameOne_canonical bs t r1 h1
          have c2 := parseFrameOne_canonical r1 ns r2 h2; have c3 := parseFrameOne_canonical r2 ky [] h3
          rw [List.append_nil] at c3; unfold cacheKeyEncode; simp only [frameList, List.append_nil]; rw [c3, c2, c1]
/-- HTTP response cache key components (§4.4): realm, auth scope, method, path, query,
    and repeated Vary header values. -/
structure HttpCacheKey where
  realm : List UInt8
  authScope : List UInt8
  method : List UInt8
  path : List UInt8
  query : List UInt8
  varyVals : List (List UInt8)
  deriving DecidableEq
def httpKeyEncode (hk : HttpCacheKey) : List UInt8 :=
  frameList ([hk.realm, hk.authScope, hk.method, hk.path, hk.query] ++ [frameList hk.varyVals])
theorem http_key_injective (a b : HttpCacheKey)
    (h : httpKeyEncode a = httpKeyEncode b) : a = b := by
  have hl := frameList_inj _ _ h; injection hl with hr h1; injection h1 with ha h2; injection h2 with hm h3
  injection h3 with hp h4; injection h4 with hq h5; injection h5 with hv _; have hvEq := frameList_inj _ _ hv
  cases a; cases b; simp only at hr ha hm hp hq hvEq; subst hr; subst ha; subst hm; subst hp; subst hq; subst hvEq; rfl
/-! ### S3-FIFO + TTL logical core (§4.1) -/
structure CacheEntry where
  encKey : List UInt8
  tenant : List UInt8
  ns : List UInt8
  val : List UInt8
  freq : Nat
  expiresNs : Int
  gen : Nat
  q : QKind
  nsEpoch : Nat
  deriving DecidableEq
def entryCharge (e : CacheEntry) : Nat := e.encKey.length + e.val.length + ENTRY_OVERHEAD
structure Slot where
  encKey : List UInt8
  gen : Nat
  deriving DecidableEq
def slotStaleCharge (sl : Slot) : Nat := sl.encKey.length + SLOT_OVERHEAD
structure Ghost where
  encKey : List UInt8
  deriving DecidableEq
def ghostCharge (g : Ghost) : Nat := g.encKey.length + GHOST_OVERHEAD
structure NsRec where
  tenant : List UInt8
  ns : List UInt8
  epoch : Nat
  count : Nat
  deriving DecidableEq
def nsCharge (nr : NsRec) : Nat := (nsPrefixBytes nr.tenant nr.ns).length + NS_OVERHEAD
/-- Logical S3-FIFO + TTL cache state (§4.1). -/
structure CacheState where
  entries : List CacheEntry
  qS : List Slot
  qM : List Slot
  qG : List Ghost
  nsRecs : List NsRec
  nextGen : Nat
  deriving DecidableEq
def emptyState : CacheState := ⟨[], [], [], [], [], 0⟩
def findEntry (entries : List CacheEntry) (k : List UInt8) : Option CacheEntry :=
  entries.find? (fun e => e.encKey == k)
def findEntryBySlot (entries : List CacheEntry) (qk : QKind) (sl : Slot) : Option CacheEntry :=
  entries.find? (fun e => e.encKey == sl.encKey && e.gen == sl.gen && e.q == qk)
def findNsRec (recs : List NsRec) (tenant ns : List UInt8) : Option NsRec :=
  recs.find? (fun nr => nr.tenant == tenant && nr.ns == ns)
def currentNsEpoch (recs : List NsRec) (tenant ns : List UInt8) : Nat :=
  match findNsRec recs tenant ns with
  | some nr => nr.epoch
  | none => 0
def liveBytes (s : CacheState) : Nat :=
  (s.entries.map entryCharge).sum
def smallLiveBytes (s : CacheState) : Nat :=
  ((s.entries.filter (fun e => e.q == .small)).map entryCharge).sum
def ghostBytes (s : CacheState) : Nat :=
  (s.qG.map ghostCharge).sum
def isLiveSlot (s : CacheState) (qk : QKind) (sl : Slot) : Bool :=
  (findEntryBySlot s.entries qk sl).isSome
def staleBytesIn (s : CacheState) (qk : QKind) (qs : List Slot) : Nat :=
  ((qs.filter (fun sl => !isLiveSlot s qk sl)).map slotStaleCharge).sum
def staleBytes (s : CacheState) : Nat :=
  staleBytesIn s .small s.qS + staleBytesIn s .main s.qM
def nsBytes (s : CacheState) : Nat :=
  (s.nsRecs.map nsCharge).sum
/-- Total logical retained bytes: live entries + ghosts + stale slots + namespace records (§4.1). -/
def retainedBytes (s : CacheState) : Nat :=
  liveBytes s + ghostBytes s + staleBytes s + nsBytes s
/-- Potential weight of a single queue slot (§4.1):
    live S entry: `2` if `freq ≥ 1` else `1`; live M entry: `freq + 1`; stale slot: `1`. -/
def slotWeight (entries : List CacheEntry) (qk : QKind) (sl : Slot) : Nat :=
  match findEntryBySlot entries qk sl with
  | none => 1
  | some e =>
    match qk with
    | .small => if 1 ≤ e.freq then 2 else 1
    | .main => e.freq + 1
def phiQueue (entries : List CacheEntry) (qk : QKind) (qs : List Slot) : Nat :=
  (qs.map (slotWeight entries qk)).sum
/-- Decreasing potential `Phi` over reachable S3-FIFO states (§4.1). -/
def Phi (s : CacheState) : Nat :=
  phiQueue s.entries .small s.qS + phiQueue s.entries .main s.qM
/-- Drop oldest ghosts from `qG` until adding `g` fits both `ghostEntries` and `ghostReserve cfg`. -/
def trimGhostsAux (cfg : CacheCfg) (gCharge : Nat) : List Ghost → List Ghost
  | [] => []
  | g :: gs =>
    if (g :: gs).length < cfg.ghostEntries &&
       ((g :: gs).map ghostCharge).sum + gCharge ≤ ghostReserve cfg then
      g :: gs
    else
      trimGhostsAux cfg gCharge gs
/-- Insert a ghost key into `qG`, skipping if `ghostEntries == 0` or the ghost cannot fit an
    empty reserve (`ghostCharge > ghostReserve`, Round 2 small-shard counterexample). -/
def insertGhost (cfg : CacheCfg) (qG : List Ghost) (encKey : List UInt8) : List Ghost :=
  let g : Ghost := ⟨encKey⟩
  let gc := ghostCharge g
  if cfg.ghostEntries == 0 || gc > ghostReserve cfg then
    qG
  else
    let qG1 := qG.filter (fun x => x.encKey != encKey)
    let qG2 := trimGhostsAux cfg gc qG1
    qG2 ++ [g]
/-- Decrement the namespace record count for `(tenant, ns)`, deleting the record when it reaches 0. -/
def decNsRec (recs : List NsRec) (tenant ns : List UInt8) : List NsRec :=
  recs.filterMap fun nr =>
    if nr.tenant == tenant && nr.ns == ns then
      if nr.count ≤ 1 then none else some { nr with count := nr.count - 1 }
    else
      some nr
/-- Increment (or create at epoch 0) the namespace record count for `(tenant, ns)`. -/
def incNsRec (recs : List NsRec) (tenant ns : List UInt8) : List NsRec × Nat :=
  match findNsRec recs tenant ns with
  | some nr =>
    (recs.map fun r => if r.tenant == tenant && r.ns == ns then { r with count := r.count + 1 } else r,
     nr.epoch)
  | none =>
    (⟨tenant, ns, 0, 1⟩ :: recs, 0)
/-- Remove an entry from `entries` and decrement its namespace record (its queue slot becomes stale). -/
def removeEntry (s : CacheState) (e : CacheEntry) : CacheState :=
  { s with
    entries := s.entries.filter (fun x => x.encKey != e.encKey),
    nsRecs := decNsRec s.nsRecs e.tenant e.ns }
/-- Preferred eviction queue (§4.1): `S` when `smallLiveBytes * 100 > liveBytes * smallPct`, else `M`. -/
def preferredQueue (cfg : CacheCfg) (s : CacheState) : QKind :=
  if smallLiveBytes s * 100 > liveBytes s * cfg.smallPct then .small else .main
/-- Chosen eviction queue with fallback when the preferred queue has no slot (§4.1). -/
def chosenQueue (cfg : CacheCfg) (s : CacheState) : Option QKind :=
  match preferredQueue cfg s with
  | .small => if !s.qS.isEmpty then some .small else if !s.qM.isEmpty then some .main else none
  | .main => if !s.qM.isEmpty then some .main else if !s.qS.isEmpty then some .small else none
/-- One logical S3-FIFO + TTL eviction step (§4.1). Returns `none` iff both `qS` and `qM` are empty. -/
def evictStep (cfg : CacheCfg) (s : CacheState) (nowNs : Int) : Option CacheState :=
  match chosenQueue cfg s with
  | none => none
  | some .small =>
    match s.qS with
    | [] => none
    | sl :: restS =>
      let s0 := { s with qS := restS }
      match findEntryBySlot s.entries .small sl with
      | none => some s0 -- stale slot discarded
      | some e =>
        if e.expiresNs ≤ nowNs || e.nsEpoch < currentNsEpoch s.nsRecs e.tenant e.ns then
          some (removeEntry s0 e)
        else if 1 ≤ e.freq then
          let e' := { e with q := .main, freq := 0 }
          some { s0 with
            entries := e' :: s0.entries.filter (fun x => x.encKey != e.encKey),
            qM := s0.qM ++ [sl] }
        else
          let s1 := removeEntry s0 e
          some { s1 with qG := insertGhost cfg s1.qG e.encKey }
  | some .main =>
    match s.qM with
    | [] => none
    | sl :: restM =>
      let s0 := { s with qM := restM }
      match findEntryBySlot s.entries .main sl with
      | none => some s0 -- stale slot discarded
      | some e =>
        if e.expiresNs ≤ nowNs || e.nsEpoch < currentNsEpoch s.nsRecs e.tenant e.ns then
          some (removeEntry s0 e)
        else if 1 ≤ e.freq then
          let e' := { e with freq := e.freq - 1 }
          some { s0 with
            entries := e' :: s0.entries.filter (fun x => x.encKey != e.encKey),
            qM := s0.qM ++ [sl] }
        else
          some (removeEntry s0 e)
/-- Needed charge for inserting an entry of `(tenant, ns, encKey, val)` into `s`. -/
def neededPutCharge (s : CacheState) (tenant ns encKey val : List UInt8) : Nat :=
  let ec := encKey.length + val.length + ENTRY_OVERHEAD
  let nc := match findNsRec s.nsRecs tenant ns with
    | some _ => 0
    | none => (nsPrefixBytes tenant ns).length + NS_OVERHEAD
  ec + nc
def putFits (cfg : CacheCfg) (s : CacheState) (tenant ns encKey val : List UInt8) : Bool :=
  decide (s.entries.length + 1 ≤ cfg.maxEntries) &&
  decide (retainedBytes s + neededPutCharge s tenant ns encKey val ≤ cfg.maxBytes)
/-- Bounded eviction loop with explicit step budget (§4.1). -/
def evictLoop (cfg : CacheCfg) (tenant ns encKey val : List UInt8) (nowNs : Int) :
    Nat → CacheState → CacheState × Bool
  | 0, s => (s, putFits cfg s tenant ns encKey val)
  | budget + 1, s =>
    if putFits cfg s tenant ns encKey val then (s, true)
    else
      match evictStep cfg s nowNs with
      | none => (s, false)
      | some s' => evictLoop cfg tenant ns encKey val nowNs budget s'
inductive CacheGetRes where
  | hit (val : List UInt8)
  | miss
  | badClock
  deriving DecidableEq
inductive CachePutRes where
  | ok
  | badKey
  | tooLarge
  | badTtl
  | badClock
  | busy
  deriving DecidableEq
/-- Pure `cache-get` (§4.1): checks clock, expiry, and namespace epoch; bumps `freq := min(freq+1, 3)`. -/
def cacheGet (s : CacheState) (k : CacheKey) (nowNs : Int) : CacheGetRes × CacheState :=
  if nowNs < 0 || nowNs ≥ MAX_NOW_NS then
    (.badClock, s)
  else
    let enc := cacheKeyEncode k
    match findEntry s.entries enc with
    | none => (.miss, s)
    | some e =>
      if e.expiresNs ≤ nowNs || e.nsEpoch < currentNsEpoch s.nsRecs e.tenant e.ns then
        (.miss, removeEntry s e)
      else
        let e' := { e with freq := min (e.freq + 1) 3 }
        (.hit e.val, { s with entries := e' :: s.entries.filter (fun x => x.encKey != enc) })
/-- Pure synchronous namespace purge (`cache-purge-ns`, §4.1): bumps the namespace's epoch
    in place if present; all entries inserted before the purge become logically absent immediately. -/
def cachePurgeNs (s : CacheState) (tenant ns : List UInt8) : CacheState :=
  { s with
    nsRecs := s.nsRecs.map fun nr =>
      if nr.tenant == tenant && nr.ns == ns then { nr with epoch := nr.epoch + 1 } else nr }
private def entrySlot (e : CacheEntry) : Slot := ⟨e.encKey, e.gen⟩
private def cacheQueue (s : CacheState) : QKind → List Slot
  | .small => s.qS
  | .main => s.qM
private def setCacheQueue (s : CacheState) : QKind → List Slot → CacheState
  | .small, qs => { s with qS := qs }
  | .main, qs => { s with qM := qs }
private def appendEntry (s : CacheState) (e : CacheEntry) (next : Nat) : CacheState :=
  { s with
    entries := e :: s.entries
    nextGen := next
    qS := match e.q with | .small => s.qS ++ [entrySlot e] | .main => s.qS
    qM := match e.q with | .small => s.qM | .main => s.qM ++ [entrySlot e] }
private def eraseKey (entries : List CacheEntry) (key : List UInt8) : List CacheEntry :=
  entries.filter (fun e => e.encKey != key)
-- A live entry owns a slot in its recorded queue. Global slot uniqueness also
-- rules out a duplicate in the other queue; the slot's generation bounds the entry's.
/-- Pure `cache-put` (§4.1). -/
def cachePut (cfg : CacheCfg) (s : CacheState) (k : CacheKey) (val : List UInt8)
    (ttlMs : Nat) (nowNs : Int) (budget : Nat) : CachePutRes × CacheState :=
  if nowNs < 0 || nowNs ≥ MAX_NOW_NS then
    (.badClock, s)
  else
    let enc := cacheKeyEncode k
    let tns := nsPrefixBytes k.tenant k.ns
    if enc.length > cfg.maxKeyBytes || tns.length > cfg.maxKeyBytes then
      (.badKey, s)
    else if val.length > cfg.maxValueBytes then
      (.tooLarge, s)
    else if ttlMs < 1 then
      (.badTtl, s)
    else
      let effTtl := min ttlMs cfg.maxTtlMs
      let expNs := nowNs + (effTtl : Int) * 1000000
      -- Step 2: if existing key, delete it first, remembering queue & freq (never self-evicts).
      let (sDel, prevInfo) :=
        match findEntry s.entries enc with
        | some old =>
          if old.expiresNs ≤ nowNs || old.nsEpoch < currentNsEpoch s.nsRecs old.tenant old.ns then
            (removeEntry s old, none)
          else
            (removeEntry s old, some (old.q, old.freq))
        | none => (s, none)
      -- Step 3: evict within budget.
      let (sEv, ok) := evictLoop cfg k.tenant k.ns enc val nowNs budget sDel
      if !ok then
        (.busy, sEv)
      else
        -- Step 4: insert into remembered queue (replace), M (ghost hit), or S (fresh).
        let isGhost := sEv.qG.any (fun g => g.encKey == enc)
        let qG' := sEv.qG.filter (fun g => g.encKey != enc)
        let (targetQ, initFreq) :=
          match prevInfo with
          | some (pq, pf) => (pq, pf)
          | none => if isGhost then (.main, 0) else (.small, 0)
        let (nsRecs', ep) := incNsRec sEv.nsRecs k.tenant k.ns
        let gen := sEv.nextGen
        let newE : CacheEntry := ⟨enc, k.tenant, k.ns, val, initFreq, expNs, gen, targetQ, ep⟩
        let sl : Slot := ⟨enc, gen⟩
        let qS' := match targetQ with | .small => sEv.qS ++ [sl] | .main => sEv.qS
        let qM' := match targetQ with | .small => sEv.qM | .main => sEv.qM ++ [sl]
        (.ok, { entries := newE :: sEv.entries, qS := qS', qM := qM', qG := qG',
                nsRecs := nsRecs', nextGen := gen + 1 })
/-! ### Structural invariants & reachability for W7-M3 -/
private structure CacheLayout (s : CacheState) : Prop where
  keysNodup : (s.entries.map CacheEntry.encKey).Nodup
  freqLe : ∀ e ∈ s.entries, e.freq ≤ 3
  slotGenLt : ∀ sl ∈ s.qS ++ s.qM, sl.gen < s.nextGen
  slotsNodup : (s.qS ++ s.qM).Nodup
  hasSlot : ∀ e ∈ s.entries, entrySlot e ∈ cacheQueue s e.q
private theorem queue_mem_all {s : CacheState} {q : QKind} {sl : Slot} :
    sl ∈ cacheQueue s q → sl ∈ s.qS ++ s.qM := by
  cases q; (. exact List.mem_append_left _); (. exact List.mem_append_right _)
private theorem queue_set_same (s : CacheState) (q : QKind) (qs : List Slot) :
    cacheQueue (setCacheQueue s q qs) q = qs := by cases q <;> rfl
private theorem queue_set_other (s : CacheState) (q r : QKind) (qs : List Slot) (h : r ≠ q) :
    cacheQueue (setCacheQueue s q qs) r = cacheQueue s r := by
  cases q <;> cases r <;> first | rfl | exact False.elim (h rfl)
private theorem eraseKey_mem {es : List CacheEntry} {k : List UInt8} {e : CacheEntry} :
    e ∈ eraseKey es k ↔ e ∈ es ∧ e.encKey ≠ k := by simp [eraseKey]
private theorem eraseKey_layout {s : CacheState} (h : CacheLayout s) (k : List UInt8) :
    CacheLayout { s with entries := eraseKey s.entries k } := by
  exact ⟨((List.filter_sublist (p := fun x : CacheEntry => x.encKey != k)).map _).nodup h.keysNodup,
    fun e he => h.freqLe e (eraseKey_mem.mp he).1, h.slotGenLt, h.slotsNodup,
    fun e he => h.hasSlot e (eraseKey_mem.mp he).1⟩
private theorem entry_split {es : List CacheEntry} {e : CacheEntry}
    (hn : (es.map CacheEntry.encKey).Nodup) (he : e ∈ es) :
    es.Perm (e :: eraseKey es e.encKey) := by
  induction es with
  | nil => cases he
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at hn; rcases List.mem_cons.mp he with rfl | hm
    · have hf : eraseKey xs e.encKey = xs := List.filter_eq_self.mpr fun y hy => by
        simpa using (show y.encKey ≠ e.encKey from fun h => hn.1 (List.mem_map.mpr ⟨y, hy, h⟩))
      change (e :: xs).Perm (e :: ((e :: xs).filter _)); rw [List.filter_cons]
      ((have hff : (e.encKey != e.encKey) = false := by simp); rw [hff]); simp only [Bool.false_eq_true, reduceIte]
      rw [show xs.filter (fun y => y.encKey != e.encKey) = xs from hf]
    · have hne : x.encKey ≠ e.encKey := fun ha => hn.1 (List.mem_map.mpr ⟨e, hm, ha.symm⟩)
      have hp := (List.Perm.cons x (ih hn.2 hm)).trans (List.Perm.swap e x _); simpa [eraseKey, hne] using hp
private theorem pop_layout {s : CacheState} {q : QKind} {sl : Slot} {rest : List Slot}
    (h : CacheLayout s) (hq : cacheQueue s q = sl :: rest)
    (hdead : ∀ e ∈ s.entries, e.q = q → entrySlot e ≠ sl) :
    CacheLayout (setCacheQueue s q rest) := by
  have hp : (setCacheQueue s q rest).entries = s.entries := by cases q <;> rfl
  have hgen : (setCacheQueue s q rest).nextGen = s.nextGen := by cases q <;> rfl
  have hs : ((setCacheQueue s q rest).qS ++ (setCacheQueue s q rest).qM).Sublist (s.qS ++ s.qM) := by
    cases q <;> simp only [cacheQueue] at hq <;> simp only [setCacheQueue, hq]
    (. exact (List.sublist_cons_self ..).append_right _); (. exact (List.sublist_cons_self ..).append_left _)
  refine ⟨?_, ?_, ?_, hs.nodup h.slotsNodup, ?_⟩
  (. rw [hp]; exact h.keysNodup); (. rw [hp]; exact h.freqLe)
  · rw [hgen]; exact fun x hx => h.slotGenLt x (hs.subset hx)
  · intro e he
    rw [hp] at he; have hm := h.hasSlot e he; by_cases heq : e.q = q
    · rw [heq, hq] at hm
      cases q <;> simp only [setCacheQueue, heq, cacheQueue] <;>
        exact (List.mem_cons.mp hm).resolve_left (hdead e he heq)
    · rw [queue_set_other _ _ _ _ heq]; exact hm
private theorem appendEntry_layout {s : CacheState} {e : CacheEntry} {next : Nat}
    (h : CacheLayout s) (hkey : e.encKey ∉ s.entries.map CacheEntry.encKey)
    (hslot : entrySlot e ∉ s.qS ++ s.qM) (hf : e.freq ≤ 3)
    (hnext : s.nextGen ≤ next) (hg : e.gen < next) : CacheLayout (appendEntry s e next) := by
  have hp : (appendEntry s e next).qS ++ (appendEntry s e next).qM |>.Perm
      (entrySlot e :: (s.qS ++ s.qM)) := by
    cases he : e.q with
    | small =>
      simp only [appendEntry, he]
      exact (List.perm_append_singleton _ _).append_right _
    | main =>
      simp only [appendEntry, he, ← List.append_assoc]
      exact List.perm_append_singleton _ _
  refine ⟨List.nodup_cons.mpr ⟨hkey, h.keysNodup⟩, ?_, ?_,
    hp.nodup_iff.mpr (List.nodup_cons.mpr ⟨hslot, h.slotsNodup⟩), ?_⟩
  . intro x hx; rcases List.mem_cons.mp hx with rfl | hx; (. exact hf); (. exact h.freqLe x hx)
  · intro sl hs
    rcases List.mem_cons.mp (hp.mem_iff.mp hs) with rfl | hs; (. exact hg)
    · exact Nat.lt_of_lt_of_le (h.slotGenLt sl hs) hnext
  · intro x hx
    have hq (q : QKind) : cacheQueue (appendEntry s e next) q =
        cacheQueue (setCacheQueue s e.q (cacheQueue s e.q ++ [entrySlot e])) q := by
      cases q <;> cases hEq : e.q <;> simp [hEq, appendEntry, setCacheQueue, cacheQueue]
    rw [hq]; rcases List.mem_cons.mp hx with rfl | hx; (. rw [queue_set_same]; simp)
    · by_cases heq : x.q = e.q
      · rw [heq, queue_set_same, ← heq]; exact List.mem_append_left _ (h.hasSlot x hx)
      · rw [queue_set_other _ _ _ _ heq]; exact h.hasSlot x hx
private theorem replaceEntry_layout {s : CacheState} {e e' : CacheEntry}
    (h : CacheLayout s) (hm : e ∈ s.entries) (hk : e'.encKey = e.encKey)
    (hs : entrySlot e' = entrySlot e) (hq : e'.q = e.q) (hf : e'.freq ≤ 3) :
    CacheLayout { s with entries := e' :: eraseKey s.entries e.encKey } := by
  have hd := eraseKey_layout h e.encKey
  refine ⟨List.nodup_cons.mpr ⟨?_, hd.keysNodup⟩, ?_, h.slotGenLt, h.slotsNodup, ?_⟩
  · rintro hx
    obtain ⟨x, hx, hxe⟩ := List.mem_map.mp hx
    exact (eraseKey_mem.mp hx).2 (hxe.trans hk)
  . intro x hx; rcases List.mem_cons.mp hx with rfl | hx; (. exact hf); (. exact hd.freqLe x hx)
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · change entrySlot x ∈ cacheQueue s x.q
      rw [hs, hq]; exact h.hasSlot e hm
    · exact hd.hasSlot x hx
private def chargeSum {α : Type} (f : α → Nat) (l : List α) : Nat := (l.map f).sum
private theorem chargeSum_perm {α : Type} (f : α → Nat) {xs ys : List α} (h : xs.Perm ys) :
    chargeSum f xs = chargeSum f ys := by
  induction h with
  | nil => rfl | cons a _ ih => simp [chargeSum, show (List.map f _).sum = (List.map f _).sum from ih]
  | swap a b l => simp [chargeSum, Nat.add_left_comm] | trans _ _ ih1 ih2 => exact ih1.trans ih2
private theorem chargeSum_sublist {α : Type} (f : α → Nat) {xs ys : List α} (h : xs.Sublist ys) :
    chargeSum f xs ≤ chargeSum f ys := by
  obtain ⟨rest, hr⟩ := h.exists_perm_append
  rw [chargeSum_perm f hr]; simp [chargeSum, List.sum_append]
private theorem slot_of_find {es : List CacheEntry} {q : QKind} {sl : Slot} {e : CacheEntry}
    (h : findEntryBySlot es q sl = some e) : e ∈ es ∧ e.q = q ∧ entrySlot e = sl := by
  have hp := List.find?_some h; simp only [Bool.and_eq_true, beq_iff_eq] at hp
  refine (.intro (List.mem_of_find?_eq_some h) (.intro hp.2 ?_)); cases sl; simp_all [entrySlot]
private theorem isLiveSlot_iff (s : CacheState) (q : QKind) (sl : Slot) :
    isLiveSlot s q sl = true ↔ ∃ e ∈ s.entries, e.q = q ∧ entrySlot e = sl := by
  unfold isLiveSlot findEntryBySlot; rw [List.find?_isSome]; apply exists_congr; intro e
  simp only [Bool.and_eq_true, beq_iff_eq]; cases sl; simp [entrySlot, and_assoc, and_comm, and_left_comm]
private theorem liveSlots_perm {s : CacheState} (h : CacheLayout s) :
    ((s.qS.filter (isLiveSlot s .small)) ++ (s.qM.filter (isLiveSlot s .main))).Perm
      (s.entries.map entrySlot) := by
  have hqN := (List.filter_sublist (p := isLiveSlot s .small) |>.append
    (List.filter_sublist (p := isLiveSlot s .main))).nodup h.slotsNodup
  have heN : (s.entries.map entrySlot).Nodup := by
    have hn := h.keysNodup; rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at hn |-
    exact hn.imp (fun hne hEq => hne (congrArg Slot.encKey hEq))
  apply (List.perm_ext_iff_of_nodup hqN heN).mpr; intro sl
  simp only [List.mem_append, List.mem_filter, List.mem_map, isLiveSlot_iff]; constructor
  · rintro (⟨_, e, he, _, rfl⟩ | ⟨_, e, he, _, rfl⟩) <;> exact ⟨e, he, rfl⟩
  · rintro ⟨e, he, rfl⟩
    have hq := h.hasSlot e he; cases hq' : e.q with
    | small => rw [hq'] at hq; exact Or.inl ⟨hq, e, he, hq', rfl⟩
    | main => rw [hq'] at hq; exact Or.inr ⟨hq, e, he, hq', rfl⟩
private def entryNetCharge (e : CacheEntry) : Nat := e.val.length + (ENTRY_OVERHEAD - SLOT_OVERHEAD)
private def allSlotBytes (s : CacheState) : Nat := chargeSum slotStaleCharge (s.qS ++ s.qM)
private theorem sum_charge_filter {α : Type} (f : α → Nat) (p : α → Bool) (xs : List α) :
    chargeSum f (xs.filter p) + chargeSum f (xs.filter (fun a => !p a)) = chargeSum f xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hp : p x <;> simp only [chargeSum, List.filter_cons, hp, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons] at * <;> omega
private theorem entry_charge_split (es : List CacheEntry) :
    chargeSum entryCharge es = chargeSum entryNetCharge es + chargeSum slotStaleCharge (es.map entrySlot) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [chargeSum, List.map_cons, List.sum_cons] at *
    have hc : entryCharge e = entryNetCharge e + slotStaleCharge (entrySlot e) := by
      simp [entryNetCharge, entryCharge, slotStaleCharge, entrySlot, ENTRY_OVERHEAD, SLOT_OVERHEAD]; omega
    omega
-- Count every slot once, and give each entry credit for the slot it makes live.
-- This is equivalent to the executable live + stale accounting on well-formed queues.
private theorem retained_layout {s : CacheState} (h : CacheLayout s) :
    retainedBytes s = chargeSum entryNetCharge s.entries + allSlotBytes s + ghostBytes s + nsBytes s := by
  have hl := chargeSum_perm slotStaleCharge (liveSlots_perm h)
  have hS := sum_charge_filter slotStaleCharge (isLiveSlot s .small) s.qS
  have hM := sum_charge_filter slotStaleCharge (isLiveSlot s .main) s.qM; have he := entry_charge_split s.entries
  simp only [retainedBytes, liveBytes, staleBytes, staleBytesIn, allSlotBytes, chargeSum,
    List.map_append, List.sum_append] at *
  omega
private theorem pop_slots_charge {s : CacheState} {q : QKind} {sl : Slot} {rest : List Slot}
    (hq : cacheQueue s q = sl :: rest) :
    allSlotBytes (setCacheQueue s q rest) + slotStaleCharge sl = allSlotBytes s := by
  cases q <;> simp only [cacheQueue] at hq <;>
    simp only [allSlotBytes, setCacheQueue, hq, chargeSum, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons] <;> omega
private theorem append_slots_charge (s : CacheState) (e : CacheEntry) (n : Nat) :
    allSlotBytes (appendEntry s e n) = allSlotBytes s + slotStaleCharge (entrySlot e) := by
  cases hq : e.q <;> simp [allSlotBytes, appendEntry, hq, chargeSum, List.map_append, List.sum_append] <;> omega
private theorem insertGhost_charge (cfg : CacheCfg) (gs : List Ghost) (key : List UInt8)
    (hl : gs.length ≤ cfg.ghostEntries) (hb : chargeSum ghostCharge gs ≤ ghostReserve cfg) :
    let out := insertGhost cfg gs key
    out.length ≤ cfg.ghostEntries ∧ chargeSum ghostCharge out ≤ ghostReserve cfg ∧
      chargeSum ghostCharge out ≤ chargeSum ghostCharge gs + ghostCharge ⟨key⟩ := by
  have trim (n : Nat) (xs : List Ghost) (hn : n ≤ ghostReserve cfg) (he : 0 < cfg.ghostEntries) :
      let ys := trimGhostsAux cfg n xs
      ys.Sublist xs ∧ ys.length < cfg.ghostEntries ∧ chargeSum ghostCharge ys + n ≤ ghostReserve cfg := by
    induction xs with
    | nil => exact ⟨List.Sublist.refl _, he, by simpa [trimGhostsAux, chargeSum] using hn⟩
    | cons x xs ih =>
      unfold trimGhostsAux
      split
      · rename_i h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact ⟨List.Sublist.refl _, h.1, h.2⟩
      · exact ⟨List.Sublist.cons x ih.1, ih.2⟩
  dsimp only
  unfold insertGhost
  dsimp only
  split
  · exact ⟨hl, hb, by omega⟩
  · rename_i h
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or, Nat.not_lt] at h
    have ht := trim (ghostCharge ⟨key⟩) (gs.filter (fun x => x.encKey != key)) h.2 (by omega)
    have hsub := chargeSum_sublist ghostCharge (ht.1.trans List.filter_sublist)
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add,
      chargeSum, List.map_append, List.map_cons, List.map_nil, List.sum_append,
      List.sum_cons, List.sum_nil, Nat.add_zero] at ht hsub ⊢
    exact ⟨ht.2.1, ht.2.2, by omega⟩
/-! ### Namespace accounting -/
private def recKey (r : NsRec) : List UInt8 × List UInt8 := (r.tenant, r.ns)
private def entryNs (e : CacheEntry) : List UInt8 × List UInt8 := (e.tenant, e.ns)
private def recsAt (rs : List NsRec) (k : List UInt8 × List UInt8) : List NsRec :=
  rs.filter (fun r => recKey r == k)
private def entriesAt (es : List CacheEntry) (k : List UInt8 × List UInt8) : List CacheEntry :=
  es.filter (fun e => entryNs e == k)
-- Per namespace: no record for an empty namespace, otherwise exactly one
-- positive, exact count and an epoch at least as new as every resident entry.
private def NsAt (es : List CacheEntry) : List NsRec → Prop
  | [] => es = []
  | [r] => 0 < es.length ∧ r.count = es.length ∧ ∀ e ∈ es, e.nsEpoch ≤ r.epoch
  | _ :: _ :: _ => False
private def NsInv (es : List CacheEntry) (rs : List NsRec) : Prop :=
  ∀ k, NsAt (entriesAt es k) (recsAt rs k)
private theorem nsInv_empty : NsInv [] [] := fun _ => rfl
private theorem nsAt_perm {es es' : List CacheEntry} {rs : List NsRec}
    (p : es.Perm es') (h : NsAt es rs) : NsAt es' rs := by
  cases rs with
  | nil =>
    change es' = []; exact List.eq_nil_of_length_eq_zero (p.length_eq.symm.trans (by rw [show es = [] from h]; rfl))
  | cons r rs =>
    cases rs with
    | nil =>
      obtain ⟨hp, hc, he⟩ := h
      exact ⟨p.length_eq ▸ hp, hc.trans p.length_eq, fun e hm => he e (p.mem_iff.mpr hm)⟩
    | cons _ _ => exact h
private theorem nsInv_perm {es es' : List CacheEntry} {rs : List NsRec}
    (h : NsInv es rs) (p : es.Perm es') : NsInv es' rs :=
  fun k => nsAt_perm (p.filter _) (h k)
private theorem nsInv_records_empty {es : List CacheEntry} {rs : List NsRec}
    (h : NsInv es rs) (he : es = []) : rs = [] := by
  subst es; cases rs with
  | nil => rfl
  | cons r rs =>
    have hh := h (recKey r); have hr : recsAt (r :: rs) (recKey r) = r :: recsAt rs (recKey r) := by simp [recsAt]
    rw [hr] at hh; cases hx : recsAt rs (recKey r) with
    | nil => rw [hx] at hh; exact False.elim (Nat.lt_irrefl 0 hh.1) | cons _ _ => rw [hx] at hh; exact False.elim hh
private theorem findNsRec_head (rs : List NsRec) (t ns : List UInt8) :
    findNsRec rs t ns = (recsAt rs (t, ns)).head? := by
  have hp : (fun r => r.tenant == t && r.ns == ns) = (fun r => recKey r == (t, ns)) := by funext r; rfl
  unfold findNsRec recsAt; rw [hp]; induction rs with
  | nil => rfl
  | cons r rs ih => simp only [List.find?, List.filter_cons]; cases (recKey r == (t, ns)); (. exact ih); (. rfl)
private theorem nsInv_entry {es : List CacheEntry} {rs : List NsRec} {e : CacheEntry}
    (h : NsInv es rs) (he : e ∈ es) :
    (findNsRec rs e.tenant e.ns).isSome = true ∧ e.nsEpoch ≤ currentNsEpoch rs e.tenant e.ns := by
  have hm : e ∈ entriesAt es (entryNs e) := List.mem_filter.mpr ⟨he, beq_self_eq_true _⟩
  have hh := h (entryNs e); unfold currentNsEpoch; rw [findNsRec_head]
  change (recsAt rs (entryNs e)).head?.isSome = true ∧
    e.nsEpoch ≤ (match (recsAt rs (entryNs e)).head? with | some r => r.epoch | none => 0)
  cases hr : recsAt rs (entryNs e) with
  | nil => rw [hr] at hh; rw [show entriesAt es (entryNs e) = [] from hh] at hm; cases hm
  | cons r rr =>
    rw [hr] at hh; cases rr with
    | nil => exact (.intro rfl (hh.2.2 e hm)) | cons _ _ => exact False.elim hh
private def editRecs (rs : List NsRec) (target : List UInt8 × List UInt8) (f : NsRec → Option NsRec) : List NsRec :=
  rs.filterMap (fun r => if recKey r == target then f r else some r)
private theorem recsAt_edit (rs : List NsRec) (target k : List UInt8 × List UInt8)
    (f : NsRec → Option NsRec) (hf : ∀ r r', f r = some r' → recKey r' = recKey r) :
    recsAt (editRecs rs target f) k =
      if k = target then (recsAt rs k).filterMap f else recsAt rs k := by
  induction rs with
  | nil => split <;> rfl
  | cons r rs ih =>
    unfold editRecs at ih |-; rw [List.filterMap_cons]; by_cases ht : recKey r = target
    · have ht' : (recKey r == target) = true := beq_iff_eq.mpr ht
      rw [ite_eq_left ht']; by_cases hk : k = target
      · subst k
        simp only [ite_true] at ih |-; cases he : f r with
        | none => simpa [recsAt, he, ht] using ih
        | some r' => have hr' := (hf r r' he).trans ht; simp [recsAt, he, ht, hr'] at ih |-; exact ih
      · have hr : recKey r ≠ k := fun h => hk (h.symm.trans ht)
        rw [ite_eq_right hk] at ih |-; cases he : f r with
        | none => simpa [recsAt, hr] using ih
        | some r' =>
          have hr' : recKey r' ≠ k := fun heq => hr ((hf r r' he).symm.trans heq)
          simpa [recsAt, hr, hr'] using ih
    · have ht' : ¬(recKey r == target) = true := fun h => ht (eq_of_beq h)
      rw [ite_eq_right ht']; by_cases hk : k = target; (. subst k; simpa [recsAt, ht] using ih)
      . rw [ite_eq_right hk] at ih |-; by_cases hr : recKey r = k <;> simp [recsAt, hr] at ih |- <;> exact ih
private def decRecord (r : NsRec) : Option NsRec :=
  if r.count ≤ 1 then none else some { r with count := r.count - 1 }
private def incRecord (r : NsRec) : Option NsRec := some { r with count := r.count + 1 }
private def purgeRecord (r : NsRec) : Option NsRec := some { r with epoch := r.epoch + 1 }
private theorem editRecs_map (rs : List NsRec) (target : List UInt8 × List UInt8) (f : NsRec → NsRec) :
    editRecs rs target (fun r => some (f r)) = rs.map (fun r => if recKey r == target then f r else r) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    unfold editRecs at ih |-; rw [List.filterMap_cons, List.map_cons]
    cases (recKey r == target) <;> exact congrArg (List.cons _) ih
private theorem editRecs_dec (rs : List NsRec) (t ns : List UInt8) :
    decNsRec rs t ns = editRecs rs (t, ns) decRecord := rfl
private theorem incRecords_eq (rs : List NsRec) (t ns : List UInt8) :
    incNsRec rs t ns =
      match findNsRec rs t ns with
      | none => (⟨t, ns, 0, 1⟩ :: rs, 0)
      | some r => (editRecs rs (t, ns) incRecord, r.epoch) := by
  unfold incNsRec incRecord; cases findNsRec rs t ns with
  | none => rfl | some r => rw [editRecs_map]; rfl
private theorem purgeRecords_eq (s : CacheState) (t ns : List UInt8) :
    (cachePurgeNs s t ns).nsRecs = editRecs s.nsRecs (t, ns) purgeRecord := by
  unfold cachePurgeNs purgeRecord; rw [editRecs_map]; rfl
private theorem decRecord_key (r r' : NsRec) (h : decRecord r = some r') : recKey r' = recKey r := by
  unfold decRecord at h; split at h; (. cases h); (. cases h; rfl)
private theorem incRecord_key (r r' : NsRec) (h : incRecord r = some r') : recKey r' = recKey r := by cases h; rfl
private theorem purgeRecord_key (r r' : NsRec) (h : purgeRecord r = some r') : recKey r' = recKey r := by cases h; rfl
private theorem entriesAt_cons (e : CacheEntry) (es : List CacheEntry) (k : List UInt8 × List UInt8) :
    entriesAt (e :: es) k = if entryNs e = k then e :: entriesAt es k else entriesAt es k := by
  simp [entriesAt, List.filter_cons]
private theorem nsAt_remove (e : CacheEntry) (es : List CacheEntry) (rs : List NsRec)
    (h : NsAt (e :: es) rs) : NsAt es (rs.filterMap decRecord) := by
  cases rs with
  | nil => cases (show e :: es = [] from h)
  | cons r rs =>
    cases rs with
    | nil =>
      obtain ⟨_, hc, hep⟩ := h
      unfold List.filterMap decRecord; cases es with
      | nil => (have hp : r.count <= 1 := by simpa using Nat.le_of_eq hc); simp [hp, NsAt]
      | cons x xs =>
        simp only [List.length_cons] at hc
        have hp : ¬ r.count ≤ 1 := by omega
        simp only [hp, ↓reduceIte, NsAt, List.filterMap_nil, List.length_cons]
        exact ⟨by omega, by omega, fun y hy => hep y (List.mem_cons_of_mem _ hy)⟩
    | cons _ _ => exact False.elim h
private theorem nsInv_remove {es es' : List CacheEntry} {rs : List NsRec} {e : CacheEntry}
    (h : NsInv es rs) (p : es.Perm (e :: es')) : NsInv es' (decNsRec rs e.tenant e.ns) := by
  intro k; have hh := nsInv_perm h p k; change NsAt (entriesAt es' k) (recsAt (editRecs rs (entryNs e) decRecord) k)
  rw [recsAt_edit _ _ _ _ decRecord_key]; rw [entriesAt_cons] at hh; by_cases hk : k = entryNs e
  . subst k; simp only [ite_true] at hh |-; exact nsAt_remove e _ _ hh
  . simp only [hk, Ne.symm hk, reduceIte] at hh |-; exact hh
private theorem nsInv_replace {es es' : List CacheEntry} {rs : List NsRec} {e e' : CacheEntry}
    (h : NsInv es rs) (p : es.Perm (e :: es')) (ht : e'.tenant = e.tenant) (hn : e'.ns = e.ns)
    (hep : e'.nsEpoch = e.nsEpoch) : NsInv (e' :: es') rs := by
  intro k; have hh := nsInv_perm h p k; rw [entriesAt_cons] at hh |-
  (have hk : entryNs e' = entryNs e := by simp [entryNs, ht, hn]); rw [hk]; by_cases hm : entryNs e = k
  · simp only [hm, ↓reduceIte] at hh ⊢
    cases hr : recsAt rs k with
    | nil => rw [hr] at hh; cases (show e :: entriesAt es' k = [] from hh)
    | cons r rr =>
      rw [hr] at hh; cases rr with
      | nil =>
        refine (.intro hh.1 (.intro hh.2.1 ?_)); intro x hx; rcases List.mem_cons.mp hx with rfl | hx
        · exact hep ▸ hh.2.2 e (List.mem_cons_self ..)
        · exact hh.2.2 x (List.mem_cons_of_mem _ hx)
      | cons _ _ => exact hh
  . simp only [hm, reduceIte] at hh |-; exact hh
private theorem nsInv_insert {es : List CacheEntry} {rs : List NsRec} {e : CacheEntry}
    (h : NsInv es rs) (hep : e.nsEpoch = (incNsRec rs e.tenant e.ns).2) :
    NsInv (e :: es) (incNsRec rs e.tenant e.ns).1 := by
  intro k; have hh := h k; rw [entriesAt_cons, incRecords_eq, findNsRec_head] at |-
  rw [incRecords_eq, findNsRec_head] at hep
  change e.nsEpoch = (match (recsAt rs (entryNs e)).head? with
    | none => ((⟨e.tenant, e.ns, 0, 1⟩ : NsRec) :: rs, (0 : Nat))
    | some r => (editRecs rs (entryNs e) incRecord, r.epoch)).2 at hep
  change NsAt _ (recsAt (match (recsAt rs (entryNs e)).head? with
    | none => ((⟨e.tenant, e.ns, 0, 1⟩ : NsRec) :: rs, (0 : Nat))
    | some r => (editRecs rs (entryNs e) incRecord, r.epoch)).1 k)
  by_cases hk : k = entryNs e
  · subst k
    simp only [ite_true]; cases hr : recsAt rs (entryNs e) with
    | nil =>
      rw [hr] at hh; have he : entriesAt es (entryNs e) = [] := hh
      let fresh : NsRec := ⟨e.tenant, e.ns, 0, 1⟩
      change NsAt (e :: entriesAt es (entryNs e)) (recsAt (fresh :: rs) (entryNs e))
      have hcons : recsAt (fresh :: rs) (entryNs e) = fresh :: recsAt rs (entryNs e) := by
        simp [recsAt, show recKey fresh = entryNs e from rfl]
      rw [hcons, hr, he]; rw [hr] at hep; refine (.intro (Nat.zero_lt_succ 0) (.intro rfl ?_)); intro x hx
      simp only [List.mem_singleton] at hx; subst x; exact Nat.le_of_eq hep
    | cons r rr =>
      rw [hr] at hh; cases rr with
      | cons _ _ => exact False.elim hh
      | nil =>
        simp only [List.head?_cons, recsAt_edit _ _ _ _ incRecord_key, ite_true, hr]
        change NsAt (e :: entriesAt es (entryNs e)) [{ r with count := r.count + 1 }]
        (refine (.intro (by simp) (.intro (by simp [hh.2.1]) ?_))); intro x hx; rcases List.mem_cons.mp hx with rfl | hx
        (. rw [hr] at hep; exact Nat.le_of_eq hep); (. exact hh.2.2 x hx)
  · have hne : entryNs e ≠ k := Ne.symm hk
    rw [ite_eq_right hne]; cases hr : (recsAt rs (entryNs e)).head? with
    | none =>
      change NsAt (entriesAt es k) (recsAt (⟨e.tenant, e.ns, 0, 1⟩ :: rs) k)
      have hnew : recKey ⟨e.tenant, e.ns, 0, 1⟩ ≠ k := hne
      simpa [recsAt, hnew] using hh
    | some r => rw [recsAt_edit _ _ _ _ incRecord_key, ite_eq_right hk]; exact hh
private theorem nsInv_purge {s : CacheState} {t ns : List UInt8} (h : NsInv s.entries s.nsRecs) :
    NsInv s.entries (cachePurgeNs s t ns).nsRecs := by
  intro k; rw [purgeRecords_eq, recsAt_edit _ _ _ _ purgeRecord_key]; have hh := h k; split
  · cases hr : recsAt s.nsRecs k with
    | nil => rw [hr] at hh; exact hh
    | cons r rr =>
      rw [hr] at hh; cases rr with
      | nil => exact ⟨hh.1, hh.2.1, fun e he => Nat.le_succ_of_le (hh.2.2 e he)⟩
      | cons _ _ => exact False.elim hh
  · exact hh
private theorem nsCharge_edit_le (rs : List NsRec) (k : List UInt8 × List UInt8) (f : NsRec → Option NsRec)
    (hf : ∀ r r', f r = some r' → nsCharge r' = nsCharge r) :
    chargeSum nsCharge (editRecs rs k f) ≤ chargeSum nsCharge rs := by
  induction rs with
  | nil => exact Nat.le_refl _
  | cons r rs ih =>
    unfold editRecs at ih |-; rw [List.filterMap_cons]; cases hk : (recKey r == k) with
    | false => simp [chargeSum] at ih ⊢; omega
    | true =>
      cases he : f r with
      | none => simp [chargeSum] at ih |-; omega | some r' => simp [hf r r' he, chargeSum] at ih |-; omega
private theorem nsCharge_edit_eq (rs : List NsRec) (k : List UInt8 × List UInt8) (f : NsRec → NsRec)
    (hf : ∀ r, nsCharge (f r) = nsCharge r) :
    chargeSum nsCharge (editRecs rs k (fun r => some (f r))) = chargeSum nsCharge rs := by
  rw [editRecs_map]; induction rs with
  | nil => rfl | cons r rs ih => by_cases hk : recKey r = k <;> simp [hk, hf, chargeSum] at ih |- <;> rw [ih]
private theorem nsCharge_dec_le (rs : List NsRec) (t ns : List UInt8) :
    chargeSum nsCharge (decNsRec rs t ns) ≤ chargeSum nsCharge rs := by
  rw [editRecs_dec]; apply nsCharge_edit_le; intro r r' h; unfold decRecord at h; split at h; (. cases h)
  · cases h; rfl
private theorem nsCharge_inc_eq (rs : List NsRec) (t ns : List UInt8) :
    chargeSum nsCharge (incNsRec rs t ns).1 = chargeSum nsCharge rs +
      (match findNsRec rs t ns with | some _ => 0 | none => (nsPrefixBytes t ns).length + NS_OVERHEAD) := by
  rw [incRecords_eq]; cases findNsRec rs t ns with
  | none => exact Nat.add_comm ..
  | some r => simp only [Nat.add_zero]; exact nsCharge_edit_eq rs (t, ns) _ (fun _ => rfl)
private theorem nsCharge_purge_eq (s : CacheState) (t ns : List UInt8) :
    nsBytes (cachePurgeNs s t ns) = nsBytes s := by
  change chargeSum nsCharge (cachePurgeNs s t ns).nsRecs = chargeSum nsCharge s.nsRecs; rw [purgeRecords_eq]
  exact nsCharge_edit_eq s.nsRecs (t, ns) _ (fun _ => rfl)
/-- Structural invariant on S3-FIFO + TTL cache states. -/
structure CacheInv (cfg : CacheCfg) (s : CacheState) : Prop where
  entriesLe : s.entries.length ≤ cfg.maxEntries
  ghostsLe : s.qG.length ≤ cfg.ghostEntries
  ghostBytesLe : ghostBytes s ≤ ghostReserve cfg
  retainedLe : retainedBytes s ≤ cfg.maxBytes
  layout : CacheLayout s
  nsOK : NsInv s.entries s.nsRecs
/-- Operations on the logical cache core. -/
inductive CacheOp where
  | opGet (k : CacheKey) (nowNs : Int)
  | opPut (k : CacheKey) (val : List UInt8) (ttlMs : Nat) (nowNs : Int) (budget : Nat)
  | opPurgeNs (tenant ns : List UInt8)
  deriving DecidableEq
def applyOp (cfg : CacheCfg) (s : CacheState) : CacheOp → CacheState
  | .opGet k nowNs => (cacheGet s k nowNs).2
  | .opPut k val ttlMs nowNs budget => (cachePut cfg s k val ttlMs nowNs budget).2
  | .opPurgeNs tenant ns => cachePurgeNs s tenant ns
private theorem findEntry_key {es : List CacheEntry} {key : List UInt8} {e : CacheEntry}
    (h : findEntry es key = some e) : e.encKey = key := by simpa using List.find?_some h
private theorem findEntry_absent {es : List CacheEntry} {key : List UInt8}
    (h : findEntry es key = none) : key ∉ es.map CacheEntry.encKey := by
  intro hm
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
  exact List.find?_eq_none.mp h e he (beq_self_eq_true _)
private theorem erased_key_absent (es : List CacheEntry) (key : List UInt8) :
    key ∉ (eraseKey es key).map CacheEntry.encKey := by
  intro hm
  obtain ⟨e, he, hk⟩ := List.mem_map.mp hm
  exact (eraseKey_mem.mp he).2 hk
private def KeysSubset (a b : CacheState) : Prop :=
  (a.entries.map CacheEntry.encKey).Subset (b.entries.map CacheEntry.encKey)
private theorem erased_keys_subset (s : CacheState) (key : List UInt8) :
    KeysSubset { s with entries := eraseKey s.entries key } s := by
  intro k hk
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hk
  exact List.mem_map.mpr ⟨e, (eraseKey_mem.mp he).1, rfl⟩
private theorem erase_charge (s : CacheState) (e : CacheEntry) (hl : CacheLayout s)
    (he : e ∈ s.entries) :
    chargeSum entryNetCharge (eraseKey s.entries e.encKey) + entryNetCharge e =
      chargeSum entryNetCharge s.entries := by
  rw [chargeSum_perm entryNetCharge (entry_split hl.keysNodup he)]; exact Nat.add_comm ..
private theorem removeEntry_inv (hi : CacheInv cfg s) (he : e ∈ s.entries) :
    CacheInv cfg (removeEntry s e) := by
  have hL := eraseKey_layout hi.layout e.encKey
  have hl : CacheLayout (removeEntry s e) :=
    ⟨hL.keysNodup, hL.freqLe, hL.slotGenLt, hL.slotsNodup, fun x hx => by
      cases hq : x.q <;> simpa only [hq, cacheQueue, removeEntry] using hL.hasSlot x hx⟩
  have hlen := (entry_split hi.layout.keysNodup he).length_eq; have hns := nsCharge_dec_le s.nsRecs e.tenant e.ns
  refine ⟨?_, hi.ghostsLe, hi.ghostBytesLe, ?_, hl, nsInv_remove hi.nsOK
    (entry_split hi.layout.keysNodup he)⟩
  · change (eraseKey s.entries e.encKey).length ≤ cfg.maxEntries
    simp only [List.length_cons] at hlen; exact Nat.le_trans (by omega) hi.entriesLe
  · rw [retained_layout hl]
    have hret := retained_layout hi.layout; have hec := erase_charge s e hi.layout he
    change chargeSum entryNetCharge (eraseKey s.entries e.encKey) + allSlotBytes s + ghostBytes s +
      chargeSum nsCharge (decNsRec s.nsRecs e.tenant e.ns) ≤ cfg.maxBytes
    have hbound := hi.retainedLe; change chargeSum nsCharge (decNsRec s.nsRecs e.tenant e.ns) <= nsBytes s at hns; omega
private theorem popStale_inv (hi : CacheInv cfg s) (hq : cacheQueue s q = sl :: rest)
    (hdead : ∀ e ∈ s.entries, e.q = q → entrySlot e ≠ sl) :
    CacheInv cfg (setCacheQueue s q rest) := by
  have hl := pop_layout hi.layout hq hdead; have hslots := pop_slots_charge hq; have hret := hi.retainedLe
  rw [retained_layout hi.layout] at hret
  cases q <;> refine ⟨hi.entriesLe, hi.ghostsLe, hi.ghostBytesLe, ?_, hl, hi.nsOK⟩ <;>
    rw [retained_layout hl] <;> change chargeSum entryNetCharge s.entries + allSlotBytes _ +
      ghostBytes s + nsBytes s ≤ _ <;> omega
private theorem headAbsent_after_erase (s : CacheState) (e : CacheEntry) (q : QKind) :
    ∀ x ∈ eraseKey s.entries e.encKey, x.q = q → entrySlot x ≠ entrySlot e := by
  intro x hx _ h; exact (eraseKey_mem.mp hx).2 (congrArg Slot.encKey h)
private theorem evict_remove_spec (hi : CacheInv cfg s) (hq : cacheQueue s q = entrySlot e :: rest)
    (he : e ∈ s.entries) (makeGhost : Bool) :
    let out := setCacheQueue (removeEntry s e) q rest
    let final := { out with qG := if makeGhost then insertGhost cfg out.qG e.encKey else out.qG }
    CacheInv cfg final ∧ KeysSubset final s := by
  have hdel := removeEntry_inv hi he
  have hq' : cacheQueue (removeEntry s e) q = entrySlot e :: rest := by cases q <;> exact hq
  have hpop := popStale_inv hdel hq' (headAbsent_after_erase s e q)
  have hkeys : KeysSubset (setCacheQueue (removeEntry s e) q rest) s := by
    cases q <;> exact erased_keys_subset s e.encKey
  cases makeGhost with
  | false => exact ⟨hpop, hkeys⟩
  | true =>
    let out := setCacheQueue (removeEntry s e) q rest
    let final := { out with qG := insertGhost cfg out.qG e.encKey }
    change CacheInv cfg final ∧ KeysSubset final s
    have houtE : out.entries = eraseKey s.entries e.encKey := by cases q <;> rfl
    have houtG : out.qG = s.qG := by cases q <;> rfl
    have houtNS : out.nsRecs = decNsRec s.nsRecs e.tenant e.ns := by cases q <;> rfl
    have houtSlots : allSlotBytes out + slotStaleCharge (entrySlot e) = allSlotBytes s := by
      have h := pop_slots_charge hq
      cases q <;> exact h
    have hghost := insertGhost_charge cfg out.qG e.encKey hpop.ghostsLe hpop.ghostBytesLe
    have hc := erase_charge s e hi.layout he
    have hns := nsCharge_dec_le s.nsRecs e.tenant e.ns
    have hL := hpop.layout
    have hfL : CacheLayout final := ⟨hL.keysNodup, hL.freqLe, hL.slotGenLt, hL.slotsNodup,
      fun x hx => by cases hfq : x.q <;> simpa only [hfq, cacheQueue] using hL.hasSlot x hx⟩
    refine ⟨⟨hpop.entriesLe, hghost.1, hghost.2.1, ?_, hfL, hpop.nsOK⟩, hkeys⟩
    rw [retained_layout hfL]
    change chargeSum entryNetCharge out.entries + allSlotBytes out +
      chargeSum ghostCharge (insertGhost cfg out.qG e.encKey) + chargeSum nsCharge out.nsRecs ≤ cfg.maxBytes
    rw [houtE, houtNS, houtG]
    have hret := hi.retainedLe
    rw [retained_layout hi.layout] at hret
    have hg := hghost.2.2
    rw [houtG] at hg
    have hpays : ghostCharge ⟨e.encKey⟩ ≤ entryNetCharge e + slotStaleCharge (entrySlot e) := by
      simp [ghostCharge, entryNetCharge, slotStaleCharge, entrySlot, GHOST_OVERHEAD,
        ENTRY_OVERHEAD, SLOT_OVERHEAD]
      omega
    change chargeSum nsCharge (decNsRec s.nsRecs e.tenant e.ns) ≤ nsBytes s at hns
    change chargeSum ghostCharge (insertGhost cfg s.qG e.encKey) ≤ ghostBytes s + ghostCharge ⟨e.encKey⟩ at hg
    omega
private theorem evict_move_spec (hi : CacheInv cfg s) (he : e ∈ s.entries)
    (hq : cacheQueue s q = entrySlot e :: rest) (freq : Nat) (hf : freq ≤ 3) :
    let base := setCacheQueue { s with entries := eraseKey s.entries e.encKey } q rest
    let e' := { e with q := .main, freq := freq }
    let out := appendEntry base e' s.nextGen
    CacheInv cfg out ∧ KeysSubset out s := by
  let base := setCacheQueue { s with entries := eraseKey s.entries e.encKey } q rest
  let e' := { e with q := .main, freq := freq }
  let out := appendEntry base e' s.nextGen
  change CacheInv cfg out ∧ KeysSubset out s
  have hbE : base.entries = eraseKey s.entries e.encKey := by cases q <;> rfl
  have hbG : base.qG = s.qG := by cases q <;> rfl
  have hbNS : base.nsRecs = s.nsRecs := by cases q <;> rfl
  have hbNext : base.nextGen = s.nextGen := by cases q <;> rfl
  have hbLayout : CacheLayout base := by
    have hq' : cacheQueue { s with entries := eraseKey s.entries e.encKey } q = entrySlot e :: rest := by
      cases q <;> exact hq
    exact pop_layout (eraseKey_layout hi.layout e.encKey) hq' (headAbsent_after_erase s e q)
  have hhead : entrySlot e ∈ s.qS ++ s.qM := queue_mem_all (hq.symm ▸ List.mem_cons_self ..)
  have hgen : e.gen < s.nextGen := hi.layout.slotGenLt _ hhead
  have hnot : entrySlot e ∉ base.qS ++ base.qM := by
    have hn := hi.layout.slotsNodup
    cases q with
    | small =>
      change s.qS = _ at hq
      rw [hq, List.cons_append, List.nodup_cons] at hn
      exact hn.1
    | main =>
      change s.qM = _ at hq
      rw [hq, List.nodup_append] at hn
      intro hm
      rcases List.mem_append.mp hm with hm | hm
      · exact hn.2.2 _ hm _ (List.mem_cons_self ..) rfl
      · exact (List.nodup_cons.mp hn.2.1).1 hm
  have hl : CacheLayout out := appendEntry_layout hbLayout
    (by rw [hbE]; exact erased_key_absent s.entries e.encKey) hnot hf (by rw [hbNext]; exact Nat.le_refl _) hgen
  have hp := entry_split hi.layout.keysNodup he
  have houtE : out.entries = e' :: eraseKey s.entries e.encKey := by
    change e' :: base.entries = _
    rw [hbE]
  have houtG : out.qG = s.qG := hbG
  have houtNS : out.nsRecs = s.nsRecs := hbNS
  have hlen : out.entries.length = s.entries.length := by
    rw [houtE, hp.length_eq]; rfl
  refine ⟨⟨by rw [hlen]; exact hi.entriesLe, ?_, ?_, ?_, hl, ?_⟩, ?_⟩
  · rw [houtG]; exact hi.ghostsLe
  · change chargeSum ghostCharge out.qG ≤ _; rw [houtG]; exact hi.ghostBytesLe
  · have hs : allSlotBytes base + slotStaleCharge (entrySlot e) = allSlotBytes s := by
      have hh := pop_slots_charge hq
      cases q <;> exact hh
    have ha := append_slots_charge base e' s.nextGen
    have hc := erase_charge s e hi.layout he
    have hret := hi.retainedLe
    rw [retained_layout hi.layout] at hret
    rw [retained_layout hl, houtE, ha]
    change chargeSum entryNetCharge (e' :: eraseKey s.entries e.encKey) +
      (allSlotBytes base + slotStaleCharge (entrySlot e)) + chargeSum ghostCharge out.qG +
      chargeSum nsCharge out.nsRecs ≤ _
    rw [houtG, houtNS, hs]
    change entryNetCharge e + chargeSum entryNetCharge (eraseKey s.entries e.encKey) +
      allSlotBytes s + ghostBytes s + nsBytes s ≤ _
    omega
  · rw [houtE, houtNS]; exact nsInv_replace hi.nsOK hp rfl rfl rfl
  · intro k hk
    have hm : k ∈ e.encKey :: (eraseKey s.entries e.encKey).map CacheEntry.encKey := by
      simpa only [houtE, List.map_cons] using hk
    exact (hp.map CacheEntry.encKey).mem_iff.mpr hm
private theorem evictStep_spec (hi : CacheInv cfg s) (hstep : evictStep cfg s nowNs = some s') :
    CacheInv cfg s' ∧ KeysSubset s' s := by
  unfold evictStep at hstep; cases hch : chosenQueue cfg s with
  | none => simp [hch] at hstep
  | some q =>
    cases q with
    | small =>
      cases hq : s.qS with
      | nil => simp [hch, hq] at hstep
      | cons sl rest =>
        rw [hch, hq] at hstep; dsimp only at hstep; cases hf : findEntryBySlot s.entries .small sl with
        | none =>
          rw [hf] at hstep; injection hstep with heq; subst s'
          refine ⟨popStale_inv hi (q := .small) hq ?_, fun _ hm => hm⟩
          intro e he heq hs; have hh := (isLiveSlot_iff s .small sl).mpr (.intro e (.intro he (.intro heq hs)))
          simp [isLiveSlot, hf] at hh
        | some e =>
          have (.intro he (.intro _ hs)) := slot_of_find hf; subst sl; rw [hf] at hstep; dsimp only at hstep
          split at hstep; (. injection hstep with heq; subst s'; exact evict_remove_spec hi (q := .small) hq he false)
          · split at hstep
            . injection hstep with heq; subst s'; exact evict_move_spec hi he (q := .small) hq 0 (by decide)
            . injection hstep with heq; subst s'; exact evict_remove_spec hi (q := .small) hq he true
    | main =>
      cases hq : s.qM with
      | nil => simp [hch, hq] at hstep
      | cons sl rest =>
        rw [hch, hq] at hstep; dsimp only at hstep; cases hf : findEntryBySlot s.entries .main sl with
        | none =>
          rw [hf] at hstep; injection hstep with heq; subst s'
          refine ⟨popStale_inv hi (q := .main) hq ?_, fun _ hm => hm⟩
          intro e he heq hs; have hh := (isLiveSlot_iff s .main sl).mpr (.intro e (.intro he (.intro heq hs)))
          simp [isLiveSlot, hf] at hh
        | some e =>
          have (.intro he (.intro hqe hs)) := slot_of_find hf; subst sl; rw [hf] at hstep; dsimp only at hstep
          split at hstep; (. injection hstep with heq; subst s'; exact evict_remove_spec hi (q := .main) hq he false)
          · split at hstep
            · injection hstep with heq; subst s'
              have hh := evict_move_spec hi he (q := .main) hq (e.freq - 1)
                (Nat.le_trans (Nat.sub_le ..) (hi.layout.freqLe e he))
              simpa [appendEntry, setCacheQueue, entrySlot, eraseKey, hqe] using hh
            . injection hstep with heq; subst s'; exact evict_remove_spec hi (q := .main) hq he false
/-- Each successful internal eviction step keeps the state within its accounting and layout bounds. -/
theorem evictStep_preserves_inv (hi : CacheInv cfg s) (hstep : evictStep cfg s nowNs = some s') :
    CacheInv cfg s' := (evictStep_spec hi hstep).1
private theorem evictLoop_spec (cfg : CacheCfg) (t ns key val : List UInt8) (now : Int) :
    ∀ fuel s, CacheInv cfg s →
    let out := evictLoop cfg t ns key val now fuel s
    CacheInv cfg out.1 ∧ KeysSubset out.1 s ∧ out.2 = putFits cfg out.1 t ns key val
  | 0, _, hi => ⟨hi, fun _ h => h, rfl⟩
  | fuel + 1, s, hi => by
    unfold evictLoop
    by_cases hf : putFits cfg s t ns key val = true
    · rw [ite_eq_left hf]; exact ⟨hi, fun _ h => h, hf.symm⟩
    · rw [ite_eq_right hf]
      cases hs : evictStep cfg s now with
      | none =>
        have hfalse : putFits cfg s t ns key val = false := by
          cases hb : putFits cfg s t ns key val <;> simp_all
        exact ⟨hi, fun _ h => h, hfalse.symm⟩
      | some s' =>
        have ⟨hi', hsub⟩ := evictStep_spec hi hs
        have ⟨hi'', hsub', hok⟩ := evictLoop_spec cfg t ns key val now fuel s' hi'
        exact ⟨hi'', fun _ hk => hsub (hsub' hk), hok⟩
/-- Every intermediate state and final result of the bounded loop satisfies the invariant. -/
theorem evictLoop_preserves_inv (hi : CacheInv cfg s) :
    CacheInv cfg (evictLoop cfg t ns key val now fuel s).1 :=
  (evictLoop_spec cfg t ns key val now fuel s hi).1
private theorem cacheGet_inv (hi : CacheInv cfg s) : CacheInv cfg (cacheGet s k now).2 := by
  unfold cacheGet; split; (. exact hi)
  · dsimp only
    cases hf : findEntry s.entries (cacheKeyEncode k) with
    | none => exact hi
    | some e =>
      have he := List.mem_of_find?_eq_some hf; have hk := findEntry_key hf; dsimp only; split
      · exact removeEntry_inv hi he
      · rw [← hk]
        let e' := { e with freq := min (e.freq + 1) 3 }
        let out := { s with entries := e' :: eraseKey s.entries e.encKey }; change CacheInv cfg out
        have hp := entry_split hi.layout.keysNodup he
        have hl : CacheLayout out := replaceEntry_layout hi.layout he rfl rfl rfl (Nat.min_le_right ..)
        have hlen := hp.length_eq
        refine ⟨?_, hi.ghostsLe, hi.ghostBytesLe, ?_, hl, nsInv_replace hi.nsOK hp rfl rfl rfl⟩
        . change (e :: eraseKey s.entries e.encKey).length <= cfg.maxEntries; rw [<- hlen]; exact hi.entriesLe
        · rw [retained_layout hl]
          have hh := hi.retainedLe; rw [retained_layout hi.layout, chargeSum_perm entryNetCharge hp] at hh; exact hh
private theorem cachePurgeNs_inv (hi : CacheInv cfg s) : CacheInv cfg (cachePurgeNs s t ns) := by
  have hl : CacheLayout (cachePurgeNs s t ns) :=
    ⟨hi.layout.keysNodup, hi.layout.freqLe, hi.layout.slotGenLt, hi.layout.slotsNodup,
     fun x hx => by cases hq : x.q <;> simpa only [hq, cacheQueue, cachePurgeNs] using hi.layout.hasSlot x hx⟩
  refine ⟨hi.entriesLe, hi.ghostsLe, hi.ghostBytesLe, ?_, hl, nsInv_purge hi.nsOK⟩
  have hb := nsCharge_purge_eq s t ns; have hret := hi.retainedLe; rw [retained_layout hi.layout] at hret
  rw [retained_layout hl, hb]; exact hret
private theorem putInsert_inv (hi : CacheInv cfg s) (k : CacheKey) (val : List UInt8)
    (q : QKind) (freq : Nat) (exp : Int) (hf : freq ≤ 3)
    (habs : cacheKeyEncode k ∉ s.entries.map CacheEntry.encKey)
    (hfit : putFits cfg s k.tenant k.ns (cacheKeyEncode k) val = true) :
    let nsUp := incNsRec s.nsRecs k.tenant k.ns
    let e : CacheEntry := ⟨cacheKeyEncode k, k.tenant, k.ns, val, freq, exp, s.nextGen, q, nsUp.2⟩
    let out := appendEntry { s with qG := s.qG.filter (fun g => g.encKey != e.encKey), nsRecs := nsUp.1 } e
      (s.nextGen + 1)
    CacheInv cfg out := by
  dsimp only
  let nsUp := incNsRec s.nsRecs k.tenant k.ns
  let e : CacheEntry := ⟨cacheKeyEncode k, k.tenant, k.ns, val, freq, exp, s.nextGen, q, nsUp.2⟩
  let base := { s with qG := s.qG.filter (fun g => g.encKey != e.encKey), nsRecs := nsUp.1 }
  let out := appendEntry base e (s.nextGen + 1)
  change CacheInv cfg out
  have hslot : entrySlot e ∉ s.qS ++ s.qM := by
    intro hm
    exact Nat.lt_irrefl _ (hi.layout.slotGenLt _ hm)
  have hb : CacheLayout base := ⟨hi.layout.keysNodup, hi.layout.freqLe, hi.layout.slotGenLt, hi.layout.slotsNodup,
    fun x hx => by cases hq : x.q <;> simpa only [hq, cacheQueue] using hi.layout.hasSlot x hx⟩
  have hl : CacheLayout out := appendEntry_layout hb habs hslot hf (Nat.le_succ _) (Nat.lt_succ_self _)
  have hgsub : out.qG.Sublist s.qG := List.filter_sublist
  have hlG := hgsub.length_le
  have hbG : ghostBytes out ≤ ghostBytes s := chargeSum_sublist ghostCharge hgsub
  have hret := hi.retainedLe
  rw [retained_layout hi.layout] at hret
  have hns := nsCharge_inc_eq s.nsRecs k.tenant k.ns
  have hpay : chargeSum nsCharge (incNsRec s.nsRecs k.tenant k.ns).1 =
      nsBytes s + (match findNsRec s.nsRecs k.tenant k.ns with
        | some _ => 0 | none => (nsPrefixBytes k.tenant k.ns).length + NS_OVERHEAD) := hns
  have hcost : entryNetCharge e + slotStaleCharge (entrySlot e) = entryCharge e := by
    simp [entryNetCharge, slotStaleCharge, entryCharge, entrySlot, ENTRY_OVERHEAD, SLOT_OVERHEAD]
    omega
  unfold putFits at hfit
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hfit
  refine ⟨hfit.1, Nat.le_trans hlG hi.ghostsLe, Nat.le_trans hbG hi.ghostBytesLe, ?_, hl, ?_⟩
  · rw [retained_layout hl, append_slots_charge base]
    have hcap := hfit.2
    unfold neededPutCharge at hcap
    dsimp only at hcap
    rw [retained_layout hi.layout] at hcap
    change (entryNetCharge e + chargeSum entryNetCharge s.entries) +
      (allSlotBytes s + slotStaleCharge (entrySlot e)) + ghostBytes out +
      chargeSum nsCharge (incNsRec s.nsRecs k.tenant k.ns).1 ≤ _
    rw [hpay]
    change entryNetCharge e + slotStaleCharge (entrySlot e) =
      (cacheKeyEncode k).length + val.length + ENTRY_OVERHEAD at hcost
    omega
  · exact nsInv_insert hi.nsOK (e := e) rfl
/-- A rejected put returns its input state, so an invariant of that state survives each guard. -/
private theorem ite_snd_inv {a b : Prod CachePutRes CacheState} {c : Prop} [Decidable c] {P : CacheState -> Prop}
    (ha : P a.2) (hb : Not c -> P b.2) : P (if c then a else b).2 := by split; (. exact ha); (. rename_i h; exact hb h)
private theorem cachePut_inv (hi : CacheInv cfg s) :
    CacheInv cfg (cachePut cfg s k val ttlMs now budget).2 := by
  unfold cachePut; refine ite_snd_inv hi fun _ => ?_
  . dsimp only; refine ite_snd_inv hi fun _ => ?_
    . refine ite_snd_inv hi fun _ => ?_
      . refine ite_snd_inv hi fun _ => ?_
        · let enc := cacheKeyEncode k
          let prev : CacheState × Option (QKind × Nat) :=
            match findEntry s.entries enc with
            | some old =>
              if old.expiresNs ≤ now || old.nsEpoch < currentNsEpoch s.nsRecs old.tenant old.ns then
                (removeEntry s old, none)
              else
                (removeEntry s old, some (old.q, old.freq))
            | none => (s, none)
          have hprev : CacheInv cfg prev.1 ∧ enc ∉ prev.1.entries.map CacheEntry.encKey ∧
              ∀ q f, prev.2 = some (q, f) → f ≤ 3 := by
            dsimp [prev]
            cases hf : findEntry s.entries enc with
            | none => exact ⟨hi, findEntry_absent hf, fun _ _ h => by cases h⟩
            | some e =>
              have hm := List.mem_of_find?_eq_some hf
              have hd := removeEntry_inv hi hm
              have hk := findEntry_key hf
              have ha : enc ∉ (removeEntry s e).entries.map CacheEntry.encKey := by
                rw [← hk]; exact erased_key_absent s.entries e.encKey
              dsimp only
              split
              · exact ⟨hd, ha, fun _ _ h => by cases h⟩
              · refine ⟨hd, ha, ?_⟩
                intro q f h
                cases h
                exact hi.layout.freqLe e hm
          let ev := evictLoop cfg k.tenant k.ns enc val now budget prev.1
          have ⟨hE, hSub, hFit⟩ := evictLoop_spec cfg k.tenant k.ns enc val now budget prev.1 hprev.1
          let target : QKind × Nat :=
            match prev.2 with
            | some (pq, pf) => (pq, pf)
            | none => if ev.1.qG.any (fun g => g.encKey == enc) then (.main, 0) else (.small, 0)
          have hfreq : target.2 ≤ 3 := by
            unfold target; cases hp : prev.2 with
            | none => by_cases hg : ev.1.qG.any (fun g => g.encKey == enc) = true <;> simp [hg]
            | some p => rcases p with ⟨q, f⟩; exact hprev.2.2 q f hp
          change CacheInv cfg ((if !ev.2 then (CachePutRes.busy, ev.1) else _).2); cases hok : ev.2 with
          | false => exact hE
          | true =>
            exact putInsert_inv hE k val target.1 target.2 (now + (min ttlMs cfg.maxTtlMs : Nat) * 1000000)
              hfreq (fun hm => hprev.2.1 (hSub hm))
              (hFit.symm.trans hok)
/-- All external operations preserve cache accounting and layout, including a put that runs out of fuel.
    `CacheCfg` carries the configuration validation witnesses. -/
theorem applyOp_preserves_inv (hi : CacheInv cfg s) : CacheInv cfg (applyOp cfg s op) := by
  cases op with
  | opGet => exact cacheGet_inv hi | opPut => exact cachePut_inv hi | opPurgeNs => exact cachePurgeNs_inv hi
/-- Reachable states: empty state closed under every `CacheOp`, including rejected puts. -/
inductive Reachable (cfg : CacheCfg) : CacheState → Prop where
  | empty : Reachable cfg emptyState
  | step {s : CacheState} (op : CacheOp) (hr : Reachable cfg s) : Reachable cfg (applyOp cfg s op)
theorem emptyState_inv (cfg : CacheCfg) : CacheInv cfg emptyState :=
  { entriesLe := Nat.zero_le _
    ghostsLe := Nat.zero_le _
    ghostBytesLe := Nat.zero_le _
    retainedLe := Nat.zero_le _
    layout := ⟨List.nodup_nil, (fun _ h => by cases h), (fun _ h => by cases h),
      List.nodup_nil, fun _ h => by cases h⟩
    nsOK := nsInv_empty }
theorem reachable_inv {cfg : CacheCfg} {s : CacheState} (hr : Reachable cfg s) : CacheInv cfg s := by
  induction hr with
  | empty => exact emptyState_inv cfg | step _ _ ih => exact applyOp_preserves_inv ih
/-- Every resident entry owns a slot of an older generation, exclusively in its own queue. -/
theorem resident_slot_sound {cfg : CacheCfg} {s : CacheState} (hr : Reachable cfg s)
    (e : CacheEntry) (he : e ∈ s.entries) :
    e.gen < s.nextGen ∧
    (e.q = .small → Slot.mk e.encKey e.gen ∈ s.qS ∧ Slot.mk e.encKey e.gen ∉ s.qM) ∧
    (e.q = .main → Slot.mk e.encKey e.gen ∈ s.qM ∧ Slot.mk e.encKey e.gen ∉ s.qS) := by
  let h := (reachable_inv hr).layout; have hs := h.hasSlot e he
  have distinct := (List.nodup_append.mp h.slotsNodup).2.2
  refine ⟨h.slotGenLt _ (queue_mem_all hs), ?_, ?_⟩
  · intro hq
    rw [hq] at hs
    exact ⟨hs, fun hm => distinct _ hs _ hm rfl⟩
  · intro hq
    rw [hq] at hs
    exact ⟨hs, fun hm => distinct _ hm _ hs rfl⟩
/-- Each nonempty namespace has exactly one record with its exact live count and current epoch.
    Empty namespaces retain no record. -/
theorem namespace_records_exact {cfg : CacheCfg} {s : CacheState} (hr : Reachable cfg s)
    (tenant ns : List UInt8) :
    let es := s.entries.filter (fun e => e.tenant == tenant && e.ns == ns)
    let rs := s.nsRecs.filter (fun r => r.tenant == tenant && r.ns == ns)
    (es = [] ∧ rs = []) ∨ ∃ r, rs = [r] ∧ 0 < r.count ∧ r.count = es.length ∧
      ∀ e ∈ es, e.nsEpoch ≤ r.epoch := by
  let es := entriesAt s.entries (tenant, ns)
  let rs := recsAt s.nsRecs (tenant, ns)
  change (es = [] ∧ rs = []) ∨ ∃ r, rs = [r] ∧ 0 < r.count ∧ r.count = es.length ∧ _
  have h : NsAt es rs := (reachable_inv hr).nsOK (tenant, ns)
  cases hrs : rs with
  | nil => rw [hrs] at h; exact Or.inl ⟨h, rfl⟩
  | cons r rest =>
    rw [hrs] at h
    cases rest with
    | nil =>
      obtain ⟨hp, hc, he⟩ := h
      exact Or.inr ⟨r, rfl, hc.symm ▸ hp, hc, he⟩
    | cons _ _ => exact False.elim h
/-- Headline byte/count invariants over reachable states. -/
theorem retained_bounded {cfg : CacheCfg} {s : CacheState} (hr : Reachable cfg s) :
    retainedBytes s ≤ cfg.maxBytes :=
  (reachable_inv hr).retainedLe
theorem entries_bounded {cfg : CacheCfg} {s : CacheState} (hr : Reachable cfg s) :
    s.entries.length ≤ cfg.maxEntries :=
  (reachable_inv hr).entriesLe
theorem ghosts_bounded {cfg : CacheCfg} {s : CacheState} (hr : Reachable cfg s) :
    s.qG.length ≤ cfg.ghostEntries ∧ ghostBytes s ≤ ghostReserve cfg :=
  ⟨(reachable_inv hr).ghostsLe, (reachable_inv hr).ghostBytesLe⟩
theorem ns_records_charged {cfg : CacheCfg} {s : CacheState} (hr : Reachable cfg s) :
    nsBytes s ≤ retainedBytes s ∧ retainedBytes s ≤ cfg.maxBytes :=
  ⟨by unfold retainedBytes; omega, retained_bounded hr⟩
/-- Round 2 small-shard ghost counterexample: when `ghostEntries == 0` or `ghostCharge > ghostReserve`,
    `insertGhost` skips insertion and leaves `qG` unchanged. -/
theorem ghost_skipped_when_unfit (cfg : CacheCfg) (qG : List Ghost) (encKey : List UInt8)
    (hunfit : cfg.ghostEntries = 0 ∨ ghostCharge ⟨encKey⟩ > ghostReserve cfg) :
    insertGhost cfg qG encKey = qG := by
  unfold insertGhost
  have hcond : ((cfg.ghostEntries == 0) || decide (ghostCharge ⟨encKey⟩ > ghostReserve cfg)) = true := by
    rcases hunfit with h0 | hgt; (. rw [h0]; rfl)
    · have : decide (ghostCharge ⟨encKey⟩ > ghostReserve cfg) = true := decide_eq_true hgt
      rw [this, Bool.or_true]
  simp [hcond]
theorem oversize_rejected (cfg : CacheCfg) (s : CacheState) (k : CacheKey) (val : List UInt8)
    (ttlMs : Nat) (nowNs : Int) (budget : Nat)
    (hnow : 0 ≤ nowNs ∧ nowNs < MAX_NOW_NS)
    (hkey : (cacheKeyEncode k).length ≤ cfg.maxKeyBytes ∧ (nsPrefixBytes k.tenant k.ns).length ≤ cfg.maxKeyBytes)
    (hover : val.length > cfg.maxValueBytes) :
    cachePut cfg s k val ttlMs nowNs budget = (.tooLarge, s) := by
  have hc1 : (decide (nowNs < 0) || decide (nowNs ≥ MAX_NOW_NS)) = false := by
    have a : decide (nowNs < 0) = false := decide_eq_false (by omega)
    (have b : decide (nowNs >= MAX_NOW_NS) = false := decide_eq_false (by omega)); rw [a, b]; rfl
  have hc2 : (decide ((cacheKeyEncode k).length > cfg.maxKeyBytes) ||
              decide ((nsPrefixBytes k.tenant k.ns).length > cfg.maxKeyBytes)) = false := by
    have a : decide ((cacheKeyEncode k).length > cfg.maxKeyBytes) = false := decide_eq_false (by omega)
    have b : decide ((nsPrefixBytes k.tenant k.ns).length > cfg.maxKeyBytes) = false := decide_eq_false (by omega)
    rw [a, b]; rfl
  unfold cachePut; simp [hc1, hc2, hover]
theorem bad_ttl_rejected (cfg : CacheCfg) (s : CacheState) (k : CacheKey) (val : List UInt8)
    (nowNs : Int) (budget : Nat)
    (hnow : 0 ≤ nowNs ∧ nowNs < MAX_NOW_NS)
    (hkey : (cacheKeyEncode k).length ≤ cfg.maxKeyBytes ∧ (nsPrefixBytes k.tenant k.ns).length ≤ cfg.maxKeyBytes)
    (hval : val.length ≤ cfg.maxValueBytes) :
    cachePut cfg s k val 0 nowNs budget = (.badTtl, s) := by
  have hc1 : (decide (nowNs < 0) || decide (nowNs ≥ MAX_NOW_NS)) = false := by
    have a : decide (nowNs < 0) = false := decide_eq_false (by omega)
    (have b : decide (nowNs >= MAX_NOW_NS) = false := decide_eq_false (by omega)); rw [a, b]; rfl
  have hc2 : (decide ((cacheKeyEncode k).length > cfg.maxKeyBytes) ||
              decide ((nsPrefixBytes k.tenant k.ns).length > cfg.maxKeyBytes)) = false := by
    have a : decide ((cacheKeyEncode k).length > cfg.maxKeyBytes) = false := decide_eq_false (by omega)
    have b : decide ((nsPrefixBytes k.tenant k.ns).length > cfg.maxKeyBytes) = false := decide_eq_false (by omega)
    rw [a, b]; rfl
  (have hc3 : Not (val.length > cfg.maxValueBytes) := by omega); unfold cachePut; simp [hc1, hc2, hc3]
theorem invalid_clock_noop (cfg : CacheCfg) (s : CacheState) (k : CacheKey) (val : List UInt8)
    (ttlMs : Nat) (nowNs : Int) (budget : Nat)
    (hbad : nowNs < 0 ∨ nowNs ≥ MAX_NOW_NS) :
    cacheGet s k nowNs = (.badClock, s) ∧
    cachePut cfg s k val ttlMs nowNs budget = (.badClock, s) := by
  have hc : (decide (nowNs < 0) || decide (nowNs ≥ MAX_NOW_NS)) = true := by
    rcases hbad with h1 | h2; (. rw [decide_eq_true h1]; rfl); (. rw [decide_eq_true h2, Bool.or_true])
  exact ⟨by unfold cacheGet; simp [hc], by unfold cachePut; simp [hc]⟩
/-- Reachability invariant (§4.1): if `qS = []` and `qM = []` on a reachable state, there are no live
    entries, no stale slots, and no namespace records, so any validated put already fits. -/
theorem no_slot_implies_fits (cfg : CacheCfg) (s : CacheState) (hr : Reachable cfg s)
    (hS : s.qS = []) (hM : s.qM = [])
    (tenant ns encKey val : List UInt8)
    (henc : encKey.length ≤ cfg.maxKeyBytes)
    (htns : (nsPrefixBytes tenant ns).length ≤ cfg.maxKeyBytes)
    (hval : val.length ≤ cfg.maxValueBytes) :
    putFits cfg s tenant ns encKey val = true := by
  have hinv := reachable_inv hr
  have hentEmpty : s.entries = [] := by
    cases he : s.entries with
    | nil => rfl
    | cons e _ =>
      have hmem : e ∈ s.entries := by rw [he]; exact List.mem_cons_self ..
      have hs := hinv.layout.hasSlot e hmem; cases hq : e.q with
      | small => rw [hq] at hs; change entrySlot e ∈ s.qS at hs; rw [hS] at hs; cases hs
      | main => rw [hq] at hs; change entrySlot e ∈ s.qM at hs; rw [hM] at hs; cases hs
  have hnsEmpty := nsInv_records_empty hinv.nsOK hentEmpty
  have hlive0 : liveBytes s = 0 := by unfold liveBytes; rw [hentEmpty]; rfl
  have hstale0 : staleBytes s = 0 := by unfold staleBytes staleBytesIn; rw [hS, hM]; rfl
  have hns0 : nsBytes s = 0 := by unfold nsBytes; rw [hnsEmpty]; rfl
  have hret : retainedBytes s = ghostBytes s := by unfold retainedBytes; omega
  have hgb : ghostBytes s ≤ cfg.maxBytes / 8 := hinv.ghostBytesLe
  have hneed : neededPutCharge s tenant ns encKey val ≤
      2 * cfg.maxKeyBytes + cfg.maxValueBytes + ENTRY_OVERHEAD + NS_OVERHEAD := by
    unfold neededPutCharge
    cases findNsRec s.nsRecs tenant ns with
    | some _ => simp only [ENTRY_OVERHEAD, NS_OVERHEAD]; omega
    | none => simp only [ENTRY_OVERHEAD, NS_OVERHEAD]; omega
  have hfit := cfg.hFit; have hme := cfg.hMaxEntries; unfold putFits
  have h1 : s.entries.length + 1 ≤ cfg.maxEntries := by rw [hentEmpty]; simp; omega
  (have h2 : retainedBytes s + neededPutCharge s tenant ns encKey val <= cfg.maxBytes := by omega); simp [h1, h2]
theorem fallback_when_preferred_empty (cfg : CacheCfg) (s : CacheState) :
    (preferredQueue cfg s = .small → s.qS = [] → s.qM ≠ [] → chosenQueue cfg s = some .main) ∧
    (preferredQueue cfg s = .main → s.qM = [] → s.qS ≠ [] → chosenQueue cfg s = some .small) := by
  constructor
  · intro hp hS hM
    unfold chosenQueue; rw [hp, hS]; cases hm : s.qM with
    | nil => exact absurd hm hM | cons _ _ => rfl
  · intro hp hM hS
    unfold chosenQueue; rw [hp, hM]; cases hs : s.qS with
    | nil => exact absurd hs hS | cons _ _ => rfl
/-! ### Decreasing potential `Phi` and eviction termination (§4.1) -/
private theorem findEntryBySlot_of_mem {entries : List CacheEntry} {qk : QKind} {e : CacheEntry}
    (hnodup : (entries.map CacheEntry.encKey).Nodup)
    (he : e ∈ entries) (hq : e.q = qk) :
    findEntryBySlot entries qk ⟨e.encKey, e.gen⟩ = some e := by
  induction entries with
  | nil => cases he
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup; unfold findEntryBySlot List.find?
    simp only [List.mem_cons] at he; rcases he with rfl | htail; (. simp [hq])
    · have hne : x.encKey ≠ e.encKey := by
        intro heq
        exact hnodup.1 (heq ▸ List.mem_map.mpr ⟨e, htail, rfl⟩)
      have hbeq : (x.encKey == e.encKey) = false := beq_false_of_ne hne; simp only [hbeq, Bool.false_and]
      exact ih hnodup.2 htail
private theorem findEntryBySlot_none_of_filter {entries : List CacheEntry} {qk : QKind}
    {sl : Slot} {k : List UInt8}
    (hne : sl.encKey ≠ k) :
    findEntryBySlot (entries.filter (fun x => x.encKey != k)) qk sl =
    findEntryBySlot entries qk sl := by
  induction entries with
  | nil => rfl
  | cons x xs ih =>
    unfold findEntryBySlot; rw [List.filter_cons]; cases hxk : (x.encKey != k) with
    | true =>
      simp only [reduceIte, List.find?]; cases (x.encKey == sl.encKey && x.gen == sl.gen && x.q == qk) with
      | true => rfl | false => exact ih
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.find?]
      have hxeq : x.encKey = k := by simp only [bne_eq_false_iff_eq] at hxk; exact hxk
      have hxs : (x.encKey == sl.encKey) = false := beq_false_of_ne (hxeq ▸ hne.symm)
      simp only [hxs, Bool.false_and]; exact ih
private theorem phiQueue_filter_other {entries : List CacheEntry} {qk : QKind}
    {k : List UInt8} {qs : List Slot}
    (hne : ∀ sl ∈ qs, sl.encKey ≠ k) :
    phiQueue (entries.filter (fun x => x.encKey != k)) qk qs = phiQueue entries qk qs := by
  unfold phiQueue; congr 1; apply List.map_congr_left; intro sl hsl; unfold slotWeight
  rw [findEntryBySlot_none_of_filter (hne sl hsl)]
private theorem phiQueue_cons_other {entries : List CacheEntry} {qk : QKind}
    {e' : CacheEntry} {qs : List Slot}
    (hne : ∀ sl ∈ qs, sl.encKey ≠ e'.encKey) :
    phiQueue (e' :: entries) qk qs = phiQueue entries qk qs := by
  unfold phiQueue; congr 1; apply List.map_congr_left; intro sl hsl; unfold slotWeight findEntryBySlot
  have hnb : (e'.encKey == sl.encKey) = false := beq_false_of_ne (hne sl hsl).symm; simp [List.find?, hnb]
private theorem findEntryBySlot_filter_eq_le (entries : List CacheEntry) (qk : QKind) (k : List UInt8) (sl : Slot) :
    slotWeight (entries.filter (fun x => x.encKey != k)) qk sl ≤ slotWeight entries qk sl := by
  by_cases hkeq : sl.encKey = k
  · have hnone : findEntryBySlot (entries.filter (fun x => x.encKey != k)) qk sl = none := by
      unfold findEntryBySlot; cases hf : (entries.filter (fun x => x.encKey != k)).find? _ with
      | none => rfl
      | some e =>
        have hmem := List.mem_of_find?_eq_some hf; have hpred := List.find?_some hf
        have hfilt := (List.mem_filter.mp hmem).2; simp only [Bool.and_eq_true, beq_iff_eq] at hpred
        simp only [bne_iff_ne] at hfilt; exact absurd (hpred.1.1.trans hkeq) hfilt
    unfold slotWeight; rw [hnone]; cases findEntryBySlot entries qk sl with
    | none => exact Nat.le_refl 1
    | some e =>
      dsimp only; cases qk with
      | small => dsimp only; split <;> omega | main => dsimp only; omega
  . unfold slotWeight; rw [findEntryBySlot_none_of_filter hkeq]; exact Nat.le_refl _
private theorem phiQueue_remove_le (entries : List CacheEntry) (qk : QKind) (k : List UInt8) (qs : List Slot) :
    phiQueue (entries.filter (fun x => x.encKey != k)) qk qs ≤ phiQueue entries qk qs := by
  induction qs with
  | nil => exact Nat.le_refl 0
  | cons sl rest ih =>
    unfold phiQueue at ih |-; simp only [List.map_cons, List.sum_cons]
    have h1 := findEntryBySlot_filter_eq_le entries qk k sl; omega
private theorem slotWeight_pos (entries : List CacheEntry) (qk : QKind) (sl : Slot) :
    1 ≤ slotWeight entries qk sl := by
  unfold slotWeight; cases findEntryBySlot entries qk sl with
  | none => exact Nat.le_refl 1
  | some e =>
    dsimp only; cases qk with
    | small => dsimp only; split <;> omega | main => dsimp only; omega
private theorem phiQueue_append_singleton (entries : List CacheEntry) (qk : QKind) (qs : List Slot) (sl : Slot) :
    phiQueue entries qk (qs ++ [sl]) = phiQueue entries qk qs + slotWeight entries qk sl := by
  unfold phiQueue; simp [List.map_append, List.sum_append]
private theorem slotWeight_update_other {entries : List CacheEntry} {qk : QKind}
    {e' : CacheEntry} {sl : Slot}
    (hne : sl ≠ ⟨e'.encKey, e'.gen⟩) :
    slotWeight (e' :: entries.filter (fun x => x.encKey != e'.encKey)) qk sl ≤
    slotWeight entries qk sl := by
  by_cases hkey : sl.encKey = e'.encKey
  · have hgen : e'.gen ≠ sl.gen := by
      intro hg; apply hne; cases sl; simp only at hkey hg; subst hkey; subst hg; rfl
    have hnone : findEntryBySlot (e' :: entries.filter (fun x => x.encKey != e'.encKey)) qk sl = none := by
      unfold findEntryBySlot; simp only [List.find?]; have hgb : (e'.gen == sl.gen) = false := beq_false_of_ne hgen
      simp only [hgb, Bool.and_false, Bool.false_and]
      cases hf : (entries.filter (fun x => x.encKey != e'.encKey)).find? _ with
      | none => rfl
      | some e =>
        have hmem := List.mem_of_find?_eq_some hf; have hpred := List.find?_some hf
        have hfilt := (List.mem_filter.mp hmem).2; simp only [Bool.and_eq_true, beq_iff_eq] at hpred
        simp only [bne_iff_ne] at hfilt; exact absurd (hpred.1.1.trans hkey) hfilt
    unfold slotWeight; rw [hnone]; exact slotWeight_pos entries qk sl
  · unfold slotWeight
    have hnb : (e'.encKey == sl.encKey) = false := beq_false_of_ne (fun h => hkey h.symm)
    have hfe : findEntryBySlot (e' :: entries.filter (fun x => x.encKey != e'.encKey)) qk sl =
        findEntryBySlot entries qk sl := by
      unfold findEntryBySlot
      simp only [List.find?, hnb, Bool.false_and]
      exact findEntryBySlot_none_of_filter hkey
    rw [hfe]; exact Nat.le_refl _
private theorem phiQueue_update_le {entries : List CacheEntry} {qk : QKind}
    {e' : CacheEntry} {qs : List Slot}
    (hnotin : ⟨e'.encKey, e'.gen⟩ ∉ qs) :
    phiQueue (e' :: entries.filter (fun x => x.encKey != e'.encKey)) qk qs ≤
    phiQueue entries qk qs := by
  induction qs with
  | nil => exact Nat.le_refl 0
  | cons sl rest ih =>
    have hne : sl ≠ ⟨e'.encKey, e'.gen⟩ := fun h => hnotin (h ▸ List.mem_cons_self ..)
    have hrest : ⟨e'.encKey, e'.gen⟩ ∉ rest := fun h => hnotin (List.mem_cons_of_mem _ h)
    unfold phiQueue at ih |-; simp only [List.map_cons, List.sum_cons]
    have h1 := slotWeight_update_other (entries := entries) (qk := qk) hne; have h2 := ih hrest; omega
/-- Every S3-FIFO eviction step on a well-formed queue strictly lowers `Phi` by at least 1 (§4.1). -/
theorem step_decreases_potential (cfg : CacheCfg) (s s' : CacheState) (nowNs : Int)
    (hNoDup : (s.qS ++ s.qM).Nodup) (hstep : evictStep cfg s nowNs = some s') :
    Phi s' + 1 ≤ Phi s := by
  unfold evictStep at hstep; cases hch : chosenQueue cfg s with
  | none => rw [hch] at hstep; cases hstep
  | some qk =>
    rw [hch] at hstep; cases qk with
    | small =>
      cases hqS : s.qS with
      | nil => rw [hqS] at hstep; cases hstep
      | cons sl restS =>
        rw [hqS] at hstep; dsimp only at hstep; have hnodup := hNoDup; rw [hqS] at hnodup
        simp only [List.cons_append, List.nodup_cons, List.mem_append] at hnodup
        have hslNotRestS : sl ∉ restS := fun hm => hnodup.1 (Or.inl hm)
        have hslNotM : sl ∉ s.qM := fun hm => hnodup.1 (Or.inr hm)
        cases hf : findEntryBySlot s.entries .small sl with
        | none =>
          rw [hf] at hstep; injection hstep with hEq; subst hEq; unfold Phi phiQueue; rw [hqS]
          simp only [List.map_cons, List.sum_cons]; have hpos := slotWeight_pos s.entries .small sl; omega
        | some e =>
          rw [hf] at hstep; dsimp only at hstep; have hpred := List.find?_some hf
          simp only [Bool.and_eq_true, beq_iff_eq] at hpred
          have hslEq : sl = ⟨e.encKey, e.gen⟩ := by cases sl; simp only at hpred; rw [hpred.1.1, hpred.1.2]
          by_cases hexp : (decide (e.expiresNs ≤ nowNs) || decide (e.nsEpoch < currentNsEpoch s.nsRecs e.tenant e.ns)) = true
          · rw [hexp] at hstep; simp only [↓reduceIte, Option.some.injEq] at hstep; subst hstep
            unfold Phi removeEntry; dsimp only
            have hS : phiQueue (s.entries.filter (fun x => x.encKey != e.encKey)) .small restS ≤
                phiQueue s.entries .small restS := phiQueue_remove_le _ _ _ _
            have hM : phiQueue (s.entries.filter (fun x => x.encKey != e.encKey)) .main s.qM ≤
                phiQueue s.entries .main s.qM := phiQueue_remove_le _ _ _ _
            have hhead : phiQueue s.entries .small s.qS = slotWeight s.entries .small sl + phiQueue s.entries .small restS := by
              unfold phiQueue; rw [hqS]; rfl
            have hpos := slotWeight_pos s.entries .small sl; omega
          · simp only [hexp, Bool.false_eq_true, ↓reduceIte] at hstep
            by_cases hfr : 1 ≤ e.freq
            · simp only [hfr, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
              have hneS : ⟨e.encKey, e.gen⟩ ∉ restS := by rw [← hslEq]; exact hslNotRestS
              have hneM : ⟨e.encKey, e.gen⟩ ∉ s.qM := by rw [← hslEq]; exact hslNotM
              have hS : phiQueue ({ e with q := .main, freq := 0 } :: s.entries.filter (fun x => x.encKey != e.encKey)) .small restS ≤
                  phiQueue s.entries .small restS :=
                phiQueue_update_le (e' := { e with q := .main, freq := 0 }) hneS
              have hM : phiQueue ({ e with q := .main, freq := 0 } :: s.entries.filter (fun x => x.encKey != e.encKey)) .main s.qM ≤
                  phiQueue s.entries .main s.qM :=
                phiQueue_update_le (e' := { e with q := .main, freq := 0 }) hneM
              have hOldW : slotWeight s.entries .small sl = 2 := by unfold slotWeight; rw [hf]; simp [hfr]
              have hNewW : slotWeight ({ e with q := .main, freq := 0 } :: s.entries.filter (fun x => x.encKey != e.encKey)) .main sl = 1 := by
                unfold slotWeight findEntryBySlot; rw [hslEq]; simp [List.find?]
              have hhead : phiQueue s.entries .small s.qS = 2 + phiQueue s.entries .small restS := by
                unfold phiQueue; rw [hqS]; simp [List.map_cons, List.sum_cons, hOldW]
              unfold Phi; dsimp only; rw [phiQueue_append_singleton, hNewW]; omega
            · simp only [hfr, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
              unfold Phi removeEntry; dsimp only; have hS := phiQueue_remove_le s.entries .small e.encKey restS
              have hM := phiQueue_remove_le s.entries .main e.encKey s.qM
              have hhead : phiQueue s.entries .small s.qS = slotWeight s.entries .small sl + phiQueue s.entries .small restS := by
                unfold phiQueue; rw [hqS]; rfl
              have hpos := slotWeight_pos s.entries .small sl; omega
    | main =>
      cases hqM : s.qM with
      | nil => rw [hqM] at hstep; cases hstep
      | cons sl restM =>
        rw [hqM] at hstep; dsimp only at hstep; have hnodup := hNoDup; rw [hqM] at hnodup
        have hslNotS : sl ∉ s.qS := by
          intro hm; have hdup := List.nodup_append.mp hnodup; exact hdup.2.2 sl hm sl (List.mem_cons_self ..) rfl
        have hslNotRestM : sl ∉ restM := by
          have hdup := (List.nodup_append.mp hnodup).2.1; exact (List.nodup_cons.mp hdup).1
        cases hf : findEntryBySlot s.entries .main sl with
        | none =>
          rw [hf] at hstep; injection hstep with hEq; subst hEq; unfold Phi phiQueue; rw [hqM]
          simp only [List.map_cons, List.sum_cons]; have hpos := slotWeight_pos s.entries .main sl; omega
        | some e =>
          rw [hf] at hstep; dsimp only at hstep; have hpred := List.find?_some hf
          simp only [Bool.and_eq_true, beq_iff_eq] at hpred
          have hslEq : sl = ⟨e.encKey, e.gen⟩ := by cases sl; simp only at hpred; rw [hpred.1.1, hpred.1.2]
          by_cases hexp : (decide (e.expiresNs ≤ nowNs) || decide (e.nsEpoch < currentNsEpoch s.nsRecs e.tenant e.ns)) = true
          · rw [hexp] at hstep; simp only [↓reduceIte, Option.some.injEq] at hstep; subst hstep
            unfold Phi removeEntry; dsimp only; have hS := phiQueue_remove_le s.entries .small e.encKey s.qS
            have hM := phiQueue_remove_le s.entries .main e.encKey restM
            have hhead : phiQueue s.entries .main s.qM = slotWeight s.entries .main sl + phiQueue s.entries .main restM := by
              unfold phiQueue; rw [hqM]; rfl
            have hpos := slotWeight_pos s.entries .main sl; omega
          · simp only [hexp, Bool.false_eq_true, ↓reduceIte] at hstep
            by_cases hfr : 1 ≤ e.freq
            · simp only [hfr, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
              have hneS : ⟨e.encKey, e.gen⟩ ∉ s.qS := by rw [← hslEq]; exact hslNotS
              have hneM : ⟨e.encKey, e.gen⟩ ∉ restM := by rw [← hslEq]; exact hslNotRestM
              have hS : phiQueue ({ e with freq := e.freq - 1 } :: s.entries.filter (fun x => x.encKey != e.encKey)) .small s.qS ≤
                  phiQueue s.entries .small s.qS :=
                phiQueue_update_le (e' := { e with freq := e.freq - 1 }) hneS
              have hM : phiQueue ({ e with freq := e.freq - 1 } :: s.entries.filter (fun x => x.encKey != e.encKey)) .main restM ≤
                  phiQueue s.entries .main restM :=
                phiQueue_update_le (e' := { e with freq := e.freq - 1 }) hneM
              have hOldW : slotWeight s.entries .main sl = e.freq + 1 := by unfold slotWeight; rw [hf]
              have hNewW : slotWeight ({ e with freq := e.freq - 1 } :: s.entries.filter (fun x => x.encKey != e.encKey)) .main sl = e.freq := by
                unfold slotWeight findEntryBySlot; rw [hslEq]
                simp only [List.find?, beq_self_eq_true, Bool.and_self, hpred.2]; omega
              have hhead : phiQueue s.entries .main s.qM = (e.freq + 1) + phiQueue s.entries .main restM := by
                unfold phiQueue; rw [hqM]; simp [List.map_cons, List.sum_cons, hOldW]
              unfold Phi; dsimp only; rw [phiQueue_append_singleton, hNewW]; omega
            · simp only [hfr, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
              unfold Phi removeEntry; dsimp only; have hS := phiQueue_remove_le s.entries .small e.encKey s.qS
              have hM := phiQueue_remove_le s.entries .main e.encKey restM
              have hhead : phiQueue s.entries .main s.qM = slotWeight s.entries .main sl + phiQueue s.entries .main restM := by
                unfold phiQueue; rw [hqM]; rfl
              have hpos := slotWeight_pos s.entries .main sl; omega
/-- With fuel `Phi s`, `evictLoop` terminates in a state where either `putFits` holds
    or no further eviction step exists (and on reachable states with `no_slot_implies_fits`,
    the latter already implies `putFits`). -/
theorem evict_terminates (cfg : CacheCfg) (tenant ns encKey val : List UInt8) (nowNs : Int) :
    ∀ (fuel : Nat) (s : CacheState),
      Phi s ≤ fuel →
      CacheInv cfg s →
      let (sOut, ok) := evictLoop cfg tenant ns encKey val nowNs fuel s
      ok = true ∨ evictStep cfg sOut nowNs = none
  | 0, s, hphi, hi => by
    unfold evictLoop
    cases hf : putFits cfg s tenant ns encKey val with
    | true => exact Or.inl rfl
    | false =>
      right
      cases hst : evictStep cfg s nowNs with
      | none => rfl
      | some s' =>
        have hlt := step_decreases_potential cfg s s' nowNs hi.layout.slotsNodup hst
        omega
  | fuel + 1, s, hphi, hi => by
    unfold evictLoop
    cases hf : putFits cfg s tenant ns encKey val with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hst : evictStep cfg s nowNs with
      | none => exact Or.inr hst
      | some s' =>
        have hlt := step_decreases_potential cfg s s' nowNs hi.layout.slotsNodup hst
        exact evict_terminates cfg tenant ns encKey val nowNs fuel s' (by omega)
          (evictStep_preserves_inv hi hst)
/-- A replace deletes the old entry (non-increasing `Phi`) and re-inserts one slot with `freq ≤ 3`
    (raising `Phi` by at most `4 ≤ 5`). -/
theorem replace_raises_potential_le_5 (s : CacheState) (old newE : CacheEntry) (sl : Slot)
    (hfreq : newE.freq ≤ 3) (hgenFresh : ∀ x ∈ s.qS ++ s.qM, x.gen < newE.gen)
    (hsl : sl = ⟨newE.encKey, newE.gen⟩) :
    let sDel := removeEntry s old
    let qS' := match newE.q with | .small => sDel.qS ++ [sl] | .main => sDel.qS
    let qM' := match newE.q with | .small => sDel.qM | .main => sDel.qM ++ [sl]
    let sIns : CacheState := { sDel with entries := newE :: sDel.entries, qS := qS', qM := qM' }
    Phi sIns ≤ Phi s + 5 := by
  dsimp only
  have hDelS := phiQueue_remove_le s.entries .small old.encKey s.qS
  have hDelM := phiQueue_remove_le s.entries .main old.encKey s.qM
  have hNotS : ∀ x ∈ s.qS, x.gen ≠ newE.gen := fun x hx => Nat.ne_of_lt (hgenFresh x (List.mem_append_left _ hx))
  have hNotM : ∀ x ∈ s.qM, x.gen ≠ newE.gen := fun x hx => Nat.ne_of_lt (hgenFresh x (List.mem_append_right _ hx))
  have hConsEq : ∀ (entries : List CacheEntry) (qk : QKind) (qs : List Slot),
      (∀ x ∈ qs, x.gen ≠ newE.gen) →
      phiQueue (newE :: entries) qk qs = phiQueue entries qk qs := by
    intro entries qk qs hng
    unfold phiQueue
    congr 1
    apply List.map_congr_left
    intro x hx
    unfold slotWeight findEntryBySlot
    have hnb : (newE.gen == x.gen) = false := beq_false_of_ne (hng x hx).symm
    simp [List.find?, hnb]
  unfold Phi
  cases hq : newE.q with
  | small =>
    simp only [removeEntry]
    rw [phiQueue_append_singleton, hConsEq _ .small s.qS hNotS, hConsEq _ .main s.qM hNotM]
    have hw : slotWeight (newE :: s.entries.filter (fun x => x.encKey != old.encKey)) .small sl ≤ 2 := by
      unfold slotWeight findEntryBySlot; rw [hsl]; simp [List.find?, hq]; split <;> omega
    omega
  | main =>
    simp only [removeEntry]
    rw [phiQueue_append_singleton, hConsEq _ .small s.qS hNotS, hConsEq _ .main s.qM hNotM]
    have hw : slotWeight (newE :: s.entries.filter (fun x => x.encKey != old.encKey)) .main sl ≤ 4 := by
      unfold slotWeight findEntryBySlot; rw [hsl]; simp [List.find?, hq]; omega
    omega
/-- A busy put preserves the whole invariant from a reachable input, even after partial eviction. -/
theorem busy_preserves_invariants (cfg : CacheCfg) (s : CacheState) (k : CacheKey) (val : List UInt8)
    (ttlMs : Nat) (nowNs : Int) (budget : Nat) (sOut : CacheState)
    (hbusy : cachePut cfg s k val ttlMs nowNs budget = (.busy, sOut))
    (hr : Reachable cfg s) : CacheInv cfg sOut := by
  have hi := cachePut_inv (k := k) (val := val) (ttlMs := ttlMs) (now := nowNs) (budget := budget) (reachable_inv hr)
  rw [hbusy] at hi; exact hi
/-- During replace, the old entry is deleted BEFORE the eviction loop runs, so the replaced key
    is absent from `sDel.entries` and can never self-evict. -/
theorem replace_never_self_evicts (s : CacheState) (old : CacheEntry) :
    findEntry (removeEntry s old).entries old.encKey = none := by
  unfold findEntry removeEntry; dsimp only
  cases hf : (s.entries.filter (fun x => x.encKey != old.encKey)).find? (fun e => e.encKey == old.encKey) with
  | none => rfl
  | some e =>
    have hmem := List.mem_of_find?_eq_some hf; have hpred := List.find?_some hf
    have hfilt := (List.mem_filter.mp hmem).2; simp only [beq_iff_eq] at hpred; simp only [bne_iff_ne] at hfilt
    exact absurd hpred hfilt
/-- Immediately after a successful `cachePut`, `cacheGet` at the same timestamp hits with `val`. -/
theorem put_then_get_hit (cfg : CacheCfg) (s s' : CacheState) (k : CacheKey) (val : List UInt8)
    (ttlMs : Nat) (nowNs : Int) (budget : Nat)
    (hput : cachePut cfg s k val ttlMs nowNs budget = (.ok, s')) :
    (cacheGet s' k nowNs).1 = .hit val := by
  unfold cachePut at hput; cases hclk : (decide (nowNs < 0) || decide (nowNs >= MAX_NOW_NS)) with
  | true => rw [hclk] at hput; simp at hput
  | false =>
    rw [hclk] at hput; simp only [Bool.false_eq_true, ↓reduceIte] at hput
    cases hkey : (decide ((cacheKeyEncode k).length > cfg.maxKeyBytes) ||
                  decide ((nsPrefixBytes k.tenant k.ns).length > cfg.maxKeyBytes)) with
    | true => rw [hkey] at hput; simp at hput
    | false =>
      rw [hkey] at hput; simp only [Bool.false_eq_true, ↓reduceIte] at hput
      by_cases hval : val.length > cfg.maxValueBytes; (. simp [hval] at hput)
      · simp only [hval, ↓reduceIte] at hput
        by_cases httl : ttlMs < 1; (. simp [httl] at hput)
        · simp only [httl, ↓reduceIte] at hput
          let prev :=
            match findEntry s.entries (cacheKeyEncode k) with
            | some old =>
              if old.expiresNs ≤ nowNs || old.nsEpoch < currentNsEpoch s.nsRecs old.tenant old.ns then
                (removeEntry s old, none)
              else
                (removeEntry s old, some (old.q, old.freq))
            | none => (s, none)
          let ev := evictLoop cfg k.tenant k.ns (cacheKeyEncode k) val nowNs budget prev.1
          change (if !ev.2 then (CachePutRes.busy, ev.1) else _) = (CachePutRes.ok, s') at hput; cases hok : ev.2 with
          | false => rw [hok] at hput; simp at hput
          | true =>
            rw [hok] at hput; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hput
            injection hput with _ hs'; subst hs'; unfold cacheGet; rw [hclk]; simp only [Bool.false_eq_true, reduceIte]
            unfold findEntry; simp only [List.find?, beq_self_eq_true]; have hmt := cfg.hMaxTtl
            have hnotExp : decide (nowNs + ((min ttlMs cfg.maxTtlMs : Nat) : Int) * 1000000 ≤ nowNs) = false :=
              decide_eq_false (by omega)
            have hepEq : ∀ (recs : List NsRec),
                let p := incNsRec recs k.tenant k.ns
                currentNsEpoch p.1 k.tenant k.ns = p.2 := by
              intro recs
              unfold incNsRec currentNsEpoch
              cases hfr : findNsRec recs k.tenant k.ns with
              | none =>
                dsimp only [findNsRec]
                simp [List.find?]
              | some nr =>
                dsimp only
                have hfind : ∀ rs0 : List NsRec, findNsRec rs0 k.tenant k.ns = some nr →
                    findNsRec (rs0.map fun r => if r.tenant == k.tenant && r.ns == k.ns then { r with count := r.count + 1 } else r) k.tenant k.ns =
                    some { nr with count := nr.count + 1 } := by
                  intro rs0
                  induction rs0 with
                  | nil => intro h; cases h
                  | cons r rs ih =>
                    intro h
                    unfold findNsRec at h ⊢
                    simp only [List.find?, List.map_cons] at h ⊢
                    cases hrk : (r.tenant == k.tenant && r.ns == k.ns) with
                    | true =>
                      rw [hrk] at h; injection h with hnr; subst hnr
                      simp [hrk]
                    | false =>
                      rw [hrk] at h
                      simp only [hrk, Bool.false_eq_true, ↓reduceIte]
                      exact ih h
                rw [hfind recs hfr]
            have hnotOld : ∀ recs : List NsRec,
                decide ((incNsRec recs k.tenant k.ns).2 < currentNsEpoch (incNsRec recs k.tenant k.ns).1 k.tenant k.ns) = false := by
              intro recs
              rw [hepEq recs]
              exact decide_eq_false (Nat.lt_irrefl _)
            rw [hnotExp, hnotOld]; rfl
/-- An expired entry (`e.expiresNs ≤ nowNs`) is never returned as a hit by `cacheGet`. -/
theorem expired_never_hit (s : CacheState) (k : CacheKey) (e : CacheEntry) (nowNs : Int)
    (hfind : findEntry s.entries (cacheKeyEncode k) = some e)
    (hexp : e.expiresNs ≤ nowNs) :
    ∀ v, (cacheGet s k nowNs).1 ≠ .hit v := by
  intro v; unfold cacheGet; cases (decide (nowNs < 0) || decide (nowNs >= MAX_NOW_NS)) with
  | true => simp only [↓reduceIte]; intro h; cases h
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, hfind]
    have he : decide (e.expiresNs <= nowNs) = true := decide_eq_true hexp; simp [he]
/-- An immediate get after a synchronous purge cannot hit a previously resident entry in that
    namespace: the entry is strictly behind the new epoch. -/
theorem purged_never_hit (s : CacheState) (k : CacheKey) (e : CacheEntry) (nowNs : Int)
    (hr : Reachable cfg s)
    (hfind : findEntry s.entries (cacheKeyEncode k) = some e)
    (ht : e.tenant = k.tenant) (hns : e.ns = k.ns) :
    ∀ v, (cacheGet (cachePurgeNs s k.tenant k.ns) k nowNs).1 ≠ .hit v := by
  have ⟨hhasRec, hepLe⟩ := nsInv_entry (reachable_inv hr).nsOK (List.mem_of_find?_eq_some hfind)
  rw [ht, hns] at hhasRec hepLe; cases hnr : findNsRec s.nsRecs k.tenant k.ns with
  | none => rw [hnr] at hhasRec; cases hhasRec
  | some nr =>
    have hcurOld : currentNsEpoch s.nsRecs k.tenant k.ns = nr.epoch := by unfold currentNsEpoch; rw [hnr]
    rw [hcurOld] at hepLe
    have hnewFind : findNsRec (cachePurgeNs s k.tenant k.ns).nsRecs k.tenant k.ns =
        some { nr with epoch := nr.epoch + 1 } := by
      have hgen : ∀ recs : List NsRec, findNsRec recs k.tenant k.ns = some nr →
          findNsRec (recs.map fun r => if r.tenant == k.tenant && r.ns == k.ns then { r with epoch := r.epoch + 1 } else r) k.tenant k.ns =
          some { nr with epoch := nr.epoch + 1 } := by
        intro recs
        induction recs with
        | nil => intro h; cases h
        | cons r rs ih =>
          intro h
          unfold findNsRec at h ⊢
          simp only [List.find?, List.map_cons] at h ⊢
          cases hrk : (r.tenant == k.tenant && r.ns == k.ns) with
          | true =>
            rw [hrk] at h; injection h with hEq; subst hEq
            simp [hrk]
          | false =>
            rw [hrk] at h
            simp only [hrk, Bool.false_eq_true, ↓reduceIte]
            exact ih h
      exact hgen s.nsRecs hnr
    have hcurNew : currentNsEpoch (cachePurgeNs s k.tenant k.ns).nsRecs e.tenant e.ns = nr.epoch + 1 := by
      rw [ht, hns]; unfold currentNsEpoch; rw [hnewFind]
    intro v; unfold cacheGet; cases (decide (nowNs < 0) || decide (nowNs >= MAX_NOW_NS)) with
    | true => simp only [↓reduceIte]; intro h; cases h
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hf' : findEntry (cachePurgeNs s k.tenant k.ns).entries (cacheKeyEncode k) = some e := hfind; rw [hf']
      dsimp only; rw [hcurNew]; have hlt : decide (e.nsEpoch < nr.epoch + 1) = true := decide_eq_true (by omega)
      simp [hlt]
/-- Tenant isolation: distinct tenants never collide under `cacheKeyEncode`, and purging one
    tenant's namespace never alters another tenant's namespace epoch. -/
theorem tenant_isolation (t1 t2 ns1 ns2 k1 k2 : List UInt8) (s : CacheState) (hne : t1 ≠ t2) :
    cacheKeyEncode ⟨t1, ns1, k1⟩ ≠ cacheKeyEncode ⟨t2, ns2, k2⟩ ∧
    currentNsEpoch (cachePurgeNs s t1 ns1).nsRecs t2 ns2 = currentNsEpoch s.nsRecs t2 ns2 := by
  constructor
  · intro heq
    have h := key_encode_injective ⟨t1, ns1, k1⟩ ⟨t2, ns2, k2⟩ heq
    injection h with ht _ _; exact hne ht
  · unfold currentNsEpoch cachePurgeNs findNsRec
    dsimp only
    have hfind : ∀ recs : List NsRec,
        (recs.map fun nr => if nr.tenant == t1 && nr.ns == ns1 then { nr with epoch := nr.epoch + 1 } else nr).find?
          (fun nr => nr.tenant == t2 && nr.ns == ns2) =
        recs.find? (fun nr => nr.tenant == t2 && nr.ns == ns2) := by
      intro recs
      induction recs with
      | nil => rfl
      | cons r rs ih =>
        simp only [List.map_cons, List.find?]
        cases h1 : (r.tenant == t1 && r.ns == ns1) with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases (r.tenant == t2 && r.ns == ns2) with
          | false => exact ih
          | true => rfl
        | true =>
          simp only [↓reduceIte]
          simp only [Bool.and_eq_true, beq_iff_eq] at h1
          have hnb : (r.tenant == t2) = false := beq_false_of_ne (h1.1 ▸ hne)
          simp only [hnb, Bool.false_and]
          exact ih
    rw [hfind s.nsRecs]
/-! ### Conditional HTTP, write plans, `HEAD` response cache & `304` header rules (§4.2, §4.4) -/
theorem strong_compare_rejects_weak (a b : Etag) (hw : a.weak = true ∨ b.weak = true) :
    strongMatch a b = false := by unfold strongMatch; rcases hw with ha | hb; (. simp [ha]); (. simp [hb])
theorem weak_compare_symmetric (a b : Etag) :
    weakMatch a b = weakMatch b a := by
  unfold weakMatch; cases h : (a.val == b.val) with
  | true => rw [eq_of_beq h]; simp
  | false =>
    cases h2 : (b.val == a.val) with
    | false => rfl | true => rw [eq_of_beq h2, beq_self_eq_true] at h; cases h
theorem if_match_precedes_inm (m : Meth) (ifMatch ifNoneMatch : IfList) (st : CondState)
    (hfail : condEval m ifMatch .absent st = .preconditionFailed) :
    condEval m ifMatch ifNoneMatch st = .preconditionFailed := by
  unfold condEval at hfail |-; cases ifMatch with
  | absent => simp at hfail | malformed => rfl
  | star =>
    cases st with
    | absent => rfl | present _ => simp at hfail
  | tags ts =>
    cases st with
    | absent => rfl
    | present o =>
      cases o with
      | none => rfl
      | some cur =>
        cases h : ts.any (fun t => strongMatch t cur) with
        | false => simp [h] | true => simp [h] at hfail
theorem if_match_mismatch_412 (m : Meth) (ts : List Etag) (ifNoneMatch : IfList) (cur : Etag)
    (hnomatch : ts.any (fun t => strongMatch t cur) = false) :
    condEval m (.tags ts) ifNoneMatch (.present (some cur)) = .preconditionFailed := by unfold condEval; simp [hnomatch]
theorem inm_match_get_304 (ts : List Etag) (cur : Etag)
    (hmatch : ts.any (fun t => weakMatch t cur) = true) :
    condEval .mGet .absent (.tags ts) (.present (some cur)) = .notModified := by
  unfold condEval; simp [hmatch, BreachCompressionSoundness.isSafeMeth]
theorem inm_match_unsafe_412 (ts : List Etag) (cur : Etag)
    (hmatch : ts.any (fun t => weakMatch t cur) = true) :
    condEval .other .absent (.tags ts) (.present (some cur)) = .preconditionFailed := by
  unfold condEval; simp [hmatch, BreachCompressionSoundness.isSafeMeth]
theorem inm_star_without_tag (m : Meth) :
    condEval m .absent .star (.present none) =
    if BreachCompressionSoundness.isSafeMeth m then .notModified else .preconditionFailed := by unfold condEval; rfl
theorem malformed_inm_unsafe_400 (st : CondState) :
    condEval .other .absent .malformed st = .badRequest := by unfold condEval; rfl
/-- Unsafe-method conditional write planner (`web.http_cond/cond-write-plan`, §4.2). -/
inductive CondObserved where
  | absent
  | row (ver : Nat) (tag : Option Etag)
  deriving DecidableEq
inductive TableIdentity where
  | seqPk
  | callerPk (etagCol : Nat)
  deriving DecidableEq
inductive WritePin where
  | pinNone
  | absent
  | rowVersion (ver : Nat)
  | rowTag (tag : Tok)
  deriving DecidableEq
inductive CondWritePlan where
  | write (pin : WritePin)
  | reject (status : Nat)
  deriving DecidableEq
def observedState : CondObserved → CondState
  | .absent => .absent
  | .row _ tag => .present tag
/-- Exact §4.2 `cond-write-plan` model: header syntax decided first (malformed `If-Match` -> 412,
    malformed `If-None-Match` on unsafe -> 400 even on absent `TableSeqPk` row), then preconditions,
    then `TableSeqPk` absent rejection, then pin binding. -/
def condWritePlan (ident : TableIdentity) (ifMatch ifNoneMatch : IfList)
    (obs : CondObserved) : CondWritePlan :=
  if ifMatch == .malformed then
    .reject 412
  else if ifNoneMatch == .malformed then
    .reject 400
  else
    match condEval .other ifMatch ifNoneMatch (observedState obs) with
    | .preconditionFailed => .reject 412
    | .badRequest => .reject 400
    | .notModified => .reject 412
    | .proceed =>
      match ident, obs with
      | .seqPk, .absent => .reject 404
      | _, _ =>
        if ifMatch == .absent && ifNoneMatch == .absent then
          .write .pinNone
        else
          match ident, obs with
          | .seqPk, .row ver _ => .write (.rowVersion ver)
          | .callerPk _, .row _ (some t) => .write (.rowTag t.val)
          | .callerPk _, .row _ none => .reject 412
          | .callerPk _, .absent => .write .absent
          | .seqPk, .absent => .reject 404
theorem write_plan_binds_observed (ident : TableIdentity) (ifMatch ifNoneMatch : IfList)
    (obs : CondObserved) (pin : WritePin)
    (hplan : condWritePlan ident ifMatch ifNoneMatch obs = .write pin) :
    (pin = .pinNone → ifMatch = .absent ∧ ifNoneMatch = .absent) ∧
    (∀ ver, pin = .rowVersion ver → ident = .seqPk ∧ ∃ tag, obs = .row ver tag) ∧
    (∀ t, pin = .rowTag t → (∃ col, ident = .callerPk col) ∧ ∃ ver w, obs = .row ver (some ⟨w, t⟩)) ∧
    (pin = .absent → (∃ col, ident = .callerPk col) ∧ obs = .absent) := by
  unfold condWritePlan at hplan; cases him : (ifMatch == .malformed) with
  | true => rw [him] at hplan; simp at hplan
  | false =>
    rw [him] at hplan; simp only [Bool.false_eq_true, reduceIte] at hplan; cases hinm : (ifNoneMatch == .malformed) with
    | true => rw [hinm] at hplan; simp at hplan
    | false =>
      rw [hinm] at hplan; simp only [Bool.false_eq_true, ↓reduceIte] at hplan
      cases hce : condEval .other ifMatch ifNoneMatch (observedState obs) with
      | preconditionFailed => rw [hce] at hplan; cases hplan | badRequest => rw [hce] at hplan; cases hplan
      | notModified => rw [hce] at hplan; cases hplan
      | proceed =>
        rw [hce] at hplan; cases ident with
        | seqPk =>
          cases obs with
          | absent => cases hplan
          | row ver tag =>
            dsimp only at hplan; cases habs : (ifMatch == .absent && ifNoneMatch == .absent) with
            | true =>
              rw [habs] at hplan; simp only [↓reduceIte, CondWritePlan.write.injEq] at hplan
              subst hplan; simp only [Bool.and_eq_true, beq_iff_eq] at habs
              refine ⟨fun _ => habs, fun _ h => (by cases h), fun _ h => (by cases h), fun h => (by cases h)⟩
            | false =>
              rw [habs] at hplan; simp only [Bool.false_eq_true, ↓reduceIte, CondWritePlan.write.injEq] at hplan
              subst hplan
              refine ⟨fun h => (by cases h), fun v hv => ?_, fun _ h => (by cases h), fun h => (by cases h)⟩
              injection hv with hv'; subst hv'; exact (.intro rfl (.intro tag rfl))
        | callerPk col =>
          cases obs with
          | absent =>
            dsimp only at hplan; cases habs : (ifMatch == .absent && ifNoneMatch == .absent) with
            | true =>
              rw [habs] at hplan; simp only [↓reduceIte, CondWritePlan.write.injEq] at hplan
              subst hplan; simp only [Bool.and_eq_true, beq_iff_eq] at habs
              refine ⟨fun _ => habs, fun _ h => (by cases h), fun _ h => (by cases h), fun h => (by cases h)⟩
            | false =>
              rw [habs] at hplan; simp only [Bool.false_eq_true, ↓reduceIte, CondWritePlan.write.injEq] at hplan
              subst hplan
              exact ⟨fun h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h), fun _ => ⟨⟨col, rfl⟩, rfl⟩⟩
          | row ver tag =>
            dsimp only at hplan; cases habs : (ifMatch == .absent && ifNoneMatch == .absent) with
            | true =>
              rw [habs] at hplan; simp only [↓reduceIte, CondWritePlan.write.injEq] at hplan
              subst hplan; simp only [Bool.and_eq_true, beq_iff_eq] at habs
              refine ⟨fun _ => habs, fun _ h => (by cases h), fun _ h => (by cases h), fun h => (by cases h)⟩
            | false =>
              rw [habs] at hplan; simp only [Bool.false_eq_true, reduceIte] at hplan; cases tag with
              | none => cases hplan
              | some et =>
                injection hplan with hp; subst hp
                refine ⟨fun h => (by cases h), fun _ h => (by cases h), fun t ht => ?_, fun h => (by cases h)⟩
                injection ht with ht'; subst ht'; exact (.intro ((.intro col rfl)) (.intro ver (.intro et.weak rfl)))
theorem no_header_no_precondition (col : Nat) (obs : CondObserved) :
    condWritePlan (.callerPk col) .absent .absent obs = .write .pinNone := by cases obs <;> rfl
theorem caller_pk_pins_tag_not_version (col : Nat) (ifMatch ifNoneMatch : IfList)
    (obs : CondObserved) (ver : Nat) :
    condWritePlan (.callerPk col) ifMatch ifNoneMatch obs ≠ .write (.rowVersion ver) := by
  intro h
  have hb := (write_plan_binds_observed (.callerPk col) ifMatch ifNoneMatch obs (.rowVersion ver) h).2.1 ver rfl
  cases hb.1
theorem seq_pk_absent_rejected (ifMatch ifNoneMatch : IfList) :
    ∃ status, condWritePlan .seqPk ifMatch ifNoneMatch .absent = .reject status := by
  unfold condWritePlan; cases (ifMatch == .malformed) with
  | true => exact ⟨412, rfl⟩
  | false =>
    cases (ifNoneMatch == .malformed) with
    | true => exact ⟨400, rfl⟩
    | false => dsimp only; cases condEval .other ifMatch ifNoneMatch (observedState .absent) <;> exact (.intro _ rfl)
theorem seq_pk_absent_malformed_inm_400 :
    condWritePlan .seqPk .absent .malformed .absent = .reject 400 := rfl
inductive WriteErrKind where
  | precondFailed
  | conflict
  | notFound
  deriving DecidableEq
def condWriteErrorStatus : WriteErrKind → Nat
  | .precondFailed => 412
  | .conflict => 409
  | .notFound => 404
theorem error_status_exact (e : WriteErrKind) :
    (condWriteErrorStatus e = 412 ↔ e = .precondFailed) ∧
    (condWriteErrorStatus e = 409 ↔ e = .conflict) ∧
    (condWriteErrorStatus e = 404 ↔ e = .notFound) := by
  cases e <;> decide
/-- Response cache lookup for `HEAD` requires `headEquivalentToGet = true` (§4.4). -/
def respCacheAllowsHit (m : Meth) (headEquivalentToGet : Bool) : Bool :=
  match m with
  | .mGet => true
  | .headWithBody => headEquivalentToGet
  | .headBodyless => headEquivalentToGet
  | .other => false
theorem head_hit_requires_head_equivalent_to_get (m : Meth) (heq : Bool)
    (hm : m = .headWithBody ∨ m = .headBodyless) :
    respCacheAllowsHit m heq = true ↔ heq = true := by
  rcases hm with rfl | rfl <;> simp [respCacheAllowsHit]
/-- `304 Not Modified` builder (`resp-not-modified`, §4.2): strips body and retains only
    RFC 9110 §15.4.5 validator/cache headers plus allowlisted security headers. -/
structure WireResp where
  status : Nat
  hasBody : Bool
  etag : Option Etag
  vary : List Tok
  cacheControl : List Tok
  contentType : Option Tok
  deriving DecidableEq
def respNotModified (r : WireResp) : WireResp :=
  { status := 304, hasBody := false, etag := r.etag, vary := r.vary,
    cacheControl := r.cacheControl, contentType := none }
theorem not_modified_keeps_validators_strips_body (r : WireResp) :
    (respNotModified r).status = 304 ∧
    (respNotModified r).hasBody = false ∧
    (respNotModified r).etag = r.etag ∧
    (respNotModified r).vary = r.vary ∧
    (respNotModified r).cacheControl = r.cacheControl :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩
/-! ### Non-vacuity witness for W7-M3 -/
def sampleCacheCfg : CacheCfg :=
  { maxEntries := 8, maxBytes := 4096, maxValueBytes := 64, maxKeyBytes := 64,
    smallPct := 10, ghostEntries := 4, maxTtlMs := 60000,
    hMaxEntries := by decide, hMaxBytes := by decide, hMaxVal := by decide,
    hMaxKey := by decide, hSmallLo := by decide, hSmallHi := by decide,
    hGhostLe := by decide, hMaxTtl := by decide, hFit := by decide }
/-- Round 2 small-shard counterexample (exact 512 B key on a 4,096 B shard, `ghostReserve = 512`,
    `ghostCharge = 560 > 512`): ghost insertion is skipped cleanly without violating invariants. -/
theorem round2_small_shard_512_skipped :
    insertGhost sampleCacheCfg [] (List.replicate 512 97) = [] := by
  apply ghost_skipped_when_unfit; right; unfold ghostCharge ghostReserve sampleCacheCfg GHOST_OVERHEAD; dsimp only
  rw [List.length_replicate]; decide
theorem cache_witness :
    let k : CacheKey := ⟨[116], [110], [107]⟩
    let r := cachePut sampleCacheCfg emptyState k [118] 1000 100 16
    r.1 = .ok ∧ (cacheGet r.2 k 100).1 = .hit [118] ∧
    cacheKeyDecode (cacheKeyEncode k) = some k := by
  exact ⟨by decide, by decide, by decide⟩
end BoundedCacheEvictionSoundness
/-! ## W7-M4. OpenAPI 3.1 secret exclusion, extra-schema audit, auth views & shape consistency -/
namespace OpenApiSecretExclusionSoundness
open BreachCompressionSoundness (Tok lowerL tokEqCI)
/-- Column visibility classes from `defschema` (§5.1, §7.4). -/
inductive Vis where
  | pub
  | priv
  | secret
  deriving DecidableEq
/-- Model column metadata (`defschema` input projection, §7.4). -/
structure Col where
  name : Tok
  vis : Vis
  permitCreate : Bool
  permitUpdate : Bool
  deriving DecidableEq
/-- Macro-time API field filter (`<Model>-api-fields`, §5.1, §7.4). -/
def apiFields (cs : List Col) : List Col := cs.filter (fun c => c.vis != .secret)
def respFields (cs : List Col) : List Col := (apiFields cs).filter (fun c => c.vis == .pub)
def createFields (cs : List Col) : List Col := (apiFields cs).filter (·.permitCreate)
def updateFields (cs : List Col) : List Col := (apiFields cs).filter (·.permitUpdate)
def secretNamesOf (cs : List Col) : List Tok := (cs.filter (fun c => c.vis == .secret)).map Col.name
def createSuffix : Tok := ['C', 'r', 'e', 'a', 't', 'e']
def updateSuffix : Tok := ['U', 'p', 'd', 'a', 't', 'e']
def mvcValErrTok : Tok :=
  ['M', 'v', 'c', 'V', 'a', 'l', 'i', 'd', 'a', 't', 'i', 'o', 'n', 'E', 'r', 'r', 'o', 'r', 's']
/-- OpenAPI schema summary carrying its property names and direct `OaRef` targets (§5.6). -/
structure Schema where
  name : Tok
  fields : List Tok
  refs : List Tok := []
  deriving DecidableEq
/-- Generated schemas for one model `m` from its column list `cs` (§5.2, §7.4). -/
def generated (m : Tok) (cs : List Col) : List Schema :=
  [⟨m, (respFields cs).map Col.name, []⟩,
   ⟨m ++ createSuffix, (createFields cs).map Col.name, []⟩,
   ⟨m ++ updateSuffix, (updateFields cs).map Col.name, []⟩]
/-- Secret-name audit over extra schemas: no extra schema field matches any model's secret
    column name under ASCII case folding (§5.6, §7.4). -/
def auditOk (models : List (Tok × List Col)) (extra : List Schema) : Bool :=
  extra.all fun s => s.fields.all fun f =>
    !(models.flatMap (fun m => secretNamesOf m.2)).any (fun n => lowerL n == lowerL f)
theorem secret_not_in_api_fields (cs : List Col) (c : Col)
    (hmem : c ∈ apiFields cs) : c.vis ≠ .secret := by
  unfold apiFields at hmem; have hp := (List.mem_filter.mp hmem).2; simp only [bne_iff_ne] at hp; exact hp
private theorem secret_not_in_filtered_names (cs : List Col) (P : Col → Bool)
    (hnodup : (cs.map Col.name).Nodup) (f : Tok)
    (hf : f ∈ ((apiFields cs).filter P).map Col.name) :
    f ∉ secretNamesOf cs := by
  intro hsec
  rcases List.mem_map.mp hf with ⟨c1, hc1, hname1⟩
  rcases List.mem_map.mp hsec with ⟨c2, hc2, hname2⟩
  have hc1Api : c1 ∈ apiFields cs := (List.mem_filter.mp hc1).1
  have hc1Mem : c1 ∈ cs := (List.mem_filter.mp hc1Api).1
  have hc1NotSec : c1.vis ≠ .secret := secret_not_in_api_fields cs c1 hc1Api
  have hc2Mem : c2 ∈ cs := (List.mem_filter.mp hc2).1
  have hc2Sec : c2.vis = .secret := eq_of_beq (List.mem_filter.mp hc2).2
  have hSameName : c1.name = c2.name := hname1.trans hname2.symm
  -- Distinct positions in a Nodup-name list cannot share a name; therefore c1 = c2.
  have hc1Eqc2 : ∀ xs : List Col, (xs.map Col.name).Nodup → c1 ∈ xs → c2 ∈ xs → c1.name = c2.name → c1 = c2 := by
    intro xs; induction xs with
    | nil => intro _ h; cases h
    | cons x rest ih =>
      intro hnd h1 h2 hnm; simp only [List.map_cons, List.nodup_cons] at hnd; simp only [List.mem_cons] at h1 h2
      rcases h1 with rfl | h1r
      · rcases h2 with rfl | h2r
        · rfl
        · exfalso; exact hnd.1 (hnm ▸ List.mem_map.mpr ⟨c2, h2r, rfl⟩)
      · rcases h2 with rfl | h2r
        · exfalso; exact hnd.1 (hnm.symm ▸ List.mem_map.mpr ⟨c1, h1r, rfl⟩)
        · exact ih hnd.2 h1r h2r hnm
  have heq := hc1Eqc2 cs hnodup hc1Mem hc2Mem hSameName; rw [heq] at hc1NotSec; exact hc1NotSec hc2Sec
theorem secret_not_in_response_schema (cs : List Col) (hnodup : (cs.map Col.name).Nodup)
    (f : Tok) (hf : f ∈ (respFields cs).map Col.name) :
    f ∉ secretNamesOf cs :=
  secret_not_in_filtered_names cs (fun c => c.vis == .pub) hnodup f hf
theorem secret_not_in_request_schemas (cs : List Col) (hnodup : (cs.map Col.name).Nodup) :
    (∀ f ∈ (createFields cs).map Col.name, f ∉ secretNamesOf cs) ∧
    (∀ f ∈ (updateFields cs).map Col.name, f ∉ secretNamesOf cs) :=
  ⟨fun f hf => secret_not_in_filtered_names cs (·.permitCreate) hnodup f hf,
   fun f hf => secret_not_in_filtered_names cs (·.permitUpdate) hnodup f hf⟩
theorem private_not_in_response_schema (cs : List Col) (hnodup : (cs.map Col.name).Nodup)
    (c : Col) (hmem : c ∈ cs) (hpriv : c.vis = .priv) :
    c.name ∉ (respFields cs).map Col.name := by
  intro hf
  rcases List.mem_map.mp hf with ⟨c1, hc1, hname⟩
  have hc1Api : c1 ∈ apiFields cs := (List.mem_filter.mp hc1).1
  have hc1Mem : c1 ∈ cs := (List.mem_filter.mp hc1Api).1
  have hc1Pub : c1.vis = .pub := eq_of_beq (List.mem_filter.mp hc1).2
  have hcEq : ∀ xs : List Col, (xs.map Col.name).Nodup → c1 ∈ xs → c ∈ xs → c1.name = c.name → c1 = c := by
    intro xs; induction xs with
    | nil => intro _ h; cases h
    | cons x rest ih =>
      intro hnd h1 h2 hnm; simp only [List.map_cons, List.nodup_cons] at hnd; simp only [List.mem_cons] at h1 h2
      rcases h1 with rfl | h1r
      · rcases h2 with rfl | h2r
        · rfl
        · exfalso; exact hnd.1 (hnm ▸ List.mem_map.mpr ⟨c, h2r, rfl⟩)
      · rcases h2 with rfl | h2r
        · exfalso; exact hnd.1 (hnm.symm ▸ List.mem_map.mpr ⟨c1, h1r, rfl⟩)
        · exact ih hnd.2 h1r h2r hnm
  have heq := hcEq cs hnodup hc1Mem hmem hname; rw [heq, hpriv] at hc1Pub; cases hc1Pub
theorem secret_not_in_generated (m : Tok) (cs : List Col)
    (hnodup : (cs.map Col.name).Nodup) :
    ∀ s ∈ generated m cs, ∀ f ∈ s.fields, f ∉ secretNamesOf cs := by
  intro s hs f hf; unfold generated at hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl; (. exact secret_not_in_response_schema cs hnodup f hf)
  (. exact (secret_not_in_request_schemas cs hnodup).1 f hf); (. exact (secret_not_in_request_schemas cs hnodup).2 f hf)
theorem audit_ok_no_secret_in_projections_and_extras (models : List (Tok × List Col)) (extra : List Schema)
    (hok : auditOk models extra = true) :
    ∀ s ∈ extra, ∀ f ∈ s.fields, ∀ m ∈ models, ∀ n ∈ secretNamesOf m.2, lowerL n ≠ lowerL f := by
  intro s hs f hf m hm n hn heq; unfold auditOk at hok; have hsAll := List.all_eq_true.mp hok s hs
  have hfAll := List.all_eq_true.mp hsAll f hf; simp only [Bool.not_eq_true', List.any_eq_false] at hfAll
  have hmemFlat : n ∈ models.flatMap (fun m => secretNamesOf m.2) :=
    List.mem_flatMap.mpr ⟨m, hm, hn⟩
  have hne := hfAll n hmemFlat; rw [heq, beq_self_eq_true] at hne; exact hne rfl
/-! ### Direct and transitive request-schema-as-response audit & name collisions (§5.6) -/
/-- Request schema names generated for all models (`<M>Create` and `<M>Update`). -/
def allRequestSchemaNames (models : List (Tok × List Col)) : List Tok :=
  models.flatMap fun m => [m.1 ++ createSuffix, m.1 ++ updateSuffix]
def isRequestSchemaName (models : List (Tok × List Col)) (name : Tok) : Bool :=
  (allRequestSchemaNames models).any (fun r => tokEqCI r name)
def findSchemaCI (schemas : List Schema) (name : Tok) : Option Schema :=
  schemas.find? (fun s => tokEqCI s.name name)
/-- Transitive `OaRef` reachability over `schemas` with fuel `k`. -/
def reachesReqSchema (models : List (Tok × List Col)) (schemas : List Schema) :
    Nat → Tok → Bool
  | 0, name => isRequestSchemaName models name
  | k + 1, name =>
    isRequestSchemaName models name ||
    match findSchemaCI schemas name with
    | none => false
    | some s => s.refs.any (fun r => reachesReqSchema models schemas k r)
/-- Transitive reachability relation `RefReaches schemas a b` (0 or more `OaRef` hops). -/
inductive RefReaches (schemas : List Schema) : Tok → Tok → Prop where
  | refl (a : Tok) : RefReaches schemas a a
  | step {a b c : Tok} {s : Schema}
      (hfind : findSchemaCI schemas a = some s)
      (href : b ∈ s.refs)
      (hrest : RefReaches schemas b c) : RefReaches schemas a c
/-- Step count (distance) of a reachability path for bounded completeness. -/
inductive RefReachesIn (schemas : List Schema) : Nat → Tok → Tok → Prop where
  | zero (a : Tok) : RefReachesIn schemas 0 a a
  | succ {n : Nat} {a b c : Tok} {s : Schema}
      (hfind : findSchemaCI schemas a = some s)
      (href : b ∈ s.refs)
      (hrest : RefReachesIn schemas n b c) : RefReachesIn schemas (n + 1) a c
private theorem reachesReqSchema_mono (models : List (Tok × List Col)) (schemas : List Schema) :
    ∀ (k : Nat) (a : Tok),
      reachesReqSchema models schemas k a = true →
      reachesReqSchema models schemas (k + 1) a = true
  | 0, a, h => by
    unfold reachesReqSchema at h ⊢
    simp [h]
  | k + 1, a, h => by
    unfold reachesReqSchema at h ⊢
    simp only [Bool.or_eq_true] at h ⊢
    rcases h with h1 | h2
    · exact Or.inl h1
    · right
      cases hf : findSchemaCI schemas a with
      | none => rw [hf] at h2; cases h2
      | some s =>
        rw [hf] at h2
        dsimp only at h2 ⊢
        simp only [List.any_eq_true] at h2 ⊢
        rcases h2 with ⟨r, hr, hreach⟩
        exact ⟨r, hr, reachesReqSchema_mono models schemas k r hreach⟩
private theorem reachesReqSchema_le (models : List (Tok × List Col)) (schemas : List Schema)
    (k1 k2 : Nat) (hle : k1 ≤ k2) (a : Tok)
    (h : reachesReqSchema models schemas k1 a = true) :
    reachesReqSchema models schemas k2 a = true := by
  induction hle with
  | refl => exact h | step _ ih => exact reachesReqSchema_mono models schemas _ a ih
private theorem reachesReqSchema_complete (models : List (Tok × List Col)) (schemas : List Schema) :
    ∀ (n : Nat) (a b : Tok),
      RefReachesIn schemas n a b →
      isRequestSchemaName models b = true →
      reachesReqSchema models schemas n a = true
  | 0, a, _, .zero _, hreq => hreq
  | n + 1, a, c, .succ hfind href hrest, hreq => by
    unfold reachesReqSchema
    simp only [Bool.or_eq_true]
    right
    rw [hfind]
    simp only [List.any_eq_true]
    exact ⟨_, href, reachesReqSchema_complete models schemas n _ c hrest hreq⟩
/-- Response-schema reference audit: every response schema `r` has no direct or transitive
    path (within `fuel` hops) to any `<Model>Create` or `<Model>Update` schema. -/
def respRefAuditOk (models : List (Tok × List Col)) (schemas : List Schema)
    (respSchemas : List Tok) (fuel : Nat) : Bool :=
  respSchemas.all fun r => !reachesReqSchema models schemas fuel r
theorem audit_rejects_request_schema_as_response
    (models : List (Tok × List Col)) (schemas : List Schema)
    (respSchemas : List Tok) (fuel n : Nat) (r target : Tok)
    (hr : r ∈ respSchemas) (hle : n ≤ fuel)
    (hpath : RefReachesIn schemas n r target)
    (htarget : isRequestSchemaName models target = true) :
    respRefAuditOk models schemas respSchemas fuel = false := by
  have hreachN := reachesReqSchema_complete models schemas n r target hpath htarget
  have hreachF := reachesReqSchema_le models schemas n fuel hle r hreachN; unfold respRefAuditOk
  cases h : respSchemas.all (fun x => !reachesReqSchema models schemas fuel x) with
  | false => rfl | true => have hnot := List.all_eq_true.mp h r hr; rw [hreachF] at hnot; cases hnot
/-- Case-insensitive uniqueness checker over token lists (used for schema, scheme, and op IDs). -/
def nodupCI : List Tok → Bool
  | [] => true
  | x :: xs => !(xs.any (fun y => tokEqCI x y)) && nodupCI xs
private theorem nodupCI_iff_nodup (xs : List Tok) :
    nodupCI xs = true ↔ (xs.map lowerL).Nodup := by
  induction xs with
  | nil => simp [nodupCI]
  | cons x rest ih =>
    unfold nodupCI
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, List.map_cons, List.nodup_cons, ih]; constructor
    · rintro ⟨hnone, hnd⟩
      refine (.intro ?_ hnd); intro hmem
      rcases List.mem_map.mp hmem with ⟨y, hy, hyEq⟩
      have hnb := hnone y hy; unfold tokEqCI at hnb; rw [hyEq, beq_self_eq_true] at hnb; exact hnb rfl
    · rintro ⟨hnotmem, hnd⟩
      refine (.intro ?_ hnd); intro y hy; unfold tokEqCI; cases hb : (lowerL x == lowerL y) with
      | false => intro h; cases h
      | true =>
        have heq : lowerL x = lowerL y := eq_of_beq hb
        exact absurd (List.mem_map.mpr ⟨y, hy, heq.symm⟩) hnotmem
/-- All schema names produced by a build (generated model schemas + `MvcValidationErrors` + extras). -/
def allSchemaNames (models : List (Tok × List Col)) (extra : List Schema) : List Tok :=
  (models.flatMap (fun m => (generated m.1 m.2).map Schema.name)) ++
  [mvcValErrTok] ++
  extra.map Schema.name
def schemaNamesOk (models : List (Tok × List Col)) (extra : List Schema) : Bool :=
  nodupCI (allSchemaNames models extra)
theorem generated_and_case_collisions_rejected
    (models : List (Tok × List Col)) (extra : List Schema) :
    schemaNamesOk models extra = true ↔
    ((allSchemaNames models extra).map lowerL).Nodup :=
  nodupCI_iff_nodup (allSchemaNames models extra)
/-! ### Operations, auth modes, CSRF, response shapes & full build validation (§5.3 to §5.6) -/
inductive MvcAuthMode where
  | session
  | bearer
  deriving DecidableEq
inductive HttpMeth where
  | hGet
  | hHead
  | hPost
  | hPut
  | hPatch
  | hDelete
  deriving DecidableEq
def isSafeHttpMeth : HttpMeth → Bool
  | .hGet => true
  | .hHead => true
  | _ => false
def methSuffix : HttpMeth → Tok
  | .hGet => ['_', 'g', 'e', 't']
  | .hHead => ['_', 'h', 'e', 'a', 'd']
  | .hPost => ['_', 'p', 'o', 's', 't']
  | .hPut => ['_', 'p', 'u', 't']
  | .hPatch => ['_', 'p', 'a', 't', 'c', 'h']
  | .hDelete => ['_', 'd', 'e', 'l', 'e', 't', 'e']
inductive RouteFmt where
  | json
  | html
  deriving DecidableEq
inductive ApiAuthView where
  | authSession
  | authBearer
  | authPublic
  deriving DecidableEq
inductive SecScheme where
  | secNone
  | sessionCookie
  | bearerJwt
  deriving DecidableEq
inductive OaRespShape where
  | jsonObject (schema : Tok)
  | jsonArray (schema : Tok)
  | text
  | html
  | shapeNone
  deriving DecidableEq
/-- Media type normalization (`oa-media-normalize`, §5.3): strip `;...` parameters,
    trim ASCII spaces/tabs, and ASCII-lowercase. -/
def takeBeforeSemi : Tok → Tok
  | [] => []
  | c :: cs => if c == ';' then [] else c :: takeBeforeSemi cs
def isOws (c : Char) : Bool := c == ' ' || c == '\t'
def trimLeftOws : Tok → Tok
  | [] => []
  | c :: cs => if isOws c then trimLeftOws cs else c :: cs
def mediaNormalize (m : Tok) : Tok :=
  lowerL ((trimLeftOws (trimLeftOws (takeBeforeSemi m)).reverse).reverse)
def appJsonTok : Tok := ['a', 'p', 'p', 'l', 'i', 'c', 'a', 't', 'i', 'o', 'n', '/', 'j', 's', 'o', 'n']
def plusJsonTok : Tok := ['+', 'j', 's', 'o', 'n']
def textPlainTok : Tok := ['t', 'e', 'x', 't', '/', 'p', 'l', 'a', 'i', 'n']
def textHtmlTok : Tok := ['t', 'e', 'x', 't', '/', 'h', 't', 'm', 'l']
def csrfHeaderTok : Tok := ['x', '-', 'c', 's', 'r', 'f', '-', 't', 'o', 'k', 'e', 'n']
def endsWithTok (s suf : Tok) : Bool :=
  suf.length ≤ s.length && (s.drop (s.length - suf.length) == suf)
def isJsonMedia (normM : Tok) : Bool :=
  normM == appJsonTok || endsWithTok normM plusJsonTok
/-- Combined `(method, status, media, shape)` validator (§5.3). -/
def shapeMediaStatusOk (includeHtml : Bool) (m : HttpMeth) (status : Nat)
    (media : Tok) (shape : OaRespShape) : Bool :=
  if !(200 ≤ status && status < 300) then
    false
  else if status == 204 || status == 205 || m == .hHead then
    shape == .shapeNone && media.isEmpty
  else
    let norm := mediaNormalize media
    match shape with
    | .jsonObject _ => isJsonMedia norm
    | .jsonArray _ => isJsonMedia norm
    | .text => norm == textPlainTok
    | .html => includeHtml && (norm == textHtmlTok)
    | .shapeNone => media.isEmpty
/-- Auth view derivation (`mvc-openapi-auth-view`, §5.4). -/
def deriveAuthView (bearerOn : Bool) (allowPublic : List Tok) (handler : Tok)
    (m : HttpMeth) (mode : MvcAuthMode) : Option ApiAuthView :=
  match mode with
  | .bearer =>
    if allowPublic.contains handler then none
    else if bearerOn then some .authBearer
    else none
  | .session =>
    if allowPublic.contains handler then
      if isSafeHttpMeth m then some .authPublic else none
    else
      some .authSession
def secSchemeOf : ApiAuthView → SecScheme
  | .authSession => .sessionCookie
  | .authBearer => .bearerJwt
  | .authPublic => .secNone
def csrfRequiredHeaders (view : ApiAuthView) (m : HttpMeth) (fmt : RouteFmt) : List Tok :=
  if view == .authSession && !isSafeHttpMeth m && fmt == .json then [csrfHeaderTok] else []
/-- Input route + binding descriptor to `mvcOpenApiBuild`. -/
structure RouteSpec where
  handler : Tok
  meth : HttpMeth
  authMode : MvcAuthMode
  fmt : RouteFmt
  status : Nat
  media : Tok
  respShape : OaRespShape
  deriving DecidableEq
/-- Emitted OpenAPI operation. -/
structure BuiltOp where
  opId : Tok
  handler : Tok
  meth : HttpMeth
  authMode : MvcAuthMode
  fmt : RouteFmt
  authView : ApiAuthView
  security : SecScheme
  reqHeaders : List Tok
  status : Nat
  media : Tok
  respShape : OaRespShape
  deriving DecidableEq
/-- Assign `operationId`s: handlers with > 1 route get `_<method>` (e.g. `Posts_update_patch` /
    `Posts_update_put`, §5.3). -/
def handlerCount (routes : List RouteSpec) (h : Tok) : Nat :=
  (routes.filter (fun r => r.handler == h)).length
def computeOpId (routes : List RouteSpec) (r : RouteSpec) : Tok :=
  if handlerCount routes r.handler > 1 then r.handler ++ methSuffix r.meth else r.handler
def buildOneOp (allRoutes : List RouteSpec) (bearerOn includeHtml : Bool) (allowPublic : List Tok)
    (r : RouteSpec) : Option BuiltOp :=
  if !shapeMediaStatusOk includeHtml r.meth r.status r.media r.respShape then
    none
  else
    match deriveAuthView bearerOn allowPublic r.handler r.meth r.authMode with
    | none => none
    | some view =>
      some {
        opId := computeOpId allRoutes r
        handler := r.handler
        meth := r.meth
        authMode := r.authMode
        fmt := r.fmt
        authView := view
        security := secSchemeOf view
        reqHeaders := csrfRequiredHeaders view r.meth r.fmt
        status := r.status
        media := mediaNormalize r.media
        respShape := r.respShape
      }
def buildOpsAux (allRoutes : List RouteSpec) (bearerOn includeHtml : Bool) (allowPublic : List Tok) :
    List RouteSpec → Option (List BuiltOp)
  | [] => some []
  | r :: rs =>
    match buildOneOp allRoutes bearerOn includeHtml allowPublic r,
          buildOpsAux allRoutes bearerOn includeHtml allowPublic rs with
    | some op, some rest => some (op :: rest)
    | _, _ => none
/-- Referenced response schema name of a shape, if any. -/
def respShapeSchema : OaRespShape → Option Tok
  | .jsonObject s => some s
  | .jsonArray s => some s
  | _ => none
/-- Model of `openapi-validate` uniqueness & reference checks (§5.6). -/
structure BuiltSpec where
  schemas : List Schema
  ops : List BuiltOp
  deriving DecidableEq
def validateSpecOk (spec : BuiltSpec) : Bool :=
  nodupCI (spec.schemas.map Schema.name) &&
  nodupCI (spec.ops.map BuiltOp.opId) &&
  spec.ops.all (fun op =>
    match respShapeSchema op.respShape with
    | none => true
    | some sn => spec.schemas.any (fun s => tokEqCI s.name sn))
/-- Full `mvcOpenApiBuild` model (§5.2 to §5.6). -/
def mvcOpenApiBuild (models : List (Tok × List Col)) (extra : List Schema)
    (routes : List RouteSpec) (bearerOn includeHtml : Bool) (allowPublic : List Tok) :
    Option BuiltSpec :=
  let allSchemas :=
    (models.flatMap (fun m => generated m.1 m.2)) ++
    [⟨mvcValErrTok, [], []⟩] ++
    extra
  if !auditOk models extra then none
  else if !schemaNamesOk models extra then none
  else
    match buildOpsAux routes bearerOn includeHtml allowPublic routes with
    | none => none
    | some ops =>
      let respNames := ops.filterMap (fun op => respShapeSchema op.respShape)
      if !respRefAuditOk models allSchemas respNames (allSchemas.length + 1) then none
      else
        let spec : BuiltSpec := ⟨allSchemas, ops⟩
        if validateSpecOk spec then some spec else none
/-! ### Headline theorems for W7-M4 (§7.2) -/
theorem security_matches_auth_mode (bearerOn : Bool) (allowPublic : List Tok) (h : Tok)
    (m : HttpMeth) (mode : MvcAuthMode) (view : ApiAuthView)
    (hv : deriveAuthView bearerOn allowPublic h m mode = some view) :
    (mode = .bearer → view = .authBearer ∧ secSchemeOf view = .bearerJwt) ∧
    (mode = .session → (view = .authSession ∧ secSchemeOf view = .sessionCookie) ∨
                       (view = .authPublic ∧ secSchemeOf view = .secNone)) := by
  unfold deriveAuthView at hv; cases mode with
  | bearer =>
    dsimp only at hv; cases ha : allowPublic.contains h with
    | true => rw [ha] at hv; simp at hv
    | false =>
      rw [ha] at hv; simp only [Bool.false_eq_true, reduceIte] at hv; cases hb : bearerOn with
      | false => rw [hb] at hv; simp at hv
      | true =>
        rw [hb] at hv; simp only [reduceIte, Option.some.injEq] at hv; subst hv
        exact ⟨fun _ => ⟨rfl, rfl⟩, fun h => (by cases h)⟩
  | session =>
    dsimp only at hv; cases ha : allowPublic.contains h with
    | false =>
      rw [ha] at hv; simp only [Bool.false_eq_true, reduceIte, Option.some.injEq] at hv; subst hv
      exact ⟨fun h => (by cases h), fun _ => Or.inl ⟨rfl, rfl⟩⟩
    | true =>
      rw [ha] at hv; simp only [reduceIte] at hv; cases hs : isSafeHttpMeth m with
      | false => rw [hs] at hv; simp at hv
      | true =>
        rw [hs] at hv; simp only [reduceIte, Option.some.injEq] at hv; subst hv
        exact ⟨fun h => (by cases h), fun _ => Or.inr ⟨rfl, rfl⟩⟩
theorem bearer_never_public (bearerOn : Bool) (allowPublic : List Tok) (h : Tok) (m : HttpMeth) :
    deriveAuthView bearerOn allowPublic h m .bearer ≠ some .authPublic := by
  intro hv; have h1 := (security_matches_auth_mode bearerOn allowPublic h m .bearer .authPublic hv).1 rfl; cases h1.1
theorem unsafe_session_never_public (bearerOn : Bool) (allowPublic : List Tok) (h : Tok) (m : HttpMeth)
    (hunsafe : isSafeHttpMeth m = false) :
    deriveAuthView bearerOn allowPublic h m .session ≠ some .authPublic := by
  intro hv; unfold deriveAuthView at hv; cases ha : allowPublic.contains h with
  | false => rw [ha] at hv; simp at hv | true => rw [ha, hunsafe] at hv; simp at hv
theorem public_only_safe_allowlisted (bearerOn : Bool) (allowPublic : List Tok) (h : Tok)
    (m : HttpMeth) (mode : MvcAuthMode)
    (hpub : deriveAuthView bearerOn allowPublic h m mode = some .authPublic) :
    mode = .session ∧ isSafeHttpMeth m = true ∧ allowPublic.contains h = true := by
  unfold deriveAuthView at hpub; cases mode with
  | bearer =>
    cases ha : allowPublic.contains h with
    | true => rw [ha] at hpub; simp at hpub
    | false => rw [ha] at hpub; simp only [Bool.false_eq_true, reduceIte] at hpub; cases bearerOn <;> simp at hpub
  | session =>
    cases ha : allowPublic.contains h with
    | false => rw [ha] at hpub; simp at hpub
    | true =>
      rw [ha] at hpub; simp only [reduceIte] at hpub; cases hs : isSafeHttpMeth m with
      | false => rw [hs] at hpub; simp at hpub | true => exact (.intro rfl (.intro rfl rfl))
theorem unsafe_json_session_ops_require_csrf_header
    (allRoutes : List RouteSpec) (bearerOn includeHtml : Bool) (allowPublic : List Tok)
    (r : RouteSpec) (op : BuiltOp)
    (hb : buildOneOp allRoutes bearerOn includeHtml allowPublic r = some op)
    (hauth : op.authView = .authSession) (hunsafe : isSafeHttpMeth op.meth = false)
    (hjson : op.fmt = .json) :
    csrfHeaderTok ∈ op.reqHeaders := by
  unfold buildOneOp at hb; cases hsh : shapeMediaStatusOk includeHtml r.meth r.status r.media r.respShape with
  | false => rw [hsh] at hb; simp at hb
  | true =>
    rw [hsh] at hb; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hb
    cases hv : deriveAuthView bearerOn allowPublic r.handler r.meth r.authMode with
    | none => rw [hv] at hb; cases hb
    | some view =>
      rw [hv] at hb; injection hb with hop; subst hop; simp only at hauth hunsafe hjson; unfold csrfRequiredHeaders
      simp [hauth, hunsafe, hjson]
private theorem buildOpsAux_mem_pair (allRoutes : List RouteSpec) (bearerOn includeHtml : Bool)
    (allowPublic : List Tok) :
    ∀ (rs : List RouteSpec) (ops : List BuiltOp),
      buildOpsAux allRoutes bearerOn includeHtml allowPublic rs = some ops →
      ∀ op ∈ ops, ∃ r ∈ rs, buildOneOp allRoutes bearerOn includeHtml allowPublic r = some op
  | [], ops, h => by
    unfold buildOpsAux at h; injection h with heq; subst heq
    intro _ hm; cases hm
  | r :: rs, ops, h => by
    unfold buildOpsAux at h
    cases h1 : buildOneOp allRoutes bearerOn includeHtml allowPublic r with
    | none => rw [h1] at h; cases h
    | some op1 =>
      rw [h1] at h
      cases h2 : buildOpsAux allRoutes bearerOn includeHtml allowPublic rs with
      | none => rw [h2] at h; cases h
      | some rest =>
        rw [h2] at h; injection h with heq; subst heq
        intro op hm
        simp only [List.mem_cons] at hm
        rcases hm with rfl | htail
        · exact ⟨r, List.mem_cons_self .., h1⟩
        · rcases buildOpsAux_mem_pair allRoutes bearerOn includeHtml allowPublic rs rest h2 op htail with ⟨r', hr', hb'⟩
          exact ⟨r', List.mem_cons_of_mem _ hr', hb'⟩
theorem resp_shape_preserved (models : List (Tok × List Col)) (extra : List Schema)
    (routes : List RouteSpec) (bearerOn includeHtml : Bool) (allowPublic : List Tok)
    (spec : BuiltSpec)
    (hbuild : mvcOpenApiBuild models extra routes bearerOn includeHtml allowPublic = some spec) :
    ∀ op ∈ spec.ops, ∃ r ∈ routes, op.handler = r.handler ∧ op.respShape = r.respShape := by
  unfold mvcOpenApiBuild at hbuild; dsimp only at hbuild; cases ha : auditOk models extra with
  | false => rw [ha] at hbuild; simp at hbuild
  | true =>
    rw [ha] at hbuild; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbuild
    cases hn : schemaNamesOk models extra with
    | false => rw [hn] at hbuild; simp at hbuild
    | true =>
      rw [hn] at hbuild; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbuild
      cases hops : buildOpsAux routes bearerOn includeHtml allowPublic routes with
      | none => rw [hops] at hbuild; cases hbuild
      | some ops =>
        rw [hops] at hbuild; dsimp only at hbuild; split at hbuild; (. cases hbuild)
        · split at hbuild
          · injection hbuild with hs; subst hs
            intro op hop
            rcases buildOpsAux_mem_pair routes bearerOn includeHtml allowPublic routes ops hops op hop with ⟨r, hr, hb⟩
            unfold buildOneOp at hb; cases hsh : shapeMediaStatusOk includeHtml r.meth r.status r.media r.respShape with
            | false => rw [hsh] at hb; simp at hb
            | true =>
              rw [hsh] at hb; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hb
              cases hv : deriveAuthView bearerOn allowPublic r.handler r.meth r.authMode with
              | none => rw [hv] at hb; cases hb
              | some view =>
                rw [hv] at hb; injection hb with hEq; subst hEq; exact (.intro r (.intro hr (.intro rfl rfl)))
          · cases hbuild
theorem shape_media_status_consistent (models : List (Tok × List Col)) (extra : List Schema)
    (routes : List RouteSpec) (bearerOn includeHtml : Bool) (allowPublic : List Tok)
    (spec : BuiltSpec)
    (hbuild : mvcOpenApiBuild models extra routes bearerOn includeHtml allowPublic = some spec) :
    ∀ op ∈ spec.ops,
      200 ≤ op.status ∧ op.status < 300 ∧
      ((op.status = 204 ∨ op.status = 205 ∨ op.meth = .hHead) → op.respShape = .shapeNone) ∧
      (op.respShape = .html → op.media = textHtmlTok ∧ includeHtml = true) := by
  unfold mvcOpenApiBuild at hbuild; dsimp only at hbuild; cases ha : auditOk models extra with
  | false => rw [ha] at hbuild; simp at hbuild
  | true =>
    rw [ha] at hbuild; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbuild
    cases hn : schemaNamesOk models extra with
    | false => rw [hn] at hbuild; simp at hbuild
    | true =>
      rw [hn] at hbuild; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbuild
      cases hops : buildOpsAux routes bearerOn includeHtml allowPublic routes with
      | none => rw [hops] at hbuild; cases hbuild
      | some ops =>
        rw [hops] at hbuild; dsimp only at hbuild; split at hbuild; (. cases hbuild)
        · split at hbuild
          · injection hbuild with hs; subst hs
            intro op hop
            rcases buildOpsAux_mem_pair routes bearerOn includeHtml allowPublic routes ops hops op hop with ⟨r, _, hb⟩
            unfold buildOneOp at hb; cases hsh : shapeMediaStatusOk includeHtml r.meth r.status r.media r.respShape with
            | false => rw [hsh] at hb; simp at hb
            | true =>
              rw [hsh] at hb; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hb
              cases hv : deriveAuthView bearerOn allowPublic r.handler r.meth r.authMode with
              | none => rw [hv] at hb; cases hb
              | some view =>
                rw [hv] at hb; injection hb with hEq; subst hEq; unfold shapeMediaStatusOk at hsh
                cases h2 : (decide (200 ≤ r.status) && decide (r.status < 300)) with
                | false => rw [h2] at hsh; simp at hsh
                | true =>
                  rw [h2] at hsh; simp only [Bool.not_true, Bool.false_eq_true, reduceIte] at hsh
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
                  refine ⟨h2.1, h2.2, ?_, ?_⟩
                  · intro hbodyless
                    dsimp only at hbodyless
                    have hbl : ((r.status == 204) || (r.status == 205) || (r.meth == .hHead)) = true := by
                      rcases hbodyless with h204 | h205 | hhd; (. simp [h204]); (. simp [h205]); (. simp [hhd])
                    rw [hbl] at hsh; simp only [reduceIte, Bool.and_eq_true, beq_iff_eq] at hsh; exact hsh.1
                  · intro hhtml
                    dsimp only at hhtml; cases hbl : ((r.status == 204) || (r.status == 205) || (r.meth == .hHead)) with
                    | true =>
                      rw [hbl] at hsh; simp only [reduceIte, Bool.and_eq_true, beq_iff_eq] at hsh
                      rw [hhtml] at hsh; cases hsh.1
                    | false =>
                      rw [hbl] at hsh; simp only [Bool.false_eq_true, reduceIte] at hsh
                      rw [hhtml] at hsh; simp only [Bool.and_eq_true, beq_iff_eq] at hsh; exact (.intro hsh.2 hsh.1)
          · cases hbuild
theorem build_ok_implies_validate_ok (models : List (Tok × List Col)) (extra : List Schema)
    (routes : List RouteSpec) (bearerOn includeHtml : Bool) (allowPublic : List Tok)
    (spec : BuiltSpec)
    (hbuild : mvcOpenApiBuild models extra routes bearerOn includeHtml allowPublic = some spec) :
    validateSpecOk spec = true := by
  unfold mvcOpenApiBuild at hbuild; dsimp only at hbuild; cases ha : auditOk models extra with
  | false => rw [ha] at hbuild; simp at hbuild
  | true =>
    rw [ha] at hbuild; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbuild
    cases hn : schemaNamesOk models extra with
    | false => rw [hn] at hbuild; simp at hbuild
    | true =>
      rw [hn] at hbuild; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbuild
      cases hops : buildOpsAux routes bearerOn includeHtml allowPublic routes with
      | none => rw [hops] at hbuild; cases hbuild
      | some ops =>
        rw [hops] at hbuild; dsimp only at hbuild; split at hbuild; (. cases hbuild)
        · cases hv : validateSpecOk ⟨_, ops⟩ with
          | false => rw [hv] at hbuild; simp at hbuild
          | true => rw [hv] at hbuild; simp only [reduceIte, Option.some.injEq] at hbuild; subst hbuild; exact hv
theorem op_ids_unique (models : List (Tok × List Col)) (extra : List Schema)
    (routes : List RouteSpec) (bearerOn includeHtml : Bool) (allowPublic : List Tok)
    (spec : BuiltSpec)
    (hbuild : mvcOpenApiBuild models extra routes bearerOn includeHtml allowPublic = some spec) :
    ((spec.ops.map BuiltOp.opId).map lowerL).Nodup := by
  have hv := build_ok_implies_validate_ok models extra routes bearerOn includeHtml allowPublic spec hbuild
  unfold validateSpecOk at hv; simp only [Bool.and_eq_true] at hv
  exact (nodupCI_iff_nodup (spec.ops.map BuiltOp.opId)).mp hv.1.2
/-! ### Non-vacuity witness for W7-M4 -/
def sampleUserCols : List Col :=
  [⟨['i', 'd'], .pub, false, false⟩,
   ⟨['e', 'm', 'a', 'i', 'l'], .priv, true, true⟩,
   ⟨['p', 'a', 's', 's', 'w', 'o', 'r', 'd', '_', 'h', 'a', 's', 'h'], .secret, false, false⟩]
def sampleUserName : Tok := ['U', 's', 'e', 'r']
def sampleRoutes : List RouteSpec :=
  [⟨['U', 's', 'e', 'r', 's', '_', 'u', 'p', 'd', 'a', 't', 'e'], .hPatch, .session, .json, 200, appJsonTok, .jsonObject sampleUserName⟩,
   ⟨['U', 's', 'e', 'r', 's', '_', 'u', 'p', 'd', 'a', 't', 'e'], .hPut, .session, .json, 200, appJsonTok, .jsonObject sampleUserName⟩]
theorem openapi_witness :
    (mvcOpenApiBuild [(sampleUserName, sampleUserCols)] [] sampleRoutes true false []).isSome = true ∧
    auditOk [(sampleUserName, sampleUserCols)] [⟨['L', 'e', 'a', 'k'], [['P', 'a', 's', 's', 'w', 'o', 'r', 'd', '_', 'H', 'a', 's', 'h']], []⟩] = false := by
  exact ⟨by decide, by decide⟩
end OpenApiSecretExclusionSoundness
/-! ## Shared Vector Entrypoints (used by the generated `vec_<n>` theorems from `tests/web/w7_vectors.sexp`) -/
namespace VectorHelpers
open BreachCompressionSoundness
open GcraRateLimitSoundness
open BoundedCacheEvictionSoundness
open OpenApiSecretExclusionSoundness
def vEligible (pol : Policy) (minB maxB : Nat)
    (legacySensitive markerFound proxyAuth noTransform deferredHtml ccPrivate ccNoStore isHtml : Bool)
    (meth : Meth) (bodylessStatus hasRange preEncoded compressibleMime : Bool) (len : Nat) : Bool :=
  eligible pol minB maxB
    { legacySensitive, markerFound, proxyAuth, noTransform, deferredHtml,
      ccPrivate, ccNoStore, isHtml, meth, bodylessStatus, hasRange, preEncoded,
      compressibleMime, len }
def vPrefixMatch (pfx path : Tok) : Bool :=
  pathPrefixMatch pfx path
def vVaryMerge (ts add : List Tok) : List Tok :=
  varyMerge ts add
def vAeNegotiate (ae : List (Coding × Nat)) (wq : Option Nat) (offered : List Coding) (oversize : Bool) : Coding :=
  aeNegotiate ae wq offered oversize
def vHeadSelect (routePol : Policy) (certified : Bool) (meth : Meth) (hasTag : Bool)
    (ifMatch ifNoneMatch : IfList) (hasSetCookie : Bool) (extraBlocked : Bool)
    (etagMode : EtagMode) (cgenOn : Bool) : Nat × Bool × Bool :=
  let rk : RouteKey := ⟨['G', 'E', 'T'], ['/', 'i', 't', 'e', 'm']⟩
  let rs : CompressRouteSet :=
    { routes := [⟨['/', 'i', 't', 'e', 'm'], routePol, [rk]⟩],
      headCertified := if certified then [rk] else [],
      sessionRoutes := [] }
  let tag : Etag := ⟨false, ['t', '1']⟩
  let inp : SelectInput :=
    { rs := rs, path := ['/', 'i', 't', 'e', 'm'], route := some rk, extraBlocked := extraBlocked,
      minB := 64, maxB := 4096, cgenMaxBytes := 4096, etagMode := etagMode,
      cgen := if cgenOn then some .genStrong else none,
      ae := [(.gzip, 1000)], wq := none, offered := [.gzip], aeOversize := false,
      ifMatch := ifMatch, ifNoneMatch := ifNoneMatch, status := 200, bodySource := .bytes,
      resp := { legacySensitive := false, markerFound := false, proxyAuth := false,
                noTransform := false, deferredHtml := false, ccPrivate := false,
                ccNoStore := false, isHtml := false, meth := meth, bodylessStatus := false,
                hasRange := false, preEncoded := false, compressibleMime := true, len := 512 },
      handlerTag := if hasTag then some tag else none,
      genStrongTag := ⟨false, ['g', '1']⟩, genWeakTag := ⟨true, ['w', '1']⟩,
      variantTag := ⟨false, ['v', '1']⟩, encodeSmaller := true,
      hasSetCookie := hasSetCookie,
      cacheControls := [['p', 'u', 'b', 'l', 'i', 'c']],
      cookies := if hasSetCookie then [['s', 'i', 'd', '=', '1']] else [],
      varyHeaders := [] }
  let res := compressSelect inp
  (res.status, res.etag.isSome, res.coding.isSome)
def vReqDecode (lines : List (List Tok)) (bodyLen simOut : Nat) : Nat :=
  let cfg : ReqDecodeCfg :=
    { maxCompressedBytes := 1024, maxDecodedBytes := 4096, maxRatio := 10,
      allow := [.gzip, .deflate, .zstd],
      hMaxCompLo := by decide, hMaxCompHi := by decide,
      hMaxDecLo := by decide, hMaxDecHi := by decide,
      hMaxRatioLo := by decide, hMaxRatioHi := by decide }
  match reqDecode cfg lines bodyLen (fun _ _ => some simOut) with
  | .pass => 0
  | .decoded _ => 200
  | .reject st _ => st
def vGcra (tNs burst tat now c : Int) : Int :=
  if h : 0 < tNs ∧ 0 < burst ∧ tNs * burst ≤ 2 ^ 52 then
    let p : Params := ⟨tNs, burst, h.1, h.2.1, h.2.2⟩
    match gcra p tat now c with
    | .invalid => -1
    | .deny => -2
    | .allow nt => nt
  else -3
def vIdleEq (tNs burst tat now c : Int) : Bool :=
  if h : 0 < tNs ∧ 0 < burst ∧ tNs * burst ≤ 2 ^ 52 then
    let p : Params := ⟨tNs, burst, h.1, h.2.1, h.2.2⟩
    gcra p tat now c == gcra p now now c
  else false
def vReclaimOtherTenant (now : Int) : Bool × Nat :=
  let p : Params := ⟨100, 2, by decide, by decide, by decide⟩
  let t0 : Table Nat Nat :=
    { hw := now,
      res := [(1, now + 500), (2, now - 10)],
      part := fun _ => true,
      tenant := fun k => if k == 2 then some 2 else some 1,
      partCap := fun _ => 2,
      tenantCap := 1,
      ovf := fun _ _ => 0,
      idx := fun k => k % 4 }
  let afterRec := canStore (reclaimPart t0 true now) 3
  let t1 := (GcraRateLimitSoundness.check p t0 ⟨3, now, 1⟩).1
  (afterRec, tenantCount t1 1)
def vSprayPreservesLive (now : Int) : Option Int :=
  let p : Params := ⟨100, 2, by decide, by decide, by decide⟩
  let t0 : Table Nat Nat :=
    { hw := now,
      res := [(1, now + 500)],
      part := fun _ => true,
      tenant := fun _ => none,
      partCap := fun _ => 1,
      tenantCap := 1,
      ovf := fun _ _ => 0,
      idx := fun k => k % 4 }
  let ops : List (Op Nat) := [⟨2, now + 10, 1⟩, ⟨3, now + 20, 1⟩, ⟨4, now + 30, 1⟩]
  (run p t0 ops).res.lookup 1
def vShardDomination (t1 t2 t3 queryNow : Int) : Bool :=
  let p : Params := ⟨100, 2, by decide, by decide, by decide⟩
  let t0 : Table Nat Nat :=
    { hw := 0, res := [], part := fun _ => true, tenant := fun _ => none,
      partCap := fun _ => 1, tenantCap := 1, ovf := fun _ _ => 0, idx := fun _ => 0 }
  let ops : List (Op Nat) := [⟨1, t1, 1⟩, ⟨2, t2, 1⟩, ⟨1, t3, 1⟩]
  let tEnd := run p t0 ops
  let refEnd := refTat p 0 (admittedOf p t0 1 ops)
  decide (max refEnd queryNow ≤ eff tEnd 1 queryNow)
def vShardCaps (cap shards pct : Nat) : Nat × Nat :=
  (shardPrincipalCap cap shards pct, shardNetworkCap cap shards pct)
def vRateKeyDistinct (t1 i1 p1 t2 i2 p2 : List UInt8) : Bool :=
  rateKeyEncode ⟨.keyPrincipal, t1, i1, p1⟩ != rateKeyEncode ⟨.keyPrincipal, t2, i2, p2⟩
def vEmptyPeerClass (mode : RateKeyMode) (prinVerified : Bool) (prin : Tok) (clientTrusted : Bool) : RateKeyClass :=
  deriveKeyClass mode ⟨[], prin, prinVerified, false, true, clientTrusted⟩
def vS3FifoRound1 : Nat × Nat × Nat :=
  let e : CacheEntry := ⟨[97], [116], [110], [118], 1, 10000, 0, .small, 0⟩
  let s0 : CacheState := ⟨[e], [⟨[97], 0⟩], [], [], [⟨[116], [110], 0, 1⟩], 1⟩
  match evictStep sampleCacheCfg s0 100 with
  | none => (Phi s0, 99, 99)
  | some s1 =>
    match evictStep sampleCacheCfg s1 100 with
    | none => (Phi s0, Phi s1, 99)
    | some s2 => (Phi s0, Phi s1, Phi s2)
def vSmallShardGhost (ghostEnts keyLen : Nat) : Nat :=
  let cfg : CacheCfg :=
    { maxEntries := 8, maxBytes := 4096, maxValueBytes := 64, maxKeyBytes := 64,
      smallPct := 10, ghostEntries := min ghostEnts 8, maxTtlMs := 60000,
      hMaxEntries := by decide, hMaxBytes := by decide, hMaxVal := by decide,
      hMaxKey := by decide, hSmallLo := by decide, hSmallHi := by decide,
      hGhostLe := Nat.min_le_right _ _, hMaxTtl := by decide, hFit := by decide }
  (insertGhost cfg [] (List.replicate keyLen 97)).length
/-- Two different keys in the same namespace, starting from empty. Both puts must succeed. -/
def vCacheEvictBounds (maxEntries valLen : Nat) : Nat × Nat :=
  let cfg : CacheCfg :=
    { sampleCacheCfg with
      maxEntries := max 1 maxEntries
      maxValueBytes := 2048
      ghostEntries := 1
      hMaxEntries := Nat.le_max_left 1 maxEntries
      hMaxVal := by decide
      hGhostLe := Nat.le_max_left 1 maxEntries
      hFit := by decide }
  let val := List.replicate valLen 120
  let p1 := cachePut cfg emptyState ⟨[116], [110], [97]⟩ val 1000 100 8
  let p2 := cachePut cfg p1.2 ⟨[116], [110], [98]⟩ val 1000 101 8
  if p1.1 = .ok ∧ p2.1 = .ok then (p2.2.entries.length, retainedBytes p2.2) else (0, 0)
/-- Attempt actual ghost insertion into an empty reserve. -/
def vGhostTooBig (maxBytes keyLen : Nat) : Nat :=
  let cfg : CacheCfg := { sampleCacheCfg with
    maxBytes := max 4096 maxBytes
    hMaxBytes := Nat.le_max_left 4096 maxBytes
    hFit := by
      change 2 * 64 + 64 + ENTRY_OVERHEAD + NS_OVERHEAD ≤ max 4096 maxBytes - max 4096 maxBytes / 8
      unfold ENTRY_OVERHEAD NS_OVERHEAD
      omega }
  (insertGhost cfg [] (List.replicate keyLen 97)).length
private def vSingleEntryCacheCfg : CacheCfg :=
  { sampleCacheCfg with
    maxEntries := 1
    ghostEntries := 1
    hMaxEntries := by decide
    hGhostLe := by decide }
/-- A replace keeps its queue and frequency. One step drops its stale slot and returns busy;
    then promotion and another get allow a main-queue decrement on the next budget-one put. -/
def vCacheBusyTrace : Bool :=
  let cfg := vSingleEntryCacheCfg
  let a : CacheKey := ⟨[116], [110], [97]⟩
  let b : CacheKey := ⟨[116], [110], [98]⟩
  let first := cachePut cfg emptyState a [1] 1000 100 0
  let touched := (cacheGet first.2 a 100).2
  let replaced := cachePut cfg touched a [2] 1000 101 0
  let popped := cachePut cfg replaced.2 b [3] 1000 102 1
  decide (first.1 = .ok ∧ replaced.1 = .ok ∧ replaced.2.qS.length = 2 ∧ Phi replaced.2 = 3 ∧
    popped.1 = .busy ∧ popped.2.qS.length = 1 ∧ Phi popped.2 = 2) &&
  match evictStep cfg popped.2 103 with
  | none => false
  | some promoted =>
    let m := (cacheGet (cacheGet promoted a 103).2 a 103).2
    let pending := cachePut cfg m b [3] 1000 104 1
    decide (promoted.qS = [] ∧ promoted.qM.length = 1 ∧ Phi m = 3 ∧ pending.1 = .busy ∧
      Phi pending.2 = 2 ∧ (findEntry pending.2.entries (cacheKeyEncode a)).map CacheEntry.freq = some 1)
/-- Ghost trimming drops the oldest ghost as a third sequential put evicts the second entry. -/
def vCacheGhostTrim : Bool :=
  let cfg := vSingleEntryCacheCfg
  let a : CacheKey := ⟨[116], [110], [97]⟩
  let b : CacheKey := ⟨[116], [110], [98]⟩
  let c : CacheKey := ⟨[116], [110], [99]⟩
  let p1 := cachePut cfg emptyState a [1] 1000 100 2
  let p2 := cachePut cfg p1.2 b [2] 1000 101 2
  let p3 := cachePut cfg p2.2 c [3] 1000 102 2
  decide (p2.1 = .ok ∧ p2.2.qG = [⟨cacheKeyEncode a⟩] ∧
    p3.1 = .ok ∧ p3.2.qG = [⟨cacheKeyEncode b⟩])
def vCachePutGet (valLen ttlMs : Nat) (putNow getNow : Int) : Nat :=
  let k : CacheKey := ⟨[116], [110], [107]⟩
  let val := List.replicate valLen 120
  match cachePut sampleCacheCfg emptyState k val ttlMs putNow 16 with
  | (.ok, s1) =>
    match (cacheGet s1 k getNow).1 with
    | .hit _ => 0
    | .miss => 1
    | .badClock => 4
  | (.tooLarge, _) => 2
  | (.badTtl, _) => 3
  | (.badClock, _) => 4
  | (.badKey, _) => 5
  | (.busy, _) => 6
def vCachePurgeGet (reputAfter : Bool) : Nat :=
  let k : CacheKey := ⟨[116], [110], [107]⟩
  let s1 := (cachePut sampleCacheCfg emptyState k [118] 1000 100 16).2
  let s2 := cachePurgeNs s1 [116] [110]
  let s3 := if reputAfter then (cachePut sampleCacheCfg s2 k [119] 1000 101 16).2 else s2
  match (cacheGet s3 k 102).1 with
  | .hit _ => 0
  | .miss => 1
  | .badClock => 4
def vCacheKeyRoundtrip (t ns k : List UInt8) : Bool :=
  cacheKeyDecode (cacheKeyEncode ⟨t, ns, k⟩) == some ⟨t, ns, k⟩
def vCacheKeyDistinct (t1 ns1 k1 t2 ns2 k2 : List UInt8) : Bool :=
  cacheKeyEncode ⟨t1, ns1, k1⟩ != cacheKeyEncode ⟨t2, ns2, k2⟩
def vCacheKeyDecodeBad (raw : List UInt8) : Bool :=
  (cacheKeyDecode raw).isNone
def vCondEval (m : Meth) (im inm : IfList) (st : CondState) : CondOutcome :=
  condEval m im inm st
def vWritePlan (ident : TableIdentity) (im inm : IfList) (obs : CondObserved) : CondWritePlan :=
  condWritePlan ident im inm obs
def vWriteErrStatus (e : WriteErrKind) : Nat :=
  condWriteErrorStatus e
def vSecretExcluded (cols : List Col) (secName : Tok) : Bool :=
  !((apiFields cols).map Col.name).contains secName &&
  !((respFields cols).map Col.name).contains secName &&
  !((createFields cols).map Col.name).contains secName &&
  !((updateFields cols).map Col.name).contains secName
def vAuditExtra (models : List (Tok × List Col)) (extra : List Schema) : Bool :=
  auditOk models extra
def vRespRefAudit (models : List (Tok × List Col)) (extra : List Schema) (respSchemas : List Tok) : Bool :=
  let allS := (models.flatMap (fun m => generated m.1 m.2)) ++ [⟨mvcValErrTok, [], []⟩] ++ extra
  respRefAuditOk models allS respSchemas (allS.length + 1)
def vSchemaNamesOk (models : List (Tok × List Col)) (extra : List Schema) : Bool :=
  schemaNamesOk models extra
def vAuthView (bearerOn : Bool) (allowPublic : List Tok) (handler : Tok)
    (m : HttpMeth) (mode : MvcAuthMode) : Option ApiAuthView :=
  deriveAuthView bearerOn allowPublic handler m mode
def vShapeMediaOk (includeHtml : Bool) (m : HttpMeth) (status : Nat)
    (media : Tok) (shape : OaRespShape) : Bool :=
  shapeMediaStatusOk includeHtml m status media shape
def vPatchPutOpIds (handler : Tok) : Tok × Tok :=
  let r1 : RouteSpec := ⟨handler, .hPatch, .session, .json, 200, appJsonTok, .shapeNone⟩
  let r2 : RouteSpec := ⟨handler, .hPut, .session, .json, 200, appJsonTok, .shapeNone⟩
  (computeOpId [r1, r2] r1, computeOpId [r1, r2] r2)
end VectorHelpers
end AlienWebWave7Safety
-- Capacity vectors reduce byte lists of up to 2,000 elements in the kernel.
set_option maxRecDepth 8192
-- BEGIN GENERATED W7 VECTORS
theorem vec_1 : AlienWebWave7Safety.VectorHelpers.vEligible AlienWebWave7Safety.BreachCompressionSoundness.Policy.publicRoute 64 4096 true false false false false false false false AlienWebWave7Safety.BreachCompressionSoundness.Meth.mGet false false false true 1024 = false := by decide
theorem vec_2 : AlienWebWave7Safety.VectorHelpers.vEligible AlienWebWave7Safety.BreachCompressionSoundness.Policy.publicRoute 64 4096 false true false false false false false false AlienWebWave7Safety.BreachCompressionSoundness.Meth.mGet false false false true 1024 = false := by decide
theorem vec_3 : AlienWebWave7Safety.VectorHelpers.vEligible AlienWebWave7Safety.BreachCompressionSoundness.Policy.explicitNoSecrets 64 4096 false true false false false false false false AlienWebWave7Safety.BreachCompressionSoundness.Meth.mGet false false false true 1024 = false := by decide
theorem vec_4 : AlienWebWave7Safety.VectorHelpers.vEligible AlienWebWave7Safety.BreachCompressionSoundness.Policy.publicRoute 64 4096 false false false true false false false false AlienWebWave7Safety.BreachCompressionSoundness.Meth.mGet false false false true 1024 = false := by decide
theorem vec_5 : AlienWebWave7Safety.VectorHelpers.vEligible AlienWebWave7Safety.BreachCompressionSoundness.Policy.publicRoute 64 4096 false false false false true false false false AlienWebWave7Safety.BreachCompressionSoundness.Meth.mGet false false false true 1024 = false := by decide
theorem vec_6 : AlienWebWave7Safety.VectorHelpers.vEligible AlienWebWave7Safety.BreachCompressionSoundness.Policy.publicRoute 64 4096 false false false false false false false true AlienWebWave7Safety.BreachCompressionSoundness.Meth.mGet false false false true 1024 = true := by decide
theorem vec_7 : AlienWebWave7Safety.VectorHelpers.vEligible AlienWebWave7Safety.BreachCompressionSoundness.Policy.explicitNoSecrets 64 4096 false false false false false false false true AlienWebWave7Safety.BreachCompressionSoundness.Meth.mGet false false false true 1024 = false := by decide
theorem vec_8 : AlienWebWave7Safety.VectorHelpers.vEligible AlienWebWave7Safety.BreachCompressionSoundness.Policy.explicitNoSecrets 64 4096 false false false false false true false false AlienWebWave7Safety.BreachCompressionSoundness.Meth.mGet false false false true 1024 = true := by decide
theorem vec_9 : AlienWebWave7Safety.VectorHelpers.vEligible AlienWebWave7Safety.BreachCompressionSoundness.Policy.publicRoute 64 4096 false false false false false false false false AlienWebWave7Safety.BreachCompressionSoundness.Meth.mGet false true false true 1024 = false := by decide
theorem vec_10 : AlienWebWave7Safety.VectorHelpers.vEligible AlienWebWave7Safety.BreachCompressionSoundness.Policy.publicRoute 64 4096 false false false false false false false false AlienWebWave7Safety.BreachCompressionSoundness.Meth.headWithBody false false false true 1024 = true := by decide
theorem vec_11 : AlienWebWave7Safety.VectorHelpers.vEligible AlienWebWave7Safety.BreachCompressionSoundness.Policy.publicRoute 64 4096 false false false false false false false false AlienWebWave7Safety.BreachCompressionSoundness.Meth.headBodyless false false false true 1024 = false := by decide
theorem vec_12 : AlienWebWave7Safety.VectorHelpers.vPrefixMatch ['/', 'p', 'u', 'b', 'l', 'i', 'c'] ['/', 'p', 'u', 'b', 'l', 'i', 'c', '-', 'a', 'd', 'm', 'i', 'n'] = false := by decide
theorem vec_13 : AlienWebWave7Safety.VectorHelpers.vPrefixMatch ['/', 'p', 'u', 'b', 'l', 'i', 'c'] ['/', 'p', 'u', 'b', 'l', 'i', 'c', '/', 'd', 'o', 'c', 's'] = true := by decide
theorem vec_14 : AlienWebWave7Safety.VectorHelpers.vVaryMerge [['O', 'r', 'i', 'g', 'i', 'n'], ['*']] [['A', 'c', 'c', 'e', 'p', 't', '-', 'E', 'n', 'c', 'o', 'd', 'i', 'n', 'g']] = [['*']] := by decide
theorem vec_15 : AlienWebWave7Safety.VectorHelpers.vVaryMerge [['O', 'r', 'i', 'g', 'i', 'n'], ['a', 'c', 'c', 'e', 'p', 't', '-', 'e', 'n', 'c', 'o', 'd', 'i', 'n', 'g'], ['O', 'R', 'I', 'G', 'I', 'N']] [['A', 'c', 'c', 'e', 'p', 't', '-', 'E', 'n', 'c', 'o', 'd', 'i', 'n', 'g']] = [['O', 'r', 'i', 'g', 'i', 'n'], ['a', 'c', 'c', 'e', 'p', 't', '-', 'e', 'n', 'c', 'o', 'd', 'i', 'n', 'g']] := by decide
theorem vec_16 : AlienWebWave7Safety.VectorHelpers.vAeNegotiate [(AlienWebWave7Safety.BreachCompressionSoundness.Coding.gzip, 1000), (AlienWebWave7Safety.BreachCompressionSoundness.Coding.gzip, 0)] none [AlienWebWave7Safety.BreachCompressionSoundness.Coding.gzip] false = AlienWebWave7Safety.BreachCompressionSoundness.Coding.identity := by decide
theorem vec_17 : AlienWebWave7Safety.VectorHelpers.vAeNegotiate [(AlienWebWave7Safety.BreachCompressionSoundness.Coding.identity, 0)] none [AlienWebWave7Safety.BreachCompressionSoundness.Coding.gzip] false = AlienWebWave7Safety.BreachCompressionSoundness.Coding.identity := by decide
theorem vec_18 : AlienWebWave7Safety.VectorHelpers.vAeNegotiate [(AlienWebWave7Safety.BreachCompressionSoundness.Coding.gzip, 1000), (AlienWebWave7Safety.BreachCompressionSoundness.Coding.br, 1000), (AlienWebWave7Safety.BreachCompressionSoundness.Coding.zstd, 1000)] none [AlienWebWave7Safety.BreachCompressionSoundness.Coding.gzip, AlienWebWave7Safety.BreachCompressionSoundness.Coding.zstd, AlienWebWave7Safety.BreachCompressionSoundness.Coding.br] false = AlienWebWave7Safety.BreachCompressionSoundness.Coding.br := by decide
theorem vec_19 : AlienWebWave7Safety.VectorHelpers.vHeadSelect AlienWebWave7Safety.BreachCompressionSoundness.Policy.never true AlienWebWave7Safety.BreachCompressionSoundness.Meth.headBodyless true AlienWebWave7Safety.BreachCompressionSoundness.IfList.absent (AlienWebWave7Safety.BreachCompressionSoundness.IfList.tags [(AlienWebWave7Safety.BreachCompressionSoundness.Etag.mk false ['t', '1'])]) false false AlienWebWave7Safety.BreachCompressionSoundness.EtagMode.weaken false = (304, true, false) := by decide
theorem vec_20 : AlienWebWave7Safety.VectorHelpers.vHeadSelect AlienWebWave7Safety.BreachCompressionSoundness.Policy.never true AlienWebWave7Safety.BreachCompressionSoundness.Meth.headBodyless false AlienWebWave7Safety.BreachCompressionSoundness.IfList.absent AlienWebWave7Safety.BreachCompressionSoundness.IfList.star false false AlienWebWave7Safety.BreachCompressionSoundness.EtagMode.weaken false = (200, false, false) := by decide
theorem vec_21 : AlienWebWave7Safety.VectorHelpers.vHeadSelect AlienWebWave7Safety.BreachCompressionSoundness.Policy.never true AlienWebWave7Safety.BreachCompressionSoundness.Meth.mGet false AlienWebWave7Safety.BreachCompressionSoundness.IfList.absent AlienWebWave7Safety.BreachCompressionSoundness.IfList.star false false AlienWebWave7Safety.BreachCompressionSoundness.EtagMode.weaken false = (304, false, false) := by decide
theorem vec_22 : AlienWebWave7Safety.VectorHelpers.vHeadSelect AlienWebWave7Safety.BreachCompressionSoundness.Policy.never false AlienWebWave7Safety.BreachCompressionSoundness.Meth.headBodyless true AlienWebWave7Safety.BreachCompressionSoundness.IfList.absent (AlienWebWave7Safety.BreachCompressionSoundness.IfList.tags [(AlienWebWave7Safety.BreachCompressionSoundness.Etag.mk false ['t', '1'])]) false false AlienWebWave7Safety.BreachCompressionSoundness.EtagMode.weaken false = (200, false, false) := by decide
theorem vec_23 : AlienWebWave7Safety.VectorHelpers.vHeadSelect AlienWebWave7Safety.BreachCompressionSoundness.Policy.publicRoute false AlienWebWave7Safety.BreachCompressionSoundness.Meth.headBodyless true AlienWebWave7Safety.BreachCompressionSoundness.IfList.absent (AlienWebWave7Safety.BreachCompressionSoundness.IfList.tags [(AlienWebWave7Safety.BreachCompressionSoundness.Etag.mk false ['t', '1'])]) false false AlienWebWave7Safety.BreachCompressionSoundness.EtagMode.variantHash false = (200, false, false) := by decide
theorem vec_24 : AlienWebWave7Safety.VectorHelpers.vHeadSelect AlienWebWave7Safety.BreachCompressionSoundness.Policy.publicRoute false AlienWebWave7Safety.BreachCompressionSoundness.Meth.mGet true AlienWebWave7Safety.BreachCompressionSoundness.IfList.absent AlienWebWave7Safety.BreachCompressionSoundness.IfList.star true false AlienWebWave7Safety.BreachCompressionSoundness.EtagMode.weaken false = (200, true, true) := by decide
theorem vec_25 : AlienWebWave7Safety.VectorHelpers.vHeadSelect AlienWebWave7Safety.BreachCompressionSoundness.Policy.publicRoute false AlienWebWave7Safety.BreachCompressionSoundness.Meth.mGet true (AlienWebWave7Safety.BreachCompressionSoundness.IfList.tags [(AlienWebWave7Safety.BreachCompressionSoundness.Etag.mk false ['o', 't', 'h', 'e', 'r'])]) AlienWebWave7Safety.BreachCompressionSoundness.IfList.absent true false AlienWebWave7Safety.BreachCompressionSoundness.EtagMode.weaken false = (412, false, false) := by decide
theorem vec_26 : AlienWebWave7Safety.VectorHelpers.vReqDecode [[['g', 'z', 'i', 'p']], [['g', 'z', 'i', 'p']]] 100 200 = 415 := by decide
theorem vec_27 : AlienWebWave7Safety.VectorHelpers.vReqDecode [[['b', 'o', 'g', 'u', 's']]] 0 0 = 415 := by decide
theorem vec_28 : AlienWebWave7Safety.VectorHelpers.vReqDecode [[['g', 'z', 'i', 'p']]] 0 0 = 400 := by decide
theorem vec_29 : AlienWebWave7Safety.VectorHelpers.vReqDecode [[['g', 'z', 'i', 'p']]] 1025 200 = 413 := by decide
theorem vec_30 : AlienWebWave7Safety.VectorHelpers.vReqDecode [[['i', 'd', 'e', 'n', 't', 'i', 't', 'y'], ['I', 'D', 'E', 'N', 'T', 'I', 'T', 'Y']]] 100 100 = 0 := by decide
theorem vec_31 : AlienWebWave7Safety.VectorHelpers.vReqDecode [[['g', 'z', 'i', 'p']]] 100 500 = 200 := by decide
theorem vec_32 : AlienWebWave7Safety.VectorHelpers.vGcra 1000 3 0 1000 1 = 2000 := by decide
theorem vec_33 : AlienWebWave7Safety.VectorHelpers.vGcra 1000 3 3000 1000 2 = (-2) := by decide
theorem vec_34 : AlienWebWave7Safety.VectorHelpers.vGcra 1 1 0 1 2 = (-1) := by decide
theorem vec_35 : AlienWebWave7Safety.VectorHelpers.vIdleEq 100 3 0 500 2 = true := by decide
theorem vec_36 : AlienWebWave7Safety.VectorHelpers.vGcra 100 2 0 576460752303423487 1 = 576460752303423587 := by decide
theorem vec_37 : AlienWebWave7Safety.VectorHelpers.vGcra 100 2 0 576460752303423488 1 = (-1) := by decide
theorem vec_38 : AlienWebWave7Safety.VectorHelpers.vReclaimOtherTenant 1000 = (false, 1) := by decide
theorem vec_39 : AlienWebWave7Safety.VectorHelpers.vSprayPreservesLive 1000 = (some 1500) := by decide
theorem vec_40 : AlienWebWave7Safety.VectorHelpers.vShardDomination 100 50 80 120 = true := by decide
theorem vec_41 : AlienWebWave7Safety.VectorHelpers.vShardCaps 2 1 10 = (1, 1) := by decide
theorem vec_42 : AlienWebWave7Safety.VectorHelpers.vShardCaps 10 4 50 = (1, 1) := by decide
theorem vec_43 : AlienWebWave7Safety.VectorHelpers.vRateKeyDistinct [97] [98, 99] [112] [97, 98] [99] [112] = true := by decide
theorem vec_44 : AlienWebWave7Safety.VectorHelpers.vEmptyPeerClass AlienWebWave7Safety.GcraRateLimitSoundness.RateKeyMode.networkFirst false [] true = AlienWebWave7Safety.GcraRateLimitSoundness.RateKeyClass.keyAnonymous := by decide
theorem vec_45 : AlienWebWave7Safety.VectorHelpers.vS3FifoRound1 = (2, 1, 0) := by decide
theorem vec_46 : AlienWebWave7Safety.VectorHelpers.vSmallShardGhost 0 32 = 0 := by decide
theorem vec_47 : AlienWebWave7Safety.VectorHelpers.vSmallShardGhost 4 32 = 1 := by decide
theorem vec_48 : AlienWebWave7Safety.VectorHelpers.vCachePutGet 65 1000 100 100 = 2 := by decide
theorem vec_49 : AlienWebWave7Safety.VectorHelpers.vCachePutGet 32 0 100 100 = 3 := by decide
theorem vec_50 : AlienWebWave7Safety.VectorHelpers.vCachePutGet 32 1000 (-1) 100 = 4 := by decide
theorem vec_51 : AlienWebWave7Safety.VectorHelpers.vCachePutGet 32 1000 100 100 = 0 := by decide
theorem vec_52 : AlienWebWave7Safety.VectorHelpers.vCachePutGet 32 1 100 2000000 = 1 := by decide
theorem vec_53 : AlienWebWave7Safety.VectorHelpers.vCachePurgeGet false = 1 := by decide
theorem vec_54 : AlienWebWave7Safety.VectorHelpers.vCachePurgeGet true = 0 := by decide
theorem vec_55 : AlienWebWave7Safety.VectorHelpers.vCacheKeyRoundtrip [] [] [] = true := by decide
theorem vec_56 : AlienWebWave7Safety.VectorHelpers.vCacheKeyRoundtrip [116, 58, 49] [110, 115, 58, 50] [107, 58, 51] = true := by decide
theorem vec_57 : AlienWebWave7Safety.VectorHelpers.vCacheKeyDistinct [97] [98, 99] [100] [97, 98] [99] [100] = true := by decide
theorem vec_58 : AlienWebWave7Safety.VectorHelpers.vCacheKeyDecodeBad [48, 49, 58, 97, 48, 58, 48, 58] = true := by decide
theorem vec_59 : AlienWebWave7Safety.VectorHelpers.vCacheKeyDecodeBad [49, 58, 97, 49, 58, 98, 49, 58, 99, 120] = true := by decide
theorem vec_60 : AlienWebWave7Safety.VectorHelpers.vCondEval AlienWebWave7Safety.BreachCompressionSoundness.Meth.mGet AlienWebWave7Safety.BreachCompressionSoundness.IfList.absent (AlienWebWave7Safety.BreachCompressionSoundness.IfList.tags [(AlienWebWave7Safety.BreachCompressionSoundness.Etag.mk true ['v', '1'])]) (AlienWebWave7Safety.BreachCompressionSoundness.CondState.present (some (AlienWebWave7Safety.BreachCompressionSoundness.Etag.mk false ['v', '1']))) = AlienWebWave7Safety.BreachCompressionSoundness.CondOutcome.notModified := by decide
theorem vec_61 : AlienWebWave7Safety.VectorHelpers.vCondEval AlienWebWave7Safety.BreachCompressionSoundness.Meth.other AlienWebWave7Safety.BreachCompressionSoundness.IfList.absent (AlienWebWave7Safety.BreachCompressionSoundness.IfList.tags [(AlienWebWave7Safety.BreachCompressionSoundness.Etag.mk true ['v', '1'])]) (AlienWebWave7Safety.BreachCompressionSoundness.CondState.present (some (AlienWebWave7Safety.BreachCompressionSoundness.Etag.mk false ['v', '1']))) = AlienWebWave7Safety.BreachCompressionSoundness.CondOutcome.preconditionFailed := by decide
theorem vec_62 : AlienWebWave7Safety.VectorHelpers.vCondEval AlienWebWave7Safety.BreachCompressionSoundness.Meth.mGet (AlienWebWave7Safety.BreachCompressionSoundness.IfList.tags [(AlienWebWave7Safety.BreachCompressionSoundness.Etag.mk false ['v', '2'])]) (AlienWebWave7Safety.BreachCompressionSoundness.IfList.tags [(AlienWebWave7Safety.BreachCompressionSoundness.Etag.mk false ['v', '1'])]) (AlienWebWave7Safety.BreachCompressionSoundness.CondState.present (some (AlienWebWave7Safety.BreachCompressionSoundness.Etag.mk false ['v', '1']))) = AlienWebWave7Safety.BreachCompressionSoundness.CondOutcome.preconditionFailed := by decide
theorem vec_63 : AlienWebWave7Safety.VectorHelpers.vWritePlan AlienWebWave7Safety.BoundedCacheEvictionSoundness.TableIdentity.seqPk AlienWebWave7Safety.BreachCompressionSoundness.IfList.absent AlienWebWave7Safety.BreachCompressionSoundness.IfList.malformed AlienWebWave7Safety.BoundedCacheEvictionSoundness.CondObserved.absent = (AlienWebWave7Safety.BoundedCacheEvictionSoundness.CondWritePlan.reject 400) := by decide
theorem vec_64 : AlienWebWave7Safety.VectorHelpers.vWritePlan AlienWebWave7Safety.BoundedCacheEvictionSoundness.TableIdentity.seqPk AlienWebWave7Safety.BreachCompressionSoundness.IfList.absent AlienWebWave7Safety.BreachCompressionSoundness.IfList.absent AlienWebWave7Safety.BoundedCacheEvictionSoundness.CondObserved.absent = (AlienWebWave7Safety.BoundedCacheEvictionSoundness.CondWritePlan.reject 404) := by decide
theorem vec_65 : AlienWebWave7Safety.VectorHelpers.vWritePlan (AlienWebWave7Safety.BoundedCacheEvictionSoundness.TableIdentity.callerPk 2) (AlienWebWave7Safety.BreachCompressionSoundness.IfList.tags [(AlienWebWave7Safety.BreachCompressionSoundness.Etag.mk false ['t', '1'])]) AlienWebWave7Safety.BreachCompressionSoundness.IfList.absent (AlienWebWave7Safety.BoundedCacheEvictionSoundness.CondObserved.row 7 (some (AlienWebWave7Safety.BreachCompressionSoundness.Etag.mk false ['t', '1']))) = (AlienWebWave7Safety.BoundedCacheEvictionSoundness.CondWritePlan.write (AlienWebWave7Safety.BoundedCacheEvictionSoundness.WritePin.rowTag ['t', '1'])) := by decide
theorem vec_66 : AlienWebWave7Safety.VectorHelpers.vWriteErrStatus AlienWebWave7Safety.BoundedCacheEvictionSoundness.WriteErrKind.precondFailed = 412 := by decide
theorem vec_67 : AlienWebWave7Safety.VectorHelpers.vWriteErrStatus AlienWebWave7Safety.BoundedCacheEvictionSoundness.WriteErrKind.conflict = 409 := by decide
theorem vec_68 : AlienWebWave7Safety.VectorHelpers.vWriteErrStatus AlienWebWave7Safety.BoundedCacheEvictionSoundness.WriteErrKind.notFound = 404 := by decide
theorem vec_69 : AlienWebWave7Safety.VectorHelpers.vSecretExcluded [(AlienWebWave7Safety.OpenApiSecretExclusionSoundness.Col.mk ['i', 'd'] AlienWebWave7Safety.OpenApiSecretExclusionSoundness.Vis.pub false false), (AlienWebWave7Safety.OpenApiSecretExclusionSoundness.Col.mk ['e', 'm', 'a', 'i', 'l'] AlienWebWave7Safety.OpenApiSecretExclusionSoundness.Vis.priv true true), (AlienWebWave7Safety.OpenApiSecretExclusionSoundness.Col.mk ['p', 'a', 's', 's', 'w', 'o', 'r', 'd', '_', 'h', 'a', 's', 'h'] AlienWebWave7Safety.OpenApiSecretExclusionSoundness.Vis.secret true true)] ['p', 'a', 's', 's', 'w', 'o', 'r', 'd', '_', 'h', 'a', 's', 'h'] = true := by decide
theorem vec_70 : AlienWebWave7Safety.VectorHelpers.vAuditExtra [(['U', 's', 'e', 'r'], [(AlienWebWave7Safety.OpenApiSecretExclusionSoundness.Col.mk ['p', 'a', 's', 's', 'w', 'o', 'r', 'd', '_', 'h', 'a', 's', 'h'] AlienWebWave7Safety.OpenApiSecretExclusionSoundness.Vis.secret false false)])] [(AlienWebWave7Safety.OpenApiSecretExclusionSoundness.Schema.mk ['L', 'e', 'a', 'k'] [['P', 'a', 's', 's', 'w', 'o', 'r', 'd', '_', 'H', 'a', 's', 'h']] [])] = false := by decide
theorem vec_71 : AlienWebWave7Safety.VectorHelpers.vAuditExtra [(['U', 's', 'e', 'r'], [(AlienWebWave7Safety.OpenApiSecretExclusionSoundness.Col.mk ['p', 'a', 's', 's', 'w', 'o', 'r', 'd', '_', 'h', 'a', 's', 'h'] AlienWebWave7Safety.OpenApiSecretExclusionSoundness.Vis.secret false false)])] [(AlienWebWave7Safety.OpenApiSecretExclusionSoundness.Schema.mk ['S', 'a', 'f', 'e'] [['d', 'i', 's', 'p', 'l', 'a', 'y', '_', 'n', 'a', 'm', 'e']] [])] = true := by decide
theorem vec_72 : AlienWebWave7Safety.VectorHelpers.vRespRefAudit [(['U', 's', 'e', 'r'], [(AlienWebWave7Safety.OpenApiSecretExclusionSoundness.Col.mk ['i', 'd'] AlienWebWave7Safety.OpenApiSecretExclusionSoundness.Vis.pub false false), (AlienWebWave7Safety.OpenApiSecretExclusionSoundness.Col.mk ['e', 'm', 'a', 'i', 'l'] AlienWebWave7Safety.OpenApiSecretExclusionSoundness.Vis.priv true true)])] [(AlienWebWave7Safety.OpenApiSecretExclusionSoundness.Schema.mk ['W', 'r', 'a', 'p', 'p', 'e', 'r'] [['i', 'n', 'n', 'e', 'r']] [['H', 'e', 'l', 'p', 'e', 'r']]), (AlienWebWave7Safety.OpenApiSecretExclusionSoundness.Schema.mk ['H', 'e', 'l', 'p', 'e', 'r'] [['u']] [['U', 's', 'e', 'r', 'U', 'p', 'd', 'a', 't', 'e']])] [['W', 'r', 'a', 'p', 'p', 'e', 'r']] = false := by decide
theorem vec_73 : AlienWebWave7Safety.VectorHelpers.vSchemaNamesOk [(['P', 'o', 's', 't'], [(AlienWebWave7Safety.OpenApiSecretExclusionSoundness.Col.mk ['i', 'd'] AlienWebWave7Safety.OpenApiSecretExclusionSoundness.Vis.pub false false)]), (['P', 'o', 's', 't', 'C', 'r', 'e', 'a', 't', 'e'], [(AlienWebWave7Safety.OpenApiSecretExclusionSoundness.Col.mk ['i', 'd'] AlienWebWave7Safety.OpenApiSecretExclusionSoundness.Vis.pub false false)])] [] = false := by decide
theorem vec_74 : AlienWebWave7Safety.VectorHelpers.vSchemaNamesOk [(['U', 's', 'e', 'r'], [(AlienWebWave7Safety.OpenApiSecretExclusionSoundness.Col.mk ['i', 'd'] AlienWebWave7Safety.OpenApiSecretExclusionSoundness.Vis.pub false false)])] [(AlienWebWave7Safety.OpenApiSecretExclusionSoundness.Schema.mk ['u', 's', 'e', 'r'] [['x']] [])] = false := by decide
theorem vec_75 : AlienWebWave7Safety.VectorHelpers.vPatchPutOpIds ['P', 'o', 's', 't', 's', '_', 'u', 'p', 'd', 'a', 't', 'e'] = (['P', 'o', 's', 't', 's', '_', 'u', 'p', 'd', 'a', 't', 'e', '_', 'p', 'a', 't', 'c', 'h'], ['P', 'o', 's', 't', 's', '_', 'u', 'p', 'd', 'a', 't', 'e', '_', 'p', 'u', 't']) := by decide
theorem vec_76 : AlienWebWave7Safety.VectorHelpers.vAuthView true [['h', '1']] ['h', '1'] AlienWebWave7Safety.OpenApiSecretExclusionSoundness.HttpMeth.hGet AlienWebWave7Safety.OpenApiSecretExclusionSoundness.MvcAuthMode.bearer = none := by decide
theorem vec_77 : AlienWebWave7Safety.VectorHelpers.vAuthView true [['h', '1']] ['h', '1'] AlienWebWave7Safety.OpenApiSecretExclusionSoundness.HttpMeth.hPost AlienWebWave7Safety.OpenApiSecretExclusionSoundness.MvcAuthMode.session = none := by decide
theorem vec_78 : AlienWebWave7Safety.VectorHelpers.vAuthView true [['h', '1']] ['h', '1'] AlienWebWave7Safety.OpenApiSecretExclusionSoundness.HttpMeth.hGet AlienWebWave7Safety.OpenApiSecretExclusionSoundness.MvcAuthMode.session = (some AlienWebWave7Safety.OpenApiSecretExclusionSoundness.ApiAuthView.authPublic) := by decide
theorem vec_79 : AlienWebWave7Safety.VectorHelpers.vShapeMediaOk false AlienWebWave7Safety.OpenApiSecretExclusionSoundness.HttpMeth.hGet 204 ['a', 'p', 'p', 'l', 'i', 'c', 'a', 't', 'i', 'o', 'n', '/', 'j', 's', 'o', 'n'] (AlienWebWave7Safety.OpenApiSecretExclusionSoundness.OaRespShape.jsonObject ['U', 's', 'e', 'r']) = false := by decide
theorem vec_80 : AlienWebWave7Safety.VectorHelpers.vShapeMediaOk false AlienWebWave7Safety.OpenApiSecretExclusionSoundness.HttpMeth.hHead 200 ['t', 'e', 'x', 't', '/', 'p', 'l', 'a', 'i', 'n'] AlienWebWave7Safety.OpenApiSecretExclusionSoundness.OaRespShape.text = false := by decide
theorem vec_81 : AlienWebWave7Safety.VectorHelpers.vShapeMediaOk false AlienWebWave7Safety.OpenApiSecretExclusionSoundness.HttpMeth.hGet 204 [] AlienWebWave7Safety.OpenApiSecretExclusionSoundness.OaRespShape.shapeNone = true := by decide
theorem vec_82 : AlienWebWave7Safety.VectorHelpers.vShapeMediaOk true AlienWebWave7Safety.OpenApiSecretExclusionSoundness.HttpMeth.hGet 200 ['T', 'e', 'x', 't', '/', 'H', 'T', 'M', 'L', ';', ' ', 'c', 'h', 'a', 'r', 's', 'e', 't', '=', 'u', 't', 'f', '-', '8'] AlienWebWave7Safety.OpenApiSecretExclusionSoundness.OaRespShape.html = true := by decide
theorem vec_83 : AlienWebWave7Safety.VectorHelpers.vCacheEvictBounds 1 32 = (1, 216) := by decide
theorem vec_84 : AlienWebWave7Safety.VectorHelpers.vCacheEvictBounds 4 2000 = (1, 2184) := by decide
theorem vec_85 : AlienWebWave7Safety.VectorHelpers.vCacheEvictBounds 4 32 = (2, 264) := by decide
theorem vec_86 : AlienWebWave7Safety.VectorHelpers.vGhostTooBig 4096 465 = 0 := by decide
theorem vec_87 : AlienWebWave7Safety.VectorHelpers.vGhostTooBig 4096 464 = 1 := by decide
theorem vec_88 : AlienWebWave7Safety.VectorHelpers.vGhostTooBig 8192 465 = 1 := by decide
theorem vec_89 : AlienWebWave7Safety.VectorHelpers.vEligible AlienWebWave7Safety.BreachCompressionSoundness.Policy.publicRoute 64 4096 false false true false false false false false AlienWebWave7Safety.BreachCompressionSoundness.Meth.mGet false false false true 1024 = false := by decide
theorem vec_90 : AlienWebWave7Safety.VectorHelpers.vEligible AlienWebWave7Safety.BreachCompressionSoundness.Policy.explicitNoSecrets 64 4096 false false true false false false false false AlienWebWave7Safety.BreachCompressionSoundness.Meth.mGet false false false true 1024 = false := by decide
theorem vec_91 : AlienWebWave7Safety.VectorHelpers.vEligible AlienWebWave7Safety.BreachCompressionSoundness.Policy.publicRoute 64 4096 false false false false false false true false AlienWebWave7Safety.BreachCompressionSoundness.Meth.mGet false false false true 1024 = false := by decide
theorem vec_92 : AlienWebWave7Safety.VectorHelpers.vEligible AlienWebWave7Safety.BreachCompressionSoundness.Policy.explicitNoSecrets 64 4096 false false false false false false true false AlienWebWave7Safety.BreachCompressionSoundness.Meth.mGet false false false true 1024 = true := by decide
theorem vec_93 : AlienWebWave7Safety.VectorHelpers.vCacheBusyTrace = true := by decide
theorem vec_94 : AlienWebWave7Safety.VectorHelpers.vCacheGhostTrim = true := by decide
-- END GENERATED W7 VECTORS
