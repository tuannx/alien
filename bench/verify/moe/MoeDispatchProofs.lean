/- Formal verification of AlienMoE O(B * K + E) zero-atomic deterministic
   dispatch metadata, chunked ranking, bijective slot mapping, pre-routed
   out-of-bounds fault safety, and exact token mass conservation
   (`ext/ml/moe/amoe_dispatch.cuh`).

   Pure Lean 4.36.0 `Init` only (zero external imports, complete kernel-checked proofs).

   What is proved:
   1. Whole-token chunking (`CT = 512 / K`, `CS = CT * K`):
      - `whole_token_chunking_bounds` (`1 <= CT`, `K <= CS <= 512` for
        `1 <= K <= 16`, and `504 <= CS <= 512` for `K in {1, 2, 4, 8}`).
   2. Valid-only counts, prefix sums, and expert interval partition:
      - `prefix_monotone_and_total` (`offsets` is monotone, pairwise disjoint
        expert intervals `[offsets[e], offsets[e] + counts[e])`, total span
        equals `validCount M E route`, and equals `B * K` when all routes are
        valid via `counts_conservation`).
   3. Chunked histogram + prefix rank equals global rank (filtered valid-only):
      - `chunked_rank_eq_global_rank` (`chunkBase(i/CS, e) + localRank(i) =
        globalRank(i) < counts[e]` for every valid route `i < M`, `route i < E`).
   4. Bijective slot mapping and computable inverse:
      - `slotMap_bijection` (bijection `[0, M) <-> [0, M)` with explicit
        left/right inverse `invSlotMap` when all routes are valid; and
        bijection between valid route indices and `[0, validCount)` in general).
      - `gather_slot_in_bounds` (`slotMap(t*K+k) < B*K` and `slotToToken(s) < B`).
   5. Pre-routed out-of-bounds fault safety:
      - `pre_routed_oob_fault_safe` (any `route i >= E` sets `chunkFault = true`,
        maps invalid routes to sentinel `none` without writing out-of-bounds,
        and keeps all valid slot writes strictly in `[0, M)`).
   6. Permute/Combine correspondence and general-weight mass conservation:
      - `weight_route_correspondence` (permuted activation and weight at
        `slotMap(t*K+k)` recover `X[t]` and `W[t*K+k]` exactly).
      - `token_mass_conservation` (general-weight exact identity
        `combine(t) = (sum_{k < K} w[t, k]) * X[t]` over `Int`).
   7. 4-warp parallel `C == 1` prefix scan (`amoe_dispatch_c1_kernel`):
      - `scanWin_one`, `shflUpStep_win`, `shflUpScan_eq`, and
        `c1_shfl_up_scan_eq_warp_incl` (5-step `__shfl_up_sync` warp inclusive
        scan loop for `d in {1, 2, 4, 8, 16}`).
      - `dispatch_c1_4warp_scan_eq_serial` (exact equivalence of the 4-warp
        parallel prefix scan and `tid == 127` sentinel with the serial exclusive
        prefix sum across all `E <= 512`).
-/

namespace AlienMoE.Dispatch

/-! ## 1. Whole-token chunking (`CT = 512 / K`, `CS = CT * K`) -/

/-- Number of whole tokens per dispatch chunk. -/
def chunkTokens (K : Nat) : Nat := 512 / K

/-- Number of token-expert route slots per dispatch chunk. -/
def chunkSlots (K : Nat) : Nat := chunkTokens K * K

/-- Whole-token chunking bounds for all legal `1 <= K <= 16`. -/
theorem whole_token_chunking_bounds (K : Nat) (hLo : 1 ≤ K) (hHi : K ≤ 16) :
    32 ≤ chunkTokens K ∧
    K ≤ chunkSlots K ∧
    chunkSlots K ≤ 512 ∧
    512 - K < chunkSlots K := by
  unfold chunkSlots chunkTokens
  have hdiv := Nat.div_add_mod 512 K
  have hmod : 512 % K < K := Nat.mod_lt 512 (by omega)
  have hct : 32 <= 512 / K := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hcsLo := Nat.mul_le_mul_right K (by omega : 1 <= 512 / K)
  rw [Nat.mul_comm] at hdiv
  omega

/-- For power-of-two `K in {1, 2, 4, 8}`, `CS` is exact `512` (hence in `[504, 512]`). -/
theorem whole_token_chunking_pow2 (K : Nat)
    (hK : K = 1 ∨ K = 2 ∨ K = 4 ∨ K = 8) :
    504 ≤ chunkSlots K ∧ chunkSlots K ≤ 512 := by
  rcases hK with rfl | rfl | rfl | rfl <;> decide

/-! ## 2. Counts, prefix offsets, and valid-only conservation -/

/-- Number of positions `j < n` routed to expert `e`. -/
def countPrefix (route : Nat → Nat) (e : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => countPrefix route e n + (if route n = e then 1 else 0)

/-- Total routes to expert `e` across `[0, M)`. -/
def counts (M : Nat) (route : Nat → Nat) (e : Nat) : Nat :=
  countPrefix route e M

/-- Exclusive prefix sum `offsets[e] = sum_{j < e} counts[j]`. -/
def offsets (M : Nat) (route : Nat → Nat) : Nat → Nat
  | 0 => 0
  | e + 1 => offsets M route e + counts M route e

/-- Number of valid routes (`route j < E`) in `[0, n)`. -/
def validCountPrefix (E : Nat) (route : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => validCountPrefix E route n + (if route n < E then 1 else 0)

/-- Total valid routes in `[0, M)`. -/
def validCount (M E : Nat) (route : Nat → Nat) : Nat :=
  validCountPrefix E route M

theorem countPrefix_mono (route : Nat → Nat) (e : Nat) :
    ∀ a b, a ≤ b → countPrefix route e a ≤ countPrefix route e b := by
  intro a b hab
  induction b with
  | zero => simp [Nat.le_zero.mp hab]
  | succ b ih =>
    rcases Nat.lt_or_eq_of_le hab with h | h
    . have := ih (by omega); simp only [countPrefix]; split <;> omega
    . simp [h]

theorem countPrefix_strict_at_hit (route : Nat → Nat) (i n : Nat)
    (hi : i < n) :
    countPrefix route (route i) i < countPrefix route (route i) n := by
  have hstep : countPrefix route (route i) (i + 1) = countPrefix route (route i) i + 1 := by
    simp [countPrefix]
  have hmono := countPrefix_mono route (route i) (i + 1) n (by omega)
  omega

theorem offsets_mono (M : Nat) (route : Nat → Nat) :
    ∀ e1 e2, e1 ≤ e2 → offsets M route e1 ≤ offsets M route e2 := by
  intro e1 e2 hle
  induction e2 with
  | zero => simp [Nat.le_zero.mp hle]
  | succ e2 ih =>
    rcases Nat.lt_or_eq_of_le hle with h | h
    . have := ih (by omega); simp only [offsets]; omega
    . simp [h]

theorem offsets_add_step (route : Nat → Nat) (M : Nat) :
    ∀ E, offsets (M + 1) route E =
      offsets M route E + (if route M < E then 1 else 0) := by
  intro E
  induction E with
  | zero => simp [offsets]
  | succ E ih =>
    simp only [offsets, counts, countPrefix]
    rw [ih]
    by_cases hlt : route M < E
    · have hlt1 : route M < E + 1 := by omega
      have hne : route M ≠ E := by omega
      simp [hlt, hlt1, hne]; omega
    · by_cases heq : route M = E
      · simp [heq]; omega
      · have hlt1 : ¬(route M < E + 1) := by omega
        simp [hlt, hlt1, heq]

/-- Total span of prefix offsets equals the number of valid routes in `[0, M)`. -/
theorem offsets_total_eq_validCount (M E : Nat) (route : Nat → Nat) :
    offsets M route E = validCount M E route := by
  unfold validCount
  induction M with
  | zero =>
    have hzero : ∀ e, offsets 0 route e = 0 := by
      intro e; induction e with
      | zero => rfl
      | succ e ihe => simp [offsets, counts, countPrefix, ihe]
    rw [hzero E]; rfl
  | succ M ih =>
    rw [offsets_add_step, ih]
    rfl

theorem validCountPrefix_le (E : Nat) (route : Nat → Nat) (n : Nat) :
    validCountPrefix E route n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => simp only [validCountPrefix]; split <;> omega

theorem validCountPrefix_all_valid (E : Nat) (route : Nat → Nat) :
    ∀ n, (∀ i < n, route i < E) → validCountPrefix E route n = n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hvalid
    simp only [validCountPrefix, hvalid n (by omega), ite_true]
    rw [ih (fun i hi => hvalid i (by omega))]

/-- Monotonicity, disjointness, and exact total span of expert prefix offsets. -/
theorem prefix_monotone_and_total (M E : Nat) (route : Nat → Nat) :
    (∀ e1 e2, e1 ≤ e2 → offsets M route e1 ≤ offsets M route e2) ∧
    (∀ e1 e2, e1 < e2 → offsets M route e1 + counts M route e1 ≤ offsets M route e2) ∧
    offsets M route E = validCount M E route ∧
    offsets M route E ≤ M := by
  refine ⟨offsets_mono M route, ?_, offsets_total_eq_validCount M E route, ?_⟩
  · intro e1 e2 hlt
    have h1 : offsets M route (e1 + 1) = offsets M route e1 + counts M route e1 := rfl
    have h2 := offsets_mono M route (e1 + 1) e2 (by omega)
    omega
  · rw [offsets_total_eq_validCount]
    exact validCountPrefix_le E route M

/-- Pairwise disjointness of expert slot intervals `[offsets[e], offsets[e] + counts[e])`. -/
theorem expert_intervals_disjoint (M : Nat) (route : Nat → Nat) (e1 e2 : Nat)
    (hne : e1 ≠ e2) :
    offsets M route e1 + counts M route e1 ≤ offsets M route e2 ∨
    offsets M route e2 + counts M route e2 ≤ offsets M route e1 := by
  rcases Nat.lt_or_ge e1 e2 with hlt | hge
  . exact Or.inl (offsets_mono M route (e1 + 1) e2 (by omega))
  . exact Or.inr (offsets_mono M route (e2 + 1) e1 (by omega))

/-- Conservation `sum_{e < E} counts[e] = B * K` over all-valid routes. -/
theorem counts_conservation (B K E : Nat) (route : Nat → Nat)
    (hvalid : ∀ i < B * K, route i < E) :
    offsets (B * K) route E = B * K := by
  rw [offsets_total_eq_validCount, validCount, validCountPrefix_all_valid E route (B * K) hvalid]

/-! ## 3. Chunked histogram + prefix rank equals global rank -/

/-- Count of hits to expert `e` in half-open interval `[lo, hi)`. -/
def countRange (route : Nat → Nat) (e lo : Nat) : Nat → Nat
  | 0 => 0
  | len + 1 => countRange route e lo len + (if route (lo + len) = e then 1 else 0)

theorem countRange_eq_sub (route : Nat → Nat) (e lo : Nat) :
    ∀ len, countPrefix route e (lo + len) = countPrefix route e lo + countRange route e lo len := by
  intro len
  induction len with
  | zero => simp [countRange]
  | succ len ih =>
    have hstep : lo + (len + 1) = (lo + len) + 1 := by omega
    rw [hstep, countPrefix, ih, countRange]
    omega

/-- Stage-1 histogram count for chunk `c` and expert `e` (chunk size `CS`). -/
def chunkHist (CS : Nat) (route : Nat → Nat) (c e : Nat) : Nat :=
  countRange route e (c * CS) CS

/-- Stage-2 exclusive prefix across chunks `0..c-1` for expert `e`. -/
def chunkBase (CS : Nat) (route : Nat → Nat) (e : Nat) : Nat → Nat
  | 0 => 0
  | c + 1 => chunkBase CS route e c + chunkHist CS route c e

theorem chunkBase_eq_countPrefix (CS : Nat) (route : Nat → Nat) (e : Nat) :
    ∀ c, chunkBase CS route e c = countPrefix route e (c * CS) := by
  intro c
  induction c with
  | zero => simp [chunkBase, countPrefix]
  | succ c ih =>
    have hmul : (c + 1) * CS = c * CS + CS := by rw [Nat.add_mul, Nat.one_mul]
    rw [chunkBase, ih, chunkHist, hmul, countRange_eq_sub]

/-- Stage-3 within-chunk rank for position `i` inside chunk `c = i / CS`. -/
def localRank (CS : Nat) (route : Nat → Nat) (i : Nat) : Nat :=
  countRange route (route i) ((i / CS) * CS) (i % CS)

/-- Full chunked scatter rank `chunkBase[i/CS][e] + localRank(i)`. -/
def chunkedRank (CS : Nat) (route : Nat → Nat) (i : Nat) : Nat :=
  chunkBase CS route (route i) (i / CS) + localRank CS route i

/-- Global rank `countPrefix route (route i) i`. -/
def globalRank (route : Nat → Nat) (i : Nat) : Nat :=
  countPrefix route (route i) i

/-- Chunked rank equals global rank for EVERY valid route `i < M` (even when
    invalid routes `route j >= E` are interspersed and filtered out, because
    for valid `e = route i < E`, `route j = e` automatically excludes all
    invalid `route j >= E`). -/
theorem chunked_rank_eq_global_rank (CS M E : Nat) (hCS : 0 < CS)
    (route : Nat → Nat) (i : Nat) (hi : i < M) (hvalid : route i < E) :
    chunkedRank CS route i = globalRank route i ∧
    chunkedRank CS route i < counts M route (route i) ∧
    i % CS < CS ∧
    route i < E := by
  have heq : chunkedRank CS route i = globalRank route i := by
    unfold chunkedRank localRank globalRank
    rw [chunkBase_eq_countPrefix, ← countRange_eq_sub]
    have hdiv : (i / CS) * CS + i % CS = i := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod i CS
    rw [hdiv]
  refine ⟨heq, ?_, Nat.mod_lt i hCS, hvalid⟩
  rw [heq]
  exact countPrefix_strict_at_hit route i M hi

/-! ## 4. Bijective slot mapping and explicit inverse -/

/-- Scatter slot `slotMap[i] = offsets[route i] + globalRank(i)`. -/
def slotMap (M : Nat) (route : Nat → Nat) (i : Nat) : Nat :=
  offsets M route (route i) + globalRank route i

/-- Search `[0, n)` for the route index `i` mapped to slot `s`. -/
def findPreimage (M : Nat) (route : Nat → Nat) (s : Nat) : Nat → Option Nat
  | 0 => none
  | n + 1 =>
    if slotMap M route n = s then some n else findPreimage M route s n

/-- Computable inverse slot map `invSlotMap[s]`. -/
def invSlotMap (M : Nat) (route : Nat → Nat) (s : Nat) : Nat :=
  match findPreimage M route s M with
  | some i => i
  | none => 0

theorem slotMap_in_bounds (M E : Nat) (route : Nat → Nat) (i : Nat)
    (hi : i < M) (hvalid : route i < E) :
    slotMap M route i < offsets M route E := by
  unfold slotMap globalRank
  have hr : countPrefix route (route i) i < counts M route (route i) :=
    countPrefix_strict_at_hit route i M hi
  have hnext : offsets M route (route i + 1) = offsets M route (route i) + counts M route (route i) := rfl
  have hmono := offsets_mono M route (route i + 1) E (by omega)
  omega

theorem slotMap_injective (M : Nat) (route : Nat → Nat) (i1 i2 : Nat)
    (h1 : i1 < M) (h2 : i2 < M)
    (heq : slotMap M route i1 = slotMap M route i2) : i1 = i2 := by
  unfold slotMap globalRank at heq
  have hr1 : countPrefix route (route i1) i1 < counts M route (route i1) :=
    countPrefix_strict_at_hit route i1 M h1
  have hr2 : countPrefix route (route i2) i2 < counts M route (route i2) :=
    countPrefix_strict_at_hit route i2 M h2
  have hsame : route i1 = route i2 := by
    by_cases hne : route i1 = route i2
    . exact hne
    . rcases expert_intervals_disjoint M route (route i1) (route i2) hne with h | h <;> omega
  rw [hsame] at heq
  rcases Nat.lt_trichotomy i1 i2 with hlt | heq' | hgt
  . have := countPrefix_strict_at_hit route i1 i2 hlt
    rw [hsame] at this; omega
  . exact heq'
  . have := countPrefix_strict_at_hit route i2 i1 hgt; omega

/-- Every expert `e` and rank `r < countPrefix route e n` has a unique preimage `i < n`
    with `route i = e` and `countPrefix route e i = r`. -/
theorem exists_index_for_rank (route : Nat → Nat) (e : Nat) :
    ∀ n r, r < countPrefix route e n →
      ∃ i < n, route i = e ∧ countPrefix route e i = r := by
  intro n
  induction n with
  | zero => intro r hr; simp [countPrefix] at hr
  | succ n ih =>
    intro r hr
    simp only [countPrefix] at hr
    by_cases hhit : route n = e
    · simp only [hhit, ite_true] at hr
      by_cases hlast : r = countPrefix route e n
      · exact ⟨n, by omega, hhit, hlast.symm⟩
      · obtain ⟨i, hi, hri, hci⟩ := ih r (by omega)
        exact ⟨i, by omega, hri, hci⟩
    · simp only [hhit, ite_false, Nat.add_zero] at hr
      obtain ⟨i, hi, hri, hci⟩ := ih r hr
      exact ⟨i, by omega, hri, hci⟩

/-- Every slot `s < offsets M route E` belongs to a unique expert `e < E`. -/
theorem exists_expert_for_slot (M : Nat) (route : Nat → Nat) :
    ∀ E s, s < offsets M route E →
      ∃ e < E, offsets M route e ≤ s ∧ s < offsets M route e + counts M route e := by
  intro E
  induction E with
  | zero => intro s hs; simp [offsets] at hs
  | succ E ih =>
    intro s hs
    simp only [offsets] at hs
    by_cases hprev : s < offsets M route E
    · obtain ⟨e, he, hlo, hhi⟩ := ih s hprev
      exact ⟨e, by omega, hlo, hhi⟩
    · exact ⟨E, by omega, by omega, hs⟩

theorem findPreimage_some (M : Nat) (route : Nat → Nat) (s : Nat) :
    ∀ n i, findPreimage M route s n = some i → i < n ∧ slotMap M route i = s := by
  intro n
  induction n with
  | zero => intro i h; simp [findPreimage] at h
  | succ n ih =>
    intro i h
    simp only [findPreimage] at h
    by_cases hhit : slotMap M route n = s
    · simp only [hhit, ite_true, Option.some.injEq] at h
      subst h; exact ⟨by omega, hhit⟩
    · simp only [hhit, ite_false] at h
      obtain ⟨hi, hsm⟩ := ih i h
      exact ⟨by omega, hsm⟩

theorem findPreimage_none (M : Nat) (route : Nat → Nat) (s : Nat) :
    ∀ n, findPreimage M route s n = none → ∀ i < n, slotMap M route i ≠ s := by
  intro n
  induction n with
  | zero => intro _ i hi; omega
  | succ n ih =>
    intro h i hi
    simp only [findPreimage] at h
    by_cases hhit : slotMap M route n = s
    · simp [hhit] at h
    · simp only [hhit, ite_false] at h
      by_cases hin : i = n
      · subst hin; exact hhit
      · exact ih h i (by omega)

/-- Full bijection of `slotMap` and `invSlotMap` over `[0, M)` for valid routes. -/
theorem slotMap_bijection (M E : Nat) (route : Nat → Nat)
    (hvalid : ∀ i < M, route i < E) :
    (∀ i < M, slotMap M route i < M) ∧
    (∀ i < M, invSlotMap M route (slotMap M route i) = i) ∧
    (∀ s < M, invSlotMap M route s < M ∧ slotMap M route (invSlotMap M route s) = s) := by
  have htot : offsets M route E = M := by
    rw [offsets_total_eq_validCount, validCount, validCountPrefix_all_valid E route M hvalid]
  have hin : forall i, i < M -> slotMap M route i < M := fun i hi => by
    have := slotMap_in_bounds M E route i hi (hvalid i hi); omega
  have hright : forall s, s < M -> invSlotMap M route s < M /\ slotMap M route (invSlotMap M route s) = s := by
    intro s hs
    rw [<- htot] at hs
    have .intro e (.intro _ (.intro hlo hhi)) := exists_expert_for_slot M route E s hs
    unfold counts at hhi
    have .intro i0 (.intro hi0 (.intro hri hci)) :=
      exists_index_for_rank route e M (s - offsets M route e) (by omega)
    have hsm0 : slotMap M route i0 = s := by unfold slotMap globalRank; rw [hri, hci]; omega
    unfold invSlotMap
    cases hf : findPreimage M route s M with
    | none => exact absurd hsm0 (findPreimage_none M route s M hf i0 hi0)
    | some j => exact findPreimage_some M route s M j hf
  refine .intro hin (.intro (fun i hi => ?_) hright)
  have .intro hjM hjsm := hright (slotMap M route i) (hin i hi)
  exact slotMap_injective M route _ i hjM hi hjsm

/-- Gather slot and `slot_to_token` bounds for `(B, K, E)`. -/
theorem gather_slot_in_bounds (B K E : Nat) (hK : 0 < K) (route : Nat → Nat)
    (hvalid : ∀ i < B * K, route i < E) :
    (∀ t < B, ∀ k < K, slotMap (B * K) route (t * K + k) < B * K) ∧
    (∀ s < B * K, invSlotMap (B * K) route s / K < B) := by
  have .intro hin (.intro _ hright) := slotMap_bijection (B * K) E route hvalid
  refine .intro (fun t ht k hk => hin (t * K + k) ?_) fun s hs => (Nat.div_lt_iff_lt_mul hK).mpr (hright s hs).1
  have := Nat.mul_le_mul_right K (Nat.succ_le_of_lt ht)
  rw [Nat.succ_mul] at this; omega

/-! ## 5. Pre-routed out-of-bounds fault safety -/

/-- Guarded slot assignment matching Stage 3: invalid route `e >= E` yields
    sentinel `none` (`-1`), never indexing `counts`/`offsets` out of bounds. -/
def guardedSlotMap (M E : Nat) (route : Nat → Nat) (i : Nat) : Option Nat :=
  if route i < E then some (slotMap M route i) else none

/-- Zero-atomic sticky chunk fault aggregation across `[0, n)`. -/
def chunkFaultPrefix (E : Nat) (route : Nat → Nat) : Nat → Bool
  | 0 => false
  | n + 1 => chunkFaultPrefix E route n || decide (E ≤ route n)

theorem chunkFaultPrefix_true_iff (E : Nat) (route : Nat → Nat) :
    ∀ n, chunkFaultPrefix E route n = true ↔ ∃ i < n, E ≤ route i := by
  intro n
  induction n with
  | zero => simp [chunkFaultPrefix]
  | succ n ih =>
    simp only [chunkFaultPrefix, Bool.or_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro (⟨i, hi, hge⟩ | hge)
      · exact ⟨i, by omega, hge⟩
      · exact ⟨n, by omega, hge⟩
    · rintro ⟨i, hi, hge⟩
      by_cases hin : i = n
      · subst hin; exact Or.inr hge
      · exact Or.inl ⟨i, by omega, hge⟩

/-- Pre-routed out-of-bounds safety:
    1. `chunkFault = true` iff any route `i < M` has `route i >= E`.
    2. Invalid routes yield `none` (`-1`) with zero out-of-bounds writes.
    3. Every valid route writes strictly inside `[0, validCount) <= [0, M)`
       and never collides with any other valid route. -/
theorem pre_routed_oob_fault_safe (M E : Nat) (route : Nat → Nat) :
    (chunkFaultPrefix E route M = true ↔ ∃ i < M, E ≤ route i) ∧
    (∀ i < M, E ≤ route i → guardedSlotMap M E route i = none) ∧
    (∀ i < M, ∀ s, guardedSlotMap M E route i = some s →
      route i < E ∧ s < validCount M E route ∧ s < M) ∧
    (∀ i1 < M, ∀ i2 < M, ∀ s,
      guardedSlotMap M E route i1 = some s →
      guardedSlotMap M E route i2 = some s → i1 = i2) := by
  refine .intro (chunkFaultPrefix_true_iff E route M) (.intro ?_ (.intro ?_ ?_))
  . intro i _ hge
    have : Not (route i < E) := by omega
    simp [guardedSlotMap, this]
  . intro i hi s hs
    unfold guardedSlotMap at hs
    by_cases hlt : route i < E
    . simp only [hlt, ite_true, Option.some.injEq] at hs
      subst hs
      have h1 := slotMap_in_bounds M E route i hi hlt
      rw [offsets_total_eq_validCount] at h1
      have h2 : validCount M E route <= M := validCountPrefix_le E route M
      exact .intro hlt (.intro h1 (by omega))
    . simp [hlt] at hs
  . intro i1 h1 i2 h2 s hs1 hs2
    unfold guardedSlotMap at hs1 hs2
    by_cases hlt1 : route i1 < E
    . by_cases hlt2 : route i2 < E
      . simp only [hlt1, hlt2, ite_true, Option.some.injEq] at hs1 hs2
        exact slotMap_injective M route i1 i2 h1 h2 (hs1.trans hs2.symm)
      . simp [hlt2] at hs2
    . simp [hlt1] at hs1

/-! ## 6. Permute/Combine correspondence and exact token mass conservation -/

/-- Permuted activation row at scatter slot `s`. -/
def xPerm (B K : Nat) (route : Nat → Nat) (X : Nat → Int) (s : Nat) : Int :=
  X (invSlotMap (B * K) route s / K)

/-- Permuted routing weight at scatter slot `s`. -/
def wPerm (B K : Nat) (route : Nat → Nat) (W : Nat → Int) (s : Nat) : Int :=
  W (invSlotMap (B * K) route s)

/-- Exact correspondence between `(t, k)` and its scattered slot `s = slotMap(t*K + k)`:
    the inverse recovers `t*K + k`, `xPerm[s] = X[t]`, `wPerm[s] = W[t*K + k]`,
    and `s` lies inside expert `route(t*K + k)`'s contiguous slot interval. -/
theorem weight_route_correspondence (B K E : Nat) (hK : 0 < K)
    (route : Nat → Nat) (hvalid : ∀ i < B * K, route i < E)
    (X : Nat → Int) (W : Nat → Int) (t k : Nat) (ht : t < B) (hk : k < K) :
    let M := B * K
    let idx := t * K + k
    let s := slotMap M route idx
    invSlotMap M route s = idx ∧
    xPerm B K route X s = X t ∧
    wPerm B K route W s = W idx ∧
    offsets M route (route idx) ≤ s ∧
    s < offsets M route (route idx) + counts M route (route idx) := by
  intro M idx s
  have hidx : idx < M := by
    have := Nat.mul_le_mul_right K (Nat.succ_le_of_lt ht)
    rw [Nat.succ_mul] at this; omega
  have hinv : invSlotMap M route s = idx := (slotMap_bijection M E route hvalid).2.1 idx hidx
  have hdiv : idx / K = t := by
    show (t * K + k) / K = t
    rw [Nat.mul_comm, Nat.mul_add_div hK, Nat.div_eq_of_lt hk, Nat.add_zero]
  have hr : globalRank route idx < counts M route (route idx) :=
    countPrefix_strict_at_hit route idx M hidx
  refine .intro hinv (.intro ?_ (.intro ?_ (.intro ?_ ?_)))
  . unfold xPerm; rw [hinv, hdiv]
  . unfold wPerm; rw [hinv]
  . unfold s slotMap; omega
  . unfold s slotMap; omega

/-- Fixed ascending-`k` integer summation over `k in [0, n)`. -/
def sumInt (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sumInt f n + f n

theorem sumInt_mul_right (f : Nat → Int) (c : Int) :
    ∀ n, sumInt (fun k => f k * c) n = sumInt f n * c := by
  intro n
  induction n with
  | zero => simp [sumInt]
  | succ n ih =>
    simp only [sumInt, ih, Int.add_mul]

/-- Gather Combine for token `t` in fixed ascending `k = 0..K-1` order. -/
def combineToken (B K : Nat) (route : Nat → Nat)
    (W : Nat → Int) (YPerm : Nat → Int) (t : Nat) : Int :=
  sumInt (fun k => W (t * K + k) * YPerm (slotMap (B * K) route (t * K + k))) K

theorem sumInt_congr (f g : Nat → Int) (n : Nat) (h : ∀ k < n, f k = g k) :
    sumInt f n = sumInt g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumInt]
    rw [ih (fun k hk => h k (by omega)), h n (by omega)]

/-- General-weight exact token mass conservation identity:
    Under identity expert transform `Y_perm = xPerm`, Gather Combine recovers
    `combineToken(t) = (sum_{k < K} W[t*K + k]) * X[t]` exactly for arbitrary
    routing weights `W` and token activations `X`. -/
theorem token_mass_conservation (B K E : Nat) (hK : 0 < K)
    (route : Nat → Nat) (hvalid : ∀ i < B * K, route i < E)
    (X : Nat → Int) (W : Nat → Int) (t : Nat) (ht : t < B) :
    combineToken B K route W (xPerm B K route X) t =
    sumInt (fun k => W (t * K + k)) K * X t := by
  unfold combineToken
  have hcongr : ∀ k < K,
      W (t * K + k) * xPerm B K route X (slotMap (B * K) route (t * K + k)) =
      W (t * K + k) * X t := by
    intro k hk
    have hcorr := weight_route_correspondence B K E hK route hvalid X W t k ht hk
    rw [hcorr.2.1]
  rw [sumInt_congr _ _ K hcongr, sumInt_mul_right]

/-! ## 7. 4-warp parallel prefix scan equivalence (`amoe_dispatch_c1_kernel`) -/

/-- Sum `f` over half-open interval `[lo, lo + len)`. -/
def sumNatRange (f : Nat → Nat) (lo : Nat) : Nat → Nat
  | 0 => 0
  | len + 1 => sumNatRange f lo len + f (lo + len)

/-- Zero-extended per-expert value used by the 4-warp scan (`e < E ? val e : 0`). -/
def paddedVal (E : Nat) (f : Nat → Nat) (e : Nat) : Nat :=
  if e < E then f e else 0

/-- Per-thread 4-expert reduction (`oc` / `ot` in `amoe_dispatch_c1_kernel`, `tid in 0..127`). -/
def c1ThreadSum (E : Nat) (f : Nat → Nat) (tid : Nat) : Nat :=
  sumNatRange (paddedVal E f) (tid * 4) 4

/-- Single Kogge-Stone `__shfl_up_sync(0xffffffffu, v, d)` step across warp lanes
    (`if lane >= d then v[lane] + v[lane - d] else v[lane]`, `amoe_dispatch.cuh:59-64`). -/
def shflUpStep (d : Nat) (v : Nat → Nat) (lane : Nat) : Nat :=
  if lane ≥ d then v lane + v (lane - d) else v lane

/-- Exact 5-step warp inclusive prefix scan (`for (int d = 1; d < 32; d <<= 1)`
    in `ext/ml/moe/amoe_dispatch.cuh:59-64`). -/
def shflUpScan (v : Nat → Nat) : Nat → Nat :=
  shflUpStep 16 (shflUpStep 8 (shflUpStep 4 (shflUpStep 2 (shflUpStep 1 v))))

/-- Windowed lane sum over the last `min (lane + 1) m` lanes ending at `lane`
    (Kogge-Stone inductive invariant after shuffle steps `< m`). -/
def scanWin (v : Nat → Nat) (m lane : Nat) : Nat :=
  let len := min (lane + 1) m
  sumNatRange v (lane + 1 - len) len

/-- Inclusive warp-level prefix sum over lanes `0..lane` inside `warp in 0..3`,
    computed by the exact 5-step `__shfl_up_sync` scan (`w_oc` / `w_ot` in
    `ext/ml/moe/amoe_dispatch.cuh:58-64`). -/
def c1WarpIncl (E : Nat) (f : Nat → Nat) (warp lane : Nat) : Nat :=
  shflUpScan (fun l => c1ThreadSum E f (warp * 32 + l)) lane

/-- Warp total published by `lane == 31` into `s_w_off[warp]` / `s_w_toff[warp]`. -/
def c1WarpTotal (E : Nat) (f : Nat → Nat) (warp : Nat) : Nat :=
  c1WarpIncl E f warp 31

/-- Cross-warp exclusive block prefix (`blk_oc` / `blk_ot = sum_{w < warp} s_w[w]`). -/
def c1BlockExcl (E : Nat) (f : Nat → Nat) (warp : Nat) : Nat :=
  sumNatRange (c1WarpTotal E f) 0 warp

/-- Exclusive prefix emitted by thread `tid = e / 4` at local offset `j = e % 4`
    (`cur_o = blk_oc + (w_oc - oc) + sum_{k < j} c_loc[k]`). -/
def c1ScanExcl (E : Nat) (f : Nat → Nat) (e : Nat) : Nat :=
  let tid := e / 4
  let warp := tid / 32
  let lane := tid % 32
  c1BlockExcl E f warp + (c1WarpIncl E f warp lane - c1ThreadSum E f tid) +
    sumNatRange (paddedVal E f) (tid * 4) (e % 4)

/-- Total emitted by `tid == 127` (`warp = 3, lane = 31`) into `offsets[E]` / `tile_offsets[E]`. -/
def c1ScanTotal (E : Nat) (f : Nat → Nat) : Nat :=
  c1BlockExcl E f 3 + c1WarpIncl E f 3 31

theorem sumNatRange_add (f : Nat → Nat) (lo a : Nat) :
    ∀ b, sumNatRange f lo (a + b) = sumNatRange f lo a + sumNatRange f (lo + a) b := by
  intro b
  induction b with
  | zero => simp [sumNatRange]
  | succ b ih =>
    have h1 : a + (b + 1) = (a + b) + 1 := by omega
    have h2 : lo + (a + b) = (lo + a) + b := by omega
    rw [h1, sumNatRange, ih, sumNatRange, h2]
    omega

theorem sumNatRange_congr (f g : Nat → Nat) (lo n : Nat)
    (h : ∀ k < n, f (lo + k) = g (lo + k)) :
    sumNatRange f lo n = sumNatRange g lo n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumNatRange]
    rw [ih (fun k hk => h k (by omega)), h n (by omega)]

theorem sumNatRange_zero_tail (E : Nat) (f : Nat → Nat) (lo : Nat) (hge : E ≤ lo) :
    ∀ n, sumNatRange (paddedVal E f) lo n = 0 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumNatRange, ih, Nat.zero_add, paddedVal]
    have : ¬(lo + n < E) := by omega
    simp [this]

theorem sumNatRange_mul_block (g : Nat → Nat) (stride : Nat) (base : Nat) :
    ∀ k, sumNatRange (fun i => sumNatRange g (base + i * stride) stride) 0 k =
         sumNatRange g base (k * stride) := by
  intro k
  induction k with
  | zero => simp [sumNatRange]
  | succ k ih =>
    have hmul : (k + 1) * stride = k * stride + stride := by rw [Nat.add_mul, Nat.one_mul]
    simp only [sumNatRange, Nat.zero_add]
    rw [ih, hmul, sumNatRange_add]

theorem scanWin_one (v : Nat → Nat) (lane : Nat) :
    scanWin v 1 lane = v lane := by
  unfold scanWin
  have hmin : min (lane + 1) 1 = 1 := by omega
  have hsub : lane + 1 - 1 = lane := by omega
  simp only [hmin, hsub, sumNatRange, Nat.zero_add, Nat.add_zero]

theorem shflUpStep_win (v : Nat → Nat) (m : Nat) (u : Nat → Nat)
    (hu : ∀ l, u l = scanWin v m l) (lane : Nat) :
    shflUpStep m u lane = scanWin v (2 * m) lane := by
  unfold shflUpStep
  by_cases hge : lane >= m
  . simp only [hge, ite_true, hu]
    unfold scanWin
    have hloL : (lane - m + 1 - min (lane - m + 1) m) + min (lane - m + 1) m = lane + 1 - m := by omega
    simp only [(by omega : min (lane + 1) m = m)]
    rw [Nat.add_comm, <- hloL, (sumNatRange_add v (lane - m + 1 - min (lane - m + 1) m) (min (lane - m + 1) m) m).symm,
      (by omega : min (lane - m + 1) m + m = min (lane + 1) (2 * m)),
      (by omega : lane + 1 - min (lane + 1) (2 * m) = lane - m + 1 - min (lane - m + 1) m)]
  . simp only [hge, ite_false, hu]
    unfold scanWin
    simp only [(by omega : min (lane + 1) m = lane + 1), (by omega : min (lane + 1) (2 * m) = lane + 1)]

theorem shflUpScan_eq (v : Nat → Nat) (lane : Nat) (hlane : lane < 32) :
    shflUpScan v lane = sumNatRange v 0 (lane + 1) := by
  have h1 : ∀ l, shflUpStep 1 v l = scanWin v 2 l := fun l =>
    shflUpStep_win v 1 v (fun k => (scanWin_one v k).symm) l
  have h2 : ∀ l, shflUpStep 2 (shflUpStep 1 v) l = scanWin v 4 l := fun l =>
    shflUpStep_win v 2 _ h1 l
  have h4 : ∀ l, shflUpStep 4 (shflUpStep 2 (shflUpStep 1 v)) l = scanWin v 8 l := fun l =>
    shflUpStep_win v 4 _ h2 l
  have h8 : ∀ l, shflUpStep 8 (shflUpStep 4 (shflUpStep 2 (shflUpStep 1 v))) l = scanWin v 16 l :=
    fun l => shflUpStep_win v 8 _ h4 l
  have h16 : shflUpScan v lane = scanWin v 32 lane :=
    shflUpStep_win v 16 _ h8 lane
  rw [h16]
  unfold scanWin
  have hmin : min (lane + 1) 32 = lane + 1 := by omega
  have hsub : lane + 1 - (lane + 1) = 0 := by omega
  simp only [hmin, hsub]

/-- The 5-step `__shfl_up_sync` warp scan over per-thread 4-expert sums equals
    the closed-form inclusive prefix over lanes `0..lane` for every `lane < 32`. -/
theorem c1_shfl_up_scan_eq_warp_incl (E : Nat) (f : Nat → Nat) (warp lane : Nat)
    (hlane : lane < 32) :
    c1WarpIncl E f warp lane =
      sumNatRange (fun l => c1ThreadSum E f (warp * 32 + l)) 0 (lane + 1) := by
  unfold c1WarpIncl
  exact shflUpScan_eq (fun l => c1ThreadSum E f (warp * 32 + l)) lane hlane

theorem c1WarpIncl_eq_range (E : Nat) (f : Nat → Nat) (warp lane : Nat) (hlane : lane < 32) :
    c1WarpIncl E f warp lane = sumNatRange (paddedVal E f) (warp * 128) ((lane + 1) * 4) := by
  rw [c1_shfl_up_scan_eq_warp_incl E f warp lane hlane]
  unfold c1ThreadSum
  have hcongr : ∀ k < lane + 1,
      sumNatRange (paddedVal E f) ((warp * 32 + (0 + k)) * 4) 4 =
      sumNatRange (paddedVal E f) (warp * 128 + (0 + k) * 4) 4 := by
    intro k _
    have : (warp * 32 + (0 + k)) * 4 = warp * 128 + (0 + k) * 4 := by omega
    rw [this]
  rw [sumNatRange_congr (fun l => sumNatRange (paddedVal E f) ((warp * 32 + l) * 4) 4)
        (fun i => sumNatRange (paddedVal E f) (warp * 128 + i * 4) 4) 0 (lane + 1) hcongr,
      sumNatRange_mul_block]

theorem c1BlockExcl_eq_range (E : Nat) (f : Nat → Nat) (warp : Nat) :
    c1BlockExcl E f warp = sumNatRange (paddedVal E f) 0 (warp * 128) := by
  unfold c1BlockExcl c1WarpTotal
  have hcongr : ∀ k < warp,
      c1WarpIncl E f (0 + k) 31 = sumNatRange (paddedVal E f) (0 + (0 + k) * 128) 128 := by
    intro k _
    rw [c1WarpIncl_eq_range E f (0 + k) 31 (by omega)]; simp
  rw [sumNatRange_congr (fun w => c1WarpIncl E f w 31)
        (fun i => sumNatRange (paddedVal E f) (0 + i * 128) 128) 0 warp hcongr,
      sumNatRange_mul_block]

/-- Exact equivalence of the 4-warp parallel prefix scan (`amoe_dispatch_c1_kernel`
    in `ext/ml/moe/amoe_dispatch.cuh:47-89`, including the 5-step `__shfl_up_sync`
    warp inclusive scan at lines `59-64`) with the serial exclusive prefix sum
    for EVERY `1 <= E <= 512`, EVERY expert `e < E`, and the `tid == 127` sentinel `offsets[E]`. -/
theorem dispatch_c1_4warp_scan_eq_serial (E : Nat) (hE : E ≤ 512) (f : Nat → Nat) :
    (∀ e < E, c1ScanExcl E f e = sumNatRange f 0 e) ∧
    c1ScanTotal E f = sumNatRange f 0 E := by
  have hSame : ∀ m ≤ E, sumNatRange (paddedVal E f) 0 m = sumNatRange f 0 m := by
    intro m hm
    apply sumNatRange_congr
    intro k hk
    simp only [Nat.zero_add, paddedVal, show k < E by omega, ite_true]
  constructor
  . intro e he
    unfold c1ScanExcl
    dsimp only
    rw [c1BlockExcl_eq_range, c1WarpIncl_eq_range _ _ _ _ (by omega)]
    have htidEq : e / 4 / 32 * 128 + e / 4 % 32 * 4 = e / 4 * 4 := by omega
    have h1 := sumNatRange_add (paddedVal E f) 0 (e / 4 / 32 * 128) (e / 4 % 32 * 4)
    have h2 := sumNatRange_add (paddedVal E f) 0 (e / 4 * 4) (e % 4)
    simp only [Nat.zero_add, htidEq] at h1 h2
    rw [(by omega : (e / 4 % 32 + 1) * 4 = (e / 4 % 32) * 4 + 4), sumNatRange_add, htidEq]
    unfold c1ThreadSum
    rw [Nat.add_sub_cancel, <- h1, <- h2, (by omega : e / 4 * 4 + e % 4 = e), hSame e (by omega)]
  . unfold c1ScanTotal
    rw [c1BlockExcl_eq_range, c1WarpIncl_eq_range _ _ _ _ (by omega)]
    have h1 := (sumNatRange_add (paddedVal E f) 0 (3 * 128) ((31 + 1) * 4)).symm
    simp only [Nat.zero_add] at h1
    rw [h1, (by omega : 3 * 128 + (31 + 1) * 4 = E + (512 - E)), sumNatRange_add, Nat.zero_add,
      sumNatRange_zero_tail E f E (Nat.le_refl _), Nat.add_zero, hSame E (Nat.le_refl _)]

end AlienMoE.Dispatch
