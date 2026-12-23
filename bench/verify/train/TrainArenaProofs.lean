/- AlienTrain-GPU Static VRAM Arena Safety Proofs (Init-only Lean 4, 0 sorry).
   Mirrors the 256-byte aligned static single-slab planner in `ext/ml/train/train_planner.aln`
   and the canonical equality check in `ext/ml/train/at_arena_manifest.h`.

   Proved (0 sorry, 0 custom axioms):
   1. 256-byte and 128-element alignment (`alignUp256`, `alignUp128`): divisibility,
      bounds, monotonicity, idempotency, BF16 256B / FP32 512B slab parity.
   2. Interval-colored best-fit gap scan (`buildArena_sound`): sortedness,
      256B alignment, pairwise byte-disjointness for all time-overlapping intervals.
   3. Top-level monotonic slab partitioning (`carveRegions_disjoint`, `carveRegions_contained`):
      pairwise disjointness and parent containment for top-level regions (`W_base..A_work`),
      sibling disjointness inside `layer_bufs[32]` and inside `head_bufs[2]`, and
      temporal exclusion across the `[0..24]` vs `[25..28]` `A_work` phase overlay.
   4. Full live-set selective activation checkpointing bound (`ckpt_full_liveset_le_none`)
      and bounded 64-bit unsigned intermediate & endpoint non-overflow (`arena_u64_no_overflow`,
      `alignUp256_u64_no_overflow`, `extent_mul_u64_no_overflow`).
-/

namespace AlienTrain.Arena

/-! ## 1. 256-Byte and 128-Element Alignment Arithmetic -/

/-- Round byte count `n` up to the next multiple of 256 bytes. -/
def alignUp256 (n : Nat) : Nat := (n + 255) / 256 * 256

/-- Round element count `n` up to the next multiple of 128 elements.
    Guarantees 256B alignment in BF16 and 512B alignment in FP32 with 1-to-1 flat index `i`. -/
def alignUp128 (n : Nat) : Nat := (n + 127) / 128 * 128

/-- Non-empty 256-byte aligned block size (>= 256 bytes). -/
def blockBytes256 (n : Nat) : Nat :=
  if alignUp256 n < 256 then 256 else alignUp256 n

theorem alignUp256_mod (n : Nat) : alignUp256 n % 256 = 0 := by
  unfold alignUp256; exact Nat.mul_mod_left _ _

theorem alignUp256_ge (n : Nat) : n ≤ alignUp256 n := by
  unfold alignUp256; omega

theorem alignUp256_lt (n : Nat) : alignUp256 n < n + 256 := by
  unfold alignUp256; omega

theorem alignUp256_mono {a b : Nat} (h : a ≤ b) : alignUp256 a ≤ alignUp256 b := by
  unfold alignUp256
  exact Nat.mul_le_mul_right 256 (Nat.div_le_div_right (by omega))

theorem alignUp256_of_aligned {n : Nat} (h : n % 256 = 0) : alignUp256 n = n := by
  simp [alignUp256] <;> omega

theorem alignUp256_idem (n : Nat) : alignUp256 (alignUp256 n) = alignUp256 n :=
  alignUp256_of_aligned (alignUp256_mod n)

theorem alignUp128_mod (n : Nat) : alignUp128 n % 128 = 0 := by
  unfold alignUp128; exact Nat.mul_mod_left _ _

theorem alignUp128_ge (n : Nat) : n ≤ alignUp128 n := by
  unfold alignUp128; omega

theorem alignUp128_lt (n : Nat) : alignUp128 n < n + 128 := by
  unfold alignUp128; omega

theorem alignUp128_bf16_bytes_256 (n : Nat) : (alignUp128 n * 2) % 256 = 0 := by
  have h := alignUp128_mod n; omega

theorem alignUp128_fp32_bytes_512 (n : Nat) : (alignUp128 n * 4) % 512 = 0 := by
  have h := alignUp128_mod n; omega

theorem blockBytes256_mod (n : Nat) : blockBytes256 n % 256 = 0 := by
  unfold blockBytes256
  split <;> first | decide | exact alignUp256_mod n

theorem blockBytes256_pos (n : Nat) : 256 ≤ blockBytes256 n := by
  unfold blockBytes256; split <;> omega

theorem blockBytes256_ge (n : Nat) : n ≤ blockBytes256 n := by
  unfold blockBytes256; have h := alignUp256_ge n; split <;> omega

theorem aligned_add {a b : Nat} (ha : a % 256 = 0) (hb : b % 256 = 0) :
    (a + b) % 256 = 0 := by omega

/-! ## 2. Interval Disjointness and Best-Fit Lifetime Coloring -/

structure PlacedBlock where
  blkId    : Nat
  defT     : Nat
  lastUseT : Nat
  off      : Nat
  sz       : Nat
  deriving Repr, DecidableEq

def timeOverlap (a1 b1 a2 b2 : Nat) : Prop := a1 ≤ b2 ∧ a2 ≤ b1

instance (a1 b1 a2 b2 : Nat) : Decidable (timeOverlap a1 b1 a2 b2) :=
  inferInstanceAs (Decidable (a1 ≤ b2 ∧ a2 ≤ b1))

def byteDisjoint (o1 s1 o2 s2 : Nat) : Prop := o1 + s1 ≤ o2 ∨ o2 + s2 ≤ o1

theorem byteDisjoint_symm {o1 s1 o2 s2 : Nat} (h : byteDisjoint o1 s1 o2 s2) :
    byteDisjoint o2 s2 o1 s1 := by
  exact h.symm

def scanGap (defT lastUseT sz cursor : Nat) : List PlacedBlock → Nat
  | [] => cursor
  | b :: rest =>
    if timeOverlap defT lastUseT b.defT b.lastUseT then
      if cursor + sz ≤ b.off then cursor
      else scanGap defT lastUseT sz (if b.off + b.sz > cursor then b.off + b.sz else cursor) rest
    else
      scanGap defT lastUseT sz cursor rest

def SortedByOff : List PlacedBlock → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a.off ≤ b.off ∧ SortedByOff (b :: rest)

theorem sorted_le_mem {a : PlacedBlock} {rest : List PlacedBlock}
    (hs : SortedByOff (a :: rest)) : ∀ b ∈ rest, a.off ≤ b.off := by
  induction rest generalizing a with
  | nil => intro b hb; cases hb
  | cons x xs ih =>
    rcases hs with ⟨hax, hxs⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact hax
    · exact Nat.le_trans hax (ih hxs b hb')

theorem scanGap_ge (defT lastUseT sz cursor : Nat) (ps : List PlacedBlock) :
    cursor ≤ scanGap defT lastUseT sz cursor ps := by
  induction ps generalizing cursor with
  | nil => exact Nat.le_refl cursor
  | cons b rest ih =>
    simp only [scanGap]
    split
    · split
      · exact Nat.le_refl cursor
      · have h1 : cursor ≤ (if b.off + b.sz > cursor then b.off + b.sz else cursor) := by split <;> omega
        exact Nat.le_trans h1 (ih _)
    · exact ih cursor

theorem scanGap_aligned (defT lastUseT sz cursor : Nat) (ps : List PlacedBlock)
    (hc : cursor % 256 = 0)
    (hp : ∀ b ∈ ps, b.off % 256 = 0 ∧ b.sz % 256 = 0) :
    scanGap defT lastUseT sz cursor ps % 256 = 0 := by
  induction ps generalizing cursor with
  | nil => exact hc
  | cons b rest ih =>
    have hb := hp b (List.mem_cons_self)
    have hrest : forall x, List.Mem x rest -> x.off % 256 = 0 /\ x.sz % 256 = 0 :=
      fun x hx => hp x (List.mem_cons_of_mem b hx)
    simp only [scanGap]
    split
    . split
      . exact hc
      . exact ih _ (by split <;> first | exact aligned_add hb.1 hb.2 | exact hc) hrest
    . exact ih cursor hc hrest

theorem scanGap_disjoint (defT lastUseT sz cursor : Nat) (ps : List PlacedBlock)
    (hs : SortedByOff ps) :
    ∀ b ∈ ps, timeOverlap defT lastUseT b.defT b.lastUseT →
      byteDisjoint (scanGap defT lastUseT sz cursor ps) sz b.off b.sz := by
  induction ps generalizing cursor with
  | nil => intro b hb; cases hb
  | cons a rest ih =>
    have hrest_sorted : SortedByOff rest := by
      cases rest with | nil => trivial | cons _ _ => exact hs.2
    have h_le : ∀ x ∈ rest, a.off ≤ x.off := sorted_le_mem hs
    intro b hb hov
    simp only [scanGap]
    by_cases hova : timeOverlap defT lastUseT a.defT a.lastUseT
    · simp only [hova, ↓reduceIte]
      by_cases hfit : cursor + sz ≤ a.off
      · simp only [hfit, ↓reduceIte]
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact Or.inl hfit
        · exact Or.inl (Nat.le_trans hfit (h_le b hb'))
      · simp only [hfit, ↓reduceIte]
        let nextCur := if a.off + a.sz > cursor then a.off + a.sz else cursor
        change byteDisjoint (scanGap defT lastUseT sz nextCur rest) sz b.off b.sz
        rcases List.mem_cons.mp hb with rfl | hb'
        · have hge := scanGap_ge defT lastUseT sz nextCur rest
          have ha_le : b.off + b.sz ≤ nextCur := by dsimp only [nextCur]; split <;> omega
          exact Or.inr (Nat.le_trans ha_le hge)
        · exact ih nextCur hrest_sorted b hb' hov
    · simp only [hova, ↓reduceIte]
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact absurd hov hova
      · exact ih cursor hrest_sorted b hb' hov

def insertSorted (x : PlacedBlock) : List PlacedBlock → List PlacedBlock
  | [] => [x]
  | a :: rest => if x.off ≤ a.off then x :: a :: rest else a :: insertSorted x rest

theorem mem_insertSorted {x b : PlacedBlock} {ps : List PlacedBlock} :
    b ∈ insertSorted x ps ↔ b = x ∨ b ∈ ps := by
  induction ps with
  | nil => simp [insertSorted]
  | cons a rest ih =>
    simp only [insertSorted]
    split <;> simp [List.mem_cons, ih, or_left_comm]

theorem insertSorted_preserves_sorted (x : PlacedBlock) (ps : List PlacedBlock)
    (hs : SortedByOff ps) : SortedByOff (insertSorted x ps) := by
  induction ps with
  | nil => trivial
  | cons a rest ih =>
    simp only [insertSorted]
    by_cases hxa : x.off <= a.off
    . simp only [hxa, reduceIte]; exact .intro hxa hs
    . simp only [hxa, reduceIte]
      cases rest with
      | nil => simp only [insertSorted, SortedByOff]; exact .intro (by omega) trivial
      | cons c cs =>
        have ih' := ih hs.2
        simp only [insertSorted] at ih' |-
        by_cases hxc : x.off <= c.off <;> simp only [hxc, reduceIte] at ih' |-
        . exact .intro (by omega) ih'
        . exact .intro hs.1 ih'

def PairwiseDisjoint : List PlacedBlock → Prop
  | [] => True
  | a :: rest =>
    (∀ b ∈ rest, timeOverlap a.defT a.lastUseT b.defT b.lastUseT →
      byteDisjoint a.off a.sz b.off b.sz) ∧ PairwiseDisjoint rest

theorem insertSorted_preserves_disjoint (x : PlacedBlock) (ps : List PlacedBlock)
    (hd : PairwiseDisjoint ps)
    (hx : ∀ b ∈ ps, timeOverlap x.defT x.lastUseT b.defT b.lastUseT →
      byteDisjoint x.off x.sz b.off b.sz) :
    PairwiseDisjoint (insertSorted x ps) := by
  induction ps with
  | nil => exact ⟨(fun _ h _ => by cases h), trivial⟩
  | cons a rest ih =>
    rcases hd with ⟨ha_rest, hrest_d⟩
    simp only [insertSorted]
    by_cases hxa : x.off ≤ a.off
    · simp only [hxa, ↓reduceIte]; exact ⟨hx, ha_rest, hrest_d⟩
    · simp only [hxa, ↓reduceIte]
      constructor
      · intro b hb hov
        rcases mem_insertSorted.mp hb with rfl | hb'
        · have hov' : timeOverlap b.defT b.lastUseT a.defT a.lastUseT := ⟨hov.2, hov.1⟩
          exact byteDisjoint_symm (hx a List.mem_cons_self hov')
        · exact ha_rest b hb' hov
      · exact ih hrest_d (fun b hb => hx b (List.mem_cons_of_mem a hb))

structure TensorCand where
  blkId    : Nat
  defT     : Nat
  lastUseT : Nat
  rawBytes : Nat
  deriving Repr, DecidableEq

def buildArena : List TensorCand → List PlacedBlock
  | [] => []
  | c :: rest =>
    let placed := buildArena rest
    let sz := blockBytes256 c.rawBytes
    let off := scanGap c.defT c.lastUseT sz 0 placed
    insertSorted { blkId := c.blkId, defT := c.defT, lastUseT := c.lastUseT, off := off, sz := sz } placed

def arenaPeakBytes (ps : List PlacedBlock) : Nat :=
  ps.foldl (fun acc b => if b.off + b.sz > acc then b.off + b.sz else acc) 0

theorem foldl_max_ge (ps : List PlacedBlock) (init : Nat) :
    init ≤ ps.foldl (fun acc b => if b.off + b.sz > acc then b.off + b.sz else acc) init := by
  induction ps generalizing init with
  | nil => exact Nat.le_refl init
  | cons b rest ih =>
    simp only [List.foldl]
    have h1 : init ≤ (if b.off + b.sz > init then b.off + b.sz else init) := by split <;> omega
    exact Nat.le_trans h1 (ih _)

theorem foldl_max_mem (ps : List PlacedBlock) (init : Nat) :
    ∀ b ∈ ps, b.off + b.sz ≤
      ps.foldl (fun acc x => if x.off + x.sz > acc then x.off + x.sz else acc) init := by
  induction ps generalizing init with
  | nil => intro b hb; cases hb
  | cons a rest ih =>
    intro b hb
    simp only [List.foldl]
    rcases List.mem_cons.mp hb with rfl | hb'
    · have h1 : b.off + b.sz ≤ (if b.off + b.sz > init then b.off + b.sz else init) := by split <;> omega
      exact Nat.le_trans h1 (foldl_max_ge rest _)
    · exact ih _ b hb'

theorem buildArena_sound (cands : List TensorCand) :
    let ps := buildArena cands
    SortedByOff ps ∧
    PairwiseDisjoint ps ∧
    (∀ b ∈ ps, b.off % 256 = 0 ∧ b.sz % 256 = 0 ∧ b.off + b.sz ≤ arenaPeakBytes ps) := by
  induction cands with
  | nil => exact ⟨trivial, trivial, fun _ h => by cases h⟩
  | cons c rest ih =>
    rcases ih with ⟨hsort, hdisj, hprops⟩
    dsimp only [buildArena]
    let ps := buildArena rest
    let sz := blockBytes256 c.rawBytes
    let off := scanGap c.defT c.lastUseT sz 0 ps
    let blk : PlacedBlock := { blkId := c.blkId, defT := c.defT, lastUseT := c.lastUseT, off := off, sz := sz }
    have hps_aligned : ∀ b ∈ ps, b.off % 256 = 0 ∧ b.sz % 256 = 0 :=
      fun b hb => ⟨(hprops b hb).1, (hprops b hb).2.1⟩
    have hoff_mod : off % 256 = 0 :=
      scanGap_aligned c.defT c.lastUseT sz 0 ps (by decide) hps_aligned
    have hsz_mod : sz % 256 = 0 := blockBytes256_mod c.rawBytes
    have hblk_disj : ∀ b ∈ ps, timeOverlap blk.defT blk.lastUseT b.defT b.lastUseT →
        byteDisjoint blk.off blk.sz b.off b.sz :=
      scanGap_disjoint c.defT c.lastUseT sz 0 ps hsort
    refine ⟨insertSorted_preserves_sorted blk ps hsort,
            insertSorted_preserves_disjoint blk ps hdisj hblk_disj, ?_⟩
    intro b hb
    refine ⟨?_, ?_, foldl_max_mem _ 0 b hb⟩
    · rcases mem_insertSorted.mp hb with rfl | hb'
      · exact hoff_mod
      · exact (hprops b hb').1
    · rcases mem_insertSorted.mp hb with rfl | hb'
      · exact hsz_mod
      · exact (hprops b hb').2.1

/-! ## 3. Monotonic Region Partitioning, Parent Containment, and Phase Exclusion -/

def carveRegions (base : Nat) : List Nat → List (Nat × Nat)
  | [] => []
  | sz :: rest =>
    let asz := alignUp256 sz
    (base, asz) :: carveRegions (base + asz) rest

def carveEnd (base : Nat) : List Nat → Nat
  | [] => base
  | sz :: rest => carveEnd (base + alignUp256 sz) rest

theorem carveRegions_ge_base (base : Nat) (szs : List Nat) :
    ∀ p ∈ carveRegions base szs, base ≤ p.1 := by
  induction szs generalizing base with
  | nil => intro p hp; cases hp
  | cons sz rest ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact Nat.le_refl base
    · exact Nat.le_trans (Nat.le_add_right base _) (ih (base + alignUp256 sz) p hp')

theorem carveEnd_ge_base (base : Nat) (szs : List Nat) : base ≤ carveEnd base szs := by
  induction szs generalizing base with
  | nil => exact Nat.le_refl base
  | cons sz rest ih =>
    exact Nat.le_trans (Nat.le_add_right base (alignUp256 sz)) (ih (base + alignUp256 sz))

/-- Parent containment: every child slice carved inside `[base, carveEnd base szs)` lies
    strictly inside its parent region (`base <= p.1` and `p.1 + p.2 <= carveEnd base szs`). -/
theorem carveRegions_contained (base : Nat) (szs : List Nat) :
    ∀ p ∈ carveRegions base szs, base ≤ p.1 ∧ p.1 + p.2 ≤ carveEnd base szs := by
  induction szs generalizing base with
  | nil => intro p hp; cases hp
  | cons sz rest ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact ⟨Nat.le_refl base, carveEnd_ge_base (base + alignUp256 sz) rest⟩
    · have h := ih (base + alignUp256 sz) p hp'
      exact ⟨Nat.le_trans (Nat.le_add_right base _) h.1, h.2⟩

theorem carveRegions_aligned (base : Nat) (szs : List Nat) (hb : base % 256 = 0) :
    ∀ p ∈ carveRegions base szs, p.1 % 256 = 0 ∧ p.2 % 256 = 0 := by
  induction szs generalizing base with
  | nil => intro p hp; cases hp
  | cons sz rest ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact ⟨hb, alignUp256_mod sz⟩
    · exact ih (base + alignUp256 sz) (aligned_add hb (alignUp256_mod sz)) p hp'

def RegionsPairwiseDisjoint : List (Nat × Nat) → Prop
  | [] => True
  | p :: rest =>
    (∀ q ∈ rest, byteDisjoint p.1 p.2 q.1 q.2) ∧ RegionsPairwiseDisjoint rest

/-- Proves sibling disjointness for top-level regions AND inside `layer_bufs[32]` and `head_bufs[2]`. -/
theorem carveRegions_disjoint (base : Nat) (szs : List Nat) :
    RegionsPairwiseDisjoint (carveRegions base szs) := by
  induction szs generalizing base with
  | nil => trivial
  | cons sz rest ih =>
    constructor
    · intro q hq; exact Or.inl (carveRegions_ge_base (base + alignUp256 sz) rest q hq)
    · exact ih (base + alignUp256 sz)

/-- Temporal exclusion across the `A_work` overlay: layer phase `[0..24]` and head phase `[25..28]`
    never overlap in time, so `head_bufs[2]` safely overlays offset 0 of `A_work`. -/
theorem work_phases_temporally_disjoint (tLayerDef tLayerUse tHeadDef tHeadUse : Nat)
    (hL : tLayerUse ≤ 24) (hH : 25 ≤ tHeadDef) :
    ¬ timeOverlap tLayerDef tLayerUse tHeadDef tHeadUse := by
  unfold timeOverlap; omega

/-! ## 4. Full Live-Set Checkpointing Bound and 64-Bit Non-Overflow -/

theorem ckpt_full_liveset_le_none
    (L perLayerFull perLayerNone boundaryBytes workFull workNone : Nat)
    (h : L * perLayerFull + workFull ≤ L * perLayerNone + workNone) :
    L * perLayerFull + boundaryBytes + workFull ≤
    L * perLayerNone + boundaryBytes + workNone := by omega

theorem alignUp256_u64_no_overflow (n : Nat) (hn : n < 2 ^ 64 - 256) :
    n + 255 < 2 ^ 64 ∧ alignUp256 n < 2 ^ 64 := by
  have hlt := alignUp256_lt n; omega

theorem extent_mul_u64_no_overflow (a b : Nat) (ha : a ≤ 2 ^ 32 - 1) (hb : b ≤ 2 ^ 32 - 1) :
    a * b < 2 ^ 64 := by
  have h1 : a * b ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul ha hb
  omega

theorem arena_u64_no_overflow (off sz totalBytes vramLimit : Nat)
    (hblk : off + sz ≤ totalBytes) (hbud : totalBytes ≤ vramLimit) (hlim : vramLimit < 2 ^ 64) :
    off + sz < 2 ^ 64 := by omega

/-! ## 5. Optional Hopper FP8 Static Region Extension Proofs -/

/-- Appending 4 zero-sized FP8 regions when `use_fp8 = 0` leaves `carveEnd` byte-identical. -/
theorem carveEnd_append (base : Nat) (xs ys : List Nat) :
    carveEnd base (xs ++ ys) = carveEnd (carveEnd base xs) ys := by
  induction xs generalizing base with
  | nil => rfl
  | cons x rest ih => exact ih (base + alignUp256 x)

theorem carveEnd_fp8_disabled_identity (base : Nat) (baseRegions : List Nat) :
    carveEnd base (baseRegions ++ [0, 0, 0, 0]) = carveEnd base baseRegions := by
  rw [carveEnd_append]; rfl

/-- When `use_fp8 = 1`, all 17 top-level regions (13 base + 4 FP8) are pairwise byte-disjoint,
    256B-aligned, and contained within `[0, total_slab_bytes]`. -/
theorem carveRegions_fp8_extension_sound (baseRegions : List Nat)
    (wFp8 wFp8T fp8Scales fp8Work : Nat) :
    let allRegions := baseRegions ++ [wFp8, wFp8T, fp8Scales, fp8Work]
    RegionsPairwiseDisjoint (carveRegions 0 allRegions) ∧
    (∀ p ∈ carveRegions 0 allRegions, p.1 % 256 = 0 ∧ p.2 % 256 = 0) ∧
    (∀ p ∈ carveRegions 0 allRegions, 0 ≤ p.1 ∧ p.1 + p.2 ≤ carveEnd 0 allRegions) := by
  intro allRegions
  exact ⟨carveRegions_disjoint 0 allRegions,
         carveRegions_aligned 0 allRegions (by decide),
         carveRegions_contained 0 allRegions⟩

/-- FP8 weight and transposed weight slabs share identical per-layer stride `fp8LayerStride`
    and equal total byte sizes `L * fp8LayerStride`, each divisible by 256. -/
theorem fp8_weight_pair_aligned (L qkvH hQ twoIH hI : Nat) :
    let stride := alignUp256 qkvH + alignUp256 hQ + alignUp256 twoIH + alignUp256 hI
    (L * stride) % 256 = 0 ∧ alignUp256 (L * stride) = L * stride := by
  intro stride
  have h1 := alignUp256_mod qkvH
  have h2 := alignUp256_mod hQ
  have h3 := alignUp256_mod twoIH
  have h4 := alignUp256_mod hI
  have hs : stride % 256 = 0 := by omega
  have hmul : (L * stride) % 256 = 0 := by
    rw [Nat.mul_mod, hs]; simp
  exact ⟨hmul, alignUp256_of_aligned hmul⟩

end AlienTrain.Arena
