/- AlienVLM Static VRAM Arena Safety Proofs (Init-only Lean 4, 0 sorry, 0 custom axioms).
   Mirrors the 256-byte aligned static single-slab planner in `ext/ml/vlm/vlm_planner.aln`
   and `ext/ml/vlm/vlm_arena_manifest.h` across Qwen2.5-VL (BF16/FP8) and SigLIP-SO400M-384.
-/

namespace AlienVlm.Arena

/-- Round byte count `n` up to the next multiple of 256 bytes. -/
def alignUp256 (n : Nat) : Nat := (n + 255) / 256 * 256

theorem alignUp256_mod (n : Nat) : alignUp256 n % 256 = 0 := by
  unfold alignUp256; exact Nat.mul_mod_left _ _

theorem alignUp256_ge (n : Nat) : n ≤ alignUp256 n := by
  simp [alignUp256] <;> omega

theorem alignUp256_lt (n : Nat) : alignUp256 n < n + 256 := by
  simp [alignUp256] <;> omega

theorem alignUp256_mono {a b : Nat} (h : a ≤ b) : alignUp256 a ≤ alignUp256 b := by
  unfold alignUp256
  exact Nat.mul_le_mul_right 256 (Nat.div_le_div_right (by omega))

theorem alignUp256_of_aligned {n : Nat} (h : n % 256 = 0) : alignUp256 n = n := by
  simp [alignUp256] <;> omega

theorem alignUp256_idem (n : Nat) : alignUp256 (alignUp256 n) = alignUp256 n :=
  alignUp256_of_aligned (alignUp256_mod n)

/-- A carved byte region `[base, base + size)`. -/
structure Region where
  base : Nat
  size : Nat
  deriving DecidableEq, Repr

/-- Two regions are byte-disjoint when one ends at or before the other starts. -/
def Region.disjoint (a b : Region) : Prop :=
  a.base + a.size ≤ b.base ∨ b.base + b.size ≤ a.base

/-- Monotonic 256-byte-aligned static carving from `cursor`. -/
def carveRegions (cursor : Nat) : List Nat → List Region
  | [] => []
  | sz :: rest =>
      let asz := alignUp256 sz
      { base := cursor, size := asz } :: carveRegions (cursor + asz) rest

/-- Final cursor byte offset after carving all sizes. -/
def carveEnd (cursor : Nat) : List Nat → Nat
  | [] => cursor
  | sz :: rest => carveEnd (cursor + alignUp256 sz) rest

theorem carveEnd_ge (cursor : Nat) (szs : List Nat) : cursor ≤ carveEnd cursor szs := by
  induction szs generalizing cursor with
  | nil => exact Nat.le_refl cursor
  | cons sz rest ih =>
      simp only [carveEnd]
      exact Nat.le_trans (Nat.le_add_right cursor (alignUp256 sz)) (ih _)

theorem carveEnd_aligned {cursor : Nat} (hc : cursor % 256 = 0) (szs : List Nat) :
    carveEnd cursor szs % 256 = 0 := by
  induction szs generalizing cursor with
  | nil => exact hc
  | cons sz rest ih =>
      simp only [carveEnd]
      apply ih
      have hm := alignUp256_mod sz
      omega

theorem carveRegions_all_ge (cursor : Nat) (szs : List Nat) :
    ∀ r ∈ carveRegions cursor szs, cursor ≤ r.base ∧ r.base + r.size ≤ carveEnd cursor szs := by
  induction szs generalizing cursor with
  | nil => intro r hr; cases hr
  | cons sz rest ih =>
      intro r hr
      simp only [carveRegions, List.mem_cons] at hr
      rcases hr with rfl | hmem
      · constructor
        · exact Nat.le_refl cursor
        · simp only [carveEnd]; exact carveEnd_ge _ rest
      · have hsub := ih (cursor + alignUp256 sz) r hmem
        constructor
        · exact Nat.le_trans (Nat.le_add_right cursor _) hsub.1
        · simp only [carveEnd]; exact hsub.2

theorem carveRegions_aligned {cursor : Nat} (hc : cursor % 256 = 0) (szs : List Nat) :
    ∀ r ∈ carveRegions cursor szs, r.base % 256 = 0 ∧ r.size % 256 = 0 := by
  induction szs generalizing cursor with
  | nil => intro r hr; cases hr
  | cons sz rest ih =>
      intro r hr
      simp only [carveRegions, List.mem_cons] at hr
      have hm := alignUp256_mod sz
      rcases hr with rfl | hmem
      · exact ⟨hc, hm⟩
      · exact ih (by omega) r hmem

/-- Every pair of distinct carved regions is strictly byte-disjoint. -/
theorem carveRegions_pairwise_disjoint (cursor : Nat) (szs : List Nat) :
    (carveRegions cursor szs).Pairwise Region.disjoint := by
  induction szs generalizing cursor with
  | nil => simp [carveRegions]
  | cons sz rest ih =>
      simp only [carveRegions, List.pairwise_cons]
      refine ⟨?_, ih _⟩
      intro r hr
      left
      exact (carveRegions_all_ge (cursor + alignUp256 sz) rest r hr).1

/-- 64-bit unsigned non-overflow bound: if `carveEnd 0 szs + ws < 2^64`, every region endpoint fits in u64. -/
def U64_LIMIT : Nat := 18446744073709551616

theorem carveRegions_u64_no_overflow {szs : List Nat} {ws : Nat}
    (h : carveEnd 0 szs + ws < U64_LIMIT) :
    ∀ r ∈ carveRegions 0 szs, r.base + r.size < U64_LIMIT := by
  intro r hr
  have hb := (carveRegions_all_ge 0 szs r hr).2
  omega

/-- Phase-disjoint scratch sharing: `vit_work`, `prefill_work`, and `decode_work`
    occupy the single `A_work` overlay `[off_work, off_work + max(vit, prefill, decode))`
    and never overlap `A_persist` (which holds `vis_embed_buf` across phases). -/
inductive VlmPhase where
  | encode | prefill | decode
  deriving DecidableEq, Repr

def phaseWorkRegion (offWork vitBytes preBytes decBytes : Nat) (ph : VlmPhase) : Region :=
  match ph with
  | .encode  => { base := offWork, size := alignUp256 vitBytes }
  | .prefill => { base := offWork, size := alignUp256 preBytes }
  | .decode  => { base := offWork, size := alignUp256 decBytes }

theorem phaseWork_contained_in_aWork (offWork vitB preB decB : Nat) (ph : VlmPhase) :
    let aWork := max (alignUp256 vitB) (max (alignUp256 preB) (alignUp256 decB))
    let r := phaseWorkRegion offWork vitB preB decB ph
    offWork ≤ r.base ∧ r.base + r.size ≤ offWork + aWork := by
  cases ph <;> simp [phaseWorkRegion] <;> omega

theorem phaseWork_disjoint_from_persist {offPersist persistB offWork vitB preB decB : Nat}
    (hsep : offPersist + persistB ≤ offWork) (ph : VlmPhase) :
    Region.disjoint { base := offPersist, size := persistB }
                    (phaseWorkRegion offWork vitB preB decB ph) := by
  cases ph <;> left <;> simpa [phaseWorkRegion] using hsep

end AlienVlm.Arena
