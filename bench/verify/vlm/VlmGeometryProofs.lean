/- AlienVLM Geometry, Bijection, M-RoPE, Checked-GEMM, and Registry/Page-Allocator Proofs.
   Init-only Lean 4 (0 sorry, 0 admit, 0 axiom, 0 opaque, 0 native_decide).
-/

namespace AlienVlm.Geometry

/-! ## 1. Bijection & Inverse Permutation Laws (`window_index` / `reverse_index`) -/

/-- A pair of maps on `Fin n` is a bijection witness when they are mutual inverses. -/
structure FinBijection (n : Nat) where
  fwd : Fin n → Fin n
  inv : Fin n → Fin n
  left_inv  : ∀ i : Fin n, inv (fwd i) = i
  right_inv : ∀ j : Fin n, fwd (inv j) = j

/-- Lifting a macro-patch bijection `Fin M -> Fin M` by 2x2 merge factor `4` yields
    a bijection on `Fin (4 * M)` preserving each 4-patch group contiguously. -/
def liftBijection4 {M : Nat} (b : FinBijection M) : FinBijection (4 * M) where
  fwd i :=
    let q : Fin M := ⟨i.val / 4, Nat.div_lt_of_lt_mul (by omega)⟩
    let r : Nat := i.val % 4
    ⟨(b.fwd q).val * 4 + r, by have hq := (b.fwd q).isLt; omega⟩
  inv j :=
    let q : Fin M := ⟨j.val / 4, Nat.div_lt_of_lt_mul (by omega)⟩
    let r : Nat := j.val % 4
    ⟨(b.inv q).val * 4 + r, by have hq := (b.inv q).isLt; omega⟩
  left_inv i := by
    apply Fin.ext
    have hr : i.val % 4 < 4 := Nat.mod_lt _ (by omega)
    have hdiv : ((b.fwd ⟨i.val / 4, Nat.div_lt_of_lt_mul (by omega)⟩).val * 4 + i.val % 4) / 4 =
                (b.fwd ⟨i.val / 4, Nat.div_lt_of_lt_mul (by omega)⟩).val := by omega
    have hmod : ((b.fwd ⟨i.val / 4, Nat.div_lt_of_lt_mul (by omega)⟩).val * 4 + i.val % 4) % 4 =
                i.val % 4 := by omega
    have hfin : (⟨((b.fwd ⟨i.val / 4, Nat.div_lt_of_lt_mul (by omega)⟩).val * 4 + i.val % 4) / 4,
                  Nat.div_lt_of_lt_mul (by have := (b.fwd ⟨i.val / 4, Nat.div_lt_of_lt_mul (by omega)⟩).isLt; omega)⟩ : Fin M) =
                b.fwd ⟨i.val / 4, Nat.div_lt_of_lt_mul (by omega)⟩ := by
      apply Fin.ext; exact hdiv
    simp only [hfin, b.left_inv, hmod]
    omega
  right_inv j := by
    apply Fin.ext
    have hr : j.val % 4 < 4 := Nat.mod_lt _ (by omega)
    have hdiv : ((b.inv ⟨j.val / 4, Nat.div_lt_of_lt_mul (by omega)⟩).val * 4 + j.val % 4) / 4 =
                (b.inv ⟨j.val / 4, Nat.div_lt_of_lt_mul (by omega)⟩).val := by omega
    have hmod : ((b.inv ⟨j.val / 4, Nat.div_lt_of_lt_mul (by omega)⟩).val * 4 + j.val % 4) % 4 =
                j.val % 4 := by omega
    have hfin : (⟨((b.inv ⟨j.val / 4, Nat.div_lt_of_lt_mul (by omega)⟩).val * 4 + j.val % 4) / 4,
                  Nat.div_lt_of_lt_mul (by have := (b.inv ⟨j.val / 4, Nat.div_lt_of_lt_mul (by omega)⟩).isLt; omega)⟩ : Fin M) =
                b.inv ⟨j.val / 4, Nat.div_lt_of_lt_mul (by omega)⟩ := by
      apply Fin.ext; exact hdiv
    simp only [hfin, b.right_inv, hmod]
    omega

/-- Window patch count for a `(wh, ww)` macro-patch window with `1 <= wh, ww <= 4`
    is strictly in `[4, 64]`. -/
theorem window_patch_count_bounds {wh ww : Nat} (h1 : 1 ≤ wh) (h2 : wh ≤ 4)
    (w1 : 1 ≤ ww) (w2 : ww ≤ 4) : 4 ≤ 4 * (wh * ww) ∧ 4 * (wh * ww) ≤ 64 := by
  have hlo : 1 ≤ wh * ww := Nat.mul_le_mul h1 w1
  have hhi : wh * ww ≤ 16 := Nat.mul_le_mul h2 w2
  omega

/-- Because every Qwen temporal slice has `grid_h * grid_w >= 4`, the total number of
    temporal slices `sum_m grid_t_m` across a batch is bounded by `max_patches / 4`,
    so `cu_seqlens` length `<= max_patches / 4 + 1`. -/
theorem cu_seqlens_len_bound {slices totalPatches maxPatches : Nat}
    (hmin : 4 * slices ≤ totalPatches) (hcap : totalPatches ≤ maxPatches) :
    slices + 1 ≤ maxPatches / 4 + 1 := by
  omega

/-! ## 2. 2x2 Merger & 3420 -> 3424 Zero-Padded SwiGLU Conservation -/

theorem merger_token_conservation {gt gh gw : Nat} (hh : gh % 2 = 0) (hw : gw % 2 = 0) :
    4 * (gt * (gh / 2) * (gw / 2)) = gt * gh * gw := by
  have h1 : 2 * (gh / 2) = gh := by omega
  have h2 : 2 * (gw / 2) = gw := by omega
  have hmul : ∀ a b c : Nat, 4 * (a * b * c) = a * (2 * b) * (2 * c) := by
    intro a b c
    calc 4 * (a * b * c)
        = (2 * 2) * ((a * b) * c) := rfl
      _ = 2 * (2 * (a * b * c)) := Nat.mul_assoc 2 2 _
      _ = 2 * (a * (2 * b) * c) := by
            congr 1
            calc 2 * (a * b * c) = (2 * (a * b)) * c := (Nat.mul_assoc 2 (a * b) c).symm
              _ = (a * (2 * b)) * c := by rw [Nat.mul_left_comm 2 a b]
      _ = (a * (2 * b)) * (2 * c) := Nat.mul_left_comm 2 (a * (2 * b)) c
  rw [hmul gt (gh / 2) (gw / 2), h1, h2]

/-- Zero-padding the 4 extra columns `[3420..3424)` preserves every finite dot product exactly. -/
def dotSum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => dotSum f n + f n

theorem zero_padded_dot_conserved (f : Nat → Int)
    (hpad : ∀ k, 3420 ≤ k → k < 3424 → f k = 0) :
    dotSum f 3424 = dotSum f 3420 := by
  rw [show dotSum f 3424 = dotSum f 3420 + f 3420 + f 3421 + f 3422 + f 3423 from rfl,
    hpad 3420 (by omega) (by omega), hpad 3421 (by omega) (by omega), hpad 3422 (by omega) (by omega),
    hpad 3423 (by omega) (by omega)]
  simp

/-! ## 3. 2D Vision RoPE & 3D M-RoPE Section Partition -/

/-- 3D M-RoPE sections `[16, 24, 24]` partition `[0, 64)` into 3 disjoint contiguous bands. -/
def mropeAxis (d : Nat) : Nat :=
  if d < 16 then 0 else if d < 40 then 1 else 2

theorem mrope_section_partition (d : Nat) (hd : d < 64) :
    (d < 16 ∧ mropeAxis d = 0) ∨
    (16 ≤ d ∧ d < 40 ∧ mropeAxis d = 1) ∨
    (40 ≤ d ∧ d < 64 ∧ mropeAxis d = 2) := by
  unfold mropeAxis
  by_cases h1 : d < 16
  · left; exact ⟨h1, by simp [h1]⟩
  · right
    by_cases h2 : d < 40
    · left; exact ⟨by omega, h2, by simp [h1, h2]⟩
    · right; exact ⟨by omega, hd, by simp [h1, h2]⟩

theorem vision_rope2d_in_bounds {h w gridH gridW maxSide : Nat}
    (hh : h < gridH) (hw : w < gridW) (hgH : gridH ≤ maxSide) (hgW : gridW ≤ maxSide) :
    h < maxSide ∧ w < maxSide := ⟨by omega, by omega⟩

theorem decode_rope_pos_in_bounds {ropePos replaySteps maxRope k : Nat}
    (h1 : ropePos < maxRope) (h2 : replaySteps ≤ maxRope - ropePos) (hk : k < replaySteps) :
    ropePos + k < maxRope := by omega

/-! ## 4. Per-Operand Checked GEMM Views & Strict Padding Disjointness -/

/-- Per-operand subtraction-form checked view (`operandBase + mPad <= cap`). -/
def gemmOperandOk (operandBase mPad cap : Nat) : Prop :=
  operandBase ≤ cap ∧ mPad ≤ cap - operandBase

theorem gemm_operand_in_bounds {operandBase mPad cap r : Nat}
    (hok : gemmOperandOk operandBase mPad cap) (hr : r < mPad) :
    operandBase + r < cap := by
  rcases hok with ⟨h1, h2⟩; omega

/-- Strict padding disjointness on full-sequence slabs:
    - Nonfinal chunks have `mPad = m` (zero padding rows).
    - Final tail chunk has `chunkStart + m = liveRows`, so any padding index
      `p` with `m <= p < mPad` satisfies `liveRows <= chunkStart + p < cap`
      (never overlapping any live row `[0, liveRows)`). -/
theorem padding_disjoint_from_live_rows {chunkStart m mPad liveRows cap p : Nat}
    (hfinal : chunkStart + m = liveRows)
    (hok : gemmOperandOk chunkStart mPad cap)
    (hp1 : m ≤ p) (hp2 : p < mPad) :
    liveRows ≤ chunkStart + p ∧ chunkStart + p < cap := by
  rcases hok with ⟨h1, h2⟩; omega

/-! ## 5. Manifest Byte-Extent, Scatter Table, and Dual Decode Output Indexing -/

theorem vis_byte_extent_safe {totalVis rowBytes backingBytes : Nat}
    (hdiv : totalVis ≤ backingBytes / rowBytes) :
    totalVis * rowBytes ≤ backingBytes := by
  have h1 := Nat.mul_le_mul_right rowBytes hdiv
  have h2 := Nat.div_mul_le_self backingBytes rowBytes
  exact Nat.le_trans h1 h2

theorem scatter_pair_capacity_safe {totalPairs sumS maxPrefill : Nat}
    (h1 : totalPairs ≤ sumS) (h2 : sumS ≤ maxPrefill) :
    totalPairs ≤ maxPrefill := Nat.le_trans h1 h2

/-- Per-call reset `d_call_step` (`0 <= k < replaySteps <= maxGen`) proves BOTH:
    (1) internal strided graph store `b * maxGen + k < maxBatch * maxGen`, AND
    (2) compact caller export `b * replaySteps + k < B * replaySteps`. -/
theorem decode_dual_output_bounds {b B maxBatch k replaySteps maxGen : Nat}
    (hb : b < B) (hB : B ≤ maxBatch) (hk : k < replaySteps) (hr : replaySteps ≤ maxGen) :
    b * maxGen + k < maxBatch * maxGen ∧ b * replaySteps + k < B * replaySteps := by
  have h1 := Nat.mul_le_mul_right maxGen (Nat.succ_le_of_lt (Nat.lt_of_lt_of_le hb hB))
  have h2 := Nat.mul_le_mul_right replaySteps (Nat.succ_le_of_lt hb)
  rw [Nat.succ_mul] at h1 h2
  exact .intro (by omega) (by omega)

/-! ## 6. Per-Engine Sequence Registry & Eager KV Page-Allocator Conservation -/

/-- Discrete page pool model: `owner p = none` means free, `some sid` means owned by `sid`. -/
structure PagePool (maxPages : Nat) where
  owner : Fin maxPages → Option Nat

def countOwned {maxPages : Nat} (pool : PagePool maxPages) : Nat :=
  (List.finRange maxPages).countP (fun p => (pool.owner p).isSome)

def countFree {maxPages : Nat} (pool : PagePool maxPages) : Nat :=
  (List.finRange maxPages).countP (fun p => (pool.owner p).isNone)

private theorem countP_partition {α : Type} (l : List α) (f : α → Option Nat) :
    l.countP (fun x => (f x).isSome) + l.countP (fun x => (f x).isNone) = l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
      cases hfa : f a <;> simp [hfa] <;> omega

/-- Fundamental conservation invariant: `allocated + free = maxPages` for every pool state. -/
theorem page_pool_conservation {maxPages : Nat} (pool : PagePool maxPages) :
    countOwned pool + countFree pool = maxPages := by
  unfold countOwned countFree
  rw [countP_partition, List.length_finRange]

/-- Cross-sequence page disjointness: a physical page `p` belongs to at most one sequence ID. -/
theorem page_pool_disjoint {maxPages : Nat} (pool : PagePool maxPages)
    {p : Fin maxPages} {s1 s2 : Nat}
    (h1 : pool.owner p = some s1) (h2 : pool.owner p = some s2) : s1 = s2 := by
  rw [h1] at h2; cases h2; rfl

/-- Eager page reservation guarantees `S_b <= maxSlots -> ceil(S_b / 16) <= ceil(maxSlots / 16)`. -/
theorem eager_pages_cover_slots {s maxSlots : Nat} (h : s ≤ maxSlots) :
    (s + 15) / 16 ≤ (maxSlots + 15) / 16 :=
  Nat.div_le_div_right (by omega)

end AlienVlm.Geometry
