-- @alien-proof: pinned-model
-- @alien-pins: bench/verify/ml_mobile/MlMobileLayoutProofs.pins
/-
  MlMobileLayoutProofs.lean -- Wave 1 + Wave 2 + Wave 4 weight layout bijections, size formulas,
  static row-group thread partition proofs and 16 KiB-aligned no-copy span cover proof
  (docs/ALIEN-ML-MOBILE-DESIGN.md, Sections 4.3, 7.6, 10.1 and Appendix B14..B16, B18..B20).

  Self-contained Init-only Lean 4 (no imports, 0 sorry, 0 axiom, standard axioms only).
-/

namespace MlMobileLayoutProofs

/-- Layout 1/2 interleaved byte offset for logical coordinates `(r, b, i)` with row-pack factor `R`,
    chunk width `C` dividing block quant bytes `Bq`, and `nb` blocks per row (Section 4.3). -/
def interleaveIdx (R C Bq nb r b i : Nat) : Nat :=
  ((r / R) * nb + b) * (R * Bq) + (i / C) * (R * C) + (r % R) * C + (i % C)

/-- Closed-form inverse of `interleaveIdx` returning `(r, b, i)`. -/
def interleaveInv (R C Bq nb idx : Nat) : Nat × Nat × Nat :=
  let blockSlot := idx / (R * Bq)
  let inBlock := idx % (R * Bq)
  let rg := blockSlot / nb
  let b := blockSlot % nb
  let chunk := inBlock / (R * C)
  let inChunk := inBlock % (R * C)
  let lane := inChunk / C
  let j := inChunk % C
  (rg * R + lane, b, chunk * C + j)

/-- Padded row count `ceil(rows / R) * R`. -/
def paddedRows (rows R : Nat) : Nat :=
  ((rows + R - 1) / R) * R

private theorem mla {a n b m : Nat} (ha : a < n) (hb : b < m) : a * m + b < n * m := by
  have := Nat.mul_le_mul_right m ha; rw [Nat.succ_mul] at this; omega

private theorem dm {a b m : Nat} (h : b < m) : (a * m + b) / m = a /\ (a * m + b) % m = b := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.add_mul_mod_self_right, Nat.div_eq_of_lt h,
    Nat.mod_eq_of_lt h]
  exact .intro (Nat.zero_add a) rfl

private theorem in_block_lt (R C Bq r i : Nat)
    (hR : 0 < R) (hC : 0 < C) (hdiv : Bq % C = 0) (hi : i < Bq) :
    (i / C) * (R * C) + ((r % R) * C + (i % C)) < R * Bq := by
  have hb := Nat.div_add_mod Bq C; rw [hdiv, Nat.add_zero] at hb
  have h := mla (Nat.div_lt_of_lt_mul (show i < C * (Bq / C) by omega)) (mla (Nat.mod_lt r hR) (Nat.mod_lt i hC))
  generalize Bq / C = q at h hb; subst hb
  rwa [Nat.mul_comm q, Nat.mul_assoc] at h

/-- B16 [M] W1: The stated inverse recovers `(r, b, i)` on every valid coordinate `(r < rows, b < nb, i < Bq)`
    for `R in {4, 8}` and `C > 0` dividing `Bq`. -/
theorem interleave_inverse (R C Bq nb r b i : Nat)
    (hR : R = 4 \/ R = 8) (hC : 0 < C) (hdiv : Bq % C = 0)
    (hb : b < nb) (hi : i < Bq) :
    interleaveInv R C Bq nb (interleaveIdx R C Bq nb r b i) = (r, b, i) := by
  have hRpos : 0 < R := by omega
  have hidx : interleaveIdx R C Bq nb r b i =
      ((r / R) * nb + b) * (R * Bq) + ((i / C) * (R * C) + ((r % R) * C + (i % C))) := by
    simp only [interleaveIdx]; omega
  have h4 := dm (a := r % R) (Nat.mod_lt i hC)
  simp only [interleaveInv, hidx, dm (in_block_lt R C Bq r i hRpos hC hdiv hi), dm hb,
    dm (mla (Nat.mod_lt r hRpos) (Nat.mod_lt i hC)), h4, Nat.div_add_mod']

/-- B14 [M] W1: The interleave map is injective on `[0, rows) x [0, nb) x [0, Bq)`. -/
theorem interleave_injective (R C Bq nb rows r1 b1 i1 r2 b2 i2 : Nat)
    (hR : R = 4 \/ R = 8) (hC : 0 < C) (hdiv : Bq % C = 0)
    (_hr1 : r1 < rows) (hb1 : b1 < nb) (hi1 : i1 < Bq)
    (_hr2 : r2 < rows) (hb2 : b2 < nb) (hi2 : i2 < Bq)
    (heq : interleaveIdx R C Bq nb r1 b1 i1 = interleaveIdx R C Bq nb r2 b2 i2) :
    r1 = r2 /\ b1 = b2 /\ i1 = i2 := by
  have h1 := interleave_inverse R C Bq nb r1 b1 i1 hR hC hdiv hb1 hi1
  rw [heq, interleave_inverse R C Bq nb r2 b2 i2 hR hC hdiv hb2 hi2] at h1
  cases h1; exact .intro rfl (.intro rfl rfl)

/-- B15 [M] W1: Every interleaved offset lies strictly inside `[0, ceil(rows / R) * R * nb * Bq)`. -/
theorem interleave_extent (R C Bq nb rows r b i : Nat)
    (hR : R = 4 \/ R = 8) (hC : 0 < C) (hdiv : Bq % C = 0)
    (hr : r < rows) (hb : b < nb) (hi : i < Bq) :
    interleaveIdx R C Bq nb r b i < paddedRows rows R * nb * Bq := by
  have hRpos : 0 < R := by omega
  have hrg : r / R < (rows + R - 1) / R := Nat.div_lt_of_lt_mul (by
    have := Nat.div_add_mod (rows + R - 1) R; have := Nat.mod_lt (rows + R - 1) hRpos; omega)
  have h := mla (mla hrg hb) (in_block_lt R C Bq r i hRpos hC hdiv hi)
  simp only [interleaveIdx, paddedRows, Nat.mul_assoc, Nat.mul_left_comm nb R] at h |-
  omega

/-- GGUF tensor data types supported by AMPK v1 (Appendix A.3). -/
inductive DType where
  | f32 | f16 | q4_0 | q8_0 | q4_k | q6_k
  deriving DecidableEq

/-- Elements per quantization block (or 1 for unquantized elements). -/
def dtBlockElems : DType -> Nat
  | .f32 => 1
  | .f16 => 1
  | .q4_0 => 32
  | .q8_0 => 32
  | .q4_k => 256
  | .q6_k => 256

/-- GGUF bytes per block (Appendix A.3, Section 5.3). -/
def dtBlockBytes : DType -> Nat
  | .f32 => 4
  | .f16 => 2
  | .q4_0 => 18
  | .q8_0 => 34
  | .q4_k => 144
  | .q6_k => 210

/-- Quant-array bytes per block in split/interleaved layouts (Appendix A.4). -/
def dtQuantBytes : DType -> Nat
  | .f32 => 4
  | .f16 => 2
  | .q4_0 => 16
  | .q8_0 => 32
  | .q4_k => 128
  | .q6_k => 192

/-- Scale/header-array bytes per block in split/interleaved layouts (Appendix A.4). -/
def dtScaleBytes : DType -> Nat
  | .f32 => 0
  | .f16 => 0
  | .q4_0 => 2
  | .q8_0 => 2
  | .q4_k => 16
  | .q6_k => 18

/-- GGUF row-major byte size for `rows` rows of `cols` elements. -/
def ggufSize (dt : DType) (rows cols : Nat) : Nat :=
  rows * (cols / dtBlockElems dt) * dtBlockBytes dt

/-- Quant-array byte size for layout `lay` in `{0, 1, 2, 3}` (Appendix A.4). -/
def layoutQuantSize (dt : DType) (lay rows cols : Nat) : Nat :=
  let nb := cols / dtBlockElems dt
  match lay with
  | 0 => rows * nb * dtBlockBytes dt
  | 1 => paddedRows rows 4 * nb * dtQuantBytes dt
  | 2 => paddedRows rows 8 * nb * dtQuantBytes dt
  | _ => rows * nb * dtQuantBytes dt

/-- Scale/header-array byte size for layout `lay` in `{0, 1, 2, 3}` (Appendix A.4). -/
def layoutScaleSize (dt : DType) (lay rows cols : Nat) : Nat :=
  let nb := cols / dtBlockElems dt
  match lay with
  | 0 => 0
  | 1 => paddedRows rows 4 * nb * dtScaleBytes dt
  | 2 => paddedRows rows 8 * nb * dtScaleBytes dt
  | _ => rows * nb * dtScaleBytes dt

/-- Valid `(dt, layout)` combinations permitted by the AMPK v1 validator (Appendix A.4). -/
def validLayout (dt : DType) (lay : Nat) : Prop :=
  lay = 0 \/
  ((lay = 1 \/ lay = 2) /\ (dt = .q4_0 \/ dt = .q8_0)) \/
  (lay = 3 /\ (dt = .q4_k \/ dt = .q6_k))

private theorem paddedRows_bounds (rows R : Nat) (hR : 0 < R) :
    rows <= paddedRows rows R /\ paddedRows rows R < rows + R := by
  have := Nat.div_add_mod' (rows + R - 1) R; have := Nat.mod_lt (rows + R - 1) hR
  unfold paddedRows; omega

/-- B18 [M] W2: Layout size formula over the complete validator-accepted domain:
    (1) Unconditionally for all `rows, cols : Nat` (no span hypothesis): layouts 0 and 3 occupy
    exactly the GGUF byte size, and layouts 1 and 2 add whole padding rows (`rows <= paddedRows < rows + R`).
    (2) As a scoped implication for any validated span (`ampk_validate.c`: `spanSize <= 1 GiB = 2^30`
    and both arrays fit in the span), both array sizes and their sum stay strictly below `2^48`. -/
theorem layout_size_formula (dt : DType) (lay rows cols : Nat)
    (_hlay : validLayout dt lay) :
    (lay = 0 -> layoutQuantSize dt lay rows cols = ggufSize dt rows cols /\
                layoutScaleSize dt lay rows cols = 0) /\
    (lay = 3 -> layoutQuantSize dt lay rows cols + layoutScaleSize dt lay rows cols =
                ggufSize dt rows cols) /\
    (lay = 1 -> layoutQuantSize dt lay rows cols + layoutScaleSize dt lay rows cols =
                paddedRows rows 4 * (cols / dtBlockElems dt) * dtBlockBytes dt /\
                rows <= paddedRows rows 4 /\ paddedRows rows 4 < rows + 4) /\
    (lay = 2 -> layoutQuantSize dt lay rows cols + layoutScaleSize dt lay rows cols =
                paddedRows rows 8 * (cols / dtBlockElems dt) * dtBlockBytes dt /\
                rows <= paddedRows rows 8 /\ paddedRows rows 8 < rows + 8) /\
    (forall spanSize,
      spanSize <= 1073741824 ->
      layoutQuantSize dt lay rows cols <= spanSize ->
      layoutScaleSize dt lay rows cols <= spanSize ->
      layoutQuantSize dt lay rows cols < 2^48 /\
      layoutScaleSize dt lay rows cols < 2^48 /\
      layoutQuantSize dt lay rows cols + layoutScaleSize dt lay rows cols < 2^48) := by
  have hs : forall a, a * dtQuantBytes dt + a * dtScaleBytes dt = a * dtBlockBytes dt := fun a => by
    rw [<- Nat.mul_add]; cases dt <;> rfl
  have hpad4 := paddedRows_bounds rows 4 (by omega)
  have hpad8 := paddedRows_bounds rows 8 (by omega)
  refine .intro (fun h => ?_) (.intro (fun h => ?_) (.intro (fun h => ?_) (.intro (fun h => ?_)
    fun _ _ _ _ => by omega))) <;> subst h <;>
    simp only [layoutQuantSize, layoutScaleSize, ggufSize, hs, hpad4, hpad8, true_and]

/-- Number of row groups of size `R` covering `rows` rows: `ceil(rows / R)`. -/
def numGroups (rows R : Nat) : Nat :=
  (rows + R - 1) / R

/-- Static thread-pool slice start matching `slice_for` in `ext/ml_mobile/ampk_pool.c`. -/
def sliceBegin (tid nt total : Nat) : Nat :=
  tid * (total / nt) + (if tid < total % nt then tid else total % nt)

/-- Static thread-pool slice end matching `slice_for` in `ext/ml_mobile/ampk_pool.c`. -/
def sliceEnd (tid nt total : Nat) : Nat :=
  sliceBegin tid nt total + (total / nt) + (if tid < total % nt then 1 else 0)

/-- Row `r` belongs to thread `tid` when its row group `r / R` lies in `[sliceBegin, sliceEnd)`. -/
def rowInThread (rows R nt tid r : Nat) : Prop :=
  let g := r / R
  sliceBegin tid nt (numGroups rows R) <= g /\ g < sliceEnd tid nt (numGroups rows R)

private theorem slice_adjacent (tid nt total : Nat) (_ht : tid + 1 < nt) :
    sliceEnd tid nt total = sliceBegin (tid + 1) nt total := by
  unfold sliceEnd sliceBegin; rw [Nat.add_one_mul]; split <;> split <;> omega

private theorem slice_end_last (nt total : Nat) (hnt : 0 < nt) :
    sliceEnd (nt - 1) nt total = total := by
  have h := Nat.add_one_mul (nt - 1) (total / nt); rw [Nat.sub_add_cancel hnt] at h
  have := Nat.div_add_mod total nt; have := Nat.mod_lt total hnt
  unfold sliceEnd sliceBegin; split <;> omega

private theorem slice_end_le_begin (t1 t2 nt total : Nat) (hlt : t1 < t2) (ht2 : t2 < nt) :
    sliceEnd t1 nt total <= sliceBegin t2 nt total := by
  rw [slice_adjacent t1 nt total (by omega)]; unfold sliceBegin
  have := Nat.mul_le_mul_right (total / nt) (show t1 + 1 <= t2 from hlt); split <;> split <;> omega

private theorem exists_tid_for_item (nt total g : Nat) (hnt : 0 < nt) (hg : g < total) :
    exists tid, tid < nt /\ sliceBegin tid nt total <= g /\ g < sliceEnd tid nt total := by
  have key : forall k, k < nt -> g < sliceEnd k nt total ->
      exists tid, tid < nt /\ sliceBegin tid nt total <= g /\ g < sliceEnd tid nt total := by
    intro k; induction k with
    | zero => exact fun h1 h2 => .intro 0 (.intro h1 (.intro (by unfold sliceBegin; split <;> omega) h2))
    | succ k ih =>
      intro h1 h2; by_cases hb : sliceBegin (k + 1) nt total <= g
      . exact .intro (k + 1) (.intro h1 (.intro hb h2))
      . exact ih (by omega) (by rw [slice_adjacent k nt total h1]; omega)
  exact key (nt - 1) (by omega) (by rw [slice_end_last nt total hnt]; exact hg)

/-- B19 [M] W2: The static thread partition by row groups (`R in {1, 4, 8}`) covers `[0, rows)`
    exactly once across threads `0 .. nt - 1` for every thread count `nt in 1..64`. -/
theorem row_partition_cover (rows R nt : Nat)
    (hR : R = 1 \/ R = 4 \/ R = 8) (hnt1 : 1 <= nt) (_hnt64 : nt <= 64) :
    sliceBegin 0 nt (numGroups rows R) = 0 /\
    sliceEnd (nt - 1) nt (numGroups rows R) = numGroups rows R /\
    (forall tid, tid + 1 < nt ->
      sliceEnd tid nt (numGroups rows R) = sliceBegin (tid + 1) nt (numGroups rows R)) /\
    (forall r, r < rows ->
      exists tid, tid < nt /\ rowInThread rows R nt tid r /\
        forall tid', tid' < nt -> rowInThread rows R nt tid' r -> tid' = tid) := by
  have hRpos : 0 < R := by omega
  have hntpos : 0 < nt := by omega
  refine .intro (by unfold sliceBegin; split <;> omega) (.intro (slice_end_last nt _ hntpos)
    (.intro (fun tid ht => slice_adjacent tid nt _ ht) fun r hr => ?_))
  have hglt : r / R < numGroups rows R := Nat.div_lt_of_lt_mul (by
    have := Nat.div_add_mod (rows + R - 1) R; have := Nat.mod_lt (rows + R - 1) hRpos; unfold numGroups; omega)
  cases exists_tid_for_item nt (numGroups rows R) (r / R) hntpos hglt; rename_i tid h
  refine .intro tid (.intro h.1 (.intro h.2 fun t' ht' h' => ?_))
  unfold rowInThread at h'
  have := fun hl => slice_end_le_begin t' tid nt (numGroups rows R) hl h.1
  have := fun hl => slice_end_le_begin tid t' nt (numGroups rows R) hl ht'; omega

/-- 16 KiB Metal no-copy buffer wrap alignment (Section 4.3, Appendix A.3). -/
def spanAlign : Nat := 16384

/-- Maximum span byte length: 1 GiB (Section 4.3, Appendix A.3). -/
def spanMaxSize : Nat := 1073741824

/-- One WEIGHTS span entry `(offset, size)` relative to the WEIGHTS section base. -/
structure WeightSpan where
  offset : Nat
  size : Nat
  deriving DecidableEq

/-- A byte offset `off` belongs to span `s` when `s.offset <= off < s.offset + s.size`. -/
def inSpan (s : WeightSpan) (off : Nat) : Prop :=
  s.offset <= off /\ off < s.offset + s.size

/-- Valid span table matching `check_spans` in `ext/ml_mobile/ampk_validate.c`:
    every span has 16 KiB-aligned offset and size, positive size at most 1 GiB, and
    spans are strictly ordered and pairwise disjoint (`i < j -> s_i.offset + s_i.size <= s_j.offset`). -/
def validSpans (spans : List WeightSpan) : Prop :=
  (forall i (hi : i < spans.length),
    let s := spans[i]
    s.offset % spanAlign = 0 /\ s.size % spanAlign = 0 /\ 0 < s.size /\ s.size <= spanMaxSize) /\
  (forall i j (hi : i < spans.length) (hj : j < spans.length),
    i < j -> spans[i].offset + spans[i].size <= spans[j].offset)

/-- A tensor array `[arrOff, arrOff + arrSize)` lies inside span `s` (matching `inside` in `ampk_validate.c`). -/
def arrayInSpan (arrOff arrSize : Nat) (s : WeightSpan) : Prop :=
  s.offset <= arrOff /\ arrOff + arrSize <= s.offset + s.size

/-- B20 [M] W4: When every tensor array lies inside its recorded span `sIdx < spans.length` and
    spans are 16 KiB-aligned, positive size `<= 1 GiB`, ordered and pairwise disjoint, every
    tensor byte `off` (`arrOff <= off < arrOff + arrSize`) lies inside wrapped buffer `sIdx` at
    exact relative offset `rel = off - spans[sIdx].offset < spans[sIdx].size` with
    `spans[sIdx].offset + rel = off`, `sIdx` is the unique span containing `off`, and the
    wrapped buffer's base and length are 16 KiB-aligned. -/
theorem span_cover (spans : List WeightSpan) (sIdx arrOff arrSize : Nat)
    (hvalid : validSpans spans) (hsIdx : sIdx < spans.length)
    (harr : arrayInSpan arrOff arrSize spans[sIdx]) :
    spans[sIdx].offset % spanAlign = 0 /\
    spans[sIdx].size % spanAlign = 0 /\
    0 < spans[sIdx].size /\
    spans[sIdx].size <= spanMaxSize /\
    (forall off, arrOff <= off -> off < arrOff + arrSize ->
      let rel := off - spans[sIdx].offset
      inSpan spans[sIdx] off /\
      rel < spans[sIdx].size /\
      spans[sIdx].offset + rel = off /\
      forall j (hj : j < spans.length), inSpan spans[j] off -> j = sIdx) := by
  have hs := hvalid.1 sIdx hsIdx
  refine .intro hs.1 (.intro hs.2.1 (.intro hs.2.2.1 (.intro hs.2.2.2 fun off hlo hhi => ?_)))
  unfold arrayInSpan at harr; unfold inSpan
  refine .intro (by omega) (.intro (by omega) (.intro (by omega) fun j hj hInJ => ?_))
  have := fun h => hvalid.2 j sIdx hj hsIdx h; have := fun h => hvalid.2 sIdx j hsIdx hj h; omega

/-- R1-L1 [M]: A8_256 16-byte `bsum` slice bounds and field disjointness (`ab + 4u`, length 16, inside
    each 276-byte block): for every block `b < nb`, sub-block `j < 8`, and byte `k < 2`, the 2-byte
    `bsum[j]` field `[b*276 + 4 + 2*j, b*276 + 4 + 2*j + 2)` lies strictly inside the 16-byte slice
    `[b*276 + 4, b*276 + 20) ⊂ [0, nb * 276)`, is disjoint from both the 4-byte `f32` scale `[0, 4)`
    and the 256-byte quants `[20, 276)`, and distinct `j1 != j2` occupy disjoint bytes. -/
theorem a8_256_bsum_slice_disjoint_and_inbounds (nb b j1 j2 k1 k2 : Nat)
    (hb : b < nb) (hj1 : j1 < 8) (_hj2 : j2 < 8) (hk1 : k1 < 2) (hk2 : k2 < 2) :
    let off := b * 276 + 4 + 2 * j1 + k1
    b * 276 + 4 <= off /\ off < b * 276 + 20 /\ off < nb * 276 /\
    (b * 276 + 4 + 2 * j1 + k1 = b * 276 + 4 + 2 * j2 + k2 -> j1 = j2 /\ k1 = k2) := by
  have := mla hb (show 275 < 276 by omega); dsimp only; omega

/-- Little-endian signed 16-bit decode of two unsigned bytes `(lo, hi)` matching
    `vreinterpretq_s16_u8(vld1q_u8(p))` and `ampk_load_u16` cast to `int16_t`. -/
def le16Signed (lo hi : UInt8) : Int :=
  let u : Nat := lo.toNat + 256 * hi.toNat
  if u < 32768 then (u : Int) else (u : Int) - 65536

/-- R1-L2 [M]: Little-endian `vreinterpretq_s16_u8` byte-pair equivalence: for every unsigned byte
    pair `(lo, hi)`, `le16Signed lo hi` lies strictly in `[-32,768, 32,767]`, is uniquely determined
    by its 16-bit value modulo `65,536`, and round-trips every `int16` value `v ∈ [-32,768, 32,767]`. -/
theorem le16_u8_pair_reinterpret_exact (lo hi : UInt8) (v : Int)
    (hv : -32768 <= v /\ v <= 32767) :
    (-32768 <= le16Signed lo hi /\ le16Signed lo hi <= 32767) /\
    le16Signed (UInt8.ofNat (Int.toNat (if 0 <= v then v else v + 65536) % 256))
               (UInt8.ofNat (Int.toNat (if 0 <= v then v else v + 65536) / 256)) = v := by
  have hlo : lo.toNat < 256 := lo.toBitVec.isLt
  have hhi : hi.toNat < 256 := hi.toBitVec.isLt
  refine .intro (by unfold le16Signed; dsimp only; split <;> omega) ?_
  generalize hu : Int.toNat (if 0 <= v then v else v + 65536) = u
  unfold le16Signed; simp only [UInt8.toNat_ofNat']
  split <;> split at hu <;> omega

/-- Batched row-group output flat index `(rg * m + tk) * R + r` (`R = 8` for Q8_0 L2, `R = 4` for Q4_K/Q6_K). -/
def rgBatchOutIdx (m R rg tk r : Nat) : Nat :=
  (rg * m + tk) * R + r

/-- R1-L3 [M]: Batched row-group output indexing (`dot_q8_0_l2_rg`, `dot_q4_k_4r`, `dot_q6_k_4r`) is
    strictly in-bounds `< nRg * m * R` and globally injective on `(rg, tk, r)` (zero write aliasing). -/
theorem rg_batch_output_bounds_and_injective (nRg m R rg1 tk1 r1 rg2 tk2 r2 : Nat)
    (hrg1 : rg1 < nRg) (htk1 : tk1 < m) (hr1 : r1 < R)
    (_hrg2 : rg2 < nRg) (htk2 : tk2 < m) (hr2 : r2 < R) :
    rgBatchOutIdx m R rg1 tk1 r1 < nRg * m * R /\
    (rgBatchOutIdx m R rg1 tk1 r1 = rgBatchOutIdx m R rg2 tk2 r2 ->
      rg1 = rg2 /\ tk1 = tk2 /\ r1 = r2) := by
  unfold rgBatchOutIdx
  refine .intro (mla (mla hrg1 htk1) hr1) fun heq => ?_
  have h1 := dm (a := rg1 * m + tk1) hr1; have h2 := dm (a := rg2 * m + tk2) hr2; rw [heq] at h1
  have h3 := dm (a := rg1) htk1; have h4 := dm (a := rg2) htk2
  rw [h1.1.symm.trans h2.1] at h3
  exact .intro (h3.1.symm.trans h4.1) (.intro (h3.2.symm.trans h4.2) (h1.2.symm.trans h2.2))

/-- R1-L4 [M]: Batched row-group chunking in tiles of `B > 0` (`B = 8` or `B = 16`): every row-group
    `rg < nRg` maps uniquely to `(chunk = rg / B, local = rg % B)` with `1 <= ng <= B` and
    `local < ng`. -/
theorem rg_chunk_cover (nRg B rg : Nat) (hB : 0 < B) (hrg : rg < nRg) :
    let rg0 := (rg / B) * B
    let ng := min B (nRg - rg0)
    rg0 + (rg % B) = rg /\ 1 <= ng /\ ng <= B /\ rg % B < ng := by
  have := Nat.div_add_mod' rg B; have := Nat.mod_lt rg hB; dsimp only; omega

/-- R1-L5 [M]: Batched Q8_0 Layout-2 weight and scale byte bounds: for every `rg < nRg`, `b < nb`,
    quant byte `off < 256`, and scale byte `soff < 16`, both offsets stay strictly inside their
    respective buffers (`< nRg * (nb * 256)` and `< nRg * (nb * 16)`). -/
theorem rg_batch_q8_l2_weight_bounds (nRg nb rg b off soff : Nat)
    (hrg : rg < nRg) (hb : b < nb) (hoff : off < 256) (hsoff : soff < 16) :
    rg * (nb * 256) + b * 256 + off < nRg * (nb * 256) /\
    rg * (nb * 16) + b * 16 + soff < nRg * (nb * 16) := by
  have := mla hrg (mla hb hoff); have := mla hrg (mla hb hsoff); omega

/-- R1-L6 [M]: Batched Q4_K / Q6_K 4-row weight and header byte bounds covering BOTH Layout-3
    (`baseOff = 0, fieldBytes = stride`) and interleaved Layout-0 (`baseOff = 16, fieldBytes = 128,
    stride = 144` for Q4_K quants; `baseOff = 192, fieldBytes = 18, stride = 210` for Q6_K headers):
    whenever `baseOff + fieldBytes <= stride` and `off < fieldBytes`, the physical byte address
    `baseOff + (rg * 4 + r) * (nb * stride) + s * stride + off` stays strictly `< (4 * nRg) * (nb * stride)`. -/
theorem rg_batch_qk_4r_weight_bounds (nRg nb stride baseOff fieldBytes rg r s off : Nat)
    (hrg : rg < nRg) (hr : r < 4) (hs : s < nb) (hbf : baseOff + fieldBytes <= stride)
    (hoff : off < fieldBytes) :
    baseOff + (rg * 4 + r) * (nb * stride) + s * stride + off < (4 * nRg) * (nb * stride) := by
  have := mla (show rg * 4 + r < 4 * nRg by omega) (mla hs (show baseOff + off < stride by omega)); omega

end MlMobileLayoutProofs
