/- Formal verification of AlienMoE fixed-width UInt32/UInt64 workspace arena
   layout, 256B alignment, zero-overflow bounds, strict main-vs-shared stream
   buffer disjointness, unpadded Split-K scratch bounds, and Hopper sm_90a
   2D/3D TMA descriptor legality
   (`ext/ml/moe/amoe_plan.cuh`, `ext/ml/moe/amoe_sm90_tma.cuh`,
    `ext/ml/moe/amoe_engine.cu`).

   Pure Lean 4.36.0 `Init` only (zero external imports, complete kernel-checked proofs).

   What is proved:
   1. 256B alignment (`alignUp256Nat`, `alignUp256U64`, bitwise mask equivalence):
      - `alignUp256_props` and `alignUp256_u64_no_wrap`.
   2. Signed `int32_t` padded row bound:
      - `paddedMax_lt_2pow31` (exact `UInt32` and `Nat` proof that
        `Bmax * K + E * (TM - 1) < 2^31` under Section 2 bounds).
   3. Overflow-free `UInt64` sequential workspace ledger:
      - `workspace_no_wrap` (every buffer size and sequential `alignUp256`
        accumulation across all main-stream tensor, metadata/scale, and
        shared-stream buffers never wraps `UInt64`).
   4. Sub-buffer alignment, pairwise disjointness, and stream isolation:
      - `subbuffer_aligned_and_disjoint` (all slices `>= 256B`-aligned, inside
        `[base, totalEnd)`, strictly pairwise disjoint, and
        `main_stream_region intersect shared_stream_region = empty`).
   5. Unpadded decode Split-K scratch bounds:
      - `splitK_unpadded_in_bounds` (both Gate+Up `2*I` and Down `D` FP32
        partials indexed by unpadded `offsets[e] + r < B * K` stay strictly
        in-bounds of `split_k_scratch`).
   6. Hopper `sm_90a` TMA descriptor legality:
      - `tma_desc_legal_sound` (all 6 3D weight descriptors and all 4 paired
        2D activation descriptors satisfy Hopper alignment, stride, box, and
        `SWIZZLE_128B` legality rules).
-/

namespace AlienMoE.Workspace

/-! ## 1. 256-byte alignment (`Nat` and fixed-width `UInt64`) -/

/-- Mathematical 256-byte round-up `(x + 255) / 256 * 256`. -/
def alignUp256Nat (x : Nat) : Nat := ((x + 255) / 256) * 256

/-- Fixed-width `UInt64` 256-byte round-up matching C `(x + 255ULL) & ~255ULL`. -/
def alignUp256U64 (x : UInt64) : UInt64 := (x + 255) &&& ~~~(255 : UInt64)

theorem alignUp256_props (x : Nat) :
    x ≤ alignUp256Nat x ∧
    alignUp256Nat x % 256 = 0 ∧
    alignUp256Nat x < x + 256 ∧
    alignUp256Nat (alignUp256Nat x) = alignUp256Nat x := by
  unfold alignUp256Nat
  exact .intro (by omega) (.intro (by omega) (.intro (by omega) (by omega)))

/-- Bitwise `& (2^64 - 256)` on a 64-bit value rounds down to a multiple of 256. -/
theorem mask256_eq_round_down (n : Nat) (hn : n < 2 ^ 64) :
    n &&& (2 ^ 64 - 256) = (n / 256) * 256 := by
  grind

/-- Fixed-width `UInt64` `alignUp256U64` never wraps when `x + 255 < 2^64` and
    equals `alignUp256Nat x.toNat` identically. -/
theorem alignUp256_u64_no_wrap (x : UInt64) (hx : x.toNat + 255 < 2 ^ 64) :
    (alignUp256U64 x).toNat = alignUp256Nat x.toNat ∧
    x.toNat ≤ (alignUp256U64 x).toNat ∧
    (alignUp256U64 x).toNat % 256 = 0 ∧
    (alignUp256U64 x).toNat < x.toNat + 256 := by
  have heq : (alignUp256U64 x).toNat = alignUp256Nat x.toNat := by
    unfold alignUp256U64 alignUp256Nat
    rw [UInt64.toNat_and, UInt64.toNat_add]
    have h255 : (255 : UInt64).toNat = 255 := rfl
    have hnot : (~~~(255 : UInt64)).toNat = 2 ^ 64 - 256 := by
      have hbv : (~~~(255 : UInt64)).toNat = 2 ^ 64 - 1 - (255 : UInt64).toNat :=
        BitVec.toNat_not
      rw [hbv, h255]
    rw [h255, hnot, Nat.mod_eq_of_lt hx]
    exact mask256_eq_round_down (x.toNat + 255) hx
  have hp := alignUp256_props x.toNat
  rw [heq]
  exact ⟨rfl, hp.1, hp.2.1, hp.2.2.1⟩

/-! ## 2. Signed `int32_t` padded row bound (`paddedMax_lt_2pow31`) -/

/-- Exact `Nat` padded maximum row count `Bmax * K + E * (TM - 1)`. -/
def paddedMaxNat (Bmax K E TM : Nat) : Nat :=
  Bmax * K + E * (TM - 1)

/-- Fixed-width `UInt32` padded maximum row count. -/
def paddedMaxU32 (Bmax K E TM : UInt32) : UInt32 :=
  Bmax * K + E * (TM - 1)

/-- Under Section 2 hard bounds (`Bmax * K <= 1048576`, `E <= 512`, `1 <= TM <= 64`),
    `padded_max <= 1,080,832 < 2^31`, fitting strictly inside signed `int32_t`
    with zero `UInt32` wrap. -/
theorem paddedMax_lt_2pow31 (Bmax K E TM : Nat)
    (hMK : Bmax * K ≤ 1048576) (hE : E ≤ 512) (hTMLo : 1 ≤ TM) (hTMHi : TM ≤ 64)
    (hBmax : Bmax < 2 ^ 32) (hK : K < 2 ^ 32) :
    paddedMaxNat Bmax K E TM ≤ 1080832 ∧
    paddedMaxNat Bmax K E TM < 2 ^ 31 ∧
    (paddedMaxU32 (UInt32.ofNat Bmax) (UInt32.ofNat K) (UInt32.ofNat E) (UInt32.ofNat TM)).toNat =
      paddedMaxNat Bmax K E TM := by
  have hETM : E * (TM - 1) ≤ 512 * 63 := Nat.mul_le_mul hE (by omega)
  have hle : paddedMaxNat Bmax K E TM ≤ 1080832 := by
    unfold paddedMaxNat; omega
  have hlt : paddedMaxNat Bmax K E TM < 2 ^ 31 := by omega
  refine ⟨hle, hlt, ?_⟩
  unfold paddedMaxU32 paddedMaxNat
  rw [UInt32.toNat_add, UInt32.toNat_mul, UInt32.toNat_mul, UInt32.toNat_sub_of_le]
  · rw [UInt32.toNat_ofNat', UInt32.toNat_ofNat', UInt32.toNat_ofNat', UInt32.toNat_ofNat']
    have h1 : (1 : UInt32).toNat = 1 := rfl
    rw [h1, Nat.mod_eq_of_lt hBmax, Nat.mod_eq_of_lt hK,
        Nat.mod_eq_of_lt (by omega : E < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : TM < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : Bmax * K < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : E * (TM - 1) < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : Bmax * K + E * (TM - 1) < 2 ^ 32)]
  · change (1 : UInt32).toNat ≤ (UInt32.ofNat TM).toNat
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega : TM < 2 ^ 32)]
    exact hTMLo

/-- Corollary for `Bmax <= 16384, K <= 16, E <= 512, 1 <= TM <= 64`. -/
theorem paddedMax_lt_2pow31_16k (Bmax K E TM : Nat)
    (hB : Bmax ≤ 16384) (hK : K ≤ 16) (hE : E ≤ 512) (hTMLo : 1 ≤ TM) (hTMHi : TM ≤ 64) :
    paddedMaxNat Bmax K E TM < 2 ^ 31 := by
  have hMK : Bmax * K ≤ 1048576 := by
    have : Bmax * K ≤ 16384 * 16 := Nat.mul_le_mul hB hK
    omega
  exact (paddedMax_lt_2pow31 Bmax K E TM hMK hE hTMLo hTMHi (by omega) (by omega)).2.1

/-! ## 3. Sequential `alignUp256` bump allocator: alignment, disjointness & stream isolation -/

/-- One placed sub-buffer slice inside the arena. -/
structure Slice where
  off : Nat
  rawSz : Nat
  alignedSz : Nat
  deriving DecidableEq

/-- Two byte ranges `[o1, o1 + s1)` and `[o2, o2 + s2)` are disjoint. -/
def slicesDisjoint (a b : Slice) : Prop :=
  a.off + a.alignedSz ≤ b.off ∨ b.off + b.alignedSz ≤ a.off

/-- Sequential `alignUp256` bump planner over a list of raw buffer sizes. -/
def bumpPlan : Nat → List Nat → List Slice × Nat
  | cur, [] => ([], cur)
  | cur, sz :: rest =>
    let asz := alignUp256Nat sz
    let (tail, endOff) := bumpPlan (cur + asz) rest
    (⟨cur, sz, asz⟩ :: tail, endOff)

/-- Pairwise disjointness and bounds invariant for `bumpPlan`. -/
theorem bumpPlan_spec :
    ∀ (sizes : List Nat) (base : Nat),
      base % 256 = 0 →
      let (slices, endOff) := bumpPlan base sizes
      base ≤ endOff ∧
      endOff % 256 = 0 ∧
      slices.length = sizes.length ∧
      (∀ s ∈ slices,
        s.off % 256 = 0 ∧
        s.alignedSz % 256 = 0 ∧
        s.rawSz ≤ s.alignedSz ∧
        base ≤ s.off ∧
        s.off + s.alignedSz ≤ endOff) ∧
      slices.Pairwise (fun a b => a.off + a.alignedSz ≤ b.off) := by
  intro sizes
  induction sizes with
  | nil =>
    intro base hbase
    simp [bumpPlan, hbase]
  | cons sz rest ih =>
    intro base hbase
    have hp := alignUp256_props sz
    have hr := ih (base + alignUp256Nat sz) (by omega)
    simp only [bumpPlan]
    have .intro hEndGe (.intro hEndMod (.intro hLen (.intro hMem hPw))) := hr
    refine .intro (by omega) (.intro hEndMod (.intro (by simp [hLen]) (.intro ?_ ?_)))
    . intro s hs
      rcases List.mem_cons.mp hs with rfl | htail
      . exact .intro hbase (.intro hp.2.1 (.intro hp.1 (.intro (Nat.le_refl _) (by omega))))
      . have h := hMem s htail
        exact .intro h.1 (.intro h.2.1 (.intro h.2.2.1 (.intro (by omega) h.2.2.2.2)))
    . exact List.Pairwise.cons (fun b hb => (hMem b hb).2.2.2.1) hPw

/-- `bumpPlan` over `mainSizes ++ sharedSizes` equals sequential planning of
    `mainSizes` followed by `sharedSizes` starting at `mainEnd`. -/
theorem bumpPlan_append (mainSizes sharedSizes : List Nat) :
    ∀ (base : Nat),
      let (mainSlices, mainEnd) := bumpPlan base mainSizes
      let (sharedSlices, totalEnd) := bumpPlan mainEnd sharedSizes
      bumpPlan base (mainSizes ++ sharedSizes) = (mainSlices ++ sharedSlices, totalEnd) := by
  induction mainSizes with
  | nil =>
    intro base
    simp [bumpPlan]
  | cons sz rest ih =>
    intro base
    simp only [List.cons_append, bumpPlan]
    rw [ih (base + alignUp256Nat sz)]

theorem pairwise_distinct_disjoint :
    ∀ (l : List Slice),
      l.Pairwise (fun a b => a.off + a.alignedSz ≤ b.off) →
      ∀ (i j : Nat) (hi : i < l.length) (hj : j < l.length),
        i ≠ j → slicesDisjoint l[i] l[j] := by
  intro l
  induction l with
  | nil => intro _ i _ hi; simp at hi
  | cons x xs ih =>
    intro hpw i j hi hj hne
    have .intro hx hxs := List.pairwise_cons.mp hpw
    simp only [List.length_cons] at hi hj
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hne
      | succ j' => exact Or.inl (hx xs[j'] (List.getElem_mem (by omega)))
    | succ i' =>
      cases j with
      | zero => exact Or.inr (hx xs[i'] (List.getElem_mem (by omega)))
      | succ j' => exact ih hxs i' j' (by omega) (by omega) (by omega)

/-- Sub-buffer alignment, containment, pairwise disjointness, and strict
    main-stream vs shared-stream region disjointness given any `>= 256B`-aligned base. -/
theorem subbuffer_aligned_and_disjoint (base : Nat) (hbase : base % 256 = 0)
    (mainSizes sharedSizes : List Nat) :
    let (mainSlices, mainEnd) := bumpPlan base mainSizes
    let (sharedSlices, totalEnd) := bumpPlan mainEnd sharedSizes
    let (allSlices, allEnd) := bumpPlan base (mainSizes ++ sharedSizes)
    allEnd = totalEnd ∧
    base ≤ mainEnd ∧ mainEnd ≤ totalEnd ∧
    (∀ s ∈ allSlices,
      s.off % 256 = 0 ∧ s.alignedSz % 256 = 0 ∧ s.rawSz ≤ s.alignedSz ∧
      base ≤ s.off ∧ s.off + s.alignedSz ≤ totalEnd) ∧
    (∀ (i j : Nat) (hi : i < allSlices.length) (hj : j < allSlices.length),
      i ≠ j → slicesDisjoint allSlices[i] allSlices[j]) ∧
    (∀ sm ∈ mainSlices, ∀ ss ∈ sharedSlices,
      sm.off + sm.alignedSz ≤ mainEnd ∧ mainEnd ≤ ss.off ∧ slicesDisjoint sm ss) := by
  have hm := bumpPlan_spec mainSizes base hbase
  have hmainMod : (bumpPlan base mainSizes).2 % 256 = 0 := hm.2.1
  have hs := bumpPlan_spec sharedSizes (bumpPlan base mainSizes).2 hmainMod
  have happ := bumpPlan_append mainSizes sharedSizes base
  have hall := bumpPlan_spec (mainSizes ++ sharedSizes) base hbase
  have hEndEq : (bumpPlan base (mainSizes ++ sharedSizes)).2 =
      (bumpPlan (bumpPlan base mainSizes).2 sharedSizes).2 := by
    rw [happ]
  refine ⟨hEndEq, hm.1, hs.1, ?_, ?_, ?_⟩
  · intro s hmem
    have h := hall.2.2.2.1 s hmem
    rw [hEndEq] at h
    exact h
  · intro i j hi hj hne
    exact pairwise_distinct_disjoint _ hall.2.2.2.2 i j hi hj hne
  · intro sm hsm ss hss
    have hm' := hm.2.2.2.1 sm hsm
    have hs' := hs.2.2.2.1 ss hss
    exact ⟨hm'.2.2.2.2, hs'.2.2.2.1, Or.inl (by omega)⟩

/-! ## 4. Complete Section 2 workspace ledger & `UInt64` zero-wrap proof -/

/-- Engine geometry parameters subject to Section 2 hard bounds. -/
structure MoeGeom where
  Bmax : Nat
  E : Nat
  K : Nat
  D : Nat
  I : Nat
  IShared : Nat

/-- Section 2 hard bounds on engine geometry (strictly subsuming
    `Bmax <= 16384, E <= 512, D <= 16384, I <= 16384`). -/
def MoeGeom.Valid (g : MoeGeom) : Prop :=
  1 ≤ g.Bmax ∧ g.Bmax ≤ 65536 ∧
  1 ≤ g.K ∧ g.K ≤ 16 ∧
  g.K ≤ g.E ∧ g.E ≤ 512 ∧
  g.Bmax * g.K ≤ 1048576 ∧
  128 ≤ g.D ∧ g.D ≤ 65536 ∧ g.D % 128 = 0 ∧
  g.I ≤ 65536 ∧ g.I % 128 = 0 ∧
  g.IShared ≤ 65536 ∧ g.IShared % 128 = 0

/-- Ceiling division `ceil(a / b)` for `b > 0`. -/
def ceilDiv (a b : Nat) : Nat := (a + b - 1) / b

/-- Upper-envelope list of all main-stream buffer sizes in Section 2
    (conservatively including BF16 + FP8 + W8A8 block-128 scale buffers
     simultaneously so any concrete dtype mode is `<=` this total). -/
def mainStreamBufferSizes (g : MoeGeom) : List Nat :=
  let M := g.Bmax * g.K
  let Mdec := min g.Bmax 32 * g.K
  let P := M + g.E * 63
  let CT := 512 / g.K
  let C := ceilDiv g.Bmax CT
  let Cblk := ceilDiv C 64
  [ P * g.D * 2,                               -- X_perm (BF16 max width)
    min g.Bmax 32 * g.D,                       -- X_fp8_tok
    P * g.I * 2,                               -- inter (BF16)
    P * g.I,                                   -- inter_fp8
    M * g.D * 2,                               -- Y_perm
    16 * Mdec * max (2 * g.I) g.D * 4,         -- split_k_scratch
    M * 4,                                     -- topk_idx
    M * 4,                                     -- topk_w
    C * g.E * 2,                               -- chunk_hist
    C * g.E * 4,                               -- chunk_base
    Cblk * g.E * 4,                            -- scan_block_sums
    C * 4,                                     -- chunk_fault_arr
    g.E * 4,                                   -- counts
    (g.E + 1) * 4,                             -- offsets
    (g.E + 1) * 4,                             -- padded_offsets
    (g.E + 1) * 4,                             -- tile_offsets
    (M / 16 + g.E) * 8,                        -- tile_map
    M * 4,                                     -- slot_map
    M * 4,                                     -- padded_slot_map
    P * 4,                                     -- inv_padded_tok
    M * 4,                                     -- slot_exp
    ceilDiv g.Bmax 32 * g.E * 8,               -- aux_part_p
    4,                                         -- fault_flag
    P * (g.D / 128) * 4,                       -- s_x (block-128 max)
    min g.Bmax 32 * (g.D / 128) * 4,           -- s_x_tok
    P * (g.I / 128) * 4 ]                      -- s_inter (block-128 max)

/-- Upper-envelope list of all shared-stream buffer sizes in Section 2. -/
def sharedStreamBufferSizes (g : MoeGeom) : List Nat :=
  [ g.Bmax * g.D * 2,                                         -- shared_out
    g.Bmax * g.IShared * 2,                                   -- shared_inter
    g.Bmax * g.IShared,                                       -- shared_inter_fp8
    g.Bmax * g.D,                                             -- shared_x_fp8
    g.Bmax * (g.D / 128) * 4,                                 -- shared_s_x
    g.Bmax * (g.IShared / 128) * 4 ]                          -- shared_s_inter

/-- Sequential `UInt64` workspace accumulator matching `amoe_plan_workspace`. -/
def planTotalU64 : UInt64 → List Nat → UInt64
  | acc, [] => acc
  | acc, sz :: rest => planTotalU64 (acc + alignUp256U64 (UInt64.ofNat sz)) rest

/-- Sequential `Nat` workspace accumulator. -/
def planTotalNat : Nat → List Nat → Nat
  | acc, [] => acc
  | acc, sz :: rest => planTotalNat (acc + alignUp256Nat sz) rest

theorem planTotalNat_eq_bumpPlan :
    ∀ (sizes : List Nat) (cur : Nat),
      planTotalNat cur sizes = (bumpPlan cur sizes).2 := by
  intro sizes
  induction sizes with
  | nil => intro cur; rfl
  | cons sz rest ih =>
    intro cur
    simp only [planTotalNat, bumpPlan]
    exact ih (cur + alignUp256Nat sz)

/-- If every raw size fits with room for `alignUp256` and the `Nat` total stays
    strictly below `2^64`, the fixed-width `UInt64` planner never wraps and
    matches `planTotalNat` bit-for-bit. -/
theorem planTotalU64_no_wrap :
    ∀ (sizes : List Nat) (acc : UInt64),
      planTotalNat acc.toNat sizes < 2 ^ 64 →
      (∀ sz ∈ sizes, sz + 255 < 2 ^ 64) →
      (planTotalU64 acc sizes).toNat = planTotalNat acc.toNat sizes := by
  intro sizes
  induction sizes with
  | nil => intro acc _ _; rfl
  | cons sz rest ih =>
    intro acc htot hmem
    have hsz : sz + 255 < 2 ^ 64 := hmem sz List.mem_cons_self
    have huSz : (UInt64.ofNat sz).toNat = sz := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hAl := alignUp256_u64_no_wrap (UInt64.ofNat sz) (by rw [huSz]; exact hsz)
    rw [huSz] at hAl
    have hmono : forall (l : List Nat) (a : Nat), a <= planTotalNat a l := by
      intro l
      induction l with
      | nil => intro a; exact Nat.le_refl _
      | cons x xs ihx => intro a; exact Nat.le_trans (Nat.le_add_right _ _) (ihx _)
    have hstepLt : acc.toNat + alignUp256Nat sz < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (hmono rest _) htot
    have hadd : (acc + alignUp256U64 (UInt64.ofNat sz)).toNat = acc.toNat + alignUp256Nat sz := by
      rw [UInt64.toNat_add, hAl.1, Nat.mod_eq_of_lt hstepLt]
    simp only [planTotalU64, planTotalNat] at htot |-
    rw [ih (acc + alignUp256U64 (UInt64.ofNat sz)) (by rw [hadd]; exact htot)
        (fun x hx => hmem x (List.mem_cons_of_mem _ hx)), hadd]

theorem sum_align256_bound :
    ∀ (sizes : List Nat) (acc B : Nat),
      (∀ sz ∈ sizes, sz ≤ B) →
      planTotalNat acc sizes ≤ acc + sizes.length * (B + 256) := by
  intro sizes
  induction sizes with
  | nil => intro acc B _; simp [planTotalNat]
  | cons sz rest ih =>
    intro acc B hB
    have hsz : sz <= B := hB sz List.mem_cons_self
    have hal := (alignUp256_props sz).2.2.1
    have hr := ih (acc + alignUp256Nat sz) B (fun x hx => hB x (List.mem_cons_of_mem _ hx))
    simp only [planTotalNat, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- Fixed-width `UInt64` workspace zero-wrap theorem across all legal Section 2
    geometries (`Bmax <= 65536, Bmax*K <= 1048576, E <= 512, D,I,I_shared <= 65536`):
    every sub-buffer is `<= 2^40` bytes, the complete workspace total (main +
    shared stream regions) is `< 2^46 < 2^64`, and the `UInt64` sequential
    planner agrees identically with `Nat` arithmetic with zero wrap. -/
theorem workspace_no_wrap (g : MoeGeom) (hg : g.Valid) :
    let allSizes := mainStreamBufferSizes g ++ sharedStreamBufferSizes g
    planTotalNat 0 allSizes < 2 ^ 46 ∧
    planTotalNat 0 allSizes < 2 ^ 64 ∧
    (planTotalU64 0 allSizes).toNat = planTotalNat 0 allSizes := by
  obtain ⟨hB1, hBHi, hK1, hKHi, _, hEHi, hMK, _, hDHi, _, hIHi, _, hISHi, _⟩ := hg
  have hP : g.Bmax * g.K + g.E * 63 ≤ 1080832 := by omega
  have hMdec : min g.Bmax 32 * g.K <= 512 := by have := Nat.mul_le_mul (Nat.min_le_right g.Bmax 32) hKHi; omega
  have hCT : 32 <= 512 / g.K := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hC : ceilDiv g.Bmax (512 / g.K) <= 65536 := by
    have : 65536 * 1 <= 65536 * (512 / g.K) := Nat.mul_le_mul_left 65536 (by omega)
    exact (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr (by omega)
  have hCblk : ceilDiv (ceilDiv g.Bmax (512 / g.K)) 64 ≤ 65536 := by
    change (ceilDiv g.Bmax (512 / g.K) + 64 - 1) / 64 ≤ 65536
    omega
  have hMax2ID : max (2 * g.I) g.D ≤ 131072 := by omega
  have hBufBound : ∀ sz ∈ (mainStreamBufferSizes g ++ sharedStreamBufferSizes g),
      sz ≤ 2 ^ 40 := by
    intro sz hmem
    have := Nat.mul_le_mul hP hDHi
    have := Nat.mul_le_mul (Nat.min_le_right g.Bmax 32) hDHi
    have := Nat.mul_le_mul hP hIHi
    have := Nat.mul_le_mul hMK hDHi
    have := Nat.mul_le_mul (by omega : 16 * (min g.Bmax 32 * g.K) <= 16 * 512) hMax2ID
    have := Nat.mul_le_mul hC hEHi
    have := Nat.mul_le_mul hCblk hEHi
    have := Nat.mul_le_mul (by unfold ceilDiv; omega : ceilDiv g.Bmax 32 <= 2048) hEHi
    have := Nat.mul_le_mul hP (by omega : g.D / 128 <= 512)
    have := Nat.mul_le_mul (Nat.min_le_right g.Bmax 32) (by omega : g.D / 128 <= 512)
    have := Nat.mul_le_mul hP (by omega : g.I / 128 <= 512)
    have := Nat.mul_le_mul hBHi hDHi
    have := Nat.mul_le_mul hBHi hISHi
    have := Nat.mul_le_mul hBHi (by omega : g.D / 128 <= 512)
    have := Nat.mul_le_mul hBHi (by omega : g.IShared / 128 <= 512)
    simp only [mainStreamBufferSizes, sharedStreamBufferSizes, List.mem_append,
               List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with
      (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
       rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) |
      (rfl | rfl | rfl | rfl | rfl | rfl) <;> omega
  have hlen : (mainStreamBufferSizes g ++ sharedStreamBufferSizes g).length = 32 := by
    simp [mainStreamBufferSizes, sharedStreamBufferSizes]
  have hTotLe := sum_align256_bound (mainStreamBufferSizes g ++ sharedStreamBufferSizes g) 0 (2 ^ 40) hBufBound
  rw [hlen] at hTotLe
  have hLt64 : planTotalNat 0 (mainStreamBufferSizes g ++ sharedStreamBufferSizes g) < 2 ^ 64 := by omega
  exact .intro (by omega) (.intro hLt64 (planTotalU64_no_wrap _ 0 hLt64 fun sz hsz => by
    have := hBufBound sz hsz; omega))

/-! ## 5. Unpadded decode Split-K scratch bounds (`splitK_unpadded_in_bounds`) -/

/-- Exact planned byte capacity of `split_k_scratch` from Section 2. -/
def splitKScratchBytes (Bmax K D I : Nat) : Nat :=
  alignUp256Nat (16 * (min Bmax 32 * K) * max (2 * I) D * 4)

/-- For decode `1 <= B <= 32` (`B <= Bmax`), `1 <= split_k <= 16`, both Gate+Up
    (`width = 2 * I`) and Down (`width = D`) unpadded FP32 split-K tensors indexed
    by `offsets[e] + r < B * K` fit strictly inside `split_k_scratch`. -/
theorem splitK_unpadded_in_bounds (B Bmax K D I splitK : Nat)
    (hB32 : B ≤ 32) (hBBmax : B ≤ Bmax) (hSK : splitK ≤ 16) :
    let M := B * K
    let cap := splitKScratchBytes Bmax K D I
    splitK * M * (2 * I) * 4 ≤ cap ∧
    splitK * M * D * 4 ≤ cap ∧
    (∀ s < splitK, ∀ slot < M, ∀ c < 2 * I,
      ((s * M + slot) * (2 * I) + c) * 4 + 4 ≤ cap) ∧
    (∀ s < splitK, ∀ slot < M, ∀ c < D,
      ((s * M + slot) * D + c) * 4 + 4 ≤ cap) := by
  intro M cap
  have hMMdec : M <= min Bmax 32 * K := Nat.mul_le_mul_right K (Nat.le_min.mpr (.intro hBBmax hB32))
  have hAl : 16 * (min Bmax 32 * K) * max (2 * I) D * 4 <= cap := (alignUp256_props _).1
  have h1 : splitK * M <= 16 * (min Bmax 32 * K) := Nat.mul_le_mul hSK hMMdec
  have hGU := Nat.mul_le_mul_right 4 (Nat.mul_le_mul h1 (Nat.le_max_left (2 * I) D))
  have hDn := Nat.mul_le_mul_right 4 (Nat.mul_le_mul h1 (Nat.le_max_right (2 * I) D))
  have hElem : forall W s slot c, s < splitK -> slot < M -> c < W ->
      (s * M + slot) * W + c + 1 <= splitK * M * W := by
    intro W s slot c hs hslot hc
    have h1 := Nat.mul_le_mul_right M (Nat.succ_le_of_lt hs)
    rw [Nat.succ_mul] at h1
    have h2 := Nat.mul_le_mul_right W (show s * M + slot + 1 <= splitK * M by omega)
    rw [Nat.add_mul, Nat.one_mul] at h2
    omega
  refine .intro (by omega) (.intro (by omega) (.intro ?_ ?_))
  . intro s hs slot hslot c hc
    have := hElem (2 * I) s slot c hs hslot hc
    omega
  . intro s hs slot hslot c hc
    have := hElem D s slot c hs hslot hc
    omega

/-! ## 6. Hopper `sm_90a` 3D Weight and 2D Activation TMA Descriptor Legality -/

/-- Hopper TMA swizzle mode. -/
inductive TmaSwizzle where
  | none
  | swizzle128B
  deriving DecidableEq

/-- 3D weight TMA descriptor parameters. -/
structure TmaDesc3D where
  baseAddr : Nat
  elemBytes : Nat
  swizzle : TmaSwizzle
  gDim0 : Nat
  gDim1 : Nat
  gDim2 : Nat
  stride1 : Nat
  stride2 : Nat
  box0 : Nat
  box1 : Nat
  box2 : Nat
  elemStride0 : Nat
  elemStride1 : Nat
  elemStride2 : Nat

/-- 2D activation TMA descriptor parameters. -/
structure TmaDesc2D where
  baseAddr : Nat
  elemBytes : Nat
  swizzle : TmaSwizzle
  gDim0 : Nat
  gDim1 : Nat
  stride1 : Nat
  box0 : Nat
  box1 : Nat
  elemStride0 : Nat
  elemStride1 : Nat

/-- Exact Hopper `amoe_tma_desc_legal` predicate for 3D weight descriptors (Section 2). -/
def TmaDesc3D.Legal (d : TmaDesc3D) : Prop :=
  d.baseAddr % 16 = 0 ∧
  1 ≤ d.gDim0 ∧ d.gDim0 < 2 ^ 32 ∧
  1 ≤ d.gDim1 ∧ d.gDim1 < 2 ^ 32 ∧
  1 ≤ d.gDim2 ∧ d.gDim2 < 2 ^ 32 ∧
  0 < d.stride1 ∧ d.stride1 % 16 = 0 ∧ d.stride1 < 2 ^ 40 ∧
  0 < d.stride2 ∧ d.stride2 % 16 = 0 ∧ d.stride2 < 2 ^ 40 ∧
  1 ≤ d.box0 ∧ d.box0 ≤ 256 ∧ d.box0 ≤ d.gDim0 ∧
  1 ≤ d.box1 ∧ d.box1 ≤ 256 ∧ d.box1 ≤ d.gDim1 ∧
  1 ≤ d.box2 ∧ d.box2 ≤ 256 ∧ d.box2 ≤ d.gDim2 ∧
  d.elemStride0 = 1 ∧ d.elemStride1 = 1 ∧ d.elemStride2 = 1 ∧
  (d.swizzle = TmaSwizzle.swizzle128B → d.box0 * d.elemBytes = 128)

/-- Exact Hopper `amoe_tma_desc_legal` predicate for 2D activation descriptors (Section 2). -/
def TmaDesc2D.Legal (d : TmaDesc2D) : Prop :=
  d.baseAddr % 16 = 0 ∧
  1 ≤ d.gDim0 ∧ d.gDim0 < 2 ^ 32 ∧
  1 ≤ d.gDim1 ∧ d.gDim1 < 2 ^ 32 ∧
  0 < d.stride1 ∧ d.stride1 % 16 = 0 ∧ d.stride1 < 2 ^ 40 ∧
  1 ≤ d.box0 ∧ d.box0 ≤ 256 ∧ d.box0 ≤ d.gDim0 ∧
  1 ≤ d.box1 ∧ d.box1 ≤ 256 ∧ d.box1 ≤ d.gDim1 ∧
  d.elemStride0 = 1 ∧ d.elemStride1 = 1 ∧
  (d.swizzle = TmaSwizzle.swizzle128B → d.box0 * d.elemBytes = 128)

/-- All 6 Hopper 3D weight TMA descriptor builders from Section 4.4. -/
def tmaWeightBf16Down (addr E D I : Nat) : TmaDesc3D :=
  ⟨addr, 2, TmaSwizzle.swizzle128B, I, D, E, 2 * I, 2 * D * I, 64, 128, 1, 1, 1, 1⟩

def tmaWeightBf16GateUp (addr E D I : Nat) : TmaDesc3D :=
  ⟨addr, 2, TmaSwizzle.swizzle128B, D, 2 * I, E, 2 * D, 4 * I * D, 64, 128, 1, 1, 1, 1⟩

def tmaWeightFp8Down (addr E D I : Nat) : TmaDesc3D :=
  ⟨addr, 1, TmaSwizzle.swizzle128B, I, D, E, I, D * I, 128, 128, 1, 1, 1, 1⟩

def tmaWeightFp8GateUp (addr E D I : Nat) : TmaDesc3D :=
  ⟨addr, 1, TmaSwizzle.swizzle128B, D, 2 * I, E, D, 2 * I * D, 128, 64, 1, 1, 1, 1⟩

def tmaWeightW8A16 (addr E N K : Nat) : TmaDesc3D :=
  ⟨addr, 1, TmaSwizzle.none, K, N, E, K, N * K, 128, 64, 1, 1, 1, 1⟩

def tmaWeightW4T (addr E N K : Nat) : TmaDesc3D :=
  ⟨addr, 1, TmaSwizzle.none, K / 2, N, E, K / 2, N * (K / 2), 64, 64, 1, 1, 1, 1⟩

/-- Hopper paired 2D activation TMA descriptor builders (`TM in {16, 64}`) from Section 4.4. -/
def tmaActBf16 (addr paddedRows K TM : Nat) : TmaDesc2D :=
  ⟨addr, 2, TmaSwizzle.swizzle128B, K, paddedRows, 2 * K, 64, TM, 1, 1⟩

def tmaActFp8 (addr paddedRows K TM : Nat) : TmaDesc2D :=
  ⟨addr, 1, TmaSwizzle.swizzle128B, K, paddedRows, K, 128, TM, 1, 1⟩

/-- Hopper TMA descriptor legality soundness across ALL 6 3D weight descriptors
    and paired 2D activation descriptors for any legal Section 2 geometry
    (`128 <= D, I <= 65536`, `128 | D`, `128 | I`, `1 <= E <= 512`,
     `TM in {16, 64}`, `TM <= paddedRows <= 1080832`,
     `128B`-aligned weights and `256B`-aligned arena). -/
theorem tma_desc_legal_sound (wAddr aAddr E D I paddedRows TM : Nat)
    (hwAddr : wAddr % 128 = 0) (haAddr : aAddr % 256 = 0)
    (hELo : 1 ≤ E) (hEHi : E ≤ 512)
    (hDLo : 128 ≤ D) (hDHi : D ≤ 65536) (hD128 : D % 128 = 0)
    (hILo : 128 ≤ I) (hIHi : I ≤ 65536) (hI128 : I % 128 = 0)
    (hTM : TM = 16 ∨ TM = 64)
    (hPRLo : TM ≤ paddedRows) (hPRHi : paddedRows ≤ 1080832) :
    (tmaWeightBf16Down wAddr E D I).Legal ∧
    (tmaWeightBf16GateUp wAddr E D I).Legal ∧
    (tmaWeightFp8Down wAddr E D I).Legal ∧
    (tmaWeightFp8GateUp wAddr E D I).Legal ∧
    (tmaWeightW8A16 wAddr E D I).Legal ∧
    (tmaWeightW8A16 wAddr E (2 * I) D).Legal ∧
    (tmaWeightW4T wAddr E D I).Legal ∧
    (tmaWeightW4T wAddr E (2 * I) D).Legal ∧
    (tmaActBf16 aAddr paddedRows D TM).Legal ∧
    (tmaActBf16 aAddr paddedRows I TM).Legal ∧
    (tmaActFp8 aAddr paddedRows D TM).Legal ∧
    (tmaActFp8 aAddr paddedRows I TM).Legal := by
  have hDI : D * I <= 65536 * 65536 := Nat.mul_le_mul hDHi hIHi
  have hDIpos : 0 < D * I := Nat.mul_pos (by omega) (by omega)
  have hIDpos : 0 < I * D := Nat.mul_pos (by omega) (by omega)
  have hID : I * D <= 65536 * 65536 := Nat.mul_le_mul hIHi hDHi
  have hD16 : D % 16 = 0 := by omega
  have hI16 : I % 16 = 0 := by omega
  have hDI16 : (D * I) % 16 = 0 := by rw [Nat.mul_mod, hD16]; simp
  have hID16 : (I * D) % 16 = 0 := by rw [Nat.mul_mod, hI16]; simp
  have hDI2_16 : (D * (I / 2)) % 16 = 0 := by rw [Nat.mul_mod, hD16]; simp
  have hID2_16 : (2 * I * (D / 2)) % 16 = 0 := by rw [Nat.mul_mod, (by omega : D / 2 % 16 = 0)]; simp
  have hDI2 : D * (I / 2) <= 65536 * 32768 := Nat.mul_le_mul hDHi (by omega)
  have hDI2pos : 0 < D * (I / 2) := Nat.mul_pos (by omega) (by omega)
  have h2ID2 : 2 * I * (D / 2) <= 131072 * 32768 := Nat.mul_le_mul (by omega) (by omega)
  have h2ID2pos : 0 < 2 * I * (D / 2) := Nat.mul_pos (by omega) (by omega)
  have h2DI : 2 * D * I = 2 * (D * I) := Nat.mul_assoc 2 D I
  have h4ID : 4 * I * D = 4 * (I * D) := Nat.mul_assoc 4 I D
  have h2ID : 2 * I * D = 2 * (I * D) := Nat.mul_assoc 2 I D
  refine .intro ?_ (.intro ?_ (.intro ?_ (.intro ?_ (.intro ?_ (.intro ?_ (.intro ?_ (.intro ?_
    (.intro ?_ (.intro ?_ (.intro ?_ ?_))))))))))
  all_goals
    simp only [tmaWeightBf16Down, tmaWeightBf16GateUp, tmaWeightFp8Down, tmaWeightFp8GateUp, tmaWeightW8A16,
      tmaWeightW4T, tmaActBf16, tmaActFp8, TmaDesc3D.Legal, TmaDesc2D.Legal]
    repeat' apply And.intro
  all_goals first
    | exact True.intro
    | (intro _; exact True.intro)
    | (intro h; cases h)
    | omega

end AlienMoE.Workspace
