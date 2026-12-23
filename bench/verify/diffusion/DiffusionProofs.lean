/- Formal verification of AlienDiffusion control-plane invariants:
   1. Scheduler bounds and strict monotonicity:
      - FlowMatchEulerDiscreteScheduler (`flow_sigma_strict_mono_rat`,
        `flow_sigma_quant_mono`) with positive rational scale `E = p / q`.
      - DDIM `leading` timestep schedule (`ddim_leading_bounds`).
      - DPM-Solver++ 2M ascending-then-reversed round-half-to-even `linspace`
        schedule and terminal-first order-1 safety (`dpm2m_linspace_bounds`).
   2. Patchify / unpatchify bijections and 3-axis RoPE indexing:
      - `flux_pack_unpack_inv`, `flux_unpack_pack_inv`
      - `dit_patch_unpatch_inv`, `dit_unpatch_patch_inv`
      - `flux_rope_axes_valid`
   3. Batched CFG kernel index map safety:
      - `cfg_index_in_bounds_and_disjoint`
   4. Executable phase-partitioned 256-byte-aligned VRAM slab allocator
      mirroring `ext/ml/diffusion/diff_slab.aln`:
      - `alignUp256_mod`, `alignUp256_ge`
      - `planSlab_all_aligned`
      - `planSlab_disjoint_overlapping_phases`
      - `planSlab_regions_within_total`
      - `planSlab_total_aligned`
      - `planSlab_kernel_extent_fits`

   Pure Lean 4 `Init` only (zero Mathlib, zero `sorry`, zero extra axioms,
   zero `#eval` so `bench/verify/run_verify.aln --verify-acr-file` passes).
-/

namespace AlienDiffusion.Proofs

/-! ## Group 1: Scheduler Bounds and Strict Monotonicity -/

/-- Exact rational representation of `sigma_i = (p * (N - i)) / (p * (N - i) + q * i)`
    for positive rational scale `E = p / q` (`p > 0, q > 0`), `0 <= i <= N`. -/
def flowNum (p N i : Nat) : Nat := p * (N - i)
def flowDen (p q N i : Nat) : Nat := p * (N - i) + q * i

/-- `flowDen > 0` whenever `p > 0`, `q > 0`, `N > 0`, and `i <= N`. -/
theorem flowDen_pos (p q N i : Nat) (hp : 0 < p) (hq : 0 < q) (hN : 0 < N) (hi : i ≤ N) :
    0 < flowDen p q N i := by
  unfold flowDen
  by_cases h0 : i = 0
  . subst h0
    have : 0 < p * N := Nat.mul_pos hp hN
    omega
  . have : 0 < q * i := Nat.mul_pos hq (Nat.pos_of_ne_zero h0)
    omega

/-- Bounds, strict decrease, and terminal zero of exact rational Flow-Match sigmas:
    - `0 <= flowNum <= flowDen` (i.e. `0 <= sigma_i <= 1`)
    - `flowNum(i+1) * flowDen(i) < flowNum(i) * flowDen(i+1)` (i.e. `sigma_{i+1} < sigma_i`)
    - `flowNum(0) = flowDen(0)` (i.e. `sigma_0 = 1`)
    - `flowNum(N) = 0` (i.e. `sigma_N = 0`). -/
theorem flow_sigma_strict_mono_rat (p q N : Nat) (hp : 0 < p) (hq : 0 < q) (hN : 0 < N) :
    (∀ i, i ≤ N → flowNum p N i ≤ flowDen p q N i ∧ 0 < flowDen p q N i) ∧
    (∀ i, i < N → flowNum p N (i + 1) * flowDen p q N i <
                  flowNum p N i * flowDen p q N (i + 1)) ∧
    flowNum p N 0 = flowDen p q N 0 ∧
    flowNum p N N = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    refine ⟨?_, flowDen_pos p q N i hp hq hN hi⟩
    unfold flowNum flowDen
    omega
  · intro i hi
    unfold flowNum flowDen
    have h1 : N - i = (N - (i + 1)) + 1 := by omega
    rw [h1]
    have hcross : p * (N - (i + 1)) * (p * (N - (i + 1) + 1) + q * i) + p * q * N =
                  p * (N - (i + 1) + 1) * (p * (N - (i + 1)) + q * (i + 1)) := by
      generalize hm : N - (i + 1) = m
      have hN' : N = m + (i + 1) := by omega
      subst hN'
      simp only [Nat.mul_add, Nat.mul_one, Nat.mul_comm, Nat.mul_left_comm]
      omega
    have hpqN : 0 < p * q * N := Nat.mul_pos (Nat.mul_pos hp hq) hN
    omega
  · unfold flowNum flowDen
    simp
  · unfold flowNum
    simp

/-- Quantized floor projection `floor(scale * num / den)` is non-increasing and in `[0, scale]`. -/
def flowQuant (scale p q N i : Nat) : Nat :=
  (scale * flowNum p N i) / flowDen p q N i

theorem flow_sigma_quant_mono (scale p q N : Nat) (hp : 0 < p) (hq : 0 < q) (hN : 0 < N) :
    (∀ i, i ≤ N → flowQuant scale p q N i ≤ scale) ∧
    (∀ i, i < N → flowQuant scale p q N (i + 1) ≤ flowQuant scale p q N i) := by
  have hrat := flow_sigma_strict_mono_rat p q N hp hq hN
  refine .intro (fun i hi => ?_) fun i hi => ?_
  . unfold flowQuant
    exact Nat.div_le_of_le_mul (by
      rw [Nat.mul_comm (flowDen p q N i) scale]; exact Nat.mul_le_mul_left scale (hrat.1 i hi).1)
  . unfold flowQuant
    refine (Nat.le_div_iff_mul_le (hrat.1 i (Nat.le_of_lt hi)).2).mpr
      (Nat.le_of_mul_le_mul_right ?_ (hrat.1 (i + 1) hi).2)
    calc _ = (scale * flowNum p N (i + 1)) / flowDen p q N (i + 1) * flowDen p q N (i + 1) * flowDen p q N i :=
          Nat.mul_right_comm _ _ _
      _ <= scale * flowNum p N (i + 1) * flowDen p q N i := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
      _ <= _ := by rw [Nat.mul_assoc, Nat.mul_assoc]; exact Nat.mul_le_mul_left scale (Nat.le_of_lt (hrat.2.1 i hi))

/-- DDIM `leading` timestep schedule (reversed ascending `k * (T / N)`). -/
def ddimLeading (T N i : Nat) : Nat :=
  (N - 1 - i) * (T / N)

theorem ddim_leading_bounds (T N : Nat) (hN : 0 < N) (hNT : N ≤ T) :
    (∀ i, i < N → ddimLeading T N i < T) ∧
    (∀ i, i + 1 < N → ddimLeading T N (i + 1) < ddimLeading T N i) ∧
    ddimLeading T N (N - 1) = 0 := by
  have hstep_pos : 0 < T / N := Nat.div_pos hNT hN
  have hNstep_le : (T / N) * N <= T := Nat.div_mul_le_self T N
  refine .intro (fun i hi => ?_) (.intro (fun i hi => ?_) ?_) <;> unfold ddimLeading
  . have hmul := Nat.mul_le_mul_right (T / N) (by omega : N - 1 - i + 1 <= N)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm N] at hmul
    omega
  . exact Nat.mul_lt_mul_of_pos_right (by omega) hstep_pos
  . rw [Nat.sub_self, Nat.zero_mul]

/-- Exact rational round-half-to-even for `num / den` (`den > 0`). -/
def roundHalfToEven (num den : Nat) : Nat :=
  let q := num / den
  let r := num % den
  if 2 * r < den then q
  else if 2 * r > den then q + 1
  else if q % 2 == 0 then q else q + 1

/-- Ascending exact-rational model of `linspace(0, T - 1, N + 1)` with round-half-to-even.
    Proof boundary: production `diff_scheduler.aln` matches diffusers/NumPy binary64
    `rint(k * ((T - 1) / N))` (which differs by 1 ULP on 20 step counts such as N=26, k=13 -> 499)
    and is guarded by runtime strict-decrease validation in `ad_c_api_exec.cuh`. -/
def dpmLinspaceAsc (T N k : Nat) : Nat :=
  if N == 0 then 0
  else roundHalfToEven (k * (T - 1)) N

/-- Reversed DPM-Solver++ 2M schedule `t_i = dpmLinspaceAsc(T, N, N - i)` (`k in {N, ..., 1}`, dropping trailing `0`). -/
def dpmLinspace (T N i : Nat) : Nat :=
  dpmLinspaceAsc T N (N - i)

/-- Canonical terminal-first order vector for DPM-Solver++ 2M. -/
def dpmStepOrder (N i : Nat) : Nat :=
  if i + 1 == N then 1
  else if i == 0 then 1
  else 2

/-- Terminal coefficient `c2` for DPM-Solver++ 2M (0 whenever `step_order == 1`). -/
def dpmUsesHistory (N i : Nat) : Bool :=
  dpmStepOrder N i == 2

private theorem roundHalfToEven_le_bound (num den B : Nat) (hd : 0 < den)
    (hle : num ≤ B * den) : roundHalfToEven num den ≤ B := by
  unfold roundHalfToEven
  dsimp only
  have hq_le : num / den <= B := Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact hle)
  by_cases hlt : num / den < B
  . split <;> (try split) <;> (try split) <;> omega
  . have hq_eq : num / den = B := by omega
    have hdiv := Nat.div_add_mod num den
    rw [hq_eq, Nat.mul_comm] at hdiv
    have hzero : 2 * (num % den) < den := by omega
    simp [hzero, hq_eq]

private theorem roundHalfToEven_strict_mono (a b den : Nat) (hd : 0 < den)
    (hgap : a + den < b) : roundHalfToEven a den < roundHalfToEven b den := by
  unfold roundHalfToEven
  dsimp only
  have ha_eq := Nat.div_add_mod a den
  have hb_eq := Nat.div_add_mod b den
  have ha_rem : a % den < den := Nat.mod_lt a hd
  have hb_rem : b % den < den := Nat.mod_lt b hd
  have hq_ge : a / den + 1 <= b / den := (Nat.le_div_iff_mul_le hd).mpr (by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (a / den) den]; omega)
  have hR1 : forall x, x / den <= (if 2 * (x % den) < den then x / den else if 2 * (x % den) > den then x / den + 1
      else if (x / den % 2 == 0) = true then x / den else x / den + 1) := by
    intro x; split <;> (try split) <;> (try split) <;> omega
  have hR2 : forall x, (if 2 * (x % den) < den then x / den else if 2 * (x % den) > den then x / den + 1
      else if (x / den % 2 == 0) = true then x / den else x / den + 1) <= x / den + 1 := by
    intro x; split <;> (try split) <;> (try split) <;> omega
  have := hR1 b
  by_cases hq2 : a / den + 2 <= b / den
  . have := hR2 a; omega
  . have hq1 : b / den = a / den + 1 := by omega
    have hr_lt : a % den < b % den := by
      rw [hq1, Nat.mul_add, Nat.mul_one] at hb_eq
      omega
    by_cases h1 : 2 * (a % den) < den
    . simp only [h1, reduceIte]; omega
    . have hb2 : 2 * (b % den) > den := by omega
      have hb1 : Not (2 * (b % den) < den) := by omega
      simp only [h1, hb1, hb2, reduceIte]
      split <;> (try split) <;> omega

/-- Bounds, strict decrease, initial timestep `T - 1`, and terminal-first
    order-1 safety (`dpmStepOrder N (N-1) = 1`, `dpmUsesHistory N (N-1) = false`)
    for diffusers-exact DPM-Solver++ 2M when `1 <= N < T - 1`. -/
theorem dpm2m_linspace_bounds (T N : Nat) (hN : 0 < N) (hNT : N + 1 < T) :
    (∀ i, i < N → dpmLinspace T N i < T) ∧
    (∀ i, i + 1 < N → dpmLinspace T N (i + 1) < dpmLinspace T N i) ∧
    dpmLinspace T N 0 = T - 1 ∧
    dpmStepOrder N (N - 1) = 1 ∧
    dpmUsesHistory N (N - 1) = false ∧
    dpmUsesHistory N 0 = false := by
  have hne : (N == 0) = false := by cases N <;> simp_all
  refine .intro ?_ (.intro ?_ (.intro ?_ (.intro ?_ (.intro ?_ ?_))))
  . intro i hi
    unfold dpmLinspace dpmLinspaceAsc
    simp only [hne, Bool.false_eq_true, reduceIte]
    have hle : (N - i) * (T - 1) <= (T - 1) * N := by
      rw [Nat.mul_comm (T - 1) N]
      exact Nat.mul_le_mul_right (T - 1) (by omega)
    have hb := roundHalfToEven_le_bound ((N - i) * (T - 1)) N (T - 1) hN hle
    omega
  . intro i hi
    unfold dpmLinspace dpmLinspaceAsc
    simp only [hne, Bool.false_eq_true, reduceIte]
    rw [(by omega : N - i = (N - (i + 1)) + 1), Nat.add_mul, Nat.one_mul]
    exact roundHalfToEven_strict_mono _ _ N hN (by omega)
  . unfold dpmLinspace dpmLinspaceAsc roundHalfToEven
    simp only [hne, Bool.false_eq_true, reduceIte, Nat.sub_zero]
    rw [Nat.mul_div_cancel_left (T - 1) hN, Nat.mul_mod_right N (T - 1)]
    simp [hN]
  . unfold dpmStepOrder
    simp [(by omega : N - 1 + 1 = N)]
  . unfold dpmUsesHistory dpmStepOrder
    simp [(by omega : N - 1 + 1 = N)]
  . unfold dpmUsesHistory dpmStepOrder
    by_cases h1 : 0 + 1 == N <;> simp [h1]

/-! ## Group 2: Patchify / Unpatchify Bijections and 3-Axis RoPE Indexing -/

/-- FLUX 2x2 latent pack: `(b, c, y, x)` with `y < H_lat, x < W_lat` (`H_lat = 2*Hp, W_lat = 2*Wp`)
    maps to packed `(b, tok, ch_packed)` where `tok = (y/2)*Wp + (x/2)`, `ch = c*4 + (y%2)*2 + (x%2)`. -/
def fluxPack (Wp c y x : Nat) : Nat × Nat :=
  ((y / 2) * Wp + (x / 2), c * 4 + (y % 2) * 2 + (x % 2))

def fluxUnpack (Wp tok ch : Nat) : Nat × Nat × Nat :=
  let py := tok / Wp
  let px := tok % Wp
  let c  := ch / 4
  let rem := ch % 4
  let dy := rem / 2
  let dx := rem % 2
  (c, py * 2 + dy, px * 2 + dx)

theorem flux_pack_unpack_inv (Hp Wp C c y x : Nat)
    (hc : c < C) (hy : y < 2 * Hp) (hx : x < 2 * Wp) :
    let p := fluxPack Wp c y x
    p.1 < Hp * Wp ∧ p.2 < 4 * C ∧ fluxUnpack Wp p.1 p.2 = (c, y, x) := by
  unfold fluxPack fluxUnpack
  dsimp only
  have hWp_pos : 0 < Wp := by omega
  have hpx : x / 2 < Wp := by omega
  have htok_lt : (y / 2) * Wp + x / 2 < Hp * Wp := by
    have := Nat.mul_le_mul_right Wp (by omega : y / 2 + 1 <= Hp)
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  refine .intro htok_lt (.intro (by omega) ?_)
  rw [Nat.mul_comm (y / 2) Wp, Nat.mul_add_div hWp_pos, Nat.div_eq_of_lt hpx, Nat.add_zero, Nat.mul_add_mod,
    Nat.mod_eq_of_lt hpx]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> omega

theorem flux_unpack_pack_inv (Hp Wp C tok ch : Nat)
    (htok : tok < Hp * Wp) (hch : ch < 4 * C) :
    let u := fluxUnpack Wp tok ch
    u.1 < C ∧ u.2.1 < 2 * Hp ∧ u.2.2 < 2 * Wp ∧
    fluxPack Wp u.1 u.2.1 u.2.2 = (tok, ch) := by
  unfold fluxUnpack fluxPack
  dsimp only
  have hWp_pos : 0 < Wp := Nat.pos_of_ne_zero fun h0 => by subst h0; simp at htok
  have hpy : tok / Wp < Hp := (Nat.div_lt_iff_lt_mul hWp_pos).mpr htok
  have hpx : tok % Wp < Wp := Nat.mod_lt tok hWp_pos
  have htok_eq := Nat.div_add_mod tok Wp
  rw [Nat.mul_comm] at htok_eq
  refine .intro (by omega) (.intro (by omega) (.intro (by omega) ?_))
  refine Prod.ext ?_ ?_ <;> dsimp only
  . rw [(by omega : (tok / Wp * 2 + ch % 4 / 2) / 2 = tok / Wp),
      (by omega : (tok % Wp * 2 + ch % 4 % 2) / 2 = tok % Wp)]
    exact htok_eq
  . omega

/-- DiT 2x2 patchify / unpatchify (`P = 2`, `Hp = 16, Wp = 16`, `C = 8` output channels -> `32` dims).
    DiT unpatchifies `(tok, py_sub, px_sub, c)` via `ch = (dy * 2 + dx) * C + c`. -/
def ditPatch (Wp C c y x : Nat) : Nat × Nat :=
  ((y / 2) * Wp + (x / 2), ((y % 2) * 2 + (x % 2)) * C + c)

def ditUnpatch (Wp C tok ch : Nat) : Nat × Nat × Nat :=
  let py := tok / Wp
  let px := tok % Wp
  let spatial := ch / C
  let c := ch % C
  let dy := spatial / 2
  let dx := spatial % 2
  (c, py * 2 + dy, px * 2 + dx)

theorem dit_patch_unpatch_inv (Hp Wp C c y x : Nat)
    (hc : c < C) (hy : y < 2 * Hp) (hx : x < 2 * Wp) :
    let p := ditPatch Wp C c y x
    p.1 < Hp * Wp ∧ p.2 < 4 * C ∧ ditUnpatch Wp C p.1 p.2 = (c, y, x) := by
  unfold ditPatch ditUnpatch
  dsimp only
  have hWp_pos : 0 < Wp := by omega
  have hC_pos : 0 < C := by omega
  have hpx : x / 2 < Wp := by omega
  have htok_lt : (y / 2) * Wp + x / 2 < Hp * Wp := by
    have := Nat.mul_le_mul_right Wp (by omega : y / 2 + 1 <= Hp)
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  have hch_lt : (y % 2 * 2 + x % 2) * C + c < 4 * C := by
    have := Nat.mul_le_mul_right C (by omega : y % 2 * 2 + x % 2 + 1 <= 4)
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  refine .intro htok_lt (.intro hch_lt ?_)
  rw [Nat.mul_comm (y / 2) Wp, Nat.mul_add_div hWp_pos, Nat.div_eq_of_lt hpx, Nat.add_zero, Nat.mul_add_mod,
    Nat.mod_eq_of_lt hpx, Nat.mul_comm _ C, Nat.mul_add_div hC_pos, Nat.div_eq_of_lt hc, Nat.add_zero, Nat.mul_add_mod,
    Nat.mod_eq_of_lt hc]
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> dsimp only <;> omega

theorem dit_unpatch_patch_inv (Hp Wp C tok ch : Nat)
    (hC : 0 < C) (htok : tok < Hp * Wp) (hch : ch < 4 * C) :
    let u := ditUnpatch Wp C tok ch
    u.1 < C ∧ u.2.1 < 2 * Hp ∧ u.2.2 < 2 * Wp ∧
    ditPatch Wp C u.1 u.2.1 u.2.2 = (tok, ch) := by
  unfold ditUnpatch ditPatch
  dsimp only
  have hWp_pos : 0 < Wp := Nat.pos_of_ne_zero fun h0 => by subst h0; simp at htok
  have hpy : tok / Wp < Hp := (Nat.div_lt_iff_lt_mul hWp_pos).mpr htok
  have hpx : tok % Wp < Wp := Nat.mod_lt tok hWp_pos
  have hsp : ch / C < 4 := (Nat.div_lt_iff_lt_mul hC).mpr hch
  have hc : ch % C < C := Nat.mod_lt ch hC
  refine ⟨hc, by omega, by omega, ?_⟩
  have hdy_lt : (ch / C) / 2 < 2 := by omega
  have hdx_lt : (ch / C) % 2 < 2 := by omega
  have hy_div : (tok / Wp * 2 + (ch / C) / 2) / 2 = tok / Wp := by
    rw [Nat.mul_comm (tok / Wp) 2, Nat.mul_add_div (by omega : 0 < 2), Nat.div_eq_of_lt hdy_lt, Nat.add_zero]
  have hy_mod : (tok / Wp * 2 + (ch / C) / 2) % 2 = (ch / C) / 2 := by
    rw [Nat.mul_comm (tok / Wp) 2, Nat.mul_add_mod, Nat.mod_eq_of_lt hdy_lt]
  have hx_div : (tok % Wp * 2 + (ch / C) % 2) / 2 = tok % Wp := by
    rw [Nat.mul_comm (tok % Wp) 2, Nat.mul_add_div (by omega : 0 < 2), Nat.div_eq_of_lt hdx_lt, Nat.add_zero]
  have hx_mod : (tok % Wp * 2 + (ch / C) % 2) % 2 = (ch / C) % 2 := by
    rw [Nat.mul_comm (tok % Wp) 2, Nat.mul_add_mod, Nat.mod_eq_of_lt hdx_lt]
  rw [hy_div, hy_mod, hx_div, hx_mod]
  have htok_eq : tok / Wp * Wp + tok % Wp = tok := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod tok Wp
  have hsp_eq : (ch / C) / 2 * 2 + (ch / C) % 2 = ch / C := by omega
  rw [htok_eq, hsp_eq]
  have hch_eq : ch / C * C + ch % C = ch := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod ch C
  rw [hch_eq]

/-- 3-axis RoPE `(16, 56, 56)` partition validity (`d0 + d1 + d2 = 128`, all even,
    half-dim index `j < 64` maps cleanly into axis 0/1/2 with valid pair `(2j, 2j+1) < 128`). -/
theorem flux_rope_axes_valid (d0 d1 d2 j : Nat)
    (hsum : d0 + d1 + d2 = 128)
    (he0 : d0 % 2 = 0) (he1 : d1 % 2 = 0) (he2 : d2 % 2 = 0)
    (hj : j < 64) :
    2 * j + 1 < 128 ∧
    (j < d0 / 2 ∨ (d0 / 2 ≤ j ∧ j < (d0 + d1) / 2) ∨ ((d0 + d1) / 2 ≤ j ∧ j < 64)) := by
  omega

/-! ## Group 3: Batched CFG Kernel Index Map Safety -/

/-- Batched CFG stores conditional items at `[0, B * stride)` and unconditional items
    at `[B * stride, 2 * B * stride)`: every `(b, elem)` pair maps in-bounds and never aliases. -/
theorem cfg_index_in_bounds_and_disjoint (B stride b1 e1 b2 e2 : Nat)
    (hb1 : b1 < B) (he1 : e1 < stride)
    (hb2 : b2 < B) (he2 : e2 < stride) :
    b1 * stride + e1 < B * stride ∧
    B * stride ≤ (b2 + B) * stride + e2 ∧
    (b2 + B) * stride + e2 < 2 * B * stride ∧
    b1 * stride + e1 ≠ (b2 + B) * stride + e2 ∧
    (b1 * stride + e1 = b2 * stride + e2 → b1 = b2 ∧ e1 = e2) := by
  have h1 : b1 * stride + e1 < B * stride := by
    have := Nat.mul_le_mul_right stride (Nat.succ_le_of_lt hb1)
    rw [Nat.succ_mul] at this; omega
  have h2_hi : (b2 + B) * stride + e2 < 2 * B * stride := by
    have := Nat.mul_le_mul_right stride (by omega : b2 + B + 1 <= 2 * B)
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  have h2_lo : B * stride <= (b2 + B) * stride + e2 := by rw [Nat.add_mul]; omega
  refine .intro h1 (.intro h2_lo (.intro h2_hi (.intro (by omega) fun heq => ?_)))
  rcases Nat.lt_trichotomy b1 b2 with h | h | h
  . have := Nat.mul_le_mul_right stride (Nat.succ_le_of_lt h); rw [Nat.succ_mul] at this; omega
  . subst h; exact .intro rfl (by omega)
  . have := Nat.mul_le_mul_right stride (Nat.succ_le_of_lt h); rw [Nat.succ_mul] at this; omega

/-! ## Group 4: Executable Phase-Partitioned 256-Byte-Aligned VRAM Slab Allocator -/

def SLAB_ALIGN : Nat := 256
def U64_LIMIT : Nat := 18446744073709551616 -- 2^64

/-- Round `n` up to a multiple of 256 bytes (`(n + 255) / 256 * 256`). -/
def alignUp256 (n : Nat) : Nat := ((n + 255) / 256) * 256

theorem alignUp256_mod (n : Nat) : alignUp256 n % 256 = 0 := by
  unfold alignUp256
  exact Nat.mul_mod_left _ 256

theorem alignUp256_ge (n : Nat) : n ≤ alignUp256 n := by
  unfold alignUp256
  omega

theorem alignUp256_lt (n : Nat) : alignUp256 n < n + 256 := by
  unfold alignUp256
  omega

theorem alignUp256_mono {a b : Nat} (h : a ≤ b) : alignUp256 a ≤ alignUp256 b := by
  unfold alignUp256
  exact Nat.mul_le_mul_right 256 (Nat.div_le_div_right (by omega))

/-- Phase bitmasks matching `alien_diffusion_cuda.h`:
    `PHASE_TEXT = 1`, `PHASE_XFORM = 2`, `PHASE_VAE = 4`, `PHASE_ALL = 7`. -/
def PHASE_TEXT  : Nat := 1
def PHASE_XFORM : Nat := 2
def PHASE_VAE   : Nat := 4
def PHASE_ALL   : Nat := 7

/-- Two phase masks overlap iff they share at least one of the 3 phases. -/
def phasesOverlap (m1 m2 : Nat) : Bool :=
  ((m1 % 2 == 1) && (m2 % 2 == 1)) ||
  (((m1 / 2) % 2 == 1) && ((m2 / 2) % 2 == 1)) ||
  (((m1 / 4) % 2 == 1) && ((m2 / 4) % 2 == 1))

structure RegionSpec where
  regionId  : Nat
  phaseMask : Nat
  size      : Nat
  deriving Repr, DecidableEq

structure PlacedRegion where
  regionId  : Nat
  phaseMask : Nat
  offset    : Nat
  size      : Nat
  deriving Repr, DecidableEq

structure SlabPlan where
  regions    : List PlacedRegion
  totalBytes : Nat
  deriving Repr, DecidableEq

/-- Bump-allocate a list of regions starting from `cursor`, returning `(placed, endCursor)`. -/
def bumpRegions (cursor : Nat) : List RegionSpec → List PlacedRegion × Nat
  | [] => ([], cursor)
  | r :: rs =>
    let off := alignUp256 cursor
    let sz  := alignUp256 r.size
    let (rest, finalCursor) := bumpRegions (off + sz) rs
    ({ regionId := r.regionId, phaseMask := r.phaseMask, offset := off, size := r.size } :: rest, finalCursor)

/-- Phase-partitioned slab planner mirroring `ext/ml/diffusion/diff_slab.aln`:
    - Persistent prefix (`PHASE_ALL = 7`) laid out sequentially from offset 0.
    - Three phase-exclusive overlays (`PHASE_TEXT = 1`, `PHASE_XFORM = 2`, `PHASE_VAE = 4`)
      each start at `prefixEnd = alignUp256 persistentEnd`.
    - `totalBytes = alignUp256 (max prefixEnd (max textEnd (max xformEnd vaeEnd)))`. -/
def planSlab (persist text xform vae : List RegionSpec) : SlabPlan :=
  let (pPlaced, pEnd) := bumpRegions 0 persist
  let base := alignUp256 pEnd
  let (tPlaced, tEnd) := bumpRegions base text
  let (xPlaced, xEnd) := bumpRegions base xform
  let (vPlaced, vEnd) := bumpRegions base vae
  let total := alignUp256 (Nat.max base (Nat.max tEnd (Nat.max xEnd vEnd)))
  { regions := pPlaced ++ tPlaced ++ xPlaced ++ vPlaced, totalBytes := total }

/-- Disjointness of two half-open byte intervals `[o1, o1 + s1)` and `[o2, o2 + s2)`. -/
def intervalsDisjoint (o1 s1 o2 s2 : Nat) : Prop :=
  o1 + s1 ≤ o2 ∨ o2 + s2 ≤ o1

/-- Helper lemma: every region emitted by `bumpRegions` lies in `[cursor, endCursor]`,
    is 256-aligned, has `endCursor >= cursor`, and `endCursor` is 256-aligned if `cursor` is. -/
theorem bumpRegions_bounds (cursor : Nat) (hcur : cursor % 256 = 0) (rs : List RegionSpec) :
    let res := bumpRegions cursor rs
    cursor ≤ res.2 ∧
    res.2 % 256 = 0 ∧
    (∀ r ∈ res.1, r.offset % 256 = 0 ∧ cursor ≤ r.offset ∧ r.offset + r.size ≤ res.2) ∧
    (∀ r ∈ res.1, ∃ s ∈ rs, r.phaseMask = s.phaseMask ∧ r.size = s.size) := by
  induction rs generalizing cursor with
  | nil =>
    simp [bumpRegions, hcur]
  | cons hd tl ih =>
    simp only [bumpRegions]
    have hoff_eq : alignUp256 cursor = cursor := by
      unfold alignUp256; omega
    have hnext_mod : (alignUp256 cursor + alignUp256 hd.size) % 256 = 0 := by
      have hm1 := alignUp256_mod cursor
      have hm2 := alignUp256_mod hd.size
      omega
    have hih := ih (alignUp256 cursor + alignUp256 hd.size) hnext_mod
    have hsz_le : hd.size ≤ alignUp256 hd.size := alignUp256_ge hd.size
    refine ⟨?_, hih.2.1, ?_, ?_⟩
    · omega
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hmem
      · refine ⟨alignUp256_mod cursor, ?_, ?_⟩
        · exact alignUp256_ge cursor
        · dsimp only
          have h1 := hih.1
          omega
      · have hb := hih.2.2.1 r hmem
        exact ⟨hb.1, by omega, hb.2.2⟩
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hmem
      · exact ⟨hd, List.mem_cons_self, rfl, rfl⟩
      · have ⟨s, hs, hpm, hsz⟩ := hih.2.2.2 r hmem
        exact ⟨s, List.mem_cons_of_mem hd hs, hpm, hsz⟩

/-- Pairwise disjointness of all distinct elements in a `bumpRegions` output list. -/
theorem bumpRegions_pairwise_disjoint (cursor : Nat) (hcur : cursor % 256 = 0) (rs : List RegionSpec) :
    (bumpRegions cursor rs).1.Pairwise
      (fun a b => intervalsDisjoint a.offset a.size b.offset b.size) := by
  induction rs generalizing cursor with
  | nil =>
    simp [bumpRegions]
  | cons hd tl ih =>
    simp only [bumpRegions, List.pairwise_cons]
    have hnext_mod : (alignUp256 cursor + alignUp256 hd.size) % 256 = 0 := by
      have hm1 := alignUp256_mod cursor
      have hm2 := alignUp256_mod hd.size
      omega
    refine ⟨?_, ih (alignUp256 cursor + alignUp256 hd.size) hnext_mod⟩
    intro b hb
    have hbounds := bumpRegions_bounds (alignUp256 cursor + alignUp256 hd.size) hnext_mod tl
    have hbm := hbounds.2.2.1 b hb
    have hsz_le : hd.size ≤ alignUp256 hd.size := alignUp256_ge hd.size
    exact Or.inl (by omega)

/-- Helper: if two lists are internally pairwise valid under `P`, and every cross-pair
    `(a, b)` satisfies `P a b`, then `l1 ++ l2` is pairwise valid under `P`. -/
private theorem pairwise_append_of {α : Type} {P : α → α → Prop} {l1 l2 : List α}
    (h1 : l1.Pairwise P) (h2 : l2.Pairwise P)
    (hcross : ∀ a ∈ l1, ∀ b ∈ l2, P a b) : (l1 ++ l2).Pairwise P := by
  rw [List.pairwise_append]
  exact ⟨h1, h2, hcross⟩

/-- Main Slab Theorem 1: Every region in `planSlab` is 256-byte aligned. -/
theorem planSlab_all_aligned (persist text xform vae : List RegionSpec) :
    ∀ r ∈ (planSlab persist text xform vae).regions, r.offset % 256 = 0 := by
  unfold planSlab
  dsimp only
  have hp := bumpRegions_bounds 0 (by decide) persist
  have hbase_mod : alignUp256 (bumpRegions 0 persist).2 % 256 = 0 := alignUp256_mod _
  have ht := bumpRegions_bounds _ hbase_mod text
  have hx := bumpRegions_bounds _ hbase_mod xform
  have hv := bumpRegions_bounds _ hbase_mod vae
  intro r hr
  simp only [List.mem_append] at hr
  rcases hr with ((h | h) | h) | h
  · exact (hp.2.2.1 r h).1
  · exact (ht.2.2.1 r h).1
  · exact (hx.2.2.1 r h).1
  · exact (hv.2.2.1 r h).1

/-- Main Slab Theorem 2: `totalBytes` is 256-byte aligned. -/
theorem planSlab_total_aligned (persist text xform vae : List RegionSpec) :
    (planSlab persist text xform vae).totalBytes % 256 = 0 := by
  unfold planSlab
  exact alignUp256_mod _

/-- Main Slab Theorem 3: Every region `[offset, offset + size)` fits strictly within `totalBytes`. -/
theorem planSlab_regions_within_total (persist text xform vae : List RegionSpec) :
    ∀ r ∈ (planSlab persist text xform vae).regions,
      r.offset + r.size ≤ (planSlab persist text xform vae).totalBytes := by
  unfold planSlab
  dsimp only
  have hp := bumpRegions_bounds 0 (by decide) persist
  have hbase_mod : alignUp256 (bumpRegions 0 persist).2 % 256 = 0 := alignUp256_mod _
  have hbase_ge : (bumpRegions 0 persist).2 ≤ alignUp256 (bumpRegions 0 persist).2 := alignUp256_ge _
  have ht := bumpRegions_bounds _ hbase_mod text
  have hx := bumpRegions_bounds _ hbase_mod xform
  have hv := bumpRegions_bounds _ hbase_mod vae
  have htot_ge : Nat.max (alignUp256 (bumpRegions 0 persist).2)
      (Nat.max (bumpRegions (alignUp256 (bumpRegions 0 persist).2) text).2
        (Nat.max (bumpRegions (alignUp256 (bumpRegions 0 persist).2) xform).2
          (bumpRegions (alignUp256 (bumpRegions 0 persist).2) vae).2)) ≤
      alignUp256 (Nat.max (alignUp256 (bumpRegions 0 persist).2)
        (Nat.max (bumpRegions (alignUp256 (bumpRegions 0 persist).2) text).2
          (Nat.max (bumpRegions (alignUp256 (bumpRegions 0 persist).2) xform).2
            (bumpRegions (alignUp256 (bumpRegions 0 persist).2) vae).2))) :=
    alignUp256_ge _
  intro r hr
  have hm1 : alignUp256 (bumpRegions 0 persist).2 ≤
      Nat.max (alignUp256 (bumpRegions 0 persist).2)
        (Nat.max (bumpRegions (alignUp256 (bumpRegions 0 persist).2) text).2
          (Nat.max (bumpRegions (alignUp256 (bumpRegions 0 persist).2) xform).2
            (bumpRegions (alignUp256 (bumpRegions 0 persist).2) vae).2)) := Nat.le_max_left _ _
  have hm2 : (bumpRegions (alignUp256 (bumpRegions 0 persist).2) text).2 ≤
      Nat.max (alignUp256 (bumpRegions 0 persist).2)
        (Nat.max (bumpRegions (alignUp256 (bumpRegions 0 persist).2) text).2
          (Nat.max (bumpRegions (alignUp256 (bumpRegions 0 persist).2) xform).2
            (bumpRegions (alignUp256 (bumpRegions 0 persist).2) vae).2)) :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hm3 : (bumpRegions (alignUp256 (bumpRegions 0 persist).2) xform).2 ≤
      Nat.max (alignUp256 (bumpRegions 0 persist).2)
        (Nat.max (bumpRegions (alignUp256 (bumpRegions 0 persist).2) text).2
          (Nat.max (bumpRegions (alignUp256 (bumpRegions 0 persist).2) xform).2
            (bumpRegions (alignUp256 (bumpRegions 0 persist).2) vae).2)) :=
    Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)
  have hm4 : (bumpRegions (alignUp256 (bumpRegions 0 persist).2) vae).2 ≤
      Nat.max (alignUp256 (bumpRegions 0 persist).2)
        (Nat.max (bumpRegions (alignUp256 (bumpRegions 0 persist).2) text).2
          (Nat.max (bumpRegions (alignUp256 (bumpRegions 0 persist).2) xform).2
            (bumpRegions (alignUp256 (bumpRegions 0 persist).2) vae).2)) :=
    Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)
  simp only [List.mem_append] at hr
  rcases hr with ((h | h) | h) | h
  · have hb := (hp.2.2.1 r h).2.2; omega
  · have hb := (ht.2.2.1 r h).2.2; omega
  · have hb := (hx.2.2.1 r h).2.2; omega
  · have hb := (hv.2.2.1 r h).2.2; omega

/-- Main Slab Theorem 4: Any two distinct regions whose phase masks overlap are
    strictly byte-disjoint whenever inputs carry their canonical phase masks
    (`persist`: `PHASE_ALL`, `text`: `PHASE_TEXT`, `xform`: `PHASE_XFORM`, `vae`: `PHASE_VAE`). -/
theorem planSlab_disjoint_overlapping_phases (persist text xform vae : List RegionSpec)
    (ht_mask : ∀ s ∈ text, s.phaseMask = PHASE_TEXT)
    (hx_mask : ∀ s ∈ xform, s.phaseMask = PHASE_XFORM)
    (hv_mask : ∀ s ∈ vae, s.phaseMask = PHASE_VAE) :
    (planSlab persist text xform vae).regions.Pairwise
      (fun a b => phasesOverlap a.phaseMask b.phaseMask = true →
                  intervalsDisjoint a.offset a.size b.offset b.size) := by
  unfold planSlab
  dsimp only
  have hp_b := bumpRegions_bounds 0 (by decide) persist
  have hbase_mod : alignUp256 (bumpRegions 0 persist).2 % 256 = 0 := alignUp256_mod _
  have hbase_ge : (bumpRegions 0 persist).2 <= alignUp256 (bumpRegions 0 persist).2 := alignUp256_ge _
  have ht_b := bumpRegions_bounds _ hbase_mod text
  have hx_b := bumpRegions_bounds _ hbase_mod xform
  have hv_b := bumpRegions_bounds _ hbase_mod vae
  have hpw : forall c l, c % 256 = 0 -> (bumpRegions c l).1.Pairwise
      (fun a b => phasesOverlap a.phaseMask b.phaseMask = true -> intervalsDisjoint a.offset a.size b.offset b.size) :=
    fun c l hc => (bumpRegions_pairwise_disjoint c hc l).imp
      (fun {a b} h (_ : phasesOverlap a.phaseMask b.phaseMask = true) => h)
  have hcr : forall l1 l2 m1 m2, (forall s, List.Mem s l1 -> s.phaseMask = m1) ->
      (forall s, List.Mem s l2 -> s.phaseMask = m2) -> phasesOverlap m1 m2 = false ->
      forall a, List.Mem a (bumpRegions (alignUp256 (bumpRegions 0 persist).2) l1).1 ->
      forall b, List.Mem b (bumpRegions (alignUp256 (bumpRegions 0 persist).2) l2).1 ->
      phasesOverlap a.phaseMask b.phaseMask = true -> intervalsDisjoint a.offset a.size b.offset b.size := by
    intro l1 l2 m1 m2 h1 h2 h12 a ha b hb hov
    have .intro sa (.intro hsa (.intro hma _)) := (bumpRegions_bounds _ hbase_mod l1).2.2.2 a ha
    have .intro sb (.intro hsb (.intro hmb _)) := (bumpRegions_bounds _ hbase_mod l2).2.2.2 b hb
    rw [hma, h1 sa hsa, hmb, h2 sb hsb, h12] at hov; cases hov
  have hpt := pairwise_append_of (hpw 0 persist (by decide)) (hpw _ text hbase_mod) (by
    intro a ha b hb _
    have h1 := (hp_b.2.2.1 a ha).2.2
    have h2 := (ht_b.2.2.1 b hb).2.1
    exact Or.inl (by omega))
  have hptx := pairwise_append_of hpt (hpw _ xform hbase_mod) (by
    intro a ha b hb hov
    rcases List.mem_append.mp ha with ha_p | ha_t
    . have h1 := (hp_b.2.2.1 a ha_p).2.2
      have h2 := (hx_b.2.2.1 b hb).2.1
      exact Or.inl (by omega)
    . exact hcr text xform _ _ ht_mask hx_mask (by decide) a ha_t b hb hov)
  exact pairwise_append_of hptx (hpw _ vae hbase_mod) (by
    intro a ha b hb hov
    simp only [List.mem_append] at ha
    rcases ha with (ha_p | ha_t) | ha_x
    . have h1 := (hp_b.2.2.1 a ha_p).2.2
      have h2 := (hv_b.2.2.1 b hb).2.1
      exact Or.inl (by omega)
    . exact hcr text vae _ _ ht_mask hv_mask (by decide) a ha_t b hb hov
    . exact hcr xform vae _ _ hx_mask hv_mask (by decide) a ha_x b hb hov)

/-- Canonical VAE im2col / mid-block QKV scratch byte size: `max(48 MiB, S_vae * 1536 * 2)`. -/
def vaeIm2colBytes (S_vae : Nat) : Nat :=
  Nat.max (48 * 1024 * 1024) (S_vae * 1536 * 2)

/-- Helper: every input `RegionSpec` in `specs` produces a placed region in `bumpRegions` with exact size. -/
private theorem bumpRegions_mem_of_spec (cursor : Nat) (specs : List RegionSpec) (s : RegionSpec)
    (hs : s ∈ specs) :
    ∃ r ∈ (bumpRegions cursor specs).1, r.regionId = s.regionId ∧ r.phaseMask = s.phaseMask ∧ r.size = s.size := by
  induction specs generalizing cursor with
  | nil => cases hs
  | cons hd tl ih =>
    unfold bumpRegions
    simp only [List.mem_cons] at hs
    rcases hs with rfl | htl
    · refine ⟨{ regionId := s.regionId, phaseMask := s.phaseMask, offset := alignUp256 cursor, size := s.size }, ?_, rfl, rfl, rfl⟩
      simp
    · obtain ⟨r, hr, hid, hph, hsz⟩ := ih (alignUp256 cursor + alignUp256 hd.size) htl
      exact ⟨r, List.mem_cons_of_mem _ hr, hid, hph, hsz⟩

/-- Main Slab Theorem 5 (Concrete Launch Extent, derived directly from `planSlab`):
    Whenever the VAE spec list contains region 39 (`AD_REG_VAE_IM2COL`) with canonical size
    `vaeIm2colBytes S_vae`, `planSlab` places a region `r` for region 39 whose allocated byte size
    strictly accommodates the full VAE mid-block QKV extent `S_vae * 1536 * 2` for EVERY resolution
    (including `1024x1536` and `2048x2048`), within `totalBytes` and `U64_LIMIT`. -/
theorem planSlab_vae_qkv_extent_fits (persist text xform vae : List RegionSpec)
    (S_vae : Nat)
    (hspec : { regionId := 39, phaseMask := PHASE_VAE, size := vaeIm2colBytes S_vae } ∈ vae)
    (hbudget : (planSlab persist text xform vae).totalBytes < U64_LIMIT) :
    ∃ r ∈ (planSlab persist text xform vae).regions,
      r.regionId = 39 ∧
      S_vae * 1536 * 2 ≤ r.size ∧
      r.offset + S_vae * 1536 * 2 ≤ (planSlab persist text xform vae).totalBytes ∧
      r.offset + S_vae * 1536 * 2 < U64_LIMIT := by
  obtain ⟨r, hr_vae, hid, _, hsz⟩ :=
    bumpRegions_mem_of_spec (alignUp256 (bumpRegions 0 persist).2) vae
      { regionId := 39, phaseMask := PHASE_VAE, size := vaeIm2colBytes S_vae } hspec
  have hr : r ∈ (planSlab persist text xform vae).regions := by
    unfold planSlab
    simp only [List.mem_append]
    exact Or.inr hr_vae
  have hfit := planSlab_regions_within_total persist text xform vae r hr
  have hle : S_vae * 1536 * 2 ≤ r.size := by
    rw [hsz]; unfold vaeIm2colBytes; exact Nat.le_max_right _ _
  exact ⟨r, hr, hid, hle, by omega, by omega⟩

/-- Main Slab Theorem 6: Every kernel byte extent `extent <= r.size` accessed inside
    a planned region stays strictly within both `totalBytes` and 64-bit `U64_LIMIT`. -/
theorem planSlab_kernel_extent_fits (persist text xform vae : List RegionSpec)
    (hbudget : (planSlab persist text xform vae).totalBytes < U64_LIMIT)
    (r : PlacedRegion) (hr : r ∈ (planSlab persist text xform vae).regions)
    (extent : Nat) (hext : extent ≤ r.size) :
    r.offset + extent ≤ (planSlab persist text xform vae).totalBytes ∧
    r.offset + extent < U64_LIMIT := by
  have hfit := planSlab_regions_within_total persist text xform vae r hr
  omega

end AlienDiffusion.Proofs

#print axioms AlienDiffusion.Proofs.flowDen_pos
#print axioms AlienDiffusion.Proofs.flow_sigma_strict_mono_rat
#print axioms AlienDiffusion.Proofs.flow_sigma_quant_mono
#print axioms AlienDiffusion.Proofs.ddim_leading_bounds
#print axioms AlienDiffusion.Proofs.dpm2m_linspace_bounds
#print axioms AlienDiffusion.Proofs.flux_pack_unpack_inv
#print axioms AlienDiffusion.Proofs.flux_unpack_pack_inv
#print axioms AlienDiffusion.Proofs.dit_patch_unpatch_inv
#print axioms AlienDiffusion.Proofs.dit_unpatch_patch_inv
#print axioms AlienDiffusion.Proofs.flux_rope_axes_valid
#print axioms AlienDiffusion.Proofs.cfg_index_in_bounds_and_disjoint
#print axioms AlienDiffusion.Proofs.alignUp256_mod
#print axioms AlienDiffusion.Proofs.planSlab_vae_qkv_extent_fits
#print axioms AlienDiffusion.Proofs.alignUp256_ge
#print axioms AlienDiffusion.Proofs.alignUp256_lt
#print axioms AlienDiffusion.Proofs.alignUp256_mono
#print axioms AlienDiffusion.Proofs.bumpRegions_bounds
#print axioms AlienDiffusion.Proofs.bumpRegions_pairwise_disjoint
#print axioms AlienDiffusion.Proofs.planSlab_all_aligned
#print axioms AlienDiffusion.Proofs.planSlab_total_aligned
#print axioms AlienDiffusion.Proofs.planSlab_regions_within_total
#print axioms AlienDiffusion.Proofs.planSlab_disjoint_overlapping_phases
#print axioms AlienDiffusion.Proofs.planSlab_kernel_extent_fits
