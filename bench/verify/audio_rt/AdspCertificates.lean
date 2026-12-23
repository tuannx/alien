-- GENERATED FILE, do not edit. audio_rt.cert (lib/audio_rt/cert.aln) renders it from
-- bench/verify/audio_rt/AdspModel.lean.in and the checked-in kernels; regenerate it with
-- bench/verify/audio_rt/gen_certs.aln --write.

/-
  Shared Lean 4 model of the audio_rt scheduler template, index grammar, cost rules, ring protocol, and drain
  (docs/ALIEN-AUDIO-DSP-DESIGN.md sections 5.4, 5.5, 6.2, 6.3, and 6.4). This is the hand-written source of
  bench/verify/audio_rt/AdspCertificates.lean: `audio_rt.cert` copies it verbatim, appends the theorems of every
  checked-in kernel, and adds a `#print axioms` line for every theorem. Init-only: no import.

  Limits, as section 6.4 states them: these theorems cover the shared templates over abstract steps. That a
  concrete kernel instantiates the templates with its own steps, that its packed execution equals frame-by-frame
  execution, and that its emitted code matches the IR are checker facts and audits, not theorems here. The
  segment-count theorem bounds the segments of a call's cut list, and `segLen_end` shows that every segment of
  the dynamic template ends at a cut of those kinds; that a whole call has at most that many segments is not yet
  proved here, so the segment-loop bound (`cost_segments_le`) is over the cut list's segment program, while the
  block and control step counts and the crossfade warm-ups are counted over actual runs (`completions_count`,
  `cost_blocks_run`, `starts_count`, `cost_starts_run`). The grammar enters only as a predicate the classifier
  must be sound for (and the deltas as `DeltaSound`), unit validation as an abstract check (`applyUnit`), and the
  ring model interleaves whole protocol steps over sequentially consistent memory (no weak-memory model).
-/

namespace AdspCertificates

/-! ## Index grammar (design section 6.2)

Indexes have two domains. Exact-domain nodes are sums of constants, variables (loop counters, segment
starts, remainder bases) and constant multiples; the checker proves every exact node lies in the signed
32-bit range, so wrapping machine evaluation equals mathematical evaluation. Modular nodes (`mask`,
`clampS`) take an inner expression that may wrap freely and produce a bounded result. -/

/-- The signed 32-bit range. -/
def InR (x : Int) : Prop := -2 ^ 31 ≤ x ∧ x < 2 ^ 31

/-- Index expressions of the ADSP IR. -/
inductive IExpr where
  | const (c : Int)
  | var (i : Nat)
  | add (a b : IExpr)
  | mulc (c : Int) (a : IExpr)
  | mask (k : Nat) (a : IExpr)
  | clampS (lo hi : Int) (a : IExpr)

/-- Signed clamp of an integer to `[lo, hi]`. -/
def clampInt (lo hi x : Int) : Int := if x < lo then lo else if hi < x then hi else x

/-- The low-bit mask `2^k - 1` as a 32-bit word. -/
def maskWord (k : Nat) : BitVec 32 := BitVec.ofNat 32 (2 ^ k - 1)

/-- Wrapping 32-bit machine evaluation, as emitted code computes it. -/
def wordEval (env : Nat → Int) : IExpr → BitVec 32
  | .const c => BitVec.ofInt 32 c
  | .var i => BitVec.ofInt 32 (env i)
  | .add a b => wordEval env a + wordEval env b
  | .mulc c a => BitVec.ofInt 32 c * wordEval env a
  | .mask k a => wordEval env a &&& maskWord k
  | .clampS lo hi a => BitVec.ofInt 32 (clampInt lo hi (wordEval env a).toInt)

/-- Mathematical evaluation of the exact domain; a modular node's value is its bounded result. -/
def exactEval (env : Nat → Int) : IExpr → Int
  | .const c => c
  | .var i => env i
  | .add a b => exactEval env a + exactEval env b
  | .mulc c a => c * exactEval env a
  | .mask k a => (wordEval env a &&& maskWord k).toInt
  | .clampS lo hi a => clampInt lo hi (wordEval env a).toInt

/-- Every node is well formed, modular operands included: mask widths at most 30, and clamp bounds in the signed
32-bit range with `lo ≤ hi`. -/
def GrammarOk : IExpr → Prop
  | .const _ => True
  | .var _ => True
  | .add a b => GrammarOk a ∧ GrammarOk b
  | .mulc _ a => GrammarOk a
  | .mask k a => k ≤ 30 ∧ GrammarOk a
  | .clampS lo hi a => InR lo ∧ InR hi ∧ lo ≤ hi ∧ GrammarOk a

/-- The checker's obligation: every exact node lies in the signed 32-bit range, and every modular node is well
formed (its operand may wrap freely). -/
def AllInRange (env : Nat → Int) : IExpr → Prop
  | .const c => InR c
  | .var i => InR (env i)
  | .add a b => AllInRange env a ∧ AllInRange env b ∧ InR (exactEval env a + exactEval env b)
  | .mulc c a => InR c ∧ AllInRange env a ∧ InR (c * exactEval env a)
  | .mask k a => k ≤ 30 ∧ GrammarOk a
  | .clampS lo hi a => InR lo ∧ InR hi ∧ lo ≤ hi ∧ GrammarOk a

/-- A value in the signed 32-bit range is unchanged by balanced reduction modulo `2^32`. -/
theorem bmod_of_inR (x : Int) (h : InR x) : x.bmod (2 ^ 32) = x := by
  unfold InR at h
  simp only [Int.bmod]
  omega

/-- `toInt` of a word built from an in-range integer is that integer. -/
theorem toInt_ofInt_of_inR (x : Int) (h : InR x) : (BitVec.ofInt 32 x).toInt = x := by
  rw [BitVec.toInt_ofInt]
  exact bmod_of_inR x h

/-- Masking keeps the low `k` bits: as a natural number it is the value modulo `2^k`. -/
theorem mask_toNat (k : Nat) (hk : k ≤ 30) (e : BitVec 32) :
    (e &&& maskWord k).toNat = e.toNat % 2 ^ k := by
  have hp : 2 ^ k <= 2 ^ 30 := Nat.pow_le_pow_right (by decide) hk; have hlt : 2 ^ k - 1 < 2 ^ 32 := by omega
  rw [BitVec.toNat_and, maskWord, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
    Nat.and_two_pow_sub_one_eq_mod]

/-- `mask_range`: `mask k e` lies in `[0, 2^k - 1]` for every 32-bit `e` (design section 6.2). -/
theorem mask_range (k : Nat) (hk : k ≤ 30) (e : BitVec 32) :
    0 ≤ (e &&& maskWord k).toInt ∧ (e &&& maskWord k).toInt ≤ 2 ^ k - 1 := by
  have hp : 2 ^ k <= 2 ^ 30 := Nat.pow_le_pow_right (by decide) hk; have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hm : (e &&& maskWord k).toNat < 2 ^ k := by rw [mask_toNat k hk e]; exact Nat.mod_lt _ hpos
  have hti : (e &&& maskWord k).toInt = ((e &&& maskWord k).toNat : Int) := by apply BitVec.toInt_eq_toNat_of_lt; omega
  rw [hti]; constructor; . omega
  · have : ((e &&& maskWord k).toNat : Int) < ((2 ^ k : Nat) : Int) := by exact_mod_cast hm
    have h2 : ((2 ^ k : Nat) : Int) = (2 : Int) ^ k := by norm_cast
    omega

/-- `clamp_range`: `clamp_s lo hi e` lies in `[lo, hi]` whenever `lo ≤ hi`. -/
theorem clamp_range (lo hi x : Int) (h : lo ≤ hi) : lo ≤ clampInt lo hi x ∧ clampInt lo hi x ≤ hi := by
  unfold clampInt; split <;> (try split) <;> omega

/-- `exact_eval_eq_word_eval`: when every exact node lies in the signed 32-bit range, wrapping machine
evaluation equals mathematical evaluation (design section 6.2). -/
theorem exact_eval_eq_word_eval (env : Nat → Int) :
    ∀ e : IExpr, AllInRange env e → (wordEval env e).toInt = exactEval env e := by
  intro e; induction e with
  | const c => intro h; exact toInt_ofInt_of_inR c h
  | var i => intro h; exact toInt_ofInt_of_inR (env i) h
  | add a b iha ihb =>
    intro h
    obtain ⟨ha, hb, hs⟩ := h
    simp only [wordEval, exactEval]; rw [BitVec.toInt_add, iha ha, ihb hb]; exact bmod_of_inR _ hs
  | mulc c a iha =>
    intro h
    obtain ⟨hc, ha, hs⟩ := h
    simp only [wordEval, exactEval]; rw [BitVec.toInt_mul, iha ha, toInt_ofInt_of_inR c hc]; exact bmod_of_inR _ hs
  | mask k a _ => intro _; rfl
  | clampS lo hi a _ =>
    intro h
    obtain ⟨hlo, hhi, hle, _⟩ := h
    simp only [wordEval, exactEval]; apply toInt_ofInt_of_inR; have hc := clamp_range lo hi (wordEval env a).toInt hle
    unfold InR at hlo hhi |-; omega

/-- `modular_range`: a well-formed modular node lies in its declared range in every environment: `mask k e` in
`[0, 2^k - 1]` and `clamp_s lo hi e` in `[lo, hi]`, however its operand wraps. -/
theorem modular_range (env : Nat → Int) (k : Nat) (lo hi : Int) (a : IExpr) :
    (k ≤ 30 → 0 ≤ exactEval env (.mask k a) ∧ exactEval env (.mask k a) ≤ 2 ^ k - 1) ∧
    (lo ≤ hi → lo ≤ exactEval env (.clampS lo hi a) ∧ exactEval env (.clampS lo hi a) ≤ hi) := by
  refine .intro (fun hk => ?_) (fun hle => ?_); . exact mask_range k hk (wordEval env a)
  . exact clamp_range lo hi (wordEval env a).toInt hle

/-! ## Program cost model (design section 6.3)

Step and template code is straight-line operations, `if`, counted loops, and loops bounded by a constant that
may exit early. Each executed operation costs 1 (`prim`), and code that executes no operation, such as an empty
arm or loop body, costs 0 (`skip`); a counted loop costs, per iteration, its body plus 1 for the test and step,
plus 1 to exit; a bounded loop is charged at its maximum iteration count; an `if` costs 1 plus the arm taken. -/

/-- Program shapes of the step dialect and the template. -/
inductive Prog where
  | skip
  | prim
  | chain (a b : Prog)
  | branch (t e : Prog)
  | counted (n : Nat) (body : Prog)
  | upTo (m : Nat) (body : Prog)

/-- The checker's static cost bound. -/
def staticBound : Prog → Nat
  | .skip => 0
  | .prim => 1
  | .chain a b => staticBound a + staticBound b
  | .branch t e => 1 + max (staticBound t) (staticBound e)
  | .counted n b => n * (staticBound b + 1) + 1
  | .upTo m b => m * (staticBound b + 1) + 1

/-- `Runs p c`: some execution of `p` (any arm choices, any early exits) costs `c`. -/
inductive Runs : Prog → Nat → Prop where
  | skip : Runs .skip 0
  | prim : Runs .prim 1
  | chain {a b ca cb} : Runs a ca → Runs b cb → Runs (.chain a b) (ca + cb)
  | branchT {t e c} : Runs t c → Runs (.branch t e) (1 + c)
  | branchE {t e c} : Runs e c → Runs (.branch t e) (1 + c)
  | counted {n body} (cs : List Nat) : cs.length = n → (∀ c ∈ cs, Runs body c) →
      Runs (.counted n body) (cs.sum + n + 1)
  | upTo {m body} (cs : List Nat) : cs.length ≤ m → (∀ c ∈ cs, Runs body c) →
      Runs (.upTo m body) (cs.sum + cs.length + 1)

/-- A list of per-iteration costs, each within `b`, sums to at most `length * b`. -/
theorem sum_le_length_mul (cs : List Nat) (b : Nat) (h : ∀ c ∈ cs, c ≤ b) : cs.sum ≤ cs.length * b := by
  induction cs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (List.mem_cons_self)
    have hxs := ih (fun c hc => h c (List.mem_cons_of_mem x hc))
    simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

/-- `cost_le_bound`: every execution of a program, whatever arms it takes and however early its bounded loops
exit, costs at most the checker's static bound. -/
theorem cost_le_bound : ∀ {p c}, Runs p c → c ≤ staticBound p := by
  intro p c h; induction h with
  | skip => simp [staticBound]
  | prim => simp [staticBound]
  | chain _ _ iha ihb => simp only [staticBound]; omega
  | branchT _ ih => simp only [staticBound]; omega
  | branchE _ ih => simp only [staticBound]; omega
  | @counted n body cs hlen _ ih =>
    simp only [staticBound]; have := sum_le_length_mul cs (staticBound body) ih; rw [hlen] at this
    have : n * (staticBound body + 1) = n * staticBound body + n := by rw [Nat.mul_succ]
    omega
  | @upTo m body cs hlen _ ih =>
    simp only [staticBound]; have h1 := sum_le_length_mul cs (staticBound body) ih
    have h2 : cs.length * staticBound body <= m * staticBound body := Nat.mul_le_mul_right _ hlen
    have : m * (staticBound body + 1) = m * staticBound body + m := by rw [Nat.mul_succ]
    omega

/-! ## Segments and blocks (design sections 5.4 and 6.3)

The scheduler template splits a call of `F` frames into segments at every boundary: admitted event frames,
block completions, control ticks, and crossfade ends. A boundary source contributes its cut positions; the
template's next segment end is the smallest cut after the current position, or `F`. -/

/-- The cuts strictly inside `(p, F)`. -/
def cutsAfter (cuts : List Nat) (F p : Nat) : List Nat := cuts.filter (fun c => decide (p < c ∧ c < F))

/-- The template's next segment end after `p`: the smallest cut in `(p, F)`, or `F` when there is none. -/
def nextEnd (cuts : List Nat) (F p : Nat) : Nat := (cutsAfter cuts F p).foldl min F

/-- A left fold of `min` stays at most its seed and at most every element. -/
theorem foldl_min_le (l : List Nat) (a : Nat) : l.foldl min a ≤ a ∧ ∀ x ∈ l, l.foldl min a ≤ x := by
  induction l generalizing a with
  | nil => simp
  | cons y ys ih =>
    simp only [List.foldl_cons, List.mem_cons]
    obtain ⟨h1, h2⟩ := ih (min a y)
    refine .intro (Nat.le_trans h1 (Nat.min_le_left a y)) ?_; intro x hx; rcases hx with hx | hx
    (. subst hx; exact Nat.le_trans h1 (Nat.min_le_right a x)); . exact h2 x hx

/-- A left fold of `min` returns its seed or one of the elements. -/
theorem foldl_min_mem (l : List Nat) (a : Nat) : l.foldl min a = a ∨ l.foldl min a ∈ l := by
  induction l generalizing a with
  | nil => simp
  | cons y ys ih =>
    simp only [List.foldl_cons, List.mem_cons]; rcases ih (min a y) with h | h
    · rw [h]
      rcases Nat.le_total a y with hle | hle; . left; exact Nat.min_eq_left hle
      . right; left; exact Nat.min_eq_right hle
    . right; right; exact h

/-- The next segment end lies in `(p, F]`. -/
theorem nextEnd_bounds (cuts : List Nat) (F p : Nat) (h : p < F) :
    p < nextEnd cuts F p ∧ nextEnd cuts F p ≤ F := by
  unfold nextEnd
  obtain ⟨hle, _⟩ := foldl_min_le (cutsAfter cuts F p) F
  refine .intro ?_ hle; rcases foldl_min_mem (cutsAfter cuts F p) F with hm | hm; . rw [hm]; exact h
  · unfold cutsAfter at hm
    rw [List.mem_filter] at hm; have := hm.2; simp only [decide_eq_true_eq] at this; exact this.1

/-- A next segment end before `F` is one of the cuts. -/
theorem nextEnd_mem (cuts : List Nat) (F p : Nat) (h : nextEnd cuts F p < F) :
    nextEnd cuts F p ∈ cutsAfter cuts F p := by
  unfold nextEnd at *; rcases foldl_min_mem (cutsAfter cuts F p) F with hm | hm
  (. rw [hm] at h; exact absurd h (Nat.lt_irrefl F)); . exact hm

/-- No cut lies strictly between `p` and the next segment end. -/
theorem nextEnd_min (cuts : List Nat) (F p : Nat) (c : Nat) (hc : c ∈ cuts) (h1 : p < c) (h2 : c < F) :
    nextEnd cuts F p ≤ c := by
  unfold nextEnd; apply (foldl_min_le (cutsAfter cuts F p) F).2; unfold cutsAfter; rw [List.mem_filter]
  exact .intro hc (by simp only [decide_eq_true_eq]; exact .intro h1 h2)

/-- The segments of `[p, F)` as `(start, length)` pairs, computed the way the template computes them, with
`fuel` iterations available. -/
def segsAux (cuts : List Nat) (F : Nat) : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n + 1, p => if p < F then (p, nextEnd cuts F p - p) :: segsAux cuts F n (nextEnd cuts F p) else []

/-- The segments of a call of `F` frames (each segment advances at least one frame, so `F` iterations
suffice). -/
def segments (cuts : List Nat) (F : Nat) : List (Nat × Nat) := segsAux cuts F F 0

/-- Segments cover `[p, F)` exactly: in order, contiguous, each nonempty. -/
def Covers : Nat → Nat → List (Nat × Nat) → Prop
  | p, F, [] => p = F
  | p, F, (s, l) :: rest => s = p ∧ 0 < l ∧ Covers (p + l) F rest

/-- With enough fuel, segments from `p ≤ F` cover `[p, F)`. -/
theorem segsAux_covers (cuts : List Nat) (F : Nat) :
    ∀ n p, p ≤ F → F - p ≤ n → Covers p F (segsAux cuts F n p) := by
  intro n; induction n with
  | zero => intro p hp hn; simp only [segsAux, Covers]; omega
  | succ n ih =>
    intro p hp hn; simp only [segsAux]; split
    · rename_i hlt
      obtain ⟨h1, h2⟩ := nextEnd_bounds cuts F p hlt
      simp only [Covers, true_and]; refine .intro (by omega) ?_
      have heq : p + (nextEnd cuts F p - p) = nextEnd cuts F p := by omega
      rw [heq]; exact ih (nextEnd cuts F p) h2 (by omega)
    . simp only [Covers]; omega

/-- Filtering by a weaker predicate keeps at least as many elements. -/
theorem filter_length_mono (l : List Nat) (q r : Nat → Bool) (hqr : ∀ x, q x = true → r x = true) :
    (l.filter q).length ≤ (l.filter r).length := by
  induction l with
  | nil => simp
  | cons a as ih =>
    by_cases hq : q a = true; . have hr := hqr a hq; simp [hq, hr] <;> omega
    · by_cases hr : r a = true
      (. simp [hq, hr] <;> omega); . simp [hq, hr] <;> omega

/-- Strictly fewer cuts remain after a cut that was still ahead. -/
theorem filter_length_lt (l : List Nat) (q r : Nat → Bool) (hqr : ∀ x, q x = true → r x = true)
    (x : Nat) (hx : x ∈ l) (hrx : r x = true) (hqx : q x = false) :
    (l.filter q).length < (l.filter r).length := by
  induction l with
  | nil => simp at hx
  | cons a as ih =>
    have hmono := filter_length_mono as q r hqr; rcases List.mem_cons.mp hx with hxa | hxa
    . subst hxa; simp [hqx, hrx] <;> omega
    · have := ih hxa
      by_cases hq : q a = true; . have hr := hqr a hq; simp [hq, hr] <;> omega
      · by_cases hr : r a = true
        (. simp [hq, hr] <;> omega); . simp [hq, hr] <;> omega

/-- Each segment that ends before `F` consumes at least one remaining cut. -/
theorem cutsAfter_shrink (cuts : List Nat) (F p : Nat) (hlt : p < F) (hend : nextEnd cuts F p < F) :
    (cutsAfter cuts F (nextEnd cuts F p)).length < (cutsAfter cuts F p).length := by
  have hmem := nextEnd_mem cuts F p hend; unfold cutsAfter at *; rw [List.mem_filter] at hmem
  obtain ⟨hin, hdec⟩ := hmem
  have hb := nextEnd_bounds cuts F p hlt; apply filter_length_lt cuts _ _ _ (nextEnd cuts F p) hin hdec
  . simp only [decide_eq_false_iff_not, Nat.lt_irrefl, false_and, not_false_eq_true]
  . intro x hx; simp only [decide_eq_true_eq] at hx |-; omega

/-- With enough fuel, the number of segments from `p` is at most one more than the cuts still ahead. -/
theorem segsAux_length (cuts : List Nat) (F : Nat) :
    ∀ n p, (segsAux cuts F n p).length ≤ 1 + (cutsAfter cuts F p).length := by
  intro n; induction n with
  | zero => intro p; simp [segsAux]
  | succ n ih =>
    intro p; simp only [segsAux]; split
    · rename_i hlt
      simp only [List.length_cons]; by_cases hend : nextEnd cuts F p < F
      . have h1 := ih (nextEnd cuts F p); have h2 := cutsAfter_shrink cuts F p hlt hend; omega
      · have hge : F ≤ nextEnd cuts F p := Nat.le_of_not_lt hend
        have hnil : segsAux cuts F n (nextEnd cuts F p) = [] := by
          cases n with
          | zero => rfl
          | succ m =>
            simp only [segsAux]; split; (. omega); . rfl
        rw [hnil]
        simp
    · simp

/-- Every segment start after `0` is a cut. -/
theorem segsAux_starts (cuts : List Nat) (F : Nat) :
    ∀ n p, (p = 0 ∨ p ∈ cuts) → ∀ sl ∈ segsAux cuts F n p, sl.1 = 0 ∨ sl.1 ∈ cuts := by
  intro n
  induction n with
  | zero => intro p _ sl hsl; simp [segsAux] at hsl
  | succ n ih =>
    intro p hp sl hsl
    simp only [segsAux] at hsl
    split at hsl
    · rename_i hlt
      simp only [List.mem_cons] at hsl
      rcases hsl with hsl | hsl
      · subst hsl; exact hp
      · apply ih (nextEnd cuts F p) _ sl hsl
        by_cases hend : nextEnd cuts F p < F
        · have hm := nextEnd_mem cuts F p hend
          unfold cutsAfter at hm
          rw [List.mem_filter] at hm
          exact Or.inr hm.1
        · -- the next end is F: no further segment exists, so any start claim is vacuous
          right
          have hge : F ≤ nextEnd cuts F p := Nat.le_of_not_lt hend
          cases n with
          | zero => simp [segsAux] at hsl
          | succ m =>
            simp only [segsAux] at hsl
            split at hsl
            · omega
            · simp at hsl
    · simp at hsl

/-- Every cut inside `(p, F)` starts a segment. -/
theorem segsAux_cut_starts (cuts : List Nat) (F : Nat) :
    ∀ n p, p ≤ F → F - p ≤ n → ∀ c ∈ cuts, p < c → c < F → ∃ l, (c, l) ∈ segsAux cuts F n p := by
  intro n; induction n with
  | zero => intro p hp hn c _ h1 h2; omega
  | succ n ih =>
    intro p hp hn c hc h1 h2; have hlt : p < F := by omega
    obtain ⟨hb1, hb2⟩ := nextEnd_bounds cuts F p hlt
    have hmin := nextEnd_min cuts F p c hc h1 h2; simp only [segsAux, hlt, ite_true, List.mem_cons]
    rcases Nat.lt_or_eq_of_le hmin with hl | he
    · obtain ⟨l, hl'⟩ := ih (nextEnd cuts F p) hb2 (by omega) c hc hl h2
      exact .intro l (Or.inr hl')
    · cases n with
      | zero => omega
      | succ m => refine .intro (nextEnd cuts F c - c) (Or.inr ?_); rw [he]; simp [segsAux, h2]

/-- `segments_partition`: the template's segments cover `[0, F)` exactly, in order and contiguously, each
segment nonempty; they start only at `0` or at a boundary, every boundary inside `(0, F)` starts a segment, and
there are at most one more segments than boundaries (design sections 5.4 and 6.3). -/
theorem segments_partition (cuts : List Nat) (F : Nat) :
    Covers 0 F (segments cuts F) ∧
    (∀ sl ∈ segments cuts F, sl.1 = 0 ∨ sl.1 ∈ cuts) ∧
    (∀ c ∈ cuts, 0 < c → c < F → ∃ l, (c, l) ∈ segments cuts F) ∧
    (segments cuts F).length ≤ 1 + cuts.length := by
  refine .intro (segsAux_covers cuts F F 0 (Nat.zero_le F) (by omega)) (.intro ?_ (.intro ?_ ?_))
  . exact segsAux_starts cuts F F 0 (Or.inl rfl)
  . intro c hc h1 h2; exact segsAux_cut_starts cuts F F 0 (Nat.zero_le F) (by omega) c hc h1 h2
  · have h := segsAux_length cuts F F 0
    have h2 : (cutsAfter cuts F 0).length <= cuts.length := List.length_filter_le _ _; unfold segments; omega

/-! ### Periodic boundary sources

Block nodes, control-rate nodes and crossfades complete periodically: a source of period `B` that has already
counted `f` frames (`0 ≤ f < B`) completes after the frame positions `p` with `(f + p) % B = 0`. -/

/-- The completion positions in `(0, F]` of a periodic source of period `B` that has counted `f` frames. -/
def periodicCuts (B f F : Nat) : List Nat :=
  (List.range (F + 1)).filter (fun p => decide (0 < p ∧ (f + p) % B = 0))

/-- Membership in the periodic cuts. -/
theorem periodicCuts_mem (B f F p : Nat) :
    p ∈ periodicCuts B f F ↔ 0 < p ∧ p ≤ F ∧ (f + p) % B = 0 := by
  unfold periodicCuts; rw [List.mem_filter, List.mem_range]; simp only [decide_eq_true_eq]; omega

/-- The number of completions of a periodic source in a call of `F` frames is `(f + F) / B`. -/
theorem periodicCuts_length (B f : Nat) (hf : f < B) :
    ∀ F, (periodicCuts B f F).length = (f + F) / B := by
  intro F; induction F with
  | zero => unfold periodicCuts; simp only [Nat.add_zero, Nat.zero_add, List.range_one]; rw [Nat.div_eq_of_lt hf]; simp
  | succ n ih =>
    unfold periodicCuts at *
    rw [List.range_succ, List.filter_append, List.length_append, ih, <- Nat.add_assoc, Nat.succ_div]
    by_cases hd : (f + (n + 1)) % B = 0
    · have hdv : B ∣ f + n + 1 := by
        rw [Nat.dvd_iff_mod_eq_zero]; rw [Nat.add_assoc]; exact hd
      simp [hd, hdv]
    · have hdv : ¬ B ∣ f + n + 1 := by
        rw [Nat.dvd_iff_mod_eq_zero]; rw [Nat.add_assoc]; exact hd
      simp [hd, hdv]

/-- `blocks_partition`: a block node of size `B` with fill `f < B` completes exactly at the positions `p` in
`(0, F]` with `(f + p) % B = 0`, in increasing order, and at most `(F + B - 1) / B + 1` times per call, so each
block step sees exactly `B` frames that the scheduler filled (design sections 5.4 and 6.3). -/
theorem blocks_partition (B f F : Nat) (hB : 0 < B) (hf : f < B) :
    (∀ p, p ∈ periodicCuts B f F ↔ 0 < p ∧ p ≤ F ∧ (f + p) % B = 0) ∧
    (periodicCuts B f F).Pairwise (· < ·) ∧
    (periodicCuts B f F).length = (f + F) / B ∧
    (periodicCuts B f F).length ≤ (F + B - 1) / B + 1 := by
  refine .intro (periodicCuts_mem B f F) (.intro ?_ (.intro (periodicCuts_length B f hf F) ?_))
  . exact List.Pairwise.filter _ List.pairwise_lt_range
  . rw [periodicCuts_length B f hf F]; have : (f + F) / B <= (F + B - 1) / B := Nat.div_le_div_right (by omega); omega

/-! ### Spaced boundary sources: crossfade ends

A crossfade starts at an accepted bank group's frame, or at the end of the previous fade when a bank is pending,
and lasts `L` frames, so consecutive fade ends of one filter are at least `L` frames apart; an in-flight fade at
call entry can end at any frame. -/

/-- Cuts in increasing order, the first at least `lo`, consecutive ones at least `L` apart. -/
def Spaced (L : Nat) : Nat → List Nat → Prop
  | _, [] => True
  | lo, c :: cs => lo ≤ c ∧ Spaced L (c + L) cs

/-- Spaced cuts up to `F` number at most `(F + L - lo) / L`, in multiplied form. -/
theorem spaced_mul_le (L F : Nat) :
    ∀ (cs : List Nat) (lo : Nat), Spaced L lo cs → (∀ c ∈ cs, c ≤ F) → cs.length * L ≤ F + L - lo := by
  intro cs; induction cs with
  | nil => intro lo _ _; simp
  | cons c rest ih =>
    intro lo h hF
    obtain ⟨h1, h2⟩ := h
    have hc := hF c List.mem_cons_self; have hr := ih (c + L) h2 (fun x hx => hF x (List.mem_cons_of_mem c hx))
    simp only [List.length_cons, Nat.succ_mul]; omega

/-- `spaced_count_le`: the fade ends of one filter in a call of `F` frames number at most `(F + L - 1) / L`. -/
theorem spaced_count_le (L F : Nat) (hL : 0 < L) (cs : List Nat) (h : Spaced L 1 cs) (hF : ∀ c ∈ cs, c ≤ F) :
    cs.length ≤ (F + L - 1) / L := by
  have hm := spaced_mul_le L F cs 1 h hF; exact (Nat.le_div_iff_mul_le hL).mpr hm

/-- All boundary cuts of a call: the admitted event frames, the completions of every periodic source given as
`(period, count)` pairs, and the fade ends of every crossfaded filter given as `(length, ends)` pairs. -/
def allCuts (ev : List Nat) (srcs : List (Nat × Nat)) (fls : List (Nat × List Nat)) (F : Nat) : List Nat :=
  ev ++ (srcs.map (fun bf => periodicCuts bf.1 bf.2 F)).flatten ++ (fls.map (·.2)).flatten

/-- The design's per-source charge `(F + B - 1) / B + 1`, summed over periodic sources. -/
def srcBound (srcs : List (Nat × Nat)) (F : Nat) : Nat :=
  (srcs.map (fun bf => (F + bf.1 - 1) / bf.1 + 1)).sum

/-- The design's per-filter charge `(F + L - 1) / L + 1`, summed over crossfaded filters. -/
def fadeBound (fls : List (Nat × List Nat)) (F : Nat) : Nat :=
  (fls.map (fun lf => (F + lf.1 - 1) / lf.1 + 1)).sum

/-- The periodic sources contribute at most their design charge in cuts. -/
theorem periodic_total_le (srcs : List (Nat × Nat)) (F : Nat)
    (hsrc : ∀ bf ∈ srcs, 0 < bf.1 ∧ bf.2 < bf.1) :
    ((srcs.map (fun bf => periodicCuts bf.1 bf.2 F)).flatten).length ≤ srcBound srcs F := by
  induction srcs with
  | nil => simp [srcBound]
  | cons bf rest ih =>
    have hbf := hsrc bf (List.mem_cons_self)
    have hrest : ∀ x ∈ rest, 0 < x.1 ∧ x.2 < x.1 := fun x hx => hsrc x (List.mem_cons_of_mem bf hx)
    have h1 := (blocks_partition bf.1 bf.2 F hbf.1 hbf.2).2.2.2; have h2 := ih hrest
    simp only [List.map_cons, List.flatten_cons, List.length_append, srcBound, List.sum_cons] at h2 |-; omega

/-- The crossfaded filters contribute at most their design charge in cuts. -/
theorem fade_total_le (fls : List (Nat × List Nat)) (F : Nat)
    (hfl : ∀ lf ∈ fls, 0 < lf.1 ∧ Spaced lf.1 1 lf.2 ∧ ∀ c ∈ lf.2, c ≤ F) :
    ((fls.map (·.2)).flatten).length ≤ fadeBound fls F := by
  induction fls with
  | nil => simp [fadeBound]
  | cons lf rest ih =>
    obtain ⟨h0, h1, h2⟩ := hfl lf List.mem_cons_self
    have hc := spaced_count_le lf.1 F h0 lf.2 h1 h2; have hr := ih (fun x hx => hfl x (List.mem_cons_of_mem lf hx))
    simp only [List.map_cons, List.flatten_cons, List.length_append, fadeBound, List.sum_cons] at hr |-; omega

/-- `segments_count_le`: a call has at most `E + 1 + Σ_b ((F + B_b - 1) / B_b + 1) + Σ_f ((F + L_f - 1) / L_f + 1)`
segments (design section 6.3), when at most `E` event frames are admitted, over its periodic sources (block
nodes and control ticks) and its crossfaded filters. -/
theorem segments_count_le (ev : List Nat) (E : Nat) (srcs : List (Nat × Nat)) (fls : List (Nat × List Nat))
    (F : Nat) (hev : ev.length ≤ E) (hsrc : ∀ bf ∈ srcs, 0 < bf.1 ∧ bf.2 < bf.1)
    (hfl : ∀ lf ∈ fls, 0 < lf.1 ∧ Spaced lf.1 1 lf.2 ∧ ∀ c ∈ lf.2, c ≤ F) :
    (segments (allCuts ev srcs fls F) F).length ≤ E + 1 + srcBound srcs F + fadeBound fls F := by
  have h1 := (segments_partition (allCuts ev srcs fls F) F).2.2.2; have h2 := periodic_total_le srcs F hsrc
  have h3 := fade_total_le fls F hfl; unfold allCuts at h1 |-; rw [List.length_append, List.length_append] at h1; omega

/-! ### Segment-loop cost (design section 6.3)

The template's segment loop, as a program: for each segment, the per-segment work `kseg` (event application,
block and control steps, crossfade steps), then a counted loop over the segment's frames of the fused frame body
`body`. -/

/-- The segment loop over `segs`, as a program of the cost model. -/
def segProg (kseg body : Prog) : List (Nat × Nat) → Prog
  | [] => .prim
  | sl :: rest => .chain (.chain kseg (.counted sl.2 body)) (segProg kseg body rest)

/-- The static bound of the segment loop: per-frame and per-segment charges. -/
theorem segProg_bound (kseg body : Prog) :
    ∀ segs, staticBound (segProg kseg body segs) =
      (staticBound body + 1) * (segs.map (·.2)).sum + (staticBound kseg + 1) * segs.length + 1 := by
  intro segs; induction segs with
  | nil => simp [segProg, staticBound]
  | cons sl rest ih =>
    simp only [segProg, staticBound, ih, List.map_cons, List.sum_cons, List.length_cons]
    have e1 : (staticBound kseg + 1) * (rest.length + 1) =
        (staticBound kseg + 1) * rest.length + (staticBound kseg + 1) := Nat.mul_succ _ _
    have e2 : sl.2 * (staticBound body + 1) = (staticBound body + 1) * sl.2 := Nat.mul_comm _ _
    have e3 : (staticBound body + 1) * (sl.2 + (rest.map (·.2)).sum) =
        (staticBound body + 1) * sl.2 + (staticBound body + 1) * (rest.map (·.2)).sum := Nat.mul_add _ _ _
    omega

/-- Covering segments' lengths sum to the frames they cover. -/
theorem covers_sum : ∀ (segs : List (Nat × Nat)) (p F : Nat), Covers p F segs → p + (segs.map (·.2)).sum = F := by
  intro segs; induction segs with
  | nil => intro p F h; simp only [Covers] at h; simp [h]
  | cons sl rest ih =>
    intro p F h
    obtain ⟨_, _, h3⟩ := h
    have := ih (p + sl.2) F h3; simp only [List.map_cons, List.sum_cons]; omega

/-- `cost_segments_le`: every execution of a call's segment loop, whatever its arms and early exits, costs at
most `A_seg * F + K_seg * (E + 1 + Σ_b ... + Σ_f ...) + 1`, with `A_seg = bound body + 1` and
`K_seg = bound kseg + 1` taken from the cost semantics. -/
theorem cost_segments_le (kseg body : Prog) (ev : List Nat) (E : Nat) (srcs : List (Nat × Nat))
    (fls : List (Nat × List Nat)) (F c : Nat) (hev : ev.length ≤ E) (hsrc : ∀ bf ∈ srcs, 0 < bf.1 ∧ bf.2 < bf.1)
    (hfl : ∀ lf ∈ fls, 0 < lf.1 ∧ Spaced lf.1 1 lf.2 ∧ ∀ c ∈ lf.2, c ≤ F)
    (hrun : Runs (segProg kseg body (segments (allCuts ev srcs fls F) F)) c) :
    c ≤ (staticBound body + 1) * F + (staticBound kseg + 1) * (E + 1 + srcBound srcs F + fadeBound fls F) + 1 := by
  have h1 := cost_le_bound hrun; rw [segProg_bound] at h1; have hcov := (segments_partition (allCuts ev srcs fls F) F).1
  have hsum := covers_sum _ 0 F hcov; have hcnt := segments_count_le ev E srcs fls F hev hsrc hfl
  rw [Nat.zero_add] at hsum; rw [hsum] at h1; have := Nat.mul_le_mul_left (staticBound kseg + 1) hcnt; omega

/-- `cost_blocks_le`: the block (or control) steps a node runs in a call, each an execution of its step
program, cost at most `((F + B - 1) / B + 1) * bound step` together, however many share a boundary. -/
theorem cost_blocks_le (B f F : Nat) (hB : 0 < B) (hf : f < B) (step : Prog) (cs : List Nat)
    (hlen : cs.length = (periodicCuts B f F).length) (hrun : ∀ c ∈ cs, Runs step c) :
    cs.sum ≤ ((F + B - 1) / B + 1) * staticBound step := by
  have h1 := sum_le_length_mul cs (staticBound step) (fun c hc => cost_le_bound (hrun c hc))
  have h2 := (blocks_partition B f F hB hf).2.2.2; rw [hlen] at h1; have := Nat.mul_le_mul_right (staticBound step) h2
  omega

/-! ## The scheduler template (design section 5.4)

The template over abstract steps, one frame at a time. A frame at absolute position `p` applies the admitted
events stamped `p` in order (an event step may start crossfades: an idle fade starts a new instance, a running
one gets a pending bank), runs the fused frame steps (which see every running fade's progress, the crossfade mix),
then advances the scheduler counters, buffers the record the frame steps deliver, and appends it to the delivered
records (phase 1), and runs what is due at the boundary after the frame (phase 2): every fade that reaches its length retires its old
instance and promotes a pending bank, whose new instance starts at once, then every block or control source that
completes runs its step over the records the scheduler buffered for it. A new instance starts from the filter's
reset image and is warmed up over the last `H` delivered records (`Fade.start`). Steps are arbitrary functions
of their inputs and never see positions, segments, or calls. Positions are absolute stream frames; the emitted
code keeps them modulo `2^32` and compares them only through `when_delta_ok`. -/

/-- A block or control source: its period, and its step over the frames the scheduler buffered. -/
structure Periodic (σ In : Type) where
  period : Nat
  step : σ → List In → σ

/-- A crossfaded filter: its fade length, its history window `H`, the steps that reset a new instance to the
filter's reset image and warm it up with one delivered record, and the step that retires the old instance when a
fade ends. -/
structure Fade (σ In : Type) where
  len : Nat
  H : Nat
  reset : σ → σ
  warm : σ → In → σ
  retire : σ → σ

/-- The last `n` elements of a list. -/
def lastN {α : Type} (n : Nat) (l : List α) : List α := l.drop (l.length - n)

/-- Start a new instance: reset it to the reset image, then warm it up over the last `H` delivered records, in
order. -/
def Fade.start {σ In : Type} (fd : Fade σ In) (hist : List In) (s : σ) : σ :=
  (lastN fd.H hist).foldl fd.warm (fd.reset s)

/-- The abstract kernel. `tap` is the record the fused frame steps deliver to the block and control sources at a
frame (their graph inputs), a function of the same state, input, and fade progress as the frame step. -/
structure Kernel (σ In Out Ev : Type) where
  frame : σ → In → List (Option Nat) → σ × Out
  tap : σ → In → List (Option Nat) → In
  event : σ → Ev → σ × List Bool
  periodic : List (Periodic σ In)
  fades : List (Fade σ In)

/-- A periodic source's scheduler state: its fill counter and its buffer. -/
structure PState (In : Type) where
  ctr : Nat
  buf : List In

/-- A fade's scheduler state: running, progress, a pending bank, and the number of instances started so far (a
counter the theorems use to charge warm-ups; the code does not keep it). -/
structure FState where
  active : Bool
  prog : Nat
  pending : Bool
  starts : Nat

/-- Scheduler state: DSP state, absolute position, the per-source and per-fade scheduler counters, and the records
delivered so far (the code keeps only the last `H` of each filter's input). -/
structure Sched (σ In : Type) where
  dsp : σ
  pos : Nat
  ps : List (PState In)
  fs : List FState
  hist : List In

/-- Start the fades an event requests: an idle fade starts a new instance at progress 0, a running one gets a
pending bank (its new instance starts when the running fade ends). -/
def startFades {σ In : Type} : List (Fade σ In) → List In → List Bool → List FState → σ → σ × List FState
  | fd :: fds, hist, b :: bs, f :: fs, s =>
    let go := b && !f.active
    let f1 : FState :=
      if b then
        (if f.active then { f with pending := true }
         else { active := true, prog := 0, pending := false, starts := f.starts + 1 })
      else f
    let r := startFades fds hist bs fs (if go then fd.start hist s else s)
    (r.1, f1 :: r.2)
  | _, _, _, fs, s => (s, fs)

/-- Apply the admitted events stamped exactly at the scheduler's position, in admission order. -/
def applyAt {σ In Out Ev : Type} (k : Kernel σ In Out Ev) (evs : List (Nat × Ev)) (st : Sched σ In) :
    Sched σ In :=
  let r := (evs.filter (fun e => decide (e.1 = st.pos))).foldl
    (fun acc e => let x := k.event acc.1 e.2; startFades k.fades st.hist x.2 acc.2 x.1) (st.dsp, st.fs)
  { st with dsp := r.1, fs := r.2 }

/-- The progress of every fade, as the crossfade mix sees it. -/
def progs (fs : List FState) : List (Option Nat) := fs.map (fun f => if f.active then some f.prog else none)

/-- Phase 1 for fades: every running fade advances one frame. -/
def advFades (fs : List FState) : List FState :=
  fs.map (fun f => if f.active then { f with prog := f.prog + 1 } else f)

/-- Phase 1 for periodic sources: every counter advances and every buffer takes the frame's delivered record. -/
def advPeriodic {In : Type} (x : In) (ps : List (PState In)) : List (PState In) :=
  ps.map (fun p => { ctr := p.ctr + 1, buf := p.buf ++ [x] })

/-- Phase 2 for fades: a running fade at its length retires its old instance and promotes a pending bank, whose
new instance starts at once. -/
def dueFades {σ In : Type} : List (Fade σ In) → List In → List FState → σ → σ × List FState
  | fd :: fds, hist, f :: fs, s =>
    let hit := f.active && decide (f.prog = fd.len)
    let s1 := if hit then (if f.pending then fd.start hist (fd.retire s) else fd.retire s) else s
    let f1 : FState :=
      if hit then { active := f.pending, prog := 0, pending := false, starts := f.starts + (if f.pending then 1 else 0) }
      else f
    let r := dueFades fds hist fs s1
    (r.1, f1 :: r.2)
  | _, _, fs, s => (s, fs)

/-- Phase 2 for periodic sources: a source whose counter reached its period runs its step over its buffer. -/
def duePeriodic {σ In : Type} : List (Periodic σ In) → List (PState In) → σ → σ × List (PState In)
  | src :: srcs, p :: ps, s =>
    let hit := decide (p.ctr = src.period)
    let s1 := if hit then src.step s p.buf else s
    let p1 : PState In := if hit then { ctr := 0, buf := [] } else p
    let r := duePeriodic srcs ps s1
    (r.1, p1 :: r.2)
  | _, ps, s => (s, ps)

/-- Phase 2: fade ends first, then block and control completions. -/
def phase2 {σ In Out Ev : Type} (k : Kernel σ In Out Ev) (st : Sched σ In) : Sched σ In :=
  let f := dueFades k.fades st.hist st.fs st.dsp
  let p := duePeriodic k.periodic st.ps f.1
  { st with dsp := p.1, ps := p.2, fs := f.2 }

/-- The frame steps and phase 1 at the current position, without events or phase 2. -/
def quiet1 {σ In Out Ev : Type} (k : Kernel σ In Out Ev) (inp : Nat → In) (st : Sched σ In) :
    Sched σ In × Out :=
  let x := k.tap st.dsp (inp st.pos) (progs st.fs)
  let r := k.frame st.dsp (inp st.pos) (progs st.fs)
  ({ dsp := r.1, pos := st.pos + 1, ps := advPeriodic x st.ps, fs := advFades st.fs, hist := st.hist ++ [x] }, r.2)

/-- One frame of the template. -/
def frameAt {σ In Out Ev : Type} (k : Kernel σ In Out Ev) (evs : List (Nat × Ev)) (inp : Nat → In)
    (st : Sched σ In) : Sched σ In × Out :=
  let r := quiet1 k inp (applyAt k evs st)
  (phase2 k r.1, r.2)

/-- A call over `n` frames with its admitted events; inputs are indexed by absolute position. -/
def runCall {σ In Out Ev : Type} (k : Kernel σ In Out Ev) (evs : List (Nat × Ev)) (inp : Nat → In) :
    Nat → Sched σ In → Sched σ In × List Out
  | 0, st => (st, [])
  | n + 1, st =>
    let r := frameAt k evs inp st
    let q := runCall k evs inp n r.1
    (q.1, r.2 :: q.2)

/-- A frame advances the position by one. -/
theorem frameAt_pos {σ In Out Ev : Type} (k : Kernel σ In Out Ev) (evs : List (Nat × Ev)) (inp : Nat → In)
    (st : Sched σ In) : (frameAt k evs inp st).1.pos = st.pos + 1 := by
  simp [frameAt, phase2, quiet1, applyAt]

/-- Each frame advances the position by one. -/
theorem runCall_pos {σ In Out Ev : Type} (k : Kernel σ In Out Ev) (evs : List (Nat × Ev)) (inp : Nat → In) :
    ∀ n (st : Sched σ In), (runCall k evs inp n st).1.pos = st.pos + n := by
  intro n; induction n with
  | zero => intro st; rfl
  | succ n ih => intro st; simp only [runCall]; rw [ih, frameAt_pos]; omega

/-- Running `a + b` frames is running `a` frames and then `b` frames with the same admitted events. -/
theorem runCall_add {σ In Out Ev : Type} (k : Kernel σ In Out Ev) (evs : List (Nat × Ev)) (inp : Nat → In) :
    ∀ a b (st : Sched σ In), runCall k evs inp (a + b) st =
      ((runCall k evs inp b (runCall k evs inp a st).1).1,
       (runCall k evs inp a st).2 ++ (runCall k evs inp b (runCall k evs inp a st).1).2) := by
  intro a; induction a with
  | zero => intro b st; simp [runCall]
  | succ a ih => intro b st; rw [Nat.add_right_comm]; simp only [runCall]; rw [ih]; simp

/-- A call depends on its admitted events only through the events stamped at the positions it visits. -/
theorem runCall_congr {σ In Out Ev : Type} (k : Kernel σ In Out Ev) (evs evs' : List (Nat × Ev))
    (inp : Nat → In) :
    ∀ n (st : Sched σ In), (∀ p, st.pos ≤ p → p < st.pos + n →
      evs.filter (fun e => decide (e.1 = p)) = evs'.filter (fun e => decide (e.1 = p))) →
      runCall k evs inp n st = runCall k evs' inp n st := by
  intro n; induction n with
  | zero => intro st _; rfl
  | succ n ih =>
    intro st h; have h0 := h st.pos (Nat.le_refl _) (by omega)
    have hf : frameAt k evs inp st = frameAt k evs' inp st := by simp only [frameAt, applyAt, h0]
    simp only [runCall]; rw [hf]; rw [ih (frameAt k evs' inp st).1]; intro p hp1 hp2; rw [frameAt_pos] at hp1 hp2
    exact h p (by omega) (by omega)

/-- Events stamped elsewhere do not change what a filter at `p` sees. -/
theorem filter_append_outside {Ev : Type} (e1 e2 : List (Nat × Ev)) (p : Nat)
    (h2 : ∀ e ∈ e2, e.1 ≠ p) :
    (e1 ++ e2).filter (fun e => decide (e.1 = p)) = e1.filter (fun e => decide (e.1 = p)) := by
  rw [List.filter_append]
  have : e2.filter (fun e => decide (e.1 = p)) = [] := by
    rw [List.filter_eq_nil_iff]; intro e he; simp only [decide_eq_true_eq]; exact h2 e he
  rw [this, List.append_nil]

/-- Symmetric form: events of the first list stamped elsewhere do not change the filter. -/
theorem filter_append_outside_left {Ev : Type} (e1 e2 : List (Nat × Ev)) (p : Nat)
    (h1 : ∀ e ∈ e1, e.1 ≠ p) :
    (e1 ++ e2).filter (fun e => decide (e.1 = p)) = e2.filter (fun e => decide (e.1 = p)) := by
  rw [List.filter_append]
  have : e1.filter (fun e => decide (e.1 = p)) = [] := by
    rw [List.filter_eq_nil_iff]; intro e he; simp only [decide_eq_true_eq]; exact h1 e he
  rw [this, List.nil_append]

/-- Every admitted event of a call is on time: stamped inside the frames of that call. -/
def OnTime {Ev : Type} (evs : List (Nat × Ev)) (lo n : Nat) : Prop := ∀ e ∈ evs, lo ≤ e.1 ∧ e.1 < lo + n

/-- `split_invariant` (two calls): one call over `a + b` frames that admits `e1 ++ e2` gives the same final
scheduler state (DSP state, position, every fill counter and block buffer, and every fade's progress and
pending bank) and the same outputs as a call over `a` frames admitting `e1` followed by a call over `b` frames
admitting `e2`, when each call's events are on time. -/
theorem split_invariant {σ In Out Ev : Type} (k : Kernel σ In Out Ev) (inp : Nat → In)
    (e1 e2 : List (Nat × Ev)) (a b : Nat) (st : Sched σ In)
    (h1 : OnTime e1 st.pos a) (h2 : OnTime e2 (st.pos + a) b) :
    runCall k (e1 ++ e2) inp (a + b) st =
      ((runCall k e2 inp b (runCall k e1 inp a st).1).1,
       (runCall k e1 inp a st).2 ++ (runCall k e2 inp b (runCall k e1 inp a st).1).2) := by
  rw [runCall_add]
  have hA : runCall k (e1 ++ e2) inp a st = runCall k e1 inp a st := by
    apply runCall_congr; intro p hp1 hp2; apply filter_append_outside; intro e he heq; have := h2 e he; omega
  rw [hA]
  have hB : runCall k (e1 ++ e2) inp b (runCall k e1 inp a st).1 =
      runCall k e2 inp b (runCall k e1 inp a st).1 := by
    apply runCall_congr; intro p hp1 hp2; rw [runCall_pos] at hp1 hp2; apply filter_append_outside_left; intro e he heq
    have := h1 e he; omega
  rw [hB]

/-- Run a sequence of calls, each given by its frame count and its admitted events. -/
def runCalls {σ In Out Ev : Type} (k : Kernel σ In Out Ev) (inp : Nat → In) :
    List (Nat × List (Nat × Ev)) → Sched σ In → Sched σ In × List Out
  | [], st => (st, [])
  | c :: cs, st =>
    let r := runCall k c.2 inp c.1 st
    let q := runCalls k inp cs r.1
    (q.1, r.2 ++ q.2)

/-- Every call of a sequence admits only events stamped inside its own frames. -/
def AllOnTime {Ev : Type} : Nat → List (Nat × List (Nat × Ev)) → Prop
  | _, [] => True
  | lo, c :: cs => OnTime c.2 lo c.1 ∧ AllOnTime (lo + c.1) cs

/-- `split_invariant_seq`: any sequence of calls covering the same frames, with each admitted event on time,
gives the outputs and final state of the single call that admits all of their events. -/
theorem split_invariant_seq {σ In Out Ev : Type} (k : Kernel σ In Out Ev) (inp : Nat → In) :
    ∀ (cs : List (Nat × List (Nat × Ev))) (st : Sched σ In), AllOnTime st.pos cs →
      runCall k (cs.map (·.2)).flatten inp (cs.map (·.1)).sum st = runCalls k inp cs st := by
  intro cs; induction cs with
  | nil => intro st _; simp [runCall, runCalls]
  | cons c cs ih =>
    intro st h
    obtain ⟨hc, hcs⟩ := h
    simp only [List.map_cons, List.flatten_cons, List.sum_cons]
    have hon : OnTime (cs.map (·.2)).flatten (st.pos + c.1) (cs.map (·.1)).sum := by
      clear ih hc; revert hcs; generalize st.pos + c.1 = lo; intro hcs; induction cs generalizing lo with
      | nil => intro e he; simp at he
      | cons d ds ihd =>
        obtain ⟨hd, hds⟩ := hcs
        intro e he; simp only [List.map_cons, List.flatten_cons, List.mem_append, List.sum_cons] at he |-
        rcases he with he | he; (. have := hd e he; omega); . have := ihd (lo + d.1) hds e he; omega
    rw [split_invariant k inp c.2 _ c.1 _ st hc hon]; simp only [runCalls]; rw [ih _ (by rw [runCall_pos]; exact hcs)]

/-! ### Segmented execution

The emitted template does not test boundaries frame by frame. At the start of a segment it applies the events
stamped there, computes the segment length (the frames to the call's stop position, to the next stamped event,
to the next completion of every source, and to the end of every running fade, whichever is nearest), runs that
many frames of frame steps and phase 1 only, and then runs phase 2 once. `runSeg_eq_runCall` proves this equals
frame-at-a-time execution. -/

/-- `n` quiet frames: frame steps and phase 1 only. -/
def quietRun {σ In Out Ev : Type} (k : Kernel σ In Out Ev) (inp : Nat → In) :
    Nat → Sched σ In → Sched σ In × List Out
  | 0, st => (st, [])
  | n + 1, st =>
    let r := quiet1 k inp st
    let q := quietRun k inp n r.1
    (q.1, r.2 :: q.2)

/-- The frames to the nearest completion of a periodic source, at most `cap`. -/
def minDue {σ In : Type} : List (Periodic σ In) → List (PState In) → Nat → Nat
  | s :: ss, p :: pp, cap => min (s.period - p.ctr) (minDue ss pp cap)
  | _, _, cap => cap

/-- The frames to the nearest end of a running fade, at most `cap`. -/
def minFade {σ In : Type} : List (Fade σ In) → List FState → Nat → Nat
  | fd :: fds, f :: fs, cap => if f.active then min (fd.len - f.prog) (minFade fds fs cap) else minFade fds fs cap
  | _, _, cap => cap

/-- The frames to the nearest event stamped strictly after `q`, at most `cap`. -/
def nextStamp {Ev : Type} (evs : List (Nat × Ev)) (q cap : Nat) : Nat :=
  evs.foldl (fun m e => if q < e.1 ∧ e.1 - q < m then e.1 - q else m) cap

/-- The template's segment length at a state whose segment-start events are applied. -/
def segLen {σ In Out Ev : Type} (k : Kernel σ In Out Ev) (evs : List (Nat × Ev)) (stop : Nat)
    (st : Sched σ In) : Nat :=
  min (nextStamp evs st.pos (stop - st.pos))
    (min (minDue k.periodic st.ps (stop - st.pos)) (minFade k.fades st.fs (stop - st.pos)))

/-- The segmented template up to absolute position `stop`, with `fuel` segments available. -/
def runSeg {σ In Out Ev : Type} (k : Kernel σ In Out Ev) (evs : List (Nat × Ev)) (inp : Nat → In)
    (stop : Nat) : Nat → Sched σ In → Sched σ In × List Out
  | 0, st => (st, [])
  | fuel + 1, st =>
    if st.pos < stop then
      let st1 := applyAt k evs st
      let r := quietRun k inp (segLen k evs stop st1) st1
      let q := runSeg k evs inp stop fuel (phase2 k r.1)
      (q.1, r.2 ++ q.2)
    else (st, [])

/-- Every source has room for `m` more frames before it completes. -/
def RoomP {σ In : Type} : List (Periodic σ In) → List (PState In) → Nat → Prop
  | s :: ss, p :: pp, m => p.ctr + m ≤ s.period ∧ RoomP ss pp m
  | _, _, _ => True

/-- Every running fade has room for `m` more frames before it ends. -/
def RoomF {σ In : Type} : List (Fade σ In) → List FState → Nat → Prop
  | fd :: fds, f :: fs, m => (f.active = true → f.prog + m ≤ fd.len) ∧ RoomF fds fs m
  | _, _, _ => True

/-- No admitted event is stamped in `[a, b)`. -/
def NoStamp {Ev : Type} (evs : List (Nat × Ev)) (a b : Nat) : Prop := ∀ e ∈ evs, ¬ (a ≤ e.1 ∧ e.1 < b)

/-- With no event stamped at the current position, applying events changes nothing. -/
theorem applyAt_none {σ In Out Ev : Type} (k : Kernel σ In Out Ev) (evs : List (Nat × Ev))
    (st : Sched σ In) (h : ∀ e ∈ evs, e.1 ≠ st.pos) : applyAt k evs st = st := by
  have hf : evs.filter (fun e => decide (e.1 = st.pos)) = [] := by
    rw [List.filter_eq_nil_iff]; intro e he; simp only [decide_eq_true_eq]; exact h e he
  simp [applyAt, hf]

/-- Sources that have not reached their period are not due. -/
theorem duePeriodic_id {σ In : Type} :
    ∀ (srcs : List (Periodic σ In)) (ps : List (PState In)) (s : σ), RoomP srcs ps 1 →
      duePeriodic srcs ps s = (s, ps) := by
  intro srcs; induction srcs with
  | nil => intro ps s _; cases ps <;> rfl
  | cons src srcs ih =>
    intro ps s hroom; cases ps with
    | nil => rfl
    | cons p pp =>
      obtain ⟨h1, h2⟩ := hroom
      have hne : Not (p.ctr = src.period) := by omega
      simp [duePeriodic, hne, ih pp s h2]

/-- Fades that have not reached their length are not due. -/
theorem dueFades_id {σ In : Type} (hist : List In) :
    ∀ (fds : List (Fade σ In)) (fs : List FState) (s : σ), RoomF fds fs 1 → dueFades fds hist fs s = (s, fs) := by
  intro fds; induction fds with
  | nil => intro fs s _; cases fs <;> rfl
  | cons fd fds ih =>
    intro fs s hroom; cases fs with
    | nil => rfl
    | cons f ff =>
      obtain ⟨h1, h2⟩ := hroom
      by_cases ha : f.active = true
      · have := h1 ha
        have hne : Not (f.prog = fd.len) := by omega
        simp [dueFades, ha, hne, ih ff s h2]
      . simp [dueFades, ha, ih ff s h2]

/-- Phase 2 changes nothing when nothing is due. -/
theorem phase2_id {σ In Out Ev : Type} (k : Kernel σ In Out Ev) (st : Sched σ In)
    (hp : RoomP k.periodic st.ps 1) (hf : RoomF k.fades st.fs 1) : phase2 k st = st := by
  simp [phase2, dueFades_id st.hist k.fades st.fs st.dsp hf, duePeriodic_id k.periodic st.ps st.dsp hp]

/-- Room shrinks by one frame as counters advance. -/
theorem roomP_adv {σ In : Type} (x : In) :
    ∀ (srcs : List (Periodic σ In)) (ps : List (PState In)) (m : Nat), RoomP srcs ps (m + 1) →
      RoomP srcs (advPeriodic x ps) m := by
  intro srcs; induction srcs with
  | nil => intro ps m _; cases ps <;> trivial
  | cons src srcs ih =>
    intro ps m h
    cases ps with
    | nil => trivial
    | cons p pp =>
      obtain ⟨h1, h2⟩ := h
      simp only [advPeriodic, List.map_cons] at ih ⊢
      exact ⟨by simp only; omega, ih pp m h2⟩

/-- Room shrinks by one frame as fades advance. -/
theorem roomF_adv {σ In : Type} :
    ∀ (fds : List (Fade σ In)) (fs : List FState) (m : Nat), RoomF fds fs (m + 1) → RoomF fds (advFades fs) m := by
  intro fds; induction fds with
  | nil => intro fs m _; cases fs <;> trivial
  | cons fd fds ih =>
    intro fs m h; cases fs with
    | nil => trivial
    | cons f ff =>
      obtain ⟨h1, h2⟩ := h
      simp only [advFades, List.map_cons] at ih |-; refine .intro ?_ (ih ff m h2); by_cases ha : f.active = true
      (. intro _; simp only [ha, ite_true]; have := h1 ha; omega); . intro hc; simp [ha] at hc

/-- Room for `m` frames gives room for fewer. -/
theorem roomP_mono {σ In : Type} :
    ∀ (srcs : List (Periodic σ In)) (ps : List (PState In)) (a b : Nat), a ≤ b → RoomP srcs ps b →
      RoomP srcs ps a := by
  intro srcs; induction srcs with
  | nil => intro ps a b _ _; cases ps <;> trivial
  | cons src srcs ih =>
    intro ps a b hab h; cases ps with
    | nil => trivial
    | cons p pp =>
      obtain ⟨h1, h2⟩ := h
      exact .intro (by omega) (ih pp a b hab h2)

/-- Room for `m` frames gives room for fewer (fades). -/
theorem roomF_mono {σ In : Type} :
    ∀ (fds : List (Fade σ In)) (fs : List FState) (a b : Nat), a ≤ b → RoomF fds fs b → RoomF fds fs a := by
  intro fds; induction fds with
  | nil => intro fs a b _ _; cases fs <;> trivial
  | cons fd fds ih =>
    intro fs a b hab h; cases fs with
    | nil => trivial
    | cons f ff =>
      obtain ⟨h1, h2⟩ := h
      exact .intro (fun ha => by have := h1 ha; omega) (ih ff a b hab h2)

/-- Applying events keeps the position and the periodic sources. -/
theorem applyAt_pos_ps {σ In Out Ev : Type} (k : Kernel σ In Out Ev) (evs : List (Nat × Ev))
    (st : Sched σ In) : (applyAt k evs st).pos = st.pos ∧ (applyAt k evs st).ps = st.ps := by
  simp [applyAt]

/-- One more frame of a call. -/
theorem runCall_succ {σ In Out Ev : Type} (k : Kernel σ In Out Ev) (evs : List (Nat × Ev)) (inp : Nat → In)
    (n : Nat) (st : Sched σ In) :
    runCall k evs inp (n + 1) st =
      ((runCall k evs inp n (frameAt k evs inp st).1).1,
       (frameAt k evs inp st).2 :: (runCall k evs inp n (frameAt k evs inp st).1).2) := rfl

/-- One more quiet frame. -/
theorem quietRun_succ {σ In Out Ev : Type} (k : Kernel σ In Out Ev) (inp : Nat → In) (n : Nat)
    (st : Sched σ In) :
    quietRun k inp (n + 1) st =
      ((quietRun k inp n (quiet1 k inp st).1).1, (quiet1 k inp st).2 :: (quietRun k inp n (quiet1 k inp st).1).2) := rfl

/-- Inside a segment, frame-at-a-time execution is quiet frames followed by one phase 2: no event is stamped
after the segment start, and no source or fade comes due before the segment's last frame. -/
theorem runCall_quiet {σ In Out Ev : Type} (k : Kernel σ In Out Ev) (evs : List (Nat × Ev))
    (inp : Nat → In) :
    ∀ m (st : Sched σ In), 1 ≤ m → NoStamp evs (st.pos + 1) (st.pos + m) →
      RoomP k.periodic (applyAt k evs st).ps m → RoomF k.fades (applyAt k evs st).fs m →
      runCall k evs inp m st =
        (phase2 k (quietRun k inp m (applyAt k evs st)).1,
         (quietRun k inp m (applyAt k evs st)).2) := by
  intro m; induction m with
  | zero => intro st h; omega
  | succ m ih =>
    intro st _ hns hp hf; cases m with
    | zero => simp [runCall, frameAt, quietRun]
    | succ m =>
      have hp' := roomP_adv (k.tap (applyAt k evs st).dsp (inp (applyAt k evs st).pos) (progs (applyAt k evs st).fs))
        k.periodic _ _ hp
      have hf' := roomF_adv k.fades _ _ hf
      have hph : phase2 k (quiet1 k inp (applyAt k evs st)).1 =
          (quiet1 k inp (applyAt k evs st)).1 := by
        apply phase2_id; . exact roomP_mono _ _ 1 (m + 1) (by omega) hp'
        . exact roomF_mono _ _ 1 (m + 1) (by omega) hf'
      have hpos := (applyAt_pos_ps k evs st).1
      have hq1pos : (quiet1 k inp (applyAt k evs st)).1.pos = st.pos + 1 := by simp [quiet1, hpos]
      have hnone : applyAt k evs (quiet1 k inp (applyAt k evs st)).1 =
          (quiet1 k inp (applyAt k evs st)).1 := by apply applyAt_none; intro e he heq; have := hns e he; omega
      have hih := ih (quiet1 k inp (applyAt k evs st)).1 (by omega)
        (by intro e he hr; rw [hq1pos] at hr; exact hns e he ⟨by omega, by omega⟩)
        (by rw [hnone]; exact hp') (by rw [hnone]; exact hf')
      rw [hnone] at hih; rw [runCall_succ]
      have hfr : frameAt k evs inp st =
          (phase2 k (quiet1 k inp (applyAt k evs st)).1, (quiet1 k inp (applyAt k evs st)).2) := rfl
      rw [hfr, hph, hih, quietRun_succ k inp (m + 1) (applyAt k evs st)]

/-- Every source is below its period (the scheduler state at a segment start). -/
def CtrLt {σ In : Type} : List (Periodic σ In) → List (PState In) → Prop
  | s :: ss, p :: pp => p.ctr < s.period ∧ CtrLt ss pp
  | _, _ => True

/-- Every running fade is below its length. -/
def ProgLt {σ In : Type} : List (Fade σ In) → List FState → Prop
  | fd :: fds, f :: fs => (f.active = true → f.prog < fd.len) ∧ ProgLt fds fs
  | _, _ => True

/-- A well-formed scheduler state at a segment start: positive periods and fade lengths, counters below them, and
one scheduler entry for every configured source and every crossfaded filter. -/
def SchedOk {σ In Out Ev : Type} (k : Kernel σ In Out Ev) (st : Sched σ In) : Prop :=
  (∀ src ∈ k.periodic, 0 < src.period) ∧ (∀ fd ∈ k.fades, 0 < fd.len) ∧
  CtrLt k.periodic st.ps ∧ ProgLt k.fades st.fs ∧ st.ps.length = k.periodic.length ∧ st.fs.length = k.fades.length

/-- The nearest stamp is at most the cap, and no stamp after `q` comes before it. -/
theorem nextStamp_bounds {Ev : Type} (q : Nat) :
    ∀ (evs : List (Nat × Ev)) (m : Nat), evs.foldl (fun m e => if q < e.1 ∧ e.1 - q < m then e.1 - q else m) m ≤ m ∧
      (∀ e ∈ evs, q < e.1 → evs.foldl (fun m e => if q < e.1 ∧ e.1 - q < m then e.1 - q else m) m ≤ e.1 - q) ∧
      (1 ≤ m → 1 ≤ evs.foldl (fun m e => if q < e.1 ∧ e.1 - q < m then e.1 - q else m) m) := by
  intro evs; induction evs with
  | nil => intro m; simp
  | cons e es ih =>
    intro m; simp only [List.foldl_cons, List.mem_cons]; by_cases hc : q < e.1 /\ e.1 - q < m
    · simp only [hc, and_self, ite_true]
      obtain ⟨h1, h2, h3⟩ := ih (e.1 - q)
      refine .intro (by omega) (.intro ?_ (fun _ => h3 (by omega))); intro x hx hqx; rcases hx with hx | hx
      (. subst hx; exact h1); . exact h2 x hx hqx
    · simp only [hc, ite_false]
      obtain ⟨h1, h2, h3⟩ := ih m
      refine .intro h1 (.intro ?_ h3); intro x hx hqx; rcases hx with hx | hx
      · subst hx
        have : Not (x.1 - q < m) := fun h => hc (.intro hqx h)
        omega
      . exact h2 x hx hqx

/-- The nearest completion is at most the cap and at most every source's remaining room. -/
theorem minDue_bounds {σ In : Type} :
    ∀ (srcs : List (Periodic σ In)) (ps : List (PState In)) (cap : Nat),
      minDue srcs ps cap ≤ cap ∧ (CtrLt srcs ps → RoomP srcs ps (minDue srcs ps cap)) ∧
      (CtrLt srcs ps → 1 ≤ cap → 1 ≤ minDue srcs ps cap) := by
  intro srcs; induction srcs with
  | nil => intro ps cap; cases ps <;> simp [minDue, RoomP]
  | cons src srcs ih =>
    intro ps cap; cases ps with
    | nil => simp [minDue, RoomP]
    | cons p pp =>
      obtain ⟨h1, h2, h3⟩ := ih pp cap
      simp only [minDue, RoomP, CtrLt]; refine .intro (by omega) (.intro ?_ ?_)
      · intro ⟨hl, hr⟩
        refine .intro (by omega) (roomP_mono srcs pp _ _ (by omega) (h2 hr))
      · intro ⟨hl, hr⟩ hc
        have := h3 hr hc; omega

/-- The nearest fade end is at most the cap and at most every running fade's remaining room. -/
theorem minFade_bounds {σ In : Type} :
    ∀ (fds : List (Fade σ In)) (fs : List FState) (cap : Nat),
      minFade fds fs cap ≤ cap ∧ (ProgLt fds fs → RoomF fds fs (minFade fds fs cap)) ∧
      (ProgLt fds fs → 1 ≤ cap → 1 ≤ minFade fds fs cap) := by
  intro fds; induction fds with
  | nil => intro fs cap; cases fs <;> simp [minFade, RoomF]
  | cons fd fds ih =>
    intro fs cap; cases fs with
    | nil => simp [minFade, RoomF]
    | cons f ff =>
      obtain ⟨h1, h2, h3⟩ := ih ff cap
      by_cases ha : f.active = true
      · simp only [minFade, RoomF, ProgLt, ha, ite_true]
        refine .intro (by omega) (.intro ?_ ?_)
        · intro ⟨hl, hr⟩
          have := hl trivial; refine .intro (fun _ => by omega) (roomF_mono fds ff _ _ (by omega) (h2 hr))
        · intro ⟨hl, hr⟩ hc
          have := hl trivial; have := h3 hr hc; omega
      · simp only [minFade, RoomF, ProgLt, ha]
        refine .intro h1 (.intro ?_ ?_)
        · intro ⟨_, hr⟩
          exact .intro (fun h => by simp_all) (h2 hr)
        · intro ⟨_, hr⟩ hc
          exact h3 hr hc

/-- The segment length at a well-formed state before the stop: at least one frame, at most to the stop, with
room in every source and fade and no event stamped inside the segment. -/
theorem segLen_props {σ In Out Ev : Type} (k : Kernel σ In Out Ev) (evs : List (Nat × Ev)) (stop : Nat)
    (st : Sched σ In) (hok : SchedOk k st) (hlt : st.pos < stop) :
    1 ≤ segLen k evs stop st ∧ segLen k evs stop st ≤ stop - st.pos ∧
    RoomP k.periodic st.ps (segLen k evs stop st) ∧ RoomF k.fades st.fs (segLen k evs stop st) ∧
    NoStamp evs (st.pos + 1) (st.pos + segLen k evs stop st) := by
  obtain ⟨_, _, hc, hp, _, _⟩ := hok
  obtain ⟨n1, n2, n3⟩ := nextStamp_bounds st.pos evs (stop - st.pos)
  obtain ⟨d1, d2, d3⟩ := minDue_bounds k.periodic st.ps (stop - st.pos)
  obtain ⟨f1, f2, f3⟩ := minFade_bounds k.fades st.fs (stop - st.pos)
  have hn3 := n3 (by omega); have hd3 := d3 hc (by omega); have hf3 := f3 hp (by omega); unfold segLen; unfold nextStamp
  refine .intro (by omega) (.intro (by omega) (.intro ?_ (.intro ?_ ?_)))
  (. exact roomP_mono _ _ _ _ (by omega) (d2 hc)); . exact roomF_mono _ _ _ _ (by omega) (f2 hp)
  . intro e he hr; have := n2 e he (by omega); omega

/-- Quiet frames advance the position, and use up room in every source and fade, one frame each. -/
theorem quietRun_effects {σ In Out Ev : Type} (k : Kernel σ In Out Ev) (inp : Nat → In) :
    ∀ m (st : Sched σ In) j, (quietRun k inp m st).1.pos = st.pos + m ∧
      (RoomP k.periodic st.ps (m + j) → RoomP k.periodic (quietRun k inp m st).1.ps j) ∧
      (RoomF k.fades st.fs (m + j) → RoomF k.fades (quietRun k inp m st).1.fs j) := by
  intro m; induction m with
  | zero => intro st j; simp [quietRun]
  | succ m ih =>
    intro st j
    obtain ⟨h1, h2, h3⟩ := ih (quiet1 k inp st).1 j
    rw [quietRun_succ]; refine .intro ?_ (.intro ?_ ?_); . rw [h1]; simp [quiet1]; omega
    · intro h
      apply h2; have : m + 1 + j = (m + j) + 1 := by omega
      rw [this] at h; exact roomP_adv _ _ _ _ h
    · intro h
      apply h3; have : m + 1 + j = (m + j) + 1 := by omega
      rw [this] at h; exact roomF_adv _ _ _ h

/-- Starting fades keeps every running fade below its length and keeps one entry per fade. -/
theorem progLt_start {σ In : Type} (hist : List In) :
    ∀ (fds : List (Fade σ In)) (bs : List Bool) (fs : List FState) (s : σ), (∀ fd ∈ fds, 0 < fd.len) →
      ProgLt fds fs → ProgLt fds (startFades fds hist bs fs s).2 ∧
        (startFades fds hist bs fs s).2.length = fs.length := by
  intro fds; induction fds with
  | nil => intro bs fs s _ h; exact .intro (by cases fs <;> exact h) (by simp [startFades])
  | cons fd fds ih =>
    intro bs fs s hpos h; cases bs with
    | nil => exact .intro (by cases fs <;> exact h) (by cases fs <;> simp [startFades])
    | cons b bs =>
      cases fs with
      | nil => exact .intro trivial rfl
      | cons f ff =>
        obtain ⟨h1, h2⟩ := h
        have hfd := hpos fd List.mem_cons_self
        have hrest := fun s' => ih bs ff s' (fun x hx => hpos x (List.mem_cons_of_mem fd hx)) h2
        simp only [startFades, ProgLt, List.length_cons]; refine .intro (.intro ?_ ((hrest _).1)) (by rw [(hrest _).2])
        cases b with
        | false => simpa using h1
        | true =>
          cases ha : f.active with
          | true => simpa [ha] using h1
          | false => simp [hfd]

/-- Applying events keeps a scheduler state well formed. -/
theorem ok_applyAt {σ In Out Ev : Type} (k : Kernel σ In Out Ev) (evs : List (Nat × Ev)) (st : Sched σ In)
    (h : SchedOk k st) : SchedOk k (applyAt k evs st) := by
  obtain ⟨hp, hf, hc, hpl, hlp, hlf⟩ := h
  suffices ∀ (l : List (Nat × Ev)) (acc : σ × List FState), ProgLt k.fades acc.2 → acc.2.length = k.fades.length →
      ProgLt k.fades (l.foldl (fun acc e => let x := k.event acc.1 e.2; startFades k.fades st.hist x.2 acc.2 x.1) acc).2 ∧
      (l.foldl (fun acc e => let x := k.event acc.1 e.2; startFades k.fades st.hist x.2 acc.2 x.1) acc).2.length =
        k.fades.length by
    obtain ⟨r1, r2⟩ := this (evs.filter (fun e => decide (e.1 = st.pos))) (st.dsp, st.fs) hpl hlf
    exact ⟨hp, hf, by simp [applyAt]; exact hc, r1, by simp [applyAt]; exact hlp, r2⟩
  intro l; induction l with
  | nil => intro acc h1 h2; exact .intro h1 h2
  | cons e es ih =>
    intro acc h1 h2; simp only [List.foldl_cons]
    obtain ⟨q1, q2⟩ := progLt_start st.hist k.fades (k.event acc.1 e.2).2 acc.2 (k.event acc.1 e.2).1 hf h1
    exact ih _ q1 (by rw [q2]; exact h2)

/-- Phase 2 leaves every source below its period. -/
theorem ctrLt_due {σ In : Type} :
    ∀ (srcs : List (Periodic σ In)) (ps : List (PState In)) (s : σ), (∀ src ∈ srcs, 0 < src.period) →
      RoomP srcs ps 0 → CtrLt srcs (duePeriodic srcs ps s).2 := by
  intro srcs; induction srcs with
  | nil => intro ps s _ _; cases ps <;> trivial
  | cons src srcs ih =>
    intro ps s hpos h; cases ps with
    | nil => trivial
    | cons p pp =>
      obtain ⟨h1, h2⟩ := h
      have hsrc := hpos src List.mem_cons_self
      have hrest := fun s' => ih pp s' (fun x hx => hpos x (List.mem_cons_of_mem src hx)) h2
      by_cases hd : p.ctr = src.period
      . simp only [duePeriodic, hd, decide_true, ite_true, CtrLt]; exact .intro hsrc (hrest _)
      · simp only [duePeriodic, hd, decide_false, Bool.false_eq_true, ite_false, CtrLt]
        exact .intro (by omega) (hrest _)

/-- Phase 2 leaves every running fade below its length. -/
theorem progLt_due {σ In : Type} (hist : List In) :
    ∀ (fds : List (Fade σ In)) (fs : List FState) (s : σ), (∀ fd ∈ fds, 0 < fd.len) →
      RoomF fds fs 0 → ProgLt fds (dueFades fds hist fs s).2 := by
  intro fds; induction fds with
  | nil => intro fs s _ _; cases fs <;> trivial
  | cons fd fds ih =>
    intro fs s hpos h; cases fs with
    | nil => trivial
    | cons f ff =>
      obtain ⟨h1, h2⟩ := h
      have hfd := hpos fd List.mem_cons_self
      have hrest := fun s' => ih ff s' (fun x hx => hpos x (List.mem_cons_of_mem fd hx)) h2
      cases hhit : (f.active && decide (f.prog = fd.len)) with
      | true => simp only [dueFades, hhit, ite_true, ProgLt]; exact .intro (fun _ => hfd) (hrest _)
      | false => simp only [dueFades, hhit, Bool.false_eq_true, ite_false,
          ProgLt]; refine .intro ?_ (hrest _); intro ha; have := h1 ha; simp only [ha, Bool.true_and,
          decide_eq_false_iff_not] at hhit; omega

/-- Phase 2 for fades keeps one entry per fade. -/
theorem dueFades_length {σ In : Type} (hist : List In) :
    ∀ (fds : List (Fade σ In)) (fs : List FState) (s : σ), (dueFades fds hist fs s).2.length = fs.length := by
  intro fds; induction fds with
  | nil => intro fs s; cases fs <;> rfl
  | cons fd fds ih =>
    intro fs s; cases fs with
    | nil => rfl
    | cons f ff => simp only [dueFades, List.length_cons]; rw [ih]

/-- Phase 2 for sources keeps one entry per source. -/
theorem duePeriodic_length {σ In : Type} :
    ∀ (srcs : List (Periodic σ In)) (ps : List (PState In)) (s : σ), (duePeriodic srcs ps s).2.length = ps.length := by
  intro srcs; induction srcs with
  | nil => intro ps s; cases ps <;> rfl
  | cons src srcs ih =>
    intro ps s; cases ps with
    | nil => rfl
    | cons p pp => simp only [duePeriodic, List.length_cons]; rw [ih]

/-- Quiet frames keep one entry per source and per fade. -/
theorem quietRun_length {σ In Out Ev : Type} (k : Kernel σ In Out Ev) (inp : Nat → In) :
    ∀ m (st : Sched σ In), (quietRun k inp m st).1.ps.length = st.ps.length ∧
      (quietRun k inp m st).1.fs.length = st.fs.length := by
  intro m; induction m with
  | zero => intro st; exact .intro rfl rfl
  | succ m ih =>
    intro st; rw [quietRun_succ]
    obtain ⟨h1, h2⟩ := ih (quiet1 k inp st).1
    refine .intro ?_ ?_; (. rw [h1]; simp [quiet1, advPeriodic]); . rw [h2]; simp [quiet1, advFades]

/-- `runSeg_eq_runCall`: the segmented template equals frame-at-a-time execution, from any well-formed state, for
any events, inputs, and stop position. -/
theorem runSeg_eq_runCall {σ In Out Ev : Type} (k : Kernel σ In Out Ev) (evs : List (Nat × Ev))
    (inp : Nat → In) (stop : Nat) :
    ∀ fuel (st : Sched σ In), SchedOk k st → st.pos ≤ stop → stop - st.pos ≤ fuel →
      runSeg k evs inp stop fuel st = runCall k evs inp (stop - st.pos) st := by
  intro fuel; induction fuel with
  | zero =>
    intro st _ _ hf; have : stop - st.pos = 0 := by omega
    rw [this]; simp [runSeg, runCall]
  | succ fuel ih =>
    intro st hok hle hf; by_cases hlt : st.pos < stop
    · have hok1 := ok_applyAt k evs st hok
      have hpos1 := (applyAt_pos_ps k evs st).1; have hlt1 : (applyAt k evs st).pos < stop := by rw [hpos1]; exact hlt
      obtain ⟨l1, l2, l3, l4, l5⟩ := segLen_props k evs stop (applyAt k evs st) hok1 hlt1
      rw [hpos1] at l2 l5; generalize hl : segLen k evs stop (applyAt k evs st) = l at l1 l2 l3 l4 l5
      have hq := runCall_quiet k evs inp l st l1 l5 l3 l4
      obtain ⟨e1, e2, e3⟩ := quietRun_effects k inp l (applyAt k evs st) 0
      have hp0 := e2 (by simpa using l3); have hf0 := e3 (by simpa using l4)
      have hok2 : SchedOk k (phase2 k (quietRun k inp l (applyAt k evs st)).1) := by
        obtain ⟨hp, hfl, _, _, hlp, hlf⟩ := hok1
        obtain ⟨ql1, ql2⟩ := quietRun_length k inp l (applyAt k evs st)
        refine .intro hp (.intro hfl (.intro ?_ (.intro ?_ (.intro ?_ ?_))))
        . simp only [phase2]; exact ctrLt_due k.periodic _ _ hp hp0
        . simp only [phase2]; exact progLt_due _ k.fades _ _ hfl hf0
        . simp only [phase2]; rw [duePeriodic_length, ql1, hlp]
        . simp only [phase2]; rw [dueFades_length, ql2, hlf]
      have hpos2 : (phase2 k (quietRun k inp l (applyAt k evs st)).1).pos = st.pos + l := by
        simp only [phase2]; rw [e1, hpos1]
      have hsplit : stop - st.pos = l + (stop - (st.pos + l)) := by omega
      have hih := ih (phase2 k (quietRun k inp l (applyAt k evs st)).1) hok2 (by rw [hpos2]; omega)
        (by rw [hpos2]; omega)
      rw [hpos2] at hih; rw [hsplit, runCall_add, hq]; simp only [runSeg, hlt, ite_true, hl]; rw [hih]
    · have : stop - st.pos = 0 := by omega
      rw [this]; simp [runSeg, hlt, runCall]

/-- A source below its period has room for one more frame. -/
theorem ctrLt_room1 {σ In : Type} :
    ∀ (srcs : List (Periodic σ In)) (ps : List (PState In)), CtrLt srcs ps → RoomP srcs ps 1 := by
  intro srcs; induction srcs with
  | nil => intro ps _; cases ps <;> trivial
  | cons src srcs ih =>
    intro ps h; cases ps with
    | nil => trivial
    | cons p pp => obtain ⟨h1, h2⟩ := h; exact ⟨by omega, ih pp h2⟩

/-- A running fade below its length has room for one more frame. -/
theorem progLt_room1 {σ In : Type} :
    ∀ (fds : List (Fade σ In)) (fs : List FState), ProgLt fds fs → RoomF fds fs 1 := by
  intro fds; induction fds with
  | nil => intro fs _; cases fs <;> trivial
  | cons fd fds ih =>
    intro fs h; cases fs with
    | nil => trivial
    | cons f ff => obtain ⟨h1, h2⟩ := h; exact ⟨fun ha => by have := h1 ha; omega, ih ff h2⟩

/-- `schedOk_frameAt`: every frame keeps the scheduler state well formed. -/
theorem schedOk_frameAt {σ In Out Ev : Type} (k : Kernel σ In Out Ev) (evs : List (Nat × Ev)) (inp : Nat → In)
    (st : Sched σ In) (h : SchedOk k st) : SchedOk k (frameAt k evs inp st).1 := by
  obtain ⟨hp, hf, hc, hpl, hlp, hlf⟩ := ok_applyAt k evs st h
  have hr := roomP_adv (k.tap (applyAt k evs st).dsp (inp (applyAt k evs st).pos) (progs (applyAt k evs st).fs))
    k.periodic _ 0 (ctrLt_room1 _ _ hc)
  have hrf := roomF_adv k.fades _ 0 (progLt_room1 _ _ hpl)
  refine .intro hp (.intro hf (.intro ?_ (.intro ?_ (.intro ?_ ?_))))
  . simp only [frameAt, phase2, quiet1]; exact ctrLt_due k.periodic _ _ hp hr
  . simp only [frameAt, phase2, quiet1]; exact progLt_due _ k.fades _ _ hf hrf
  . simp only [frameAt, phase2, quiet1]; rw [duePeriodic_length]; simp [advPeriodic, hlp]
  . simp only [frameAt, phase2, quiet1]; rw [dueFades_length]; simp [advFades, hlf]

/-- `schedOk_runCall`: a call keeps the scheduler state well formed, so `runSeg_eq_runCall` applies to every call
of a sequence (`split_invariant_seq`). -/
theorem schedOk_runCall {σ In Out Ev : Type} (k : Kernel σ In Out Ev) (evs : List (Nat × Ev)) (inp : Nat → In) :
    ∀ n (st : Sched σ In), SchedOk k st → SchedOk k (runCall k evs inp n st).1 := by
  intro n; induction n with
  | zero => intro st h; exact h
  | succ n ih => intro st h; rw [runCall_succ]; exact ih _ (schedOk_frameAt k evs inp st h)

/-- The nearest stamp is the cap or the distance to a stamp after `q`. -/
theorem nextStamp_cases {Ev : Type} (q : Nat) :
    ∀ (evs : List (Nat × Ev)) (m : Nat),
      evs.foldl (fun m e => if q < e.1 ∧ e.1 - q < m then e.1 - q else m) m = m ∨
      ∃ e ∈ evs, q < e.1 ∧ evs.foldl (fun m e => if q < e.1 ∧ e.1 - q < m then e.1 - q else m) m = e.1 - q := by
  intro evs; induction evs with
  | nil => intro m; left; rfl
  | cons e es ih =>
    intro m; simp only [List.foldl_cons, List.mem_cons]; by_cases hc : q < e.1 /\ e.1 - q < m
    · simp only [hc, and_self, ite_true]
      rcases ih (e.1 - q) with h | ⟨x, hx, hqx, h⟩
      . right; exact .intro e (.intro (Or.inl rfl) (.intro hc.1 h))
      . right; exact .intro x (.intro (Or.inr hx) (.intro hqx h))
    · simp only [hc, ite_false]
      rcases ih m with h | ⟨x, hx, hqx, h⟩
      (. left; exact h); . right; exact .intro x (.intro (Or.inr hx) (.intro hqx h))

/-- The nearest completion is the cap or some source's remaining room. -/
theorem minDue_cases {σ In : Type} :
    ∀ (srcs : List (Periodic σ In)) (ps : List (PState In)) (cap : Nat),
      minDue srcs ps cap = cap ∨ ∃ sp ∈ srcs.zip ps, minDue srcs ps cap = sp.1.period - sp.2.ctr := by
  intro srcs; induction srcs with
  | nil => intro ps cap; left; cases ps <;> rfl
  | cons src srcs ih =>
    intro ps cap; cases ps with
    | nil => left; rfl
    | cons p pp =>
      simp only [minDue, List.zip_cons_cons, List.mem_cons]
      rcases ih pp cap with h | ⟨sp, hsp, h⟩
      · rw [h]
        by_cases hm : src.period - p.ctr <= cap
        (. right; exact .intro (src, p) (.intro (Or.inl rfl) (by simp only; omega))); . left; omega
      · rw [h]
        by_cases hm : src.period - p.ctr <= sp.1.period - sp.2.ctr
        . right; exact .intro (src, p) (.intro (Or.inl rfl) (by simp only; omega))
        . right; exact .intro sp (.intro (Or.inr hsp) (by omega))

/-- The nearest fade end is the cap or some running fade's remaining room. -/
theorem minFade_cases {σ In : Type} :
    ∀ (fds : List (Fade σ In)) (fs : List FState) (cap : Nat),
      minFade fds fs cap = cap ∨
        ∃ ff ∈ fds.zip fs, ff.2.active = true ∧ minFade fds fs cap = ff.1.len - ff.2.prog := by
  intro fds; induction fds with
  | nil => intro fs cap; left; cases fs <;> rfl
  | cons fd fds ih =>
    intro fs cap; cases fs with
    | nil => left; rfl
    | cons f ff =>
      simp only [List.zip_cons_cons, List.mem_cons]; by_cases ha : f.active = true
      · simp only [minFade, ha, ite_true]
        rcases ih ff cap with h | ⟨x, hx, hxa, h⟩
        · rw [h]
          by_cases hm : fd.len - f.prog <= cap
          (. right; exact .intro (fd, f) (.intro (Or.inl rfl) (.intro ha (by simp only; omega)))); . left; omega
        · rw [h]
          by_cases hm : fd.len - f.prog <= x.1.len - x.2.prog
          . right; exact .intro (fd, f) (.intro (Or.inl rfl) (.intro ha (by simp only; omega)))
          . right; exact .intro x (.intro (Or.inr hx) (.intro hxa (by omega)))
      · simp only [minFade, ha]
        rcases ih ff cap with h | ⟨x, hx, hxa, h⟩
        (. left; exact h); . right; exact .intro x (.intro (Or.inr hx) (.intro hxa h))

/-- Every source paired with its entry is below its period. -/
theorem ctrLt_zip {σ In : Type} :
    ∀ (srcs : List (Periodic σ In)) (ps : List (PState In)), CtrLt srcs ps →
      ∀ sp ∈ srcs.zip ps, sp.2.ctr < sp.1.period := by
  intro srcs; induction srcs with
  | nil => intro ps _ sp hsp; simp at hsp
  | cons src srcs ih =>
    intro ps h sp hsp; cases ps with
    | nil => simp at hsp
    | cons p pp =>
      obtain ⟨h1, h2⟩ := h
      simp only [List.zip_cons_cons, List.mem_cons] at hsp; rcases hsp with hsp | hsp; . subst hsp; exact h1
      . exact ih pp h2 sp hsp

/-- Every running fade paired with its entry is below its length. -/
theorem progLt_zip {σ In : Type} :
    ∀ (fds : List (Fade σ In)) (fs : List FState), ProgLt fds fs →
      ∀ ff ∈ fds.zip fs, ff.2.active = true → ff.2.prog < ff.1.len := by
  intro fds; induction fds with
  | nil => intro fs _ ff hff; simp at hff
  | cons fd fds ih =>
    intro fs h ff hff; cases fs with
    | nil => simp at hff
    | cons f fs' =>
      obtain ⟨h1, h2⟩ := h
      simp only [List.zip_cons_cons, List.mem_cons] at hff; rcases hff with hff | hff; . subst hff; exact h1
      . exact ih fs' h2 ff hff

/-- `segLen_end`: a segment ends at the call's stop position, at a stamped event, at the completion of a source,
or at the end of a running fade: every segment end is a cut of the kinds `segments_count_le` counts. -/
theorem segLen_end {σ In Out Ev : Type} (k : Kernel σ In Out Ev) (evs : List (Nat × Ev)) (stop : Nat)
    (st : Sched σ In) (hok : SchedOk k st) :
    segLen k evs stop st = stop - st.pos ∨
    (∃ e ∈ evs, st.pos < e.1 ∧ e.1 = st.pos + segLen k evs stop st) ∨
    (∃ sp ∈ k.periodic.zip st.ps, sp.2.ctr + segLen k evs stop st = sp.1.period) ∨
    (∃ ff ∈ k.fades.zip st.fs, ff.2.active = true ∧ ff.2.prog + segLen k evs stop st = ff.1.len) := by
  obtain ⟨_, _, hc, hp, _, _⟩ := hok
  have hcz := ctrLt_zip k.periodic st.ps hc; have hpz := progLt_zip k.fades st.fs hp
  have cN := nextStamp_cases st.pos evs (stop - st.pos); have cD := minDue_cases k.periodic st.ps (stop - st.pos)
  have cF := minFade_cases k.fades st.fs (stop - st.pos); unfold segLen nextStamp
  generalize evs.foldl (fun m e => if st.pos < e.1 ∧ e.1 - st.pos < m then e.1 - st.pos else m)
    (stop - st.pos) = N at cN ⊢
  generalize minDue k.periodic st.ps (stop - st.pos) = D at cD |-
  generalize minFade k.fades st.fs (stop - st.pos) = Fm at cF |-; by_cases h1 : N <= min D Fm
  · have hm : min N (min D Fm) = N := by omega
    rw [hm]
    rcases cN with h | ⟨e, he, hq, h⟩
    (. left; exact h); . right; left; exact .intro e (.intro he (.intro hq (by omega)))
  · by_cases h2 : D ≤ Fm
    · have hm : min N (min D Fm) = D := by omega
      rw [hm]
      rcases cD with h | ⟨sp, hsp, h⟩
      (. left; exact h); . right; right; left; exact .intro sp (.intro hsp (by have := hcz sp hsp; omega))
    · have hm : min N (min D Fm) = Fm := by omega
      rw [hm]
      rcases cF with h | ⟨ff, hff, ha, h⟩
      . left; exact h
      . right; right; right; exact .intro ff (.intro hff (.intro ha (by have := hpz ff hff ha; omega)))

/-! ### Completions over a call -/

/-- Phase 2 for sources, entry by entry: a source at its period is reset, every other entry is kept. -/
theorem duePeriodic_get {σ In : Type} :
    ∀ (srcs : List (Periodic σ In)) (ps : List (PState In)) (s : σ) (i : Nat),
      (duePeriodic srcs ps s).2[i]? =
        match srcs[i]?, ps[i]? with
        | some src, some p => some (if p.ctr = src.period then { ctr := 0, buf := [] } else p)
        | _, _ => ps[i]? := by
  intro srcs
  induction srcs with
  | nil => intro ps s i; cases ps <;> simp [duePeriodic]
  | cons src srcs ih =>
    intro ps s i
    cases ps with
    | nil => simp [duePeriodic]
    | cons p pp =>
      cases i with
      | zero => simp [duePeriodic]
      | succ j => simp only [duePeriodic, List.getElem?_cons_succ]; exact ih pp _ j

/-- A source's entry is below its period. -/
theorem ctrLt_get {σ In : Type} :
    ∀ (srcs : List (Periodic σ In)) (ps : List (PState In)) (i : Nat) (src : Periodic σ In) (p : PState In),
      CtrLt srcs ps → srcs[i]? = some src → ps[i]? = some p → p.ctr < src.period := by
  intro srcs; induction srcs with
  | nil => intro ps i src p _ hs; simp at hs
  | cons s0 srcs ih =>
    intro ps i src p h hs hp; cases ps with
    | nil => simp at hp
    | cons p0 pp =>
      obtain ⟨h1, h2⟩ := h
      cases i with
      | zero => simp at hs hp; subst hs; subst hp; exact h1
      | succ j => simp only [List.getElem?_cons_succ] at hs hp; exact ih pp j src p h2 hs hp

/-- The counter of source `i` after a frame: phase 1 counts the frame, and phase 2 resets it at the period. -/
theorem frameAt_ctr {σ In Out Ev : Type} (k : Kernel σ In Out Ev) (evs : List (Nat × Ev)) (inp : Nat → In)
    (st : Sched σ In) (i : Nat) (src : Periodic σ In) (p : PState In)
    (hs : k.periodic[i]? = some src) (hp : st.ps[i]? = some p) :
    ((frameAt k evs inp st).1.ps[i]?).map (·.ctr) = some (if p.ctr + 1 = src.period then 0 else p.ctr + 1) := by
  have hpp := applyAt_pos_ps k evs st; simp only [frameAt, phase2, quiet1]; rw [hpp.2, duePeriodic_get, hs]
  simp only [advPeriodic, List.getElem?_map, hp, Option.map_some]; by_cases h : p.ctr + 1 = src.period <;> simp [h]

/-- The number of times source `i` runs its step in a call of `n` frames: once after every frame at which its
counter reaches its period (phase 2 of `frameAt`). -/
def srcRuns {σ In Out Ev : Type} (k : Kernel σ In Out Ev) (evs : List (Nat × Ev)) (inp : Nat → In) (i : Nat) :
    Nat → Sched σ In → Nat
  | 0, _ => 0
  | n + 1, st =>
    (match k.periodic[i]?, st.ps[i]? with
     | some src, some p => if p.ctr + 1 = src.period then 1 else 0
     | _, _ => 0) + srcRuns k evs inp i n (frameAt k evs inp st).1

/-- `completions_count`: from a well-formed state, source `i` with period `B` and counter `c` runs its step
exactly `(c + n) / B` times in a call of `n` frames (the number of its periodic cuts, `blocks_partition`), and
ends the call with counter `(c + n) % B`. -/
theorem completions_count {σ In Out Ev : Type} (k : Kernel σ In Out Ev) (evs : List (Nat × Ev)) (inp : Nat → In)
    (i : Nat) (src : Periodic σ In) (hs : k.periodic[i]? = some src) :
    ∀ n (st : Sched σ In) (p : PState In), SchedOk k st → st.ps[i]? = some p →
      srcRuns k evs inp i n st = (periodicCuts src.period p.ctr n).length ∧
      ((runCall k evs inp n st).1.ps[i]?).map (·.ctr) = some ((p.ctr + n) % src.period) := by
  intro n; induction n with
  | zero =>
    intro st p hok hp; have hlt := ctrLt_get k.periodic st.ps i src p hok.2.2.1 hs hp
    rw [periodicCuts_length src.period p.ctr hlt 0]; simp only [srcRuns, runCall, hp, Option.map_some, Nat.add_zero]
    rw [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]; exact .intro rfl rfl
  | succ n ih =>
    intro st p hok hp; have hlt := ctrLt_get k.periodic st.ps i src p hok.2.2.1 hs hp
    have hB : 0 < src.period := by omega
    have hc := frameAt_ctr k evs inp st i src p hs hp
    obtain ⟨p', hp', hc'⟩ : ∃ p', (frameAt k evs inp st).1.ps[i]? = some p' ∧
        p'.ctr = (if p.ctr + 1 = src.period then 0 else p.ctr + 1) := by
      cases h : (frameAt k evs inp st).1.ps[i]? with
      | none => rw [h] at hc; simp at hc
      | some q => rw [h] at hc; simp only [Option.map_some, Option.some.injEq] at hc; exact .intro q (.intro rfl hc)
    obtain ⟨r1, r2⟩ := ih (frameAt k evs inp st).1 p' (schedOk_frameAt k evs inp st hok) hp'
    have hlt' := ctrLt_get k.periodic _ i src p' (schedOk_frameAt k evs inp st hok).2.2.1 hs hp'
    rw [periodicCuts_length src.period p'.ctr hlt' n] at r1; rw [periodicCuts_length src.period p.ctr hlt (n + 1)]
    simp only [srcRuns, hs, hp]; rw [runCall_succ, r1, r2, hc']; by_cases h : p.ctr + 1 = src.period
    · simp only [h, ite_true]
      have e1 : p.ctr + (n + 1) = n + src.period := by omega
      rw [e1, Nat.add_div_right n hB, Nat.add_mod_right, Nat.zero_add]; exact .intro (by omega) rfl
    · simp only [h, ite_false]
      have e1 : p.ctr + (n + 1) = p.ctr + 1 + n := by omega
      rw [e1]; exact .intro (by omega) rfl

/-- `cost_blocks_run`: the step executions of source `i` in a call of `n` frames from a well-formed state, each an
execution of its step program, cost at most `((n + B - 1) / B + 1) * bound step` together. -/
theorem cost_blocks_run {σ In Out Ev : Type} (k : Kernel σ In Out Ev) (evs : List (Nat × Ev)) (inp : Nat → In)
    (i : Nat) (src : Periodic σ In) (hs : k.periodic[i]? = some src) (n : Nat) (st : Sched σ In) (p : PState In)
    (hok : SchedOk k st) (hp : st.ps[i]? = some p) (step : Prog) (cs : List Nat)
    (hlen : cs.length = srcRuns k evs inp i n st) (hrun : ∀ c ∈ cs, Runs step c) :
    cs.sum ≤ ((n + src.period - 1) / src.period + 1) * staticBound step := by
  have hlt := ctrLt_get k.periodic st.ps i src p hok.2.2.1 hs hp
  rw [(completions_count k evs inp i src hs n st p hok hp).1] at hlen
  exact cost_blocks_le src.period p.ctr n (by omega) hlt step cs hlen hrun

/-! ### Block buffers

The scheduler fills every source's buffer, frame by frame, with the record the fused frame steps deliver to the
block and control sources (`Kernel.tap`), so a block step sees the values its graph input had at the frames it
covers. Frames are absolute positions of a run from a fresh state (every counter 0 and every buffer empty, as at
the start of a stream); `split_invariant` carries the result across calls. -/

/-- Each source's buffer holds, in order, the records `f q` of the frames `q` since its last completion, all of
them at or after `lo`. -/
def BufOk {σ In : Type} (f : Nat → In) (lo pos : Nat) : List (Periodic σ In) → List (PState In) → Prop
  | _ :: ss, p :: pp =>
    lo + p.ctr ≤ pos ∧ p.buf = (List.range p.ctr).map (fun j => f (pos - p.ctr + j)) ∧ BufOk f lo pos ss pp
  | _, _ => True

/-- The periods and buffers that phase 2 hands to the steps of the sources at their period. -/
def dueBufs {σ In : Type} : List (Periodic σ In) → List (PState In) → List (Nat × List In)
  | s :: ss, p :: pp => (if p.ctr = s.period then [(s.period, p.buf)] else []) ++ dueBufs ss pp
  | _, _ => []

/-- Appending the current frame's record keeps a buffer equal to the frames since the last completion. -/
theorem buf_step {In : Type} (f : Nat → In) (pos c : Nat) (hc : c ≤ pos) :
    (List.range c).map (fun j => f (pos - c + j)) ++ [f pos] =
      (List.range (c + 1)).map (fun j => f (pos + 1 - (c + 1) + j)) := by
  rw [List.range_succ, List.map_append]; have h1 : pos + 1 - (c + 1) = pos - c := by omega
  have h2 : pos - c + c = pos := by omega
  simp [h1, h2]

/-- `block_step_frames`: when every buffer holds the records of the frames since its last completion, every block
or control step that runs after the frame at `pos` receives exactly the records of the frames `pos + 1 - B ..
pos`, in order, where `B` is its period. -/
theorem block_step_frames {σ In : Type} (f : Nat → In) (lo pos : Nat) :
    ∀ (srcs : List (Periodic σ In)) (ps : List (PState In)), BufOk f lo pos srcs ps →
      ∀ pb ∈ dueBufs srcs (advPeriodic (f pos) ps),
        pb.2 = (List.range pb.1).map (fun j => f (pos + 1 - pb.1 + j)) := by
  intro srcs; induction srcs with
  | nil => intro ps _ pb hpb; cases ps <;> simp [dueBufs] at hpb
  | cons src srcs ih =>
    intro ps h pb hpb; cases ps with
    | nil => simp [advPeriodic, dueBufs] at hpb
    | cons p pp =>
      obtain ⟨h1, h2, h3⟩ := h
      simp only [advPeriodic, List.map_cons, dueBufs, List.mem_append] at hpb; rcases hpb with hpb | hpb
      · by_cases hd : p.ctr + 1 = src.period
        . simp only [hd, ite_true, List.mem_singleton] at hpb; subst hpb; simp only; rw [h2,
            <- hd]; exact buf_step f pos p.ctr (by omega)
        . simp [hd] at hpb
      . exact ih pp h3 pb (by simpa [advPeriodic] using hpb)

/-- Phase 2 for sources keeps every buffer equal to the frames since its last completion. -/
theorem bufOk_due {σ In : Type} (f : Nat → In) (lo pos : Nat) :
    ∀ (srcs : List (Periodic σ In)) (ps : List (PState In)) (s : σ), BufOk f lo pos srcs ps →
      BufOk f lo pos srcs (duePeriodic srcs ps s).2 := by
  intro srcs; induction srcs with
  | nil => intro ps s _; cases ps <;> trivial
  | cons src srcs ih =>
    intro ps s h; cases ps with
    | nil => trivial
    | cons p pp =>
      obtain ⟨h1, h2, h3⟩ := h
      by_cases hd : p.ctr = src.period
      · simp only [duePeriodic, hd, decide_true, ite_true, BufOk]
        exact .intro (by omega) (.intro (by simp) (ih pp _ h3))
      · simp only [duePeriodic, hd, decide_false, Bool.false_eq_true, ite_false, BufOk]
        exact .intro h1 (.intro h2 (ih pp _ h3))

/-- Phase 1 for sources keeps every buffer equal to the frames since its last completion, one frame later. -/
theorem bufOk_adv {σ In : Type} (f : Nat → In) (lo pos : Nat) :
    ∀ (srcs : List (Periodic σ In)) (ps : List (PState In)), BufOk f lo pos srcs ps →
      BufOk f lo (pos + 1) srcs (advPeriodic (f pos) ps) := by
  intro srcs; induction srcs with
  | nil => intro ps _; cases ps <;> trivial
  | cons src srcs ih =>
    intro ps h; cases ps with
    | nil => trivial
    | cons p pp =>
      obtain ⟨h1, h2, h3⟩ := h
      simp only [advPeriodic, List.map_cons, BufOk]; refine .intro (by omega) (.intro ?_ (ih pp h3)); rw [h2]
      exact buf_step f pos p.ctr (by omega)

/-- The record the frame steps deliver at absolute frame `q` of the run from `st0`, after the events at `q`. -/
def tapAt {σ In Out Ev : Type} (k : Kernel σ In Out Ev) (evs : List (Nat × Ev)) (inp : Nat → In)
    (st0 : Sched σ In) (q : Nat) : In :=
  k.tap (applyAt k evs (runCall k evs inp (q - st0.pos) st0).1).dsp (inp q)
    (progs (applyAt k evs (runCall k evs inp (q - st0.pos) st0).1).fs)

/-- Fresh scheduler entries: every counter 0 and every buffer empty. -/
def Fresh {In : Type} (ps : List (PState In)) : Prop := ∀ p ∈ ps, p.ctr = 0 ∧ p.buf = []

/-- Fresh entries hold no frames. -/
theorem bufOk_fresh {σ In : Type} (f : Nat → In) (pos : Nat) :
    ∀ (srcs : List (Periodic σ In)) (ps : List (PState In)), Fresh ps → BufOk f pos pos srcs ps := by
  intro srcs; induction srcs with
  | nil => intro ps _; cases ps <;> trivial
  | cons src srcs ih =>
    intro ps h; cases ps with
    | nil => trivial
    | cons p pp =>
      obtain ⟨h1, h2⟩ := h p List.mem_cons_self
      simp only [BufOk, h1, h2]
      exact .intro (by omega) (.intro (by simp) (ih pp (fun x hx => h x (List.mem_cons_of_mem p hx))))

/-- The last frame of a call of `n + 1` frames. -/
theorem runCall_snoc {σ In Out Ev : Type} (k : Kernel σ In Out Ev) (evs : List (Nat × Ev)) (inp : Nat → In)
    (n : Nat) (st : Sched σ In) :
    (runCall k evs inp (n + 1) st).1 = (frameAt k evs inp (runCall k evs inp n st).1).1 := by
  rw [runCall_add]; simp [runCall]

/-- `block_inputs`: in a run from a fresh state, after every frame each buffer holds the records the frame steps
delivered at the frames since its source's last completion, all of them frames of the run. -/
theorem block_inputs {σ In Out Ev : Type} (k : Kernel σ In Out Ev) (evs : List (Nat × Ev)) (inp : Nat → In)
    (st0 : Sched σ In) (hf : Fresh st0.ps) :
    ∀ n, BufOk (tapAt k evs inp st0) st0.pos (st0.pos + n) k.periodic (runCall k evs inp n st0).1.ps := by
  intro n; induction n with
  | zero => simpa [runCall] using bufOk_fresh (tapAt k evs inp st0) st0.pos k.periodic st0.ps hf
  | succ n ih =>
    have hpos := runCall_pos k evs inp n st0; have hpp := applyAt_pos_ps k evs (runCall k evs inp n st0).1
    have htap : k.tap (applyAt k evs (runCall k evs inp n st0).1).dsp
        (inp (applyAt k evs (runCall k evs inp n st0).1).pos) (progs (applyAt k evs (runCall k evs inp n st0).1).fs) =
        tapAt k evs inp st0 (st0.pos + n) := by unfold tapAt; rw [hpp.1, hpos, show st0.pos + n - st0.pos = n by omega]
    rw [runCall_snoc]; simp only [frameAt, phase2, quiet1]
    rw [htap, hpp.2, show st0.pos + (n + 1) = st0.pos + n + 1 by omega]
    exact bufOk_due _ _ _ _ _ _ (bufOk_adv _ _ _ _ _ ih)

/-- `block_step_run`: in a run from a fresh state, every block or control step that runs after frame
`st0.pos + n` receives exactly the records the frame steps delivered at the last `B` frames, in order, where `B`
is its period. -/
theorem block_step_run {σ In Out Ev : Type} (k : Kernel σ In Out Ev) (evs : List (Nat × Ev)) (inp : Nat → In)
    (st0 : Sched σ In) (hf : Fresh st0.ps) (n : Nat) :
    ∀ pb ∈ dueBufs k.periodic (advPeriodic (tapAt k evs inp st0 (st0.pos + n)) (runCall k evs inp n st0).1.ps),
      pb.2 = (List.range pb.1).map (fun j => tapAt k evs inp st0 (st0.pos + n + 1 - pb.1 + j)) :=
  block_step_frames (tapAt k evs inp st0) st0.pos (st0.pos + n) k.periodic _ (block_inputs k evs inp st0 hf n)

/-! ### Crossfade warm-up and starts -/

/-- The last `m` elements of a mapped range are the images of its last `min m n` indexes. -/
theorem lastN_range {α : Type} (f : Nat → α) (m n : Nat) :
    lastN m ((List.range n).map f) = (List.range (min m n)).map (fun j => f (n - min m n + j)) := by
  unfold lastN; apply List.ext_getElem; . simp; omega
  . intro j h1 h2; simp only [List.getElem_drop, List.getElem_map, List.getElem_range, List.length_map,
      List.length_range]; congr 1; omega

/-- `hist_run`: in a run from a state with no delivered records, the delivered records after `n` frames are the
records the frame steps delivered at those frames, in order. -/
theorem hist_run {σ In Out Ev : Type} (k : Kernel σ In Out Ev) (evs : List (Nat × Ev)) (inp : Nat → In)
    (st0 : Sched σ In) (h0 : st0.hist = []) :
    ∀ n, (runCall k evs inp n st0).1.hist = (List.range n).map (fun q => tapAt k evs inp st0 (st0.pos + q)) := by
  intro n; induction n with
  | zero => simp [runCall, h0]
  | succ n ih =>
    have hpos := runCall_pos k evs inp n st0; have hpp := applyAt_pos_ps k evs (runCall k evs inp n st0).1
    have hh : (applyAt k evs (runCall k evs inp n st0).1).hist = (runCall k evs inp n st0).1.hist := by simp [applyAt]
    have htap : k.tap (applyAt k evs (runCall k evs inp n st0).1).dsp
        (inp (applyAt k evs (runCall k evs inp n st0).1).pos) (progs (applyAt k evs (runCall k evs inp n st0).1).fs) =
        tapAt k evs inp st0 (st0.pos + n) := by unfold tapAt; rw [hpp.1, hpos, show st0.pos + n - st0.pos = n by omega]
    rw [runCall_snoc]; simp only [frameAt, phase2, quiet1]; rw [htap, hh, ih, List.range_succ, List.map_append]; simp

/-- The records phase 2 sees after the frame at `st0.pos + n` are the delivered records of `n + 1` frames. -/
theorem phase2_hist {σ In Out Ev : Type} (k : Kernel σ In Out Ev) (evs : List (Nat × Ev)) (inp : Nat → In)
    (st0 : Sched σ In) (n : Nat) :
    (quiet1 k inp (applyAt k evs (runCall k evs inp n st0).1)).1.hist = (runCall k evs inp (n + 1) st0).1.hist := by
  rw [runCall_snoc]; simp [frameAt, phase2]

/-- `fade_start_replays`: in a run from a state with no delivered records, a new instance of a crossfaded filter
that an event starts at frame `st0.pos + n` starts from the reset image and is warmed up over exactly the records
delivered at the last `min H n` frames, in order. A pending bank promoted at the boundary after that frame sees
the records of `n + 1` frames (`phase2_hist`), so it is warmed up over the last `min H (n + 1)`. -/
theorem fade_start_replays {σ In Out Ev : Type} (k : Kernel σ In Out Ev) (evs : List (Nat × Ev)) (inp : Nat → In)
    (st0 : Sched σ In) (h0 : st0.hist = []) (fd : Fade σ In) (n : Nat) (s : σ) :
    fd.start (runCall k evs inp n st0).1.hist s =
      ((List.range (min fd.H n)).map (fun j => tapAt k evs inp st0 (st0.pos + (n - min fd.H n + j)))).foldl fd.warm
        (fd.reset s) := by unfold Fade.start; rw [hist_run k evs inp st0 h0 n, lastN_range]

/-- The instances started so far, over all fades. -/
def startCount (fs : List FState) : Nat := (fs.map (·.starts)).sum

/-- The pending banks, over all fades. -/
def pendCount (fs : List FState) : Nat := (fs.map (fun f => if f.pending then 1 else 0)).sum

/-- One event's fade starts add at most one start or pending bank per fade. -/
theorem startFades_count {σ In : Type} (hist : List In) :
    ∀ (fds : List (Fade σ In)) (bs : List Bool) (fs : List FState) (s : σ),
      startCount (startFades fds hist bs fs s).2 + pendCount (startFades fds hist bs fs s).2 ≤
        startCount fs + pendCount fs + fs.length := by
  intro fds; induction fds with
  | nil => intro bs fs s; simp [startFades]
  | cons fd fds ih =>
    intro bs fs s; cases bs with
    | nil => cases fs <;> simp [startFades]
    | cons b bs =>
      cases fs with
      | nil => simp [startFades]
      | cons f ff =>
        cases b with
        | false => have := ih bs ff s; simp only [startFades, startCount, pendCount, List.map_cons, List.sum_cons,
            List.length_cons, Bool.false_and, Bool.false_eq_true, ite_false] at this |-; omega
        | true =>
          cases hfa : f.active with
          | true =>
            have := ih bs ff s
            simp only [startFades, startCount, pendCount, List.map_cons, List.sum_cons, List.length_cons, hfa,
              Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false, ite_true] at this ⊢
            split <;> omega
          | false =>
            have := ih bs ff (fd.start hist s)
            simp only [startFades, startCount, pendCount, List.map_cons, List.sum_cons, List.length_cons, hfa,
              Bool.not_false, Bool.and_self, Bool.false_eq_true, ite_false, ite_true] at this ⊢
            split <;> omega

/-- Phase 2 for fades turns a pending bank into a start: the starts and pending banks do not grow. -/
theorem dueFades_count {σ In : Type} (hist : List In) :
    ∀ (fds : List (Fade σ In)) (fs : List FState) (s : σ),
      startCount (dueFades fds hist fs s).2 + pendCount (dueFades fds hist fs s).2 ≤ startCount fs + pendCount fs := by
  intro fds; induction fds with
  | nil => intro fs s; cases fs <;> simp [dueFades]
  | cons fd fds ih =>
    intro fs s; cases fs with
    | nil => simp [dueFades]
    | cons f ff =>
      have := fun s' => ih ff s'
      cases hhit : (f.active && decide (f.prog = fd.len)) with
      | true => have h1 := this (if f.pending then fd.start hist (fd.retire s) else fd.retire s); simp only [dueFades,
          hhit, ite_true, startCount, pendCount, List.map_cons, List.sum_cons] at h1 |-; split <;> simp_all <;> omega
      | false => have h1 := this s; simp only [dueFades, hhit, Bool.false_eq_true, ite_false, startCount, pendCount,
          List.map_cons, List.sum_cons] at h1 |-; omega

/-- Phase 1 for fades keeps the starts and pending banks. -/
theorem advFades_count (fs : List FState) :
    startCount (advFades fs) = startCount fs ∧ pendCount (advFades fs) = pendCount fs := by
  unfold startCount pendCount advFades; rw [List.map_map, List.map_map]; constructor
  . congr 1; apply List.map_congr_left; intro f _; simp only [Function.comp]; split <;> rfl
  . congr 1; apply List.map_congr_left; intro f _; simp only [Function.comp]; split <;> rfl

/-- Starting fades keeps one entry per fade. -/
theorem startFades_length {σ In : Type} (hist : List In) :
    ∀ (fds : List (Fade σ In)) (bs : List Bool) (fs : List FState) (s : σ),
      (startFades fds hist bs fs s).2.length = fs.length := by
  intro fds; induction fds with
  | nil => intro bs fs s; simp [startFades]
  | cons fd fds ih =>
    intro bs fs s; cases bs with
    | nil => cases fs <;> simp [startFades]
    | cons b bs =>
      cases fs with
      | nil => simp [startFades]
      | cons f ff => simp only [startFades, List.length_cons]; rw [ih]

/-- Applying the events of one frame adds at most one start or pending bank per fade per event. -/
theorem applyAt_count {σ In Out Ev : Type} (k : Kernel σ In Out Ev) (evs : List (Nat × Ev)) (st : Sched σ In) :
    startCount (applyAt k evs st).fs + pendCount (applyAt k evs st).fs ≤
      startCount st.fs + pendCount st.fs + st.fs.length * (evs.filter (fun e => decide (e.1 = st.pos))).length := by
  unfold applyAt; simp only; generalize evs.filter (fun e => decide (e.1 = st.pos)) = l
  suffices ∀ (l : List (Nat × Ev)) (acc : σ × List FState), acc.2.length = st.fs.length →
      startCount (l.foldl (fun acc e => let x := k.event acc.1 e.2; startFades k.fades st.hist x.2 acc.2 x.1) acc).2 +
        pendCount (l.foldl (fun acc e => let x := k.event acc.1 e.2; startFades k.fades st.hist x.2 acc.2 x.1) acc).2 ≤
      startCount acc.2 + pendCount acc.2 + st.fs.length * l.length by exact this l (st.dsp, st.fs) rfl
  intro l; induction l with
  | nil => intro acc _; simp
  | cons e es ih =>
    intro acc hlen; simp only [List.foldl_cons, List.length_cons]
    have h1 := startFades_count st.hist k.fades (k.event acc.1 e.2).2 acc.2 (k.event acc.1 e.2).1
    have hl : (startFades k.fades st.hist (k.event acc.1 e.2).2 acc.2 (k.event acc.1 e.2).1).2.length =
        st.fs.length := by rw [startFades_length]; exact hlen
    have h2 := ih _ hl; rw [hlen] at h1; rw [Nat.mul_succ]; exact Nat.le_trans h2 (by omega)

/-- A call's events stamped in `[lo, lo + n + 1)` are those stamped `lo` and those stamped in `[lo + 1, lo + 1 + n)`. -/
theorem filter_window_succ {Ev : Type} (lo n : Nat) :
    ∀ (evs : List (Nat × Ev)),
      (evs.filter (fun e => decide (lo ≤ e.1 ∧ e.1 < lo + (n + 1)))).length =
        (evs.filter (fun e => decide (e.1 = lo))).length +
          (evs.filter (fun e => decide (lo + 1 ≤ e.1 ∧ e.1 < lo + 1 + n))).length := by
  intro evs; induction evs with
  | nil => simp
  | cons e es ih =>
    by_cases h1 : e.1 = lo
    . rw [List.filter_cons_of_pos (by simp; omega), List.filter_cons_of_pos (by simp; omega),
        List.filter_cons_of_neg (by simp; omega)]; simp only [List.length_cons]; omega
    · by_cases h2 : lo + 1 ≤ e.1 ∧ e.1 < lo + 1 + n
      . rw [List.filter_cons_of_pos (by simp; omega), List.filter_cons_of_neg (by simp; omega),
          List.filter_cons_of_pos (by simp; omega)]; simp only [List.length_cons]; omega
      . rw [List.filter_cons_of_neg (by simp; omega), List.filter_cons_of_neg (by simp; omega),
          List.filter_cons_of_neg (by simp; omega)]; exact ih

/-- `starts_count`: over a call of `n` frames, the crossfade instances started (by events and by promoted pending
banks) are at most the pending banks at the call start plus one per fade for every event the call applies. -/
theorem starts_count {σ In Out Ev : Type} (k : Kernel σ In Out Ev) (evs : List (Nat × Ev)) (inp : Nat → In) :
    ∀ n (st : Sched σ In),
      startCount (runCall k evs inp n st).1.fs + pendCount (runCall k evs inp n st).1.fs ≤
        startCount st.fs + pendCount st.fs +
          st.fs.length * (evs.filter (fun e => decide (st.pos ≤ e.1 ∧ e.1 < st.pos + n))).length := by
  intro n; induction n with
  | zero => intro st; simp [runCall]
  | succ n ih =>
    intro st; rw [runCall_succ]; have hf := frameAt_pos k evs inp st; have h1 := ih (frameAt k evs inp st).1
    have hlen : (frameAt k evs inp st).1.fs.length = st.fs.length := by
      simp only [frameAt, phase2, quiet1]; rw [dueFades_length]; simp only [advFades, List.length_map]; unfold applyAt
      simp only; generalize evs.filter (fun e => decide (e.1 = st.pos)) = l
      suffices ∀ (l : List (Nat × Ev)) (acc : σ × List FState), acc.2.length = st.fs.length →
          (l.foldl (fun acc e => let x := k.event acc.1 e.2; startFades k.fades st.hist x.2 acc.2 x.1) acc).2.length =
            st.fs.length by exact this l (st.dsp, st.fs) rfl
      intro l; induction l with
      | nil => intro acc h; exact h
      | cons e es ihl => intro acc h; simp only [List.foldl_cons]; exact ihl _ (by rw [startFades_length]; exact h)
    have hframe : startCount (frameAt k evs inp st).1.fs + pendCount (frameAt k evs inp st).1.fs ≤
        startCount st.fs + pendCount st.fs + st.fs.length * (evs.filter (fun e => decide (e.1 = st.pos))).length := by
      have ha := applyAt_count k evs st
      have hd := dueFades_count (quiet1 k inp (applyAt k evs st)).1.hist k.fades
        (advFades (applyAt k evs st).fs) (quiet1 k inp (applyAt k evs st)).1.dsp
      have hq := advFades_count (applyAt k evs st).fs; simp only [frameAt, phase2]; simp only [quiet1] at hd |-; omega
    rw [hlen, hf] at h1; have hw := filter_window_succ st.pos n evs; rw [hw, Nat.mul_add]; dsimp only; omega

/-- `cost_starts_run`: the warm-ups a call runs, each an execution of the start program, cost at most the pending
banks at the call start plus one per fade for every event the call applies, times the start program's bound. -/
theorem cost_starts_run {σ In Out Ev : Type} (k : Kernel σ In Out Ev) (evs : List (Nat × Ev)) (inp : Nat → In)
    (n : Nat) (st : Sched σ In) (start : Prog) (cs : List Nat)
    (hlen : cs.length = startCount (runCall k evs inp n st).1.fs - startCount st.fs) (hrun : ∀ c ∈ cs, Runs start c) :
    cs.sum ≤ (pendCount st.fs + st.fs.length *
      (evs.filter (fun e => decide (st.pos ≤ e.1 ∧ e.1 < st.pos + n))).length) * staticBound start := by
  have h1 := sum_le_length_mul cs (staticBound start) (fun c hc => cost_le_bound (hrun c hc))
  have h2 := starts_count k evs inp n st
  have h3 : cs.length ≤ pendCount st.fs + st.fs.length *
      (evs.filter (fun e => decide (st.pos ≤ e.1 ∧ e.1 < st.pos + n))).length := by omega
  exact Nat.le_trans h1 (Nat.mul_le_mul_right _ h3)

/-! ## Ring arithmetic (design section 5.5)

The event ring has `2^c` slots (`4 ≤ c ≤ 12`) and free-running 32-bit producer and consumer counters.
Occupancy is `(prod - cons) mod 2^32`, and a counter's slot is `counter & (2^c - 1)`. -/

/-- A ring capacity exponent the design admits. -/
def CapOk (c : Nat) : Prop := 4 ≤ c ∧ c ≤ 12

/-- The slot a counter names. -/
def slotOf (c : Nat) (x : BitVec 32) : Nat := (x &&& maskWord c).toNat

/-- Occupancy of the ring. -/
def occ (prod cons : BitVec 32) : Nat := (prod - cons).toNat

/-- `ring_wrap_ok`: the slot of `x + i` is the slot of `x` advanced by `i` modulo the capacity, across the
`2^32` wraparound of the counter, because `2^c` divides `2^32`. -/
theorem ring_wrap_ok (c : Nat) (hc : CapOk c) (x : BitVec 32) (i : Nat) :
    slotOf c (x + BitVec.ofNat 32 i) = (slotOf c x + i) % 2 ^ c := by
  have hk : c <= 30 := by unfold CapOk at hc; omega
  have hdvd : 2 ^ c ∣ 2 ^ 32 := Nat.pow_dvd_pow 2 (by unfold CapOk at hc; omega)
  unfold slotOf
  rw [mask_toNat c hk, mask_toNat c hk, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod x.toNat (i % 2 ^ 32), Nat.mod_mod_of_dvd _ hdvd,
    ← Nat.add_mod, Nat.add_mod (x.toNat % 2 ^ c) i, Nat.mod_mod, ← Nat.add_mod]

/-- One ring operation: a producer push of `n` events, or a consumer release of `k` slots. -/
inductive RingOp where
  | push (n : Nat)
  | pop (k : Nat)

/-- Ring counters. -/
structure RingState where
  prod : BitVec 32
  cons : BitVec 32

/-- An operation is permitted by the protocol: a push needs `n` free slots, a release at most the occupancy. -/
def RingOp.ok (c : Nat) (s : RingState) : RingOp → Prop
  | .push n => occ s.prod s.cons + n ≤ 2 ^ c
  | .pop k => k ≤ occ s.prod s.cons

/-- The effect of an operation on the counters. -/
def RingOp.apply (s : RingState) : RingOp → RingState
  | .push n => { s with prod := s.prod + BitVec.ofNat 32 n }
  | .pop k => { s with cons := s.cons + BitVec.ofNat 32 k }

/-- Occupancy after a permitted push grows by exactly `n`. -/
theorem occ_push (c : Nat) (hc : CapOk c) (s : RingState) (n : Nat) (h : occ s.prod s.cons + n ≤ 2 ^ c) :
    occ (s.prod + BitVec.ofNat 32 n) s.cons = occ s.prod s.cons + n := by
  have hcap : 2 ^ c <= 2 ^ 12 := Nat.pow_le_pow_right (by decide) (by unfold CapOk at hc; omega); have hp := s.prod.isLt
  have hq := s.cons.isLt; simp only [occ, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at h |-; omega

/-- Occupancy after a permitted release shrinks by exactly `k`. -/
theorem occ_pop (s : RingState) (k : Nat) (h : k ≤ occ s.prod s.cons) :
    occ s.prod (s.cons + BitVec.ofNat 32 k) = occ s.prod s.cons - k := by
  have hp := s.prod.isLt; have hq := s.cons.isLt
  simp only [occ, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at h |-; omega

/-- Apply a trace of operations left to right. -/
def runTrace (s : RingState) : List RingOp → RingState
  | [] => s
  | op :: ops => runTrace (op.apply s) ops

/-- Every operation of a trace is permitted in the state it meets. -/
def TraceOk (c : Nat) (s : RingState) : List RingOp → Prop
  | [] => True
  | op :: ops => op.ok c s ∧ TraceOk c (op.apply s) ops

/-- `ring_no_overflow`: over any trace of permitted pushes and releases that starts within capacity, the
occupancy never exceeds the capacity. -/
theorem ring_no_overflow (c : Nat) (hc : CapOk c) :
    ∀ (ops : List RingOp) (s : RingState), occ s.prod s.cons ≤ 2 ^ c → TraceOk c s ops →
      occ (runTrace s ops).prod (runTrace s ops).cons ≤ 2 ^ c := by
  intro ops; induction ops with
  | nil => intro s h _; exact h
  | cons op ops ih =>
    intro s h hok
    obtain ⟨hop, hrest⟩ := hok
    apply ih (op.apply s) _ hrest; cases op with
    | push n => simp only [RingOp.apply]; rw [occ_push c hc s n hop]; exact hop
    | pop k => simp only [RingOp.apply]; rw [occ_pop s k hop]; omega

/-! ## Modular time (design section 5.5)

Stream positions are frames modulo `2^32`. The drain computes `delta = (int32)(when - pos)`. -/

/-- `when_delta_ok`: while the absolute times are within `2^30` of each other, the 32-bit signed difference of
their wrapped encodings equals their true difference, so "due" and "future" decisions are correct across the
`2^32` wrap of `pos`. -/
theorem when_delta_ok (W P : Nat) (h1 : W ≤ P + 2 ^ 30) (h2 : P ≤ W + 2 ^ 30) :
    ((BitVec.ofNat 32 W) - (BitVec.ofNat 32 P)).toInt = (W : Int) - (P : Int) := by
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; split <;> omega

/-! ## Ring FIFO (design section 5.5)

The ring as seen by the consumer: slots indexed modulo the capacity `N`, with absolute producer and consumer
counts. `ring_wrap_ok` connects these absolute counts to the 32-bit counters the code uses. A batch push is a
sequence of single-record writes followed by one publish; the consumer sees only published records, so single
pushes model it. -/

/-- The ring: capacity, slot memory, and absolute producer and consumer counts. -/
structure Ring (α : Type) where
  N : Nat
  mem : Nat → α
  P : Nat
  C : Nat

/-- The records a consumer would read, oldest first. -/
def contents {α : Type} (r : Ring α) : List α :=
  (List.range (r.P - r.C)).map (fun j => r.mem ((r.C + j) % r.N))

/-- Producer write of one record into the slot of `P`, then publish. -/
def push1 {α : Type} (r : Ring α) (x : α) : Ring α :=
  { r with mem := fun s => if s = r.P % r.N then x else r.mem s, P := r.P + 1 }

/-- Consumer release of one record. -/
def pop1 {α : Type} (r : Ring α) : Ring α := { r with C := r.C + 1 }

/-- Distinct counts less than `N` apart name distinct slots. -/
theorem slot_ne (N x d : Nat) (hd : 0 < d) (hdN : d < N) : (x + d) % N ≠ x % N := by
  intro h; have h1 := Nat.sub_mod_eq_zero_of_mod_eq h; have h2 : x + d - x = d := by omega
  rw [h2, Nat.mod_eq_of_lt hdN] at h1; omega

/-- A permitted push appends the record to the consumer's view. -/
theorem contents_push1 {α : Type} (r : Ring α) (x : α) (hle : r.C ≤ r.P) (hfree : r.P - r.C < r.N) :
    contents (push1 r x) = contents r ++ [x] := by
  unfold contents push1; simp only; have hlen : r.P + 1 - r.C = (r.P - r.C) + 1 := by omega
  rw [hlen, List.range_succ, List.map_append]; congr 1
  · apply List.map_congr_left
    intro j hj; rw [List.mem_range] at hj; have hne := slot_ne r.N (r.C + j) (r.P - (r.C + j)) (by omega) (by omega)
    have heq : r.C + j + (r.P - (r.C + j)) = r.P := by omega
    rw [heq] at hne; simp only [Ne.symm hne, ite_false]
  · simp only [List.map_cons, List.map_nil]
    have heq : r.C + (r.P - r.C) = r.P := by omega
    rw [heq]; simp

/-- A permitted release drops the oldest record from the consumer's view. -/
theorem contents_pop1 {α : Type} (r : Ring α) (hne : r.C < r.P) :
    contents r = r.mem (r.C % r.N) :: contents (pop1 r) := by
  unfold contents pop1; simp only; have hlen : r.P - r.C = (r.P - (r.C + 1)) + 1 := by omega
  rw [hlen, List.range_succ_eq_map, List.map_cons, List.map_map]; simp only [Nat.add_zero, List.cons.injEq, true_and]
  apply List.map_congr_left; intro j _; simp only [Function.comp]; have h : r.C + (j + 1) = r.C + 1 + j := by omega
  simp only [Nat.succ_eq_add_one, h]

/-- One ring operation of the FIFO model. -/
inductive FifoOp (α : Type) where
  | push (x : α)
  | pop

/-- Run a trace, collecting the records the consumer read. -/
def runFifo {α : Type} : Ring α → List (FifoOp α) → Ring α × List α
  | r, [] => (r, [])
  | r, .push x :: ops => runFifo (push1 r x) ops
  | r, .pop :: ops =>
    let q := runFifo (pop1 r) ops
    (q.1, r.mem (r.C % r.N) :: q.2)

/-- The records a trace pushes. -/
def pushed {α : Type} : List (FifoOp α) → List α
  | [] => []
  | .push x :: ops => x :: pushed ops
  | .pop :: ops => pushed ops

/-- Every operation of a trace is permitted: a push needs a free slot, a release a published record. -/
def FifoOk {α : Type} : Ring α → List (FifoOp α) → Prop
  | _, [] => True
  | r, .push x :: ops => r.P - r.C < r.N ∧ FifoOk (push1 r x) ops
  | r, .pop :: ops => r.C < r.P ∧ FifoOk (pop1 r) ops

/-- `ring_fifo`: over any permitted trace, the records read, followed by the records still in the ring, are the
records that were in the ring followed by the records pushed, in order. -/
theorem ring_fifo {α : Type} :
    ∀ (ops : List (FifoOp α)) (r : Ring α), r.C ≤ r.P → FifoOk r ops →
      contents r ++ pushed ops = (runFifo r ops).2 ++ contents (runFifo r ops).1 := by
  intro ops; induction ops with
  | nil => intro r _ _; simp [runFifo, pushed]
  | cons op ops ih =>
    intro r hle hok; cases op with
    | push x =>
      obtain ⟨hfree, hrest⟩ := hok
      simp only [pushed, runFifo]; have := ih (push1 r x) (by simp only [push1]; omega) hrest
      rw [<- this, contents_push1 r x hle hfree]; simp
    | pop =>
      obtain ⟨hne, hrest⟩ := hok
      simp only [pushed, runFifo]; have := ih (pop1 r) (by simp only [pop1]; omega) hrest; rw [contents_pop1 r hne]
      simp only [List.cons_append]; rw [this]

/-! ### The ring protocol

A producer batch writes every record into the slots after `P`, which the consumer cannot see, and then publishes
them with one store of `P + n`. A drain copies the records of its snapshot prefix and then releases the slots it
consumed with one store of `C + k`. -/

/-- Write records into the slots of `P, P + 1, ...` without publishing them. -/
def writes {α : Type} (N : Nat) : (Nat → α) → Nat → List α → (Nat → α)
  | mem, _, [] => mem
  | mem, P, x :: xs => writes N (fun s => if s = P % N then x else mem s) (P + 1) xs

/-- A producer batch: write every record, then publish them all with one store of `P + n`. -/
def pushN {α : Type} (r : Ring α) (xs : List α) : Ring α :=
  { r with mem := writes r.N r.mem r.P xs, P := r.P + xs.length }

/-- A batch publish is a sequence of single-record publishes, so a batch appends its records in order. -/
theorem pushN_cons {α : Type} (r : Ring α) (x : α) (xs : List α) : pushN r (x :: xs) = pushN (push1 r x) xs := by
  simp only [pushN, push1, writes, List.length_cons]; congr 1; omega

/-- `contents_pushN`: a permitted batch publish appends its records to the consumer's view, in order. -/
theorem contents_pushN {α : Type} :
    ∀ (xs : List α) (r : Ring α), r.C ≤ r.P → r.P - r.C + xs.length ≤ r.N →
      contents (pushN r xs) = contents r ++ xs := by
  intro xs; induction xs with
  | nil => intro r _ _; simp [pushN, writes]
  | cons x xs ih => intro r hle hfree; rw [pushN_cons,
      ih (push1 r x) (by simp only [push1]; omega) (by simp only [push1, List.length_cons] at *; omega),
      contents_push1 r x hle (by simp only [List.length_cons] at hfree; omega)]; simp

/-- Writes leave every slot they do not name unchanged. -/
theorem writes_at {α : Type} (N : Nat) (s : Nat) :
    ∀ (xs : List α) (mem : Nat → α) (P : Nat), (∀ j, j < xs.length → (P + j) % N ≠ s) →
      writes N mem P xs s = mem s := by
  intro xs; induction xs with
  | nil => intro mem P _; rfl
  | cons x xs ih =>
    intro mem P h; simp only [writes]
    rw [ih _ (P + 1) (fun j hj => by
      have := h (j + 1) (by simp only [List.length_cons]; omega); rwa [show P + (j + 1) = P + 1 + j by omega] at this)]
    have h0 := h 0 (by simp only [List.length_cons]; omega); rw [Nat.add_zero] at h0; simp only [Ne.symm h0, ite_false]

/-- `writes_invisible`: unpublished writes after `P` never change what the consumer can see. -/
theorem writes_invisible {α : Type} (xs : List α) (r : Ring α) (hle : r.C ≤ r.P)
    (hfree : r.P - r.C + xs.length ≤ r.N) :
    contents { r with mem := writes r.N r.mem r.P xs } = contents r := by
  unfold contents; simp only; apply List.map_congr_left; intro i hi; rw [List.mem_range] at hi; apply writes_at
  intro j hj heq; have hne := slot_ne r.N (r.C + i) (r.P + j - (r.C + i)) (by omega) (by omega)
  have h2 : r.C + i + (r.P + j - (r.C + i)) = r.P + j := by omega
  rw [h2] at hne; exact hne heq

/-- `contents_release`: a release of `k` published slots drops the `k` oldest records from the consumer's view. -/
theorem contents_release {α : Type} (r : Ring α) (k : Nat) (hk : k ≤ r.P - r.C) :
    contents { r with C := r.C + k } = (contents r).drop k := by
  unfold contents; simp only; have hlen : r.P - r.C = k + (r.P - (r.C + k)) := by omega
  rw [hlen, List.range_add, List.map_append, List.drop_append_of_le_length (by simp)]
  rw [List.drop_of_length_le (by simp), List.nil_append, List.map_map]; apply List.map_congr_left; intro j _
  simp only [Function.comp]
  congr 2
  omega

/-- The protocol state: the ring, the consumer's snapshot of `P`, and the number of slots it copied and has not
released yet. -/
structure Proto (α : Type) where
  ring : Ring α
  S : Nat
  K : Nat

/-- One step of the ring protocol, in any interleaving of the two roles: a producer batch (write every record, then
publish them with one store of `P + n`); the consumer's snapshot (a load of `P`); a copy of the `k` oldest records
of the snapshot prefix; and a release of the copied slots with one store of `C + K`. -/
inductive ProtoOp (α : Type) where
  | publish (xs : List α)
  | snapshot
  | copy (k : Nat)
  | release

/-- Run protocol steps, collecting the records the consumer copied. -/
def runProto {α : Type} : Proto α → List (ProtoOp α) → Proto α × List α
  | s, [] => (s, [])
  | s, .publish xs :: ops => runProto { s with ring := pushN s.ring xs } ops
  | s, .snapshot :: ops => runProto { s with S := s.ring.P } ops
  | s, .copy k :: ops =>
    let q := runProto { s with K := k } ops
    (q.1, (contents s.ring).take k ++ q.2)
  | s, .release :: ops => runProto { ring := { s.ring with C := s.ring.C + s.K }, S := s.S, K := 0 } ops

/-- Every step is permitted: a batch needs room for all of its records (the slots copied but not released still
count), and a copy needs the previous copy released and takes only records of its snapshot prefix. -/
def ProtoOk {α : Type} : Proto α → List (ProtoOp α) → Prop
  | _, [] => True
  | s, .publish xs :: ops => s.ring.P - s.ring.C + xs.length ≤ s.ring.N ∧ ProtoOk { s with ring := pushN s.ring xs } ops
  | s, .snapshot :: ops => ProtoOk { s with S := s.ring.P } ops
  | s, .copy k :: ops => s.K = 0 ∧ s.ring.C + k ≤ s.S ∧ ProtoOk { s with K := k } ops
  | s, .release :: ops => ProtoOk { ring := { s.ring with C := s.ring.C + s.K }, S := s.S, K := 0 } ops

/-- The protocol invariant: the copied slots lie inside the snapshot prefix, the snapshot inside the published
prefix, and occupancy within the capacity. -/
def ProtoInv {α : Type} (s : Proto α) : Prop :=
  s.ring.C + s.K ≤ s.S ∧ s.S ≤ s.ring.P ∧ s.ring.P - s.ring.C ≤ s.ring.N

/-- The records a protocol trace publishes, in order. -/
def published {α : Type} : List (ProtoOp α) → List α
  | [] => []
  | .publish xs :: ops => xs ++ published ops
  | .snapshot :: ops => published ops
  | .copy _ :: ops => published ops
  | .release :: ops => published ops

/-- `ring_protocol`: over any permitted interleaving of producer batches, snapshots, copies, and releases, the
records the consumer copied, followed by the records it has not copied yet, are the records it had not copied
before, followed by every batch in order (FIFO). A copy takes only records published before its snapshot, even
when batches are published between the snapshot and the copy or between the copy and the release; the invariant
holds throughout, so occupancy never exceeds the capacity; and the 32-bit counters of the code refine the
absolute counts (`occ_refines`, `slot_refines`). -/
theorem ring_protocol {α : Type} :
    ∀ (ops : List (ProtoOp α)) (s : Proto α), ProtoInv s → ProtoOk s ops →
      (contents s.ring).drop s.K ++ published ops =
        (runProto s ops).2 ++ (contents (runProto s ops).1.ring).drop (runProto s ops).1.K ∧
      ProtoInv (runProto s ops).1 ∧ (runProto s ops).1.ring.N = s.ring.N := by
  intro ops; induction ops with
  | nil => intro s h _; simp [runProto, published]; exact h
  | cons op ops ih =>
    intro s hinv hok
    obtain ⟨i1, i2, i3⟩ := hinv
    cases op with
    | publish xs =>
      obtain ⟨hfree, hrest⟩ := hok
      obtain ⟨r1, r2, r3⟩ := ih { s with ring := pushN s.ring xs }
        ⟨by simp only [pushN]; omega, by simp only [pushN]; omega, by simp only [pushN]; omega⟩ hrest
      simp only [published, runProto]; refine .intro ?_ (.intro r2 (by rw [r3]; rfl)); rw [<- r1]; simp only
      rw [contents_pushN xs s.ring (by omega) hfree, List.drop_append_of_le_length (by simp [contents]; omega),
        List.append_assoc]
    | snapshot =>
      obtain ⟨r1, r2, r3⟩ := ih { s with S := s.ring.P } ⟨by simp only; omega, by simp only; omega, i3⟩ hok
      simp only [published, runProto]; exact .intro r1 (.intro r2 r3)
    | copy k =>
      obtain ⟨hK, hk, hrest⟩ := hok
      obtain ⟨r1, r2, r3⟩ := ih { s with K := k } ⟨by simp only; omega, i2, i3⟩ hrest
      simp only [published, runProto]; refine .intro ?_ (.intro r2 r3)
      rw [List.append_assoc, <- r1, hK, List.drop_zero]; simp only; rw [<- List.append_assoc, List.take_append_drop]
    | release =>
      obtain ⟨r1, r2, r3⟩ := ih { ring := { s.ring with C := s.ring.C + s.K }, S := s.S, K := 0 }
        ⟨by simp only; omega, by simp only; omega, by simp only; omega⟩ hok
      simp only [published, runProto]; refine .intro ?_ (.intro r2 r3); rw [<- r1]; simp only [List.drop_zero]
      rw [contents_release s.ring s.K (by omega)]

/-- `occ_refines`: the 32-bit counters of the code give the absolute occupancy. -/
theorem occ_refines (P C : Nat) (hle : C ≤ P) (hlt : P - C < 2 ^ 32) :
    occ (BitVec.ofNat 32 P) (BitVec.ofNat 32 C) = P - C := by
  simp only [occ, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

/-- `slot_refines`: the slot the code computes from a 32-bit counter is the absolute count modulo the capacity. -/
theorem slot_refines (c : Nat) (hc : CapOk c) (x : Nat) : slotOf c (BitVec.ofNat 32 x) = x % 2 ^ c := by
  have hk : c <= 30 := by unfold CapOk at hc; omega
  have hdvd : 2 ^ c ∣ 2 ^ 32 := Nat.pow_dvd_pow 2 (by unfold CapOk at hc; omega)
  unfold slotOf; rw [mask_toNat c hk, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ hdvd]

/-! ## The drain (design section 5.5)

The drain examines the published prefix `[C, P)` one unit at a time, in a loop bounded by the budget `E`. The
batch grammar is an abstract predicate `Valid` and the classifier any function that is sound for it, so these
theorems hold for any grammar and any slot contents. A malformed unit's first slot is skipped and counted, at a
cost of one budget slot; a well-formed unit is in the future (draining stops), does not fit the remaining
budget (draining stops), or applies whole, every member at frame `max(last, clamp(delta, 0, F - 1))`. -/

/-- The classifier's verdict on the unit starting at a slot. -/
inductive Cls where
  | bad
  | good (size : Nat) (delta : Int)

/-- Why the drain stopped. -/
inductive Stop where
  | endOfPrefix
  | budget
  | noFit
  | future

/-- An applied unit: its first slot, its size, and the frame it applies at. -/
structure Applied where
  start : Nat
  size : Nat
  frame : Int

/-- The drain's result: applied units, every slot read, the stop reason, the consumer index to release, the
budget left, and the number of malformed slots skipped. -/
structure DrainOut where
  applied : List Applied
  reads : List Nat
  stop : Stop
  next : Nat
  left : Nat
  skipped : Nat

/-- The slot indexes of the window at `i`: at most `G` records, never past the published prefix end `P`. -/
def window (G P i : Nat) : List Nat := (List.range (min G (P - i))).map (fun j => i + j)

/-- The drain loop with `fuel` iterations, the remaining budget, and the last applied frame. A verdict whose unit
does not fit its window counts as malformed. -/
def drainLoop {R : Type} (cls : List R → Cls) (rec : Nat → R) (G P : Nat) (F : Int) :
    Nat → Nat → Nat → Int → DrainOut
  | 0, i, b, _ => ⟨[], [], .budget, i, b, 0⟩
  | fuel + 1, i, b, last =>
    if P ≤ i then ⟨[], [], .endOfPrefix, i, b, 0⟩
    else if b = 0 then ⟨[], [], .budget, i, 0, 0⟩
    else
      match cls ((window G P i).map rec) with
      | .bad =>
        let r := drainLoop cls rec G P F fuel (i + 1) (b - 1) last
        ⟨r.applied, window G P i ++ r.reads, r.stop, r.next, r.left, r.skipped + 1⟩
      | .good size delta =>
        if 0 < size ∧ size ≤ (window G P i).length then
          if F ≤ delta then ⟨[], window G P i, .future, i, b, 0⟩
          else if b < size then ⟨[], window G P i, .noFit, i, b, 0⟩
          else
            let fr := max last (clampInt 0 (F - 1) delta)
            let r := drainLoop cls rec G P F fuel (i + size) (b - size) fr
            ⟨⟨i, size, fr⟩ :: r.applied, window G P i ++ r.reads, r.stop, r.next, r.left, r.skipped⟩
        else
          let r := drainLoop cls rec G P F fuel (i + 1) (b - 1) last
          ⟨r.applied, window G P i ++ r.reads, r.stop, r.next, r.left, r.skipped + 1⟩

/-- Window indexes lie in `[i, P)`. -/
theorem window_bounds (G P i x : Nat) (hx : x ∈ window G P i) : i ≤ x ∧ x < P := by
  unfold window at hx; rw [List.mem_map] at hx
  obtain ⟨j, hj, hjx⟩ := hx
  rw [List.mem_range] at hj; have : j < P - i := Nat.lt_of_lt_of_le hj (Nat.min_le_right G (P - i)); omega

/-- The window's length. -/
theorem window_length (G P i : Nat) : (window G P i).length = min G (P - i) := by simp [window]

/-- Every fact the drain theorems state about one run, from consumer index `C` with budget `b`. -/
def DrainFacts {R : Type} (cls : List R → Cls) (rec : Nat → R) (G P : Nat) (F : Int)
    (C b : Nat) (o : DrainOut) : Prop :=
  -- reads stay inside the published prefix
  (∀ x ∈ o.reads, C ≤ x ∧ x < P) ∧
  -- the consumer index stays inside the prefix, and every consumed slot costs one budget slot
  C ≤ o.next ∧ o.next ≤ P ∧ o.next - C + o.left = b ∧
  -- applied units are whole, well-formed units inside `[C, next)`, at most `G` long, in order, disjoint
  (∀ a ∈ o.applied, ∃ delta, cls ((window G P a.start).map rec) = .good a.size delta ∧
      0 < a.size ∧ a.size ≤ G ∧ C ≤ a.start ∧ a.start + a.size ≤ o.next) ∧
  o.applied.Pairwise (fun a a' => a.start + a.size ≤ a'.start) ∧
  -- the stop reason holds at the stop position
  (match o.stop with
    | .endOfPrefix => o.next = P
    | .budget => True
    | .noFit => ∃ size delta, cls ((window G P o.next).map rec) = .good size delta ∧ 0 < size ∧
        size ≤ (window G P o.next).length ∧ delta < F ∧ o.left < size
    | .future => ∃ size delta, cls ((window G P o.next).map rec) = .good size delta ∧ 0 < size ∧
        size ≤ (window G P o.next).length ∧ F ≤ delta)

/-- `drain_facts`: from any consumer index inside the prefix, with any budget and any slot contents, the drain
reads only slots inside the published prefix; releases a consumer index inside `[C, P]`, having charged one
budget slot per consumed slot; applies only whole well-formed units of at most `G` records, in order and
disjoint, inside `[C, next)`; and stops at the end of the prefix, at the budget, at a well-formed unit that does
not fit the budget left, or at a well-formed future unit (`drain_within_prefix`, `malformed_skipped`, and
`group_atomic` are its parts). -/
theorem drain_facts {R : Type} (cls : List R → Cls) (rec : Nat → R) (G P : Nat) (F : Int) :
    ∀ fuel C b last, C ≤ P → DrainFacts cls rec G P F C b (drainLoop cls rec G P F fuel C b last) := by
  intro fuel; induction fuel with
  | zero => intro C b last hC; simp [drainLoop, DrainFacts]; omega
  | succ fuel ih =>
    intro C b last hC; by_cases hP : P <= C; . simp [drainLoop, hP, DrainFacts]; omega
    · by_cases hb : b = 0
      . simp [drainLoop, hP, hb, DrainFacts]; omega
      · cases hc : cls ((window G P C).map rec) with
        | bad =>
          obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := ih (C + 1) (b - 1) last (by omega)
          simp only [drainLoop, hP, hb, hc, reduceIte, DrainFacts]
          refine .intro ?_ (.intro (by omega) (.intro r3 (.intro (by omega) (.intro (fun a ha => ?_) (.intro r6 r7)))))
          · intro x hx
            rw [List.mem_append] at hx; rcases hx with hx | hx; . exact window_bounds G P C x hx
            . have := r1 x hx; omega
          · obtain ⟨d, h1, h2, h3, h4, h5⟩ := r5 a ha
            exact .intro d (.intro h1 (.intro h2 (.intro h3 (.intro (by omega) h5))))
        | good size delta =>
          by_cases hw : 0 < size /\ size <= (window G P C).length
          · have hwl := window_length G P C
            by_cases hf : F <= delta
            · have heq : drainLoop cls rec G P F (fuel + 1) C b last =
                  ⟨[], window G P C, .future, C, b, 0⟩ := by
                simp [drainLoop, hP, hb, hc, hw, hf]
              rw [heq]; simp only [DrainFacts]
              refine ⟨fun x hx => window_bounds G P C x hx, Nat.le_refl _, by omega, by omega,
                fun a ha => absurd ha List.not_mem_nil, List.Pairwise.nil, ?_⟩
              exact .intro size (.intro delta (.intro hc (.intro hw.1 (.intro hw.2 hf))))
            · by_cases hbs : b < size
              · have heq : drainLoop cls rec G P F (fuel + 1) C b last =
                    ⟨[], window G P C, .noFit, C, b, 0⟩ := by
                  simp [drainLoop, hP, hb, hc, hw, hf, hbs]
                rw [heq]; simp only [DrainFacts]
                refine ⟨fun x hx => window_bounds G P C x hx, Nat.le_refl _, by omega, by omega,
                  fun a ha => absurd ha List.not_mem_nil, List.Pairwise.nil, ?_⟩
                exact .intro size (.intro delta (.intro hc (.intro hw.1 (.intro hw.2 (.intro (by omega) hbs)))))
              · have hsz : C + size ≤ P := by omega
                obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ :=
                  ih (C + size) (b - size) (max last (clampInt 0 (F - 1) delta)) hsz
                have heq : drainLoop cls rec G P F (fuel + 1) C b last =
                    let r := drainLoop cls rec G P F fuel (C + size) (b - size) (max last (clampInt 0 (F - 1) delta))
                    ⟨⟨C, size, max last (clampInt 0 (F - 1) delta)⟩ :: r.applied, window G P C ++ r.reads, r.stop,
                      r.next, r.left, r.skipped⟩ := by
                  simp [drainLoop, hP, hb, hc, hw, hf, hbs]
                rw [heq]; simp only [DrainFacts]
                refine .intro ?_ (.intro (by omega) (.intro r3 (.intro (by omega) (.intro ?_ (.intro ?_ r7)))))
                · intro x hx
                  rw [List.mem_append] at hx; rcases hx with hx | hx; . exact window_bounds G P C x hx
                  . have := r1 x hx; omega
                · intro a ha
                  rw [List.mem_cons] at ha; rcases ha with ha | ha
                  · subst ha
                    refine .intro delta (.intro hc (.intro hw.1 (.intro ?_ (.intro (Nat.le_refl _) r2)))); dsimp only
                    omega
                  · obtain ⟨d, h1, h2, h3, h4, h5⟩ := r5 a ha
                    exact .intro d (.intro h1 (.intro h2 (.intro h3 (.intro (by omega) h5))))
                · rw [List.pairwise_cons]
                  refine .intro (fun a' ha' => ?_) r6
                  obtain ⟨_, _, _, _, h4, _⟩ := r5 a' ha'
                  exact h4
          · obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := ih (C + 1) (b - 1) last (by omega)
            simp only [drainLoop, hP, hb, hc, hw, reduceIte, DrainFacts]
            refine ⟨?_, by omega, r3, by omega, fun a ha => ?_, r6, r7⟩
            · intro x hx
              rw [List.mem_append] at hx; rcases hx with hx | hx; . exact window_bounds G P C x hx
              . have := r1 x hx; omega
            · obtain ⟨d, h1, h2, h3, h4, h5⟩ := r5 a ha
              exact .intro d (.intro h1 (.intro h2 (.intro h3 (.intro (by omega) h5))))

/-- `drain_budget_stop`: with fuel at least the budget, a budget stop means the whole budget was spent. -/
theorem drain_budget_stop {R : Type} (cls : List R → Cls) (rec : Nat → R) (G P : Nat) (F : Int) :
    ∀ fuel C b last, b ≤ fuel → (drainLoop cls rec G P F fuel C b last).stop = .budget →
      (drainLoop cls rec G P F fuel C b last).left = 0 := by
  intro fuel; induction fuel with
  | zero => intro C b last hb _; simp [drainLoop]; omega
  | succ fuel ih =>
    intro C b last hbf hs; by_cases hP : P <= C; . simp [drainLoop, hP] at hs
    · by_cases hb : b = 0
      . simp [drainLoop, hP, hb]
      · cases hc : cls ((window G P C).map rec) with
        | bad => simp only [drainLoop, hP, hb, hc, reduceIte] at hs |-; exact ih (C + 1) (b - 1) last (by omega) hs
        | good size delta =>
          by_cases hw : 0 < size /\ size <= (window G P C).length
          · by_cases hf : F ≤ delta
            . simp [drainLoop, hP, hb, hc, hw, hf] at hs
            · by_cases hbs : b < size
              . simp [drainLoop, hP, hb, hc, hw, hf, hbs] at hs
              · simp only [drainLoop, hP, hb, hc, hw, hf, hbs, ↓reduceIte, and_self] at hs ⊢
                exact ih (C + size) (b - size) _ (by omega) hs
          . simp only [drainLoop, hP, hb, hc, hw, reduceIte] at hs |-; exact ih (C + 1) (b - 1) last (by omega) hs

/-- `drain_skipped`: the consumed slots are the skipped malformed slots plus the records of the applied units. -/
theorem drain_skipped {R : Type} (cls : List R → Cls) (rec : Nat → R) (G P : Nat) (F : Int) :
    ∀ fuel C b last, C ≤ P →
      (drainLoop cls rec G P F fuel C b last).next - C =
        (drainLoop cls rec G P F fuel C b last).skipped +
          ((drainLoop cls rec G P F fuel C b last).applied.map (·.size)).sum := by
  intro fuel; induction fuel with
  | zero => intro C b last _; simp [drainLoop]
  | succ fuel ih =>
    intro C b last hC; by_cases hP : P <= C; . simp [drainLoop, hP]
    · by_cases hb : b = 0
      . simp [drainLoop, hP, hb]
      · cases hc : cls ((window G P C).map rec) with
        | bad =>
          have h := ih (C + 1) (b - 1) last (by omega)
          have hf := drain_facts cls rec G P F fuel (C + 1) (b - 1) last (by omega)
          simp only [drainLoop, hP, hb, hc, reduceIte]; have := hf.2.1; omega
        | good size delta =>
          by_cases hw : 0 < size /\ size <= (window G P C).length
          · by_cases hf : F ≤ delta
            . simp [drainLoop, hP, hb, hc, hw, hf]
            · by_cases hbs : b < size
              . simp [drainLoop, hP, hb, hc, hw, hf, hbs]
              · have hwl := window_length G P C
                have h := ih (C + size) (b - size) (max last (clampInt 0 (F - 1) delta)) (by omega)
                have hfa := drain_facts cls rec G P F fuel (C + size) (b - size)
                  (max last (clampInt 0 (F - 1) delta)) (by omega)
                simp only [drainLoop, hP, hb, hc, hw, hf, hbs, reduceIte, and_self, List.map_cons, List.sum_cons]
                have := hfa.2.1; omega
          · have h := ih (C + 1) (b - 1) last (by omega)
            have hf := drain_facts cls rec G P F fuel (C + 1) (b - 1) last (by omega)
            simp only [drainLoop, hP, hb, hc, hw, reduceIte]; have := hf.2.1; omega

/-- `applied_frames_monotone`: applied frames never decrease, start no earlier than the previous call's last
applied frame, and stay in `[0, F - 1]` when that frame does. -/
theorem applied_frames_monotone {R : Type} (cls : List R → Cls) (rec : Nat → R) (G P : Nat) (F : Int) :
    ∀ fuel C b last,
      (∀ a ∈ (drainLoop cls rec G P F fuel C b last).applied, last ≤ a.frame) ∧
      ((drainLoop cls rec G P F fuel C b last).applied.Pairwise (fun a a' => a.frame ≤ a'.frame)) ∧
      (0 ≤ last → last ≤ F - 1 →
        ∀ a ∈ (drainLoop cls rec G P F fuel C b last).applied, 0 ≤ a.frame ∧ a.frame ≤ F - 1) := by
  intro fuel; induction fuel with
  | zero => intro C b last; simp [drainLoop]
  | succ fuel ih =>
    intro C b last; by_cases hP : P <= C; . simp [drainLoop, hP]
    · by_cases hb : b = 0
      . simp [drainLoop, hP, hb]
      · cases hc : cls ((window G P C).map rec) with
        | bad => have := ih (C + 1) (b - 1) last; simp only [drainLoop, hP, hb, hc, reduceIte]; exact this
        | good size delta =>
          by_cases hw : 0 < size /\ size <= (window G P C).length
          · by_cases hf : F ≤ delta
            . simp [drainLoop, hP, hb, hc, hw, hf]
            · by_cases hbs : b < size
              . simp [drainLoop, hP, hb, hc, hw, hf, hbs]
              · obtain ⟨h1, h2, h3⟩ := ih (C + size) (b - size) (max last (clampInt 0 (F - 1) delta))
                simp only [drainLoop, hP, hb, hc, hw, hf, hbs, reduceIte, and_self]; refine .intro ?_ (.intro ?_ ?_)
                · intro a ha
                  rw [List.mem_cons] at ha; rcases ha with ha | ha; . subst ha; dsimp only; omega
                  . have := h1 a ha; omega
                . rw [List.pairwise_cons]; exact .intro (fun a ha => h1 a ha) h2
                · intro h0 hl a ha
                  have hcl : 0 ≤ clampInt 0 (F - 1) delta ∧ clampInt 0 (F - 1) delta ≤ F - 1 := by
                    unfold clampInt; split <;> (try split) <;> omega
                  rw [List.mem_cons] at ha; rcases ha with ha | ha; . subst ha; dsimp only; omega
                  . exact h3 (by omega) (by omega) a ha
          . have := ih (C + 1) (b - 1) last; simp only [drainLoop, hP, hb, hc, hw, reduceIte]; exact this

/-- The delta of the well-formed unit at slot `i`, if any. -/
def deltaAt {R : Type} (cls : List R → Cls) (rec : Nat → R) (G P i : Nat) : Option Int :=
  match cls ((window G P i).map rec) with
  | .good _ delta => some delta
  | .bad => none

/-- `drain_exact`: when producers stamp nondecreasing times and every unit is on time (never late, in this call),
every applied unit applies exactly at its own delta, so its absolute frame is `pos + delta = when`
(`when_delta_ok`), independent of how a stream is split into calls. The hypotheses concern only the slots of the
published prefix `[C, P)` the drain examines. -/
theorem drain_exact {R : Type} (cls : List R → Cls) (rec : Nat → R) (G P : Nat) (F : Int) :
    ∀ fuel C b last,
      (∀ i j d d', C ≤ i → i < j → j < P → deltaAt cls rec G P i = some d → deltaAt cls rec G P j = some d' →
        d ≤ d') →
      (∀ i d, C ≤ i → i < P → deltaAt cls rec G P i = some d → 0 ≤ d) →
      (∀ j d, C ≤ j → j < P → deltaAt cls rec G P j = some d → last ≤ d) →
      ∀ a ∈ (drainLoop cls rec G P F fuel C b last).applied, deltaAt cls rec G P a.start = some a.frame := by
  intro fuel; induction fuel with
  | zero => intro C b last _ _ _ a ha; simp [drainLoop] at ha
  | succ fuel ih =>
    intro C b last hmono hlate hlast a ha; by_cases hP : P <= C; . simp [drainLoop, hP] at ha
    · by_cases hb : b = 0
      . simp [drainLoop, hP, hb] at ha
      · have hm1 : ∀ i j d d', C + 1 ≤ i → i < j → j < P → deltaAt cls rec G P i = some d →
            deltaAt cls rec G P j = some d' → d ≤ d' :=
          fun i j d d' hi hij hj => hmono i j d d' (by omega) hij hj
        have hl1 : ∀ i d, C + 1 ≤ i → i < P → deltaAt cls rec G P i = some d → 0 ≤ d :=
          fun i d hi hiP => hlate i d (by omega) hiP
        cases hc : cls ((window G P C).map rec) with
        | bad =>
          simp only [drainLoop, hP, hb, hc, reduceIte] at ha
          exact ih (C + 1) (b - 1) last hm1 hl1 (fun j d hj hjP hd => hlast j d (by omega) hjP hd) a ha
        | good size delta =>
          have hdC : deltaAt cls rec G P C = some delta := by simp [deltaAt, hc]
          by_cases hw : 0 < size /\ size <= (window G P C).length
          · by_cases hf : F ≤ delta
            . simp [drainLoop, hP, hb, hc, hw, hf] at ha
            · by_cases hbs : b < size
              . simp [drainLoop, hP, hb, hc, hw, hf, hbs] at ha
              · have h0 := hlate C delta (Nat.le_refl _) (by omega) hdC
                have hl := hlast C delta (Nat.le_refl _) (by omega) hdC
                have hcl : clampInt 0 (F - 1) delta = delta := by unfold clampInt; split <;> (try split) <;> omega
                have hfr : max last (clampInt 0 (F - 1) delta) = delta := by rw [hcl]; omega
                simp only [drainLoop, hP, hb, hc, hw, hf, hbs, reduceIte, and_self, hfr] at ha; rw [List.mem_cons] at ha
                rcases ha with ha | ha; . subst ha; exact hdC
                · apply ih (C + size) (b - size) delta
                    (fun i j d d' hi hij hj => hmono i j d d' (by omega) hij hj)
                    (fun i d hi hiP => hlate i d (by omega) hiP) _ a ha
                  intro j d hj hjP hd; exact hmono C j delta d (Nat.le_refl _) (by omega) hjP hdC hd
          · simp only [drainLoop, hP, hb, hc, hw, ↓reduceIte] at ha
            exact ih (C + 1) (b - 1) last hm1 hl1 (fun j d hj hjP hd => hlast j d (by omega) hjP hd) a ha

/-- The grammar soundness the classifier must have: a verdict of a unit of `n` records is a valid unit. -/
def Sound {R : Type} (Valid : List R → Nat → Prop) (cls : List R → Cls) : Prop :=
  ∀ w n d, cls w = .good n d → Valid w n

/-- The records of an applied unit, which the event template applies together at the unit's frame. -/
def unitRecords {R : Type} (rec : Nat → R) (a : Applied) : List R :=
  (List.range a.size).map (fun j => rec (a.start + j))

/-- `group_atomic`: every applied unit is a valid unit of the grammar for any classifier sound for it, and the
template applies all of its records together at the unit's frame; malformed units are skipped and apply nothing.
A group is therefore applied whole or not at all. -/
theorem group_atomic {R : Type} (Valid : List R → Nat → Prop) (cls : List R → Cls) (hs : Sound Valid cls)
    (rec : Nat → R) (G P : Nat) (F : Int) (fuel C b : Nat) (last : Int) (hC : C ≤ P) :
    ∀ a ∈ (drainLoop cls rec G P F fuel C b last).applied,
      Valid ((window G P a.start).map rec) a.size ∧ (unitRecords rec a).length = a.size ∧
      unitRecords rec a = ((window G P a.start).map rec).take a.size := by
  intro a ha
  obtain ⟨d, h1, h2, h3, h4, h5⟩ := (drain_facts cls rec G P F fuel C b last hC).2.2.2.2.1 a ha
  have hP := (drain_facts cls rec G P F fuel C b last hC).2.2.1
  refine .intro (hs _ _ _ h1) (.intro (by simp [unitRecords]) ?_); unfold unitRecords window
  rw [<- List.map_take, <- List.map_take]; rw [List.take_range]
  have : min a.size (min G (P - a.start)) = a.size := by omega
  rw [this, List.map_map]; rfl

/-- The event template for one admitted unit: the kernel validates the whole unit against its state, then
commits every record in order, or rejects the unit and changes nothing. -/
def applyUnit {σ R : Type} (valid : σ → List R → Bool) (commit : σ → R → σ) (s : σ) (u : List R) : σ :=
  if valid s u then u.foldl commit s else s

/-- `unit_atomic`: an admitted unit's effect is every record committed in order, or nothing. -/
theorem unit_atomic {σ R : Type} (valid : σ → List R → Bool) (commit : σ → R → σ) (s : σ) (u : List R) :
    (valid s u = true ∧ applyUnit valid commit s u = u.foldl commit s) ∨
      (valid s u = false ∧ applyUnit valid commit s u = s) := by
  unfold applyUnit; cases h : valid s u <;> simp

/-- `drain_within_prefix`: the drain reads only slots inside the published prefix `[C, P)`, whatever their
contents and whatever the grammar. -/
theorem drain_within_prefix {R : Type} (cls : List R → Cls) (rec : Nat → R) (G P : Nat) (F : Int)
    (fuel C b : Nat) (last : Int) (hC : C ≤ P) :
    ∀ x ∈ (drainLoop cls rec G P F fuel C b last).reads, C ≤ x ∧ x < P :=
  (drain_facts cls rec G P F fuel C b last hC).1

/-- `malformed_skipped`: every malformed unit is skipped one slot at a time at a cost of one budget slot, and the
drain stops only at the end of the published prefix (including an empty one), at the budget after spending all
of it, at a well-formed unit that does not fit the budget left, or at a well-formed future unit. -/
theorem malformed_skipped {R : Type} (cls : List R → Cls) (rec : Nat → R) (G P : Nat) (F : Int)
    (fuel C b : Nat) (last : Int) (hC : C ≤ P) (hfuel : b ≤ fuel) :
    ((drainLoop cls rec G P F fuel C b last).stop = .budget → (drainLoop cls rec G P F fuel C b last).left = 0) ∧
    (drainLoop cls rec G P F fuel C b last).next - C =
      (drainLoop cls rec G P F fuel C b last).skipped +
        ((drainLoop cls rec G P F fuel C b last).applied.map (·.size)).sum ∧
    (match (drainLoop cls rec G P F fuel C b last).stop with
      | .endOfPrefix => (drainLoop cls rec G P F fuel C b last).next = P
      | .budget => True
      | .noFit => ∃ size delta,
          cls ((window G P (drainLoop cls rec G P F fuel C b last).next).map rec) = .good size delta ∧ 0 < size ∧
          size ≤ (window G P (drainLoop cls rec G P F fuel C b last).next).length ∧ delta < F ∧
          (drainLoop cls rec G P F fuel C b last).left < size
      | .future => ∃ size delta,
          cls ((window G P (drainLoop cls rec G P F fuel C b last).next).map rec) = .good size delta ∧ 0 < size ∧
          size ≤ (window G P (drainLoop cls rec G P F fuel C b last).next).length ∧ F ≤ delta) :=
  ⟨drain_budget_stop cls rec G P F fuel C b last hfuel, drain_skipped cls rec G P F fuel C b last hC,
    (drain_facts cls rec G P F fuel C b last hC).2.2.2.2.2.2⟩

/-- The stamped events of a call from its drain: every applied unit, with all of its records, at absolute frame
`pos + frame`. The event template applies a unit's records together, in one event step. -/
def schedule {R : Type} (rec : Nat → R) (pos : Nat) (o : DrainOut) : List (Nat × List R) :=
  o.applied.map (fun a => (pos + a.frame.toNat, unitRecords rec a))

/-- `schedule_on_time`: a call of `n` frames whose previous applied frame lies in `[0, n - 1]` stamps every
applied unit inside its own frames, which is the on-time hypothesis of `split_invariant`. -/
theorem schedule_on_time {R : Type} (cls : List R → Cls) (rec : Nat → R) (G P : Nat) (n : Nat)
    (fuel C b : Nat) (last : Int) (pos : Nat) (h0 : 0 ≤ last) (hl : last ≤ (n : Int) - 1) :
    OnTime (schedule rec pos (drainLoop cls rec G P (n : Int) fuel C b last)) pos n := by
  intro e he; unfold schedule at he; rw [List.mem_map] at he
  obtain ⟨a, ha, hae⟩ := he
  have := (applied_frames_monotone cls rec G P (n : Int) fuel C b last).2.2 h0 hl a ha; subst hae; simp only; omega

/-- The delta soundness the classifier must have: a well-formed unit's delta is the 32-bit distance from the
call's position word to the `when` of the unit's head record. -/
def DeltaSound {R : Type} (whenOf : R → BitVec 32) (posW : BitVec 32) (cls : List R → Cls) : Prop :=
  ∀ w n d, cls w = .good n d → ∀ r, w.head? = some r → d = (whenOf r - posW).toInt

/-- `schedule_when`: when the classifier computes deltas from the records' `when` words, every record of the
published prefix has an absolute time `W` within `2^30` frames of the call position, producers stamp
nondecreasing times, and no unit is late, the call's schedule is every applied unit with all of its records at
its head record's absolute time. Neither the stamps nor the payloads depend on the call position, so the
schedules of split and unsplit calls agree unit by unit. The hypotheses concern only the slots of `[C, P)`. -/
theorem schedule_when {R : Type} (cls : List R → Cls) (rec : Nat → R) (whenOf : R → BitVec 32) (W : Nat → Nat)
    (G P : Nat) (F : Int) (pos : Nat) (hds : DeltaSound whenOf (BitVec.ofNat 32 pos) cls)
    (fuel C b : Nat) (last : Int) (hC : C ≤ P)
    (hW : ∀ i, C ≤ i → i < P → whenOf (rec i) = BitVec.ofNat 32 (W i))
    (hwin : ∀ i, C ≤ i → i < P → W i ≤ pos + 2 ^ 30 ∧ pos ≤ W i + 2 ^ 30)
    (hmono : ∀ i j d d', C ≤ i → i < j → j < P → deltaAt cls rec G P i = some d → deltaAt cls rec G P j = some d' →
      d ≤ d')
    (hlate : ∀ i d, C ≤ i → i < P → deltaAt cls rec G P i = some d → 0 ≤ d)
    (hlast : ∀ j d, C ≤ j → j < P → deltaAt cls rec G P j = some d → last ≤ d) :
    schedule rec pos (drainLoop cls rec G P F fuel C b last) =
      (drainLoop cls rec G P F fuel C b last).applied.map (fun a => (W a.start, unitRecords rec a)) := by
  unfold schedule; apply List.map_congr_left; intro a ha
  have hex := drain_exact cls rec G P F fuel C b last hmono hlate hlast a ha
  have hP := (drain_facts cls rec G P F fuel C b last hC).2.2.1
  obtain ⟨d, h1, h2, h3, h4, h5⟩ := (drain_facts cls rec G P F fuel C b last hC).2.2.2.2.1 a ha
  have hhead : ((window G P a.start).map rec).head? = some (rec a.start) := by
    unfold window
    obtain ⟨m, hm⟩ : ∃ m, min G (P - a.start) = m + 1 := ⟨min G (P - a.start) - 1, by omega⟩
    rw [hm, List.range_succ_eq_map]; simp
  have hd := hds _ _ _ h1 (rec a.start) hhead
  rw [hW a.start h4 (by omega), when_delta_ok (W a.start) pos (hwin a.start h4 (by omega)).1
    (hwin a.start h4 (by omega)).2] at hd
  have hdA : deltaAt cls rec G P a.start = some d := by simp [deltaAt, h1]
  rw [hdA] at hex; injection hex with hfr; have h0 := hlate a.start d h4 (by omega) hdA
  simp only [Prod.mk.injEq, and_true]; omega

/-- The schedule built from the records the consumer copied (`copied`, the protocol's copy output, which starts
at slot `C`): every applied unit with its records taken from the copy, which slots reused after the release
cannot change. -/
def scheduleOf {R : Type} (copied : List R) (C pos : Nat) (o : DrainOut) : List (Nat × List R) :=
  o.applied.map (fun a => (pos + a.frame.toNat, (copied.drop (a.start - C)).take a.size))

/-- `schedule_staged`: when the drain reads the ring's slots over a snapshot prefix `[C, S)` and the consumer
copies the records of `[C, next)` before it releases them (`ring_protocol`), the schedule built from the copy
equals the schedule built from the slots, so every event step receives exactly the records copied from the
snapshot prefix. -/
theorem schedule_staged {R : Type} (cls : List R → Cls) (r : Ring R) (G S : Nat) (F : Int) (pos fuel b : Nat)
    (last : Int) (hS : r.C ≤ S) (hSP : S ≤ r.P) :
    scheduleOf ((contents r).take ((drainLoop cls (fun i => r.mem (i % r.N)) G S F fuel r.C b last).next - r.C))
        r.C pos (drainLoop cls (fun i => r.mem (i % r.N)) G S F fuel r.C b last) =
      schedule (fun i => r.mem (i % r.N)) pos (drainLoop cls (fun i => r.mem (i % r.N)) G S F fuel r.C b last) := by
  unfold scheduleOf schedule; apply List.map_congr_left; intro a ha
  have hn := (drain_facts cls (fun i => r.mem (i % r.N)) G S F fuel r.C b last hS).2.2.1
  obtain ⟨_, _, _, _, h4, h5⟩ := (drain_facts cls (fun i => r.mem (i % r.N)) G S F fuel r.C b last hS).2.2.2.2.1 a ha
  simp only [Prod.mk.injEq, true_and]; apply List.ext_getElem; . simp [contents, unitRecords]; omega
  . intro j h1 h2; simp only [contents, unitRecords, List.getElem_take, List.getElem_drop, List.getElem_map,
      List.getElem_range]; rw [show r.C + (a.start - r.C + j) = a.start + j by omega]

end AdspCertificates

namespace AdspCertificates

/-- Layout soundness certificate for kernel adsp_w1_gain_mix: power-of-two base alignments cover every region,
and all slab and constant regions are aligned, positive-sized, in bounds, and pairwise disjoint. -/
theorem adsp_w1_gain_mix_layout_ok :
    384 ≤ 5888 ∧ 5888 ≤ 67108864 ∧ 128 ≤ 128 ∧ 128 ≤ 4096 ∧ 128 = 2 ^ 7 ∧ 5888 % 128 = 0 ∧ 0 ≤ 16777216 ∧ 16 ≤ 16 ∧ 16 ≤ 4096 ∧ 16 = 2 ^ 4 ∧
    0 < 8 ∧ 16 ≤ 128 ∧ 128 % 16 = 0 ∧ 384 ≤ 384 ∧ 384 + 8 ≤ 5888 ∧ 384 % 16 = 0 ∧
    0 < 2048 ∧ 16 ≤ 128 ∧ 128 % 16 = 0 ∧ 392 ≤ 400 ∧ 400 + 2048 ≤ 5888 ∧ 400 % 16 = 0 ∧
    0 < 1024 ∧ 16 ≤ 128 ∧ 128 % 16 = 0 ∧ 2448 ≤ 2448 ∧ 2448 + 1024 ≤ 5888 ∧ 2448 % 16 = 0 ∧
    0 < 1536 ∧ 16 ≤ 128 ∧ 128 % 16 = 0 ∧ 3472 ≤ 3472 ∧ 3472 + 1536 ≤ 5888 ∧ 3472 % 16 = 0 ∧
    0 < 768 ∧ 16 ≤ 128 ∧ 128 % 16 = 0 ∧ 5008 ≤ 5008 ∧ 5008 + 768 ≤ 5888 ∧ 5008 % 16 = 0 ∧
    0 < 40 ∧ 16 ≤ 128 ∧ 128 % 16 = 0 ∧ 5776 ≤ 5776 ∧ 5776 + 40 ≤ 5888 ∧ 5776 % 16 = 0 ∧
    0 < 4 ∧ 16 ≤ 128 ∧ 128 % 16 = 0 ∧ 5816 ≤ 5824 ∧ 5824 + 4 ≤ 5888 ∧ 5824 % 16 = 0 := by
  omega

/-- IR-level memory-access bounds certificate for kernel adsp_w1_gain_mix: for every admitted loop
environment, every IR index expression satisfies AllInRange and wrapping 32-bit wordEval
stays within its region count and below 2^27 bytes. -/
theorem adsp_w1_gain_mix_access_in_bounds :
    (∀ env : Nat → Int, AllInRange env (IExpr.const 0) ∧ (0 : Int) ≤ (wordEval env (IExpr.const 0)).toInt ∧ (wordEval env (IExpr.const 0)).toInt + 1 ≤ 2 ∧ ((wordEval env (IExpr.const 0)).toInt + 1) * 4 ≤ 134217728 ∧ (0 : Int) < 1 ∧ (1 : Int) ≤ 2) ∧
    (∀ env : Nat → Int, AllInRange env (IExpr.const 1) ∧ (0 : Int) ≤ (wordEval env (IExpr.const 1)).toInt ∧ (wordEval env (IExpr.const 1)).toInt + 1 ≤ 2 ∧ ((wordEval env (IExpr.const 1)).toInt + 1) * 4 ≤ 134217728 ∧ (0 : Int) < 1 ∧ (1 : Int) ≤ 2) := by
  constructor
  ·
    intro env
    have hall : AllInRange env (IExpr.const 0) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.const 0) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  intro env
  have hall : AllInRange env (IExpr.const 1) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
  have hw := exact_eval_eq_word_eval env (IExpr.const 1) hall
  refine ⟨hall, ?_⟩
  rw [hw]; dsimp [exactEval]; omega

def adsp_w1_gain_mix_step_0_prog : Prog :=
  (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim)) (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim))))

def adsp_w1_gain_mix_step_1_prog : Prog :=
  (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim)) (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim))))

def adsp_w1_gain_mix_step_2_prog : Prog :=
  (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim))) (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim))))

/-- IR-level work-bound certificate for kernel adsp_w1_gain_mix: evaluates staticBound directly on each
step's Prog AST and proves the total call cost stays within the ceiling for all frames ≤ max_frames. -/
theorem adsp_w1_gain_mix_work_bound (frames : Nat) (hf : frames ≤ 128) :
    frames * (28 + staticBound adsp_w1_gain_mix_step_0_prog + staticBound adsp_w1_gain_mix_step_1_prog + staticBound adsp_w1_gain_mix_step_2_prog) + 32 * (16 + 1) + 16 * 80 + 152 ≤ 16384 := by
  have hs0 : staticBound adsp_w1_gain_mix_step_0_prog = 7 := by decide +kernel
  have hs1 : staticBound adsp_w1_gain_mix_step_1_prog = 7 := by decide +kernel
  have hs2 : staticBound adsp_w1_gain_mix_step_2_prog = 8 := by decide +kernel
  rw [hs0, hs1, hs2]
  omega

end AdspCertificates

namespace AdspCertificates

/-- Layout soundness certificate for kernel adsp_w1_biquad8: power-of-two base alignments cover every region,
and all slab and constant regions are aligned, positive-sized, in bounds, and pairwise disjoint. -/
theorem adsp_w1_biquad8_layout_ok :
    384 ≤ 6272 ∧ 6272 ≤ 67108864 ∧ 128 ≤ 128 ∧ 128 ≤ 4096 ∧ 128 = 2 ^ 7 ∧ 6272 % 128 = 0 ∧ 0 ≤ 16777216 ∧ 16 ≤ 16 ∧ 16 ≤ 4096 ∧ 16 = 2 ^ 4 ∧
    0 < 160 ∧ 16 ≤ 128 ∧ 128 % 16 = 0 ∧ 384 ≤ 384 ∧ 384 + 160 ≤ 6272 ∧ 384 % 16 = 0 ∧
    0 < 160 ∧ 16 ≤ 128 ∧ 128 % 16 = 0 ∧ 544 ≤ 544 ∧ 544 + 160 ≤ 6272 ∧ 544 % 16 = 0 ∧
    0 < 160 ∧ 16 ≤ 128 ∧ 128 % 16 = 0 ∧ 704 ≤ 704 ∧ 704 + 160 ≤ 6272 ∧ 704 % 16 = 0 ∧
    0 < 160 ∧ 16 ≤ 128 ∧ 128 % 16 = 0 ∧ 864 ≤ 864 ∧ 864 + 160 ≤ 6272 ∧ 864 % 16 = 0 ∧
    0 < 128 ∧ 16 ≤ 128 ∧ 128 % 16 = 0 ∧ 1024 ≤ 1024 ∧ 1024 + 128 ≤ 6272 ∧ 1024 % 16 = 0 ∧
    0 < 128 ∧ 16 ≤ 128 ∧ 128 % 16 = 0 ∧ 1152 ≤ 1152 ∧ 1152 + 128 ≤ 6272 ∧ 1152 % 16 = 0 ∧
    0 < 512 ∧ 16 ≤ 128 ∧ 128 % 16 = 0 ∧ 1280 ≤ 1280 ∧ 1280 + 512 ≤ 6272 ∧ 1280 % 16 = 0 ∧
    0 < 1024 ∧ 16 ≤ 128 ∧ 128 % 16 = 0 ∧ 1792 ≤ 1792 ∧ 1792 + 1024 ≤ 6272 ∧ 1792 % 16 = 0 ∧
    0 < 1024 ∧ 16 ≤ 128 ∧ 128 % 16 = 0 ∧ 2816 ≤ 2816 ∧ 2816 + 1024 ≤ 6272 ∧ 2816 % 16 = 0 ∧
    0 < 1536 ∧ 16 ≤ 128 ∧ 128 % 16 = 0 ∧ 3840 ≤ 3840 ∧ 3840 + 1536 ≤ 6272 ∧ 3840 % 16 = 0 ∧
    0 < 768 ∧ 16 ≤ 128 ∧ 128 % 16 = 0 ∧ 5376 ≤ 5376 ∧ 5376 + 768 ≤ 6272 ∧ 5376 % 16 = 0 ∧
    0 < 40 ∧ 16 ≤ 128 ∧ 128 % 16 = 0 ∧ 6144 ≤ 6144 ∧ 6144 + 40 ≤ 6272 ∧ 6144 % 16 = 0 ∧
    0 < 20 ∧ 16 ≤ 128 ∧ 128 % 16 = 0 ∧ 6184 ≤ 6192 ∧ 6192 + 20 ≤ 6272 ∧ 6192 % 16 = 0 := by
  omega

/-- IR-level memory-access bounds certificate for kernel adsp_w1_biquad8: for every admitted loop
environment, every IR index expression satisfies AllInRange and wrapping 32-bit wordEval
stays within its region count and below 2^27 bytes. -/
theorem adsp_w1_biquad8_access_in_bounds :
    (∀ env : Nat → Int, 0 ≤ env 0 ∧ env 0 < 8 → AllInRange env (IExpr.mulc 5 (IExpr.var 0)) ∧ (0 : Int) ≤ (wordEval env (IExpr.mulc 5 (IExpr.var 0))).toInt ∧ (wordEval env (IExpr.mulc 5 (IExpr.var 0))).toInt + 1 ≤ 40 ∧ ((wordEval env (IExpr.mulc 5 (IExpr.var 0))).toInt + 1) * 4 ≤ 134217728 ∧ (0 : Int) < 1 ∧ (1 : Int) ≤ 40) ∧
    (∀ env : Nat → Int, 0 ≤ env 0 ∧ env 0 < 8 → AllInRange env (IExpr.add (IExpr.mulc 5 (IExpr.var 0)) (IExpr.const 1)) ∧ (0 : Int) ≤ (wordEval env (IExpr.add (IExpr.mulc 5 (IExpr.var 0)) (IExpr.const 1))).toInt ∧ (wordEval env (IExpr.add (IExpr.mulc 5 (IExpr.var 0)) (IExpr.const 1))).toInt + 1 ≤ 40 ∧ ((wordEval env (IExpr.add (IExpr.mulc 5 (IExpr.var 0)) (IExpr.const 1))).toInt + 1) * 4 ≤ 134217728 ∧ (0 : Int) < 1 ∧ (1 : Int) ≤ 40) ∧
    (∀ env : Nat → Int, 0 ≤ env 0 ∧ env 0 < 8 → AllInRange env (IExpr.add (IExpr.mulc 5 (IExpr.var 0)) (IExpr.const 2)) ∧ (0 : Int) ≤ (wordEval env (IExpr.add (IExpr.mulc 5 (IExpr.var 0)) (IExpr.const 2))).toInt ∧ (wordEval env (IExpr.add (IExpr.mulc 5 (IExpr.var 0)) (IExpr.const 2))).toInt + 1 ≤ 40 ∧ ((wordEval env (IExpr.add (IExpr.mulc 5 (IExpr.var 0)) (IExpr.const 2))).toInt + 1) * 4 ≤ 134217728 ∧ (0 : Int) < 1 ∧ (1 : Int) ≤ 40) ∧
    (∀ env : Nat → Int, 0 ≤ env 0 ∧ env 0 < 8 → AllInRange env (IExpr.add (IExpr.mulc 5 (IExpr.var 0)) (IExpr.const 3)) ∧ (0 : Int) ≤ (wordEval env (IExpr.add (IExpr.mulc 5 (IExpr.var 0)) (IExpr.const 3))).toInt ∧ (wordEval env (IExpr.add (IExpr.mulc 5 (IExpr.var 0)) (IExpr.const 3))).toInt + 1 ≤ 40 ∧ ((wordEval env (IExpr.add (IExpr.mulc 5 (IExpr.var 0)) (IExpr.const 3))).toInt + 1) * 4 ≤ 134217728 ∧ (0 : Int) < 1 ∧ (1 : Int) ≤ 40) ∧
    (∀ env : Nat → Int, 0 ≤ env 0 ∧ env 0 < 8 → AllInRange env (IExpr.add (IExpr.mulc 5 (IExpr.var 0)) (IExpr.const 4)) ∧ (0 : Int) ≤ (wordEval env (IExpr.add (IExpr.mulc 5 (IExpr.var 0)) (IExpr.const 4))).toInt ∧ (wordEval env (IExpr.add (IExpr.mulc 5 (IExpr.var 0)) (IExpr.const 4))).toInt + 1 ≤ 40 ∧ ((wordEval env (IExpr.add (IExpr.mulc 5 (IExpr.var 0)) (IExpr.const 4))).toInt + 1) * 4 ≤ 134217728 ∧ (0 : Int) < 1 ∧ (1 : Int) ≤ 40) ∧
    (∀ env : Nat → Int, 0 ≤ env 0 ∧ env 0 < 8 → AllInRange env (IExpr.add (IExpr.mulc 2 (IExpr.var 0)) (IExpr.const 0)) ∧ (0 : Int) ≤ (wordEval env (IExpr.add (IExpr.mulc 2 (IExpr.var 0)) (IExpr.const 0))).toInt ∧ (wordEval env (IExpr.add (IExpr.mulc 2 (IExpr.var 0)) (IExpr.const 0))).toInt + 1 ≤ 32 ∧ ((wordEval env (IExpr.add (IExpr.mulc 2 (IExpr.var 0)) (IExpr.const 0))).toInt + 1) * 4 ≤ 134217728 ∧ (0 : Int) < 1 ∧ (1 : Int) ≤ 32) ∧
    (∀ env : Nat → Int, 0 ≤ env 0 ∧ env 0 < 8 → AllInRange env (IExpr.add (IExpr.mulc 2 (IExpr.var 0)) (IExpr.const 1)) ∧ (0 : Int) ≤ (wordEval env (IExpr.add (IExpr.mulc 2 (IExpr.var 0)) (IExpr.const 1))).toInt ∧ (wordEval env (IExpr.add (IExpr.mulc 2 (IExpr.var 0)) (IExpr.const 1))).toInt + 1 ≤ 32 ∧ ((wordEval env (IExpr.add (IExpr.mulc 2 (IExpr.var 0)) (IExpr.const 1))).toInt + 1) * 4 ≤ 134217728 ∧ (0 : Int) < 1 ∧ (1 : Int) ≤ 32) ∧
    (∀ env : Nat → Int, 0 ≤ env 0 ∧ env 0 < 8 → AllInRange env (IExpr.add (IExpr.mulc 2 (IExpr.var 0)) (IExpr.const 0)) ∧ (0 : Int) ≤ (wordEval env (IExpr.add (IExpr.mulc 2 (IExpr.var 0)) (IExpr.const 0))).toInt ∧ (wordEval env (IExpr.add (IExpr.mulc 2 (IExpr.var 0)) (IExpr.const 0))).toInt + 1 ≤ 32 ∧ ((wordEval env (IExpr.add (IExpr.mulc 2 (IExpr.var 0)) (IExpr.const 0))).toInt + 1) * 4 ≤ 134217728 ∧ (0 : Int) < 1 ∧ (1 : Int) ≤ 32) ∧
    (∀ env : Nat → Int, 0 ≤ env 0 ∧ env 0 < 8 → AllInRange env (IExpr.add (IExpr.mulc 2 (IExpr.var 0)) (IExpr.const 1)) ∧ (0 : Int) ≤ (wordEval env (IExpr.add (IExpr.mulc 2 (IExpr.var 0)) (IExpr.const 1))).toInt ∧ (wordEval env (IExpr.add (IExpr.mulc 2 (IExpr.var 0)) (IExpr.const 1))).toInt + 1 ≤ 32 ∧ ((wordEval env (IExpr.add (IExpr.mulc 2 (IExpr.var 0)) (IExpr.const 1))).toInt + 1) * 4 ≤ 134217728 ∧ (0 : Int) < 1 ∧ (1 : Int) ≤ 32) ∧
    (∀ env : Nat → Int, 0 ≤ env 0 ∧ env 0 < 8 → AllInRange env (IExpr.mulc 5 (IExpr.var 0)) ∧ (0 : Int) ≤ (wordEval env (IExpr.mulc 5 (IExpr.var 0))).toInt ∧ (wordEval env (IExpr.mulc 5 (IExpr.var 0))).toInt + 1 ≤ 40 ∧ ((wordEval env (IExpr.mulc 5 (IExpr.var 0))).toInt + 1) * 4 ≤ 134217728 ∧ (0 : Int) < 1 ∧ (1 : Int) ≤ 40) ∧
    (∀ env : Nat → Int, 0 ≤ env 0 ∧ env 0 < 8 → AllInRange env (IExpr.add (IExpr.mulc 5 (IExpr.var 0)) (IExpr.const 1)) ∧ (0 : Int) ≤ (wordEval env (IExpr.add (IExpr.mulc 5 (IExpr.var 0)) (IExpr.const 1))).toInt ∧ (wordEval env (IExpr.add (IExpr.mulc 5 (IExpr.var 0)) (IExpr.const 1))).toInt + 1 ≤ 40 ∧ ((wordEval env (IExpr.add (IExpr.mulc 5 (IExpr.var 0)) (IExpr.const 1))).toInt + 1) * 4 ≤ 134217728 ∧ (0 : Int) < 1 ∧ (1 : Int) ≤ 40) ∧
    (∀ env : Nat → Int, 0 ≤ env 0 ∧ env 0 < 8 → AllInRange env (IExpr.add (IExpr.mulc 5 (IExpr.var 0)) (IExpr.const 2)) ∧ (0 : Int) ≤ (wordEval env (IExpr.add (IExpr.mulc 5 (IExpr.var 0)) (IExpr.const 2))).toInt ∧ (wordEval env (IExpr.add (IExpr.mulc 5 (IExpr.var 0)) (IExpr.const 2))).toInt + 1 ≤ 40 ∧ ((wordEval env (IExpr.add (IExpr.mulc 5 (IExpr.var 0)) (IExpr.const 2))).toInt + 1) * 4 ≤ 134217728 ∧ (0 : Int) < 1 ∧ (1 : Int) ≤ 40) ∧
    (∀ env : Nat → Int, 0 ≤ env 0 ∧ env 0 < 8 → AllInRange env (IExpr.add (IExpr.mulc 5 (IExpr.var 0)) (IExpr.const 3)) ∧ (0 : Int) ≤ (wordEval env (IExpr.add (IExpr.mulc 5 (IExpr.var 0)) (IExpr.const 3))).toInt ∧ (wordEval env (IExpr.add (IExpr.mulc 5 (IExpr.var 0)) (IExpr.const 3))).toInt + 1 ≤ 40 ∧ ((wordEval env (IExpr.add (IExpr.mulc 5 (IExpr.var 0)) (IExpr.const 3))).toInt + 1) * 4 ≤ 134217728 ∧ (0 : Int) < 1 ∧ (1 : Int) ≤ 40) ∧
    (∀ env : Nat → Int, 0 ≤ env 0 ∧ env 0 < 8 → AllInRange env (IExpr.add (IExpr.mulc 5 (IExpr.var 0)) (IExpr.const 4)) ∧ (0 : Int) ≤ (wordEval env (IExpr.add (IExpr.mulc 5 (IExpr.var 0)) (IExpr.const 4))).toInt ∧ (wordEval env (IExpr.add (IExpr.mulc 5 (IExpr.var 0)) (IExpr.const 4))).toInt + 1 ≤ 40 ∧ ((wordEval env (IExpr.add (IExpr.mulc 5 (IExpr.var 0)) (IExpr.const 4))).toInt + 1) * 4 ≤ 134217728 ∧ (0 : Int) < 1 ∧ (1 : Int) ≤ 40) ∧
    (∀ env : Nat → Int, 0 ≤ env 0 ∧ env 0 < 8 → AllInRange env (IExpr.add (IExpr.mulc 2 (IExpr.var 0)) (IExpr.const 16)) ∧ (0 : Int) ≤ (wordEval env (IExpr.add (IExpr.mulc 2 (IExpr.var 0)) (IExpr.const 16))).toInt ∧ (wordEval env (IExpr.add (IExpr.mulc 2 (IExpr.var 0)) (IExpr.const 16))).toInt + 1 ≤ 32 ∧ ((wordEval env (IExpr.add (IExpr.mulc 2 (IExpr.var 0)) (IExpr.const 16))).toInt + 1) * 4 ≤ 134217728 ∧ (0 : Int) < 1 ∧ (1 : Int) ≤ 32) ∧
    (∀ env : Nat → Int, 0 ≤ env 0 ∧ env 0 < 8 → AllInRange env (IExpr.add (IExpr.mulc 2 (IExpr.var 0)) (IExpr.const 17)) ∧ (0 : Int) ≤ (wordEval env (IExpr.add (IExpr.mulc 2 (IExpr.var 0)) (IExpr.const 17))).toInt ∧ (wordEval env (IExpr.add (IExpr.mulc 2 (IExpr.var 0)) (IExpr.const 17))).toInt + 1 ≤ 32 ∧ ((wordEval env (IExpr.add (IExpr.mulc 2 (IExpr.var 0)) (IExpr.const 17))).toInt + 1) * 4 ≤ 134217728 ∧ (0 : Int) < 1 ∧ (1 : Int) ≤ 32) ∧
    (∀ env : Nat → Int, 0 ≤ env 0 ∧ env 0 < 8 → AllInRange env (IExpr.add (IExpr.mulc 2 (IExpr.var 0)) (IExpr.const 16)) ∧ (0 : Int) ≤ (wordEval env (IExpr.add (IExpr.mulc 2 (IExpr.var 0)) (IExpr.const 16))).toInt ∧ (wordEval env (IExpr.add (IExpr.mulc 2 (IExpr.var 0)) (IExpr.const 16))).toInt + 1 ≤ 32 ∧ ((wordEval env (IExpr.add (IExpr.mulc 2 (IExpr.var 0)) (IExpr.const 16))).toInt + 1) * 4 ≤ 134217728 ∧ (0 : Int) < 1 ∧ (1 : Int) ≤ 32) ∧
    (∀ env : Nat → Int, 0 ≤ env 0 ∧ env 0 < 8 → AllInRange env (IExpr.add (IExpr.mulc 2 (IExpr.var 0)) (IExpr.const 17)) ∧ (0 : Int) ≤ (wordEval env (IExpr.add (IExpr.mulc 2 (IExpr.var 0)) (IExpr.const 17))).toInt ∧ (wordEval env (IExpr.add (IExpr.mulc 2 (IExpr.var 0)) (IExpr.const 17))).toInt + 1 ≤ 32 ∧ ((wordEval env (IExpr.add (IExpr.mulc 2 (IExpr.var 0)) (IExpr.const 17))).toInt + 1) * 4 ≤ 134217728 ∧ (0 : Int) < 1 ∧ (1 : Int) ≤ 32) := by
  constructor
  ·
    intro env h
    have hall : AllInRange env (IExpr.mulc 5 (IExpr.var 0)) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.mulc 5 (IExpr.var 0)) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env h
    have hall : AllInRange env (IExpr.add (IExpr.mulc 5 (IExpr.var 0)) (IExpr.const 1)) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.add (IExpr.mulc 5 (IExpr.var 0)) (IExpr.const 1)) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env h
    have hall : AllInRange env (IExpr.add (IExpr.mulc 5 (IExpr.var 0)) (IExpr.const 2)) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.add (IExpr.mulc 5 (IExpr.var 0)) (IExpr.const 2)) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env h
    have hall : AllInRange env (IExpr.add (IExpr.mulc 5 (IExpr.var 0)) (IExpr.const 3)) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.add (IExpr.mulc 5 (IExpr.var 0)) (IExpr.const 3)) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env h
    have hall : AllInRange env (IExpr.add (IExpr.mulc 5 (IExpr.var 0)) (IExpr.const 4)) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.add (IExpr.mulc 5 (IExpr.var 0)) (IExpr.const 4)) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env h
    have hall : AllInRange env (IExpr.add (IExpr.mulc 2 (IExpr.var 0)) (IExpr.const 0)) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.add (IExpr.mulc 2 (IExpr.var 0)) (IExpr.const 0)) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env h
    have hall : AllInRange env (IExpr.add (IExpr.mulc 2 (IExpr.var 0)) (IExpr.const 1)) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.add (IExpr.mulc 2 (IExpr.var 0)) (IExpr.const 1)) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env h
    have hall : AllInRange env (IExpr.add (IExpr.mulc 2 (IExpr.var 0)) (IExpr.const 0)) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.add (IExpr.mulc 2 (IExpr.var 0)) (IExpr.const 0)) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env h
    have hall : AllInRange env (IExpr.add (IExpr.mulc 2 (IExpr.var 0)) (IExpr.const 1)) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.add (IExpr.mulc 2 (IExpr.var 0)) (IExpr.const 1)) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env h
    have hall : AllInRange env (IExpr.mulc 5 (IExpr.var 0)) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.mulc 5 (IExpr.var 0)) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env h
    have hall : AllInRange env (IExpr.add (IExpr.mulc 5 (IExpr.var 0)) (IExpr.const 1)) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.add (IExpr.mulc 5 (IExpr.var 0)) (IExpr.const 1)) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env h
    have hall : AllInRange env (IExpr.add (IExpr.mulc 5 (IExpr.var 0)) (IExpr.const 2)) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.add (IExpr.mulc 5 (IExpr.var 0)) (IExpr.const 2)) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env h
    have hall : AllInRange env (IExpr.add (IExpr.mulc 5 (IExpr.var 0)) (IExpr.const 3)) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.add (IExpr.mulc 5 (IExpr.var 0)) (IExpr.const 3)) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env h
    have hall : AllInRange env (IExpr.add (IExpr.mulc 5 (IExpr.var 0)) (IExpr.const 4)) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.add (IExpr.mulc 5 (IExpr.var 0)) (IExpr.const 4)) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env h
    have hall : AllInRange env (IExpr.add (IExpr.mulc 2 (IExpr.var 0)) (IExpr.const 16)) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.add (IExpr.mulc 2 (IExpr.var 0)) (IExpr.const 16)) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env h
    have hall : AllInRange env (IExpr.add (IExpr.mulc 2 (IExpr.var 0)) (IExpr.const 17)) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.add (IExpr.mulc 2 (IExpr.var 0)) (IExpr.const 17)) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env h
    have hall : AllInRange env (IExpr.add (IExpr.mulc 2 (IExpr.var 0)) (IExpr.const 16)) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.add (IExpr.mulc 2 (IExpr.var 0)) (IExpr.const 16)) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  intro env h
  have hall : AllInRange env (IExpr.add (IExpr.mulc 2 (IExpr.var 0)) (IExpr.const 17)) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
  have hw := exact_eval_eq_word_eval env (IExpr.add (IExpr.mulc 2 (IExpr.var 0)) (IExpr.const 17)) hall
  refine ⟨hall, ?_⟩
  rw [hw]; dsimp [exactEval]; omega

def adsp_w1_biquad8_step_0_prog : Prog :=
  (Prog.chain Prog.prim (Prog.chain (Prog.counted 8 (Prog.chain (Prog.chain Prog.prim Prog.prim) (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim)) (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim)) (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim)) (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim)) (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim)) (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim)) (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim)))) (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim)))) (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim)) (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim)))))))))))))) (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain (Prog.counted 8 (Prog.chain (Prog.chain Prog.prim Prog.prim) (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim)) (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim)) (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim)) (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim)) (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim)) (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim)) (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim)))) (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim)))) (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim)) (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim)))))))))))))) Prog.prim)))))

/-- IR-level work-bound certificate for kernel adsp_w1_biquad8: evaluates staticBound directly on each
step's Prog AST and proves the total call cost stays within the ceiling for all frames ≤ max_frames. -/
theorem adsp_w1_biquad8_work_bound (frames : Nat) (hf : frames ≤ 128) :
    frames * (670 + staticBound adsp_w1_biquad8_step_0_prog) + 40 * (16 + 1 + ((frames + 63) / 64 + 1)) + 16 * 1008 + 124336 ≤ 393216 := by
  have hs0 : staticBound adsp_w1_biquad8_step_0_prog = 614 := by decide +kernel
  rw [hs0]
  omega

end AdspCertificates

namespace AdspCertificates

/-- Layout soundness certificate for kernel adsp_w2_svf16: power-of-two base alignments cover every region,
and all slab and constant regions are aligned, positive-sized, in bounds, and pairwise disjoint. -/
theorem adsp_w2_svf16_layout_ok :
    384 ≤ 3968 ∧ 3968 ≤ 67108864 ∧ 128 ≤ 128 ∧ 128 ≤ 4096 ∧ 128 = 2 ^ 7 ∧ 3968 % 128 = 0 ∧ 64 ≤ 16777216 ∧ 16 ≤ 16 ∧ 16 ≤ 4096 ∧ 16 = 2 ^ 4 ∧
    0 < 8 ∧ 16 ≤ 128 ∧ 128 % 16 = 0 ∧ 384 ≤ 384 ∧ 384 + 8 ≤ 3968 ∧ 384 % 16 = 0 ∧
    0 < 128 ∧ 16 ≤ 128 ∧ 128 % 16 = 0 ∧ 392 ≤ 400 ∧ 400 + 128 ≤ 3968 ∧ 400 % 16 = 0 ∧
    0 < 512 ∧ 16 ≤ 128 ∧ 128 % 16 = 0 ∧ 528 ≤ 528 ∧ 528 + 512 ≤ 3968 ∧ 528 % 16 = 0 ∧
    0 < 512 ∧ 16 ≤ 128 ∧ 128 % 16 = 0 ∧ 1040 ≤ 1040 ∧ 1040 + 512 ≤ 3968 ∧ 1040 % 16 = 0 ∧
    0 < 1536 ∧ 16 ≤ 128 ∧ 128 % 16 = 0 ∧ 1552 ≤ 1552 ∧ 1552 + 1536 ≤ 3968 ∧ 1552 % 16 = 0 ∧
    0 < 768 ∧ 16 ≤ 128 ∧ 128 % 16 = 0 ∧ 3088 ≤ 3088 ∧ 3088 + 768 ≤ 3968 ∧ 3088 % 16 = 0 ∧
    0 < 40 ∧ 16 ≤ 128 ∧ 128 % 16 = 0 ∧ 3856 ≤ 3856 ∧ 3856 + 40 ≤ 3968 ∧ 3856 % 16 = 0 ∧
    0 < 4 ∧ 16 ≤ 128 ∧ 128 % 16 = 0 ∧ 3896 ≤ 3904 ∧ 3904 + 4 ≤ 3968 ∧ 3904 % 16 = 0 ∧
    0 < 64 ∧ 16 ≤ 16 ∧ 16 % 16 = 0 ∧ 0 ≤ 0 ∧ 0 + 64 ≤ 64 ∧ 0 % 16 = 0 := by
  omega

/-- IR-level memory-access bounds certificate for kernel adsp_w2_svf16: for every admitted loop
environment, every IR index expression satisfies AllInRange and wrapping 32-bit wordEval
stays within its region count and below 2^27 bytes. -/
theorem adsp_w2_svf16_access_in_bounds :
    (∀ env : Nat → Int, AllInRange env (IExpr.const 0) ∧ (0 : Int) ≤ (wordEval env (IExpr.const 0)).toInt ∧ (wordEval env (IExpr.const 0)).toInt + 1 ≤ 2 ∧ ((wordEval env (IExpr.const 0)).toInt + 1) * 4 ≤ 134217728 ∧ (0 : Int) < 1 ∧ (1 : Int) ≤ 2) ∧
    (∀ env : Nat → Int, AllInRange env (IExpr.const 1) ∧ (0 : Int) ≤ (wordEval env (IExpr.const 1)).toInt ∧ (wordEval env (IExpr.const 1)).toInt + 1 ≤ 2 ∧ ((wordEval env (IExpr.const 1)).toInt + 1) * 4 ≤ 134217728 ∧ (0 : Int) < 1 ∧ (1 : Int) ≤ 2) ∧
    (∀ env : Nat → Int, 0 ≤ env 0 ∧ env 0 < 4 → AllInRange env (IExpr.mulc 4 (IExpr.var 0)) ∧ (0 : Int) ≤ (wordEval env (IExpr.mulc 4 (IExpr.var 0))).toInt ∧ (wordEval env (IExpr.mulc 4 (IExpr.var 0))).toInt + 4 ≤ 16 ∧ ((wordEval env (IExpr.mulc 4 (IExpr.var 0))).toInt + 4) * 4 ≤ 134217728 ∧ (0 : Int) < 4 ∧ (4 : Int) ≤ 16) ∧
    (∀ env : Nat → Int, 0 ≤ env 0 ∧ env 0 < 4 → AllInRange env (IExpr.mulc 4 (IExpr.var 0)) ∧ (0 : Int) ≤ (wordEval env (IExpr.mulc 4 (IExpr.var 0))).toInt ∧ (wordEval env (IExpr.mulc 4 (IExpr.var 0))).toInt + 4 ≤ 32 ∧ ((wordEval env (IExpr.mulc 4 (IExpr.var 0))).toInt + 4) * 4 ≤ 134217728 ∧ (0 : Int) < 4 ∧ (4 : Int) ≤ 32) ∧
    (∀ env : Nat → Int, 0 ≤ env 0 ∧ env 0 < 4 → AllInRange env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 16)) ∧ (0 : Int) ≤ (wordEval env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 16))).toInt ∧ (wordEval env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 16))).toInt + 4 ≤ 32 ∧ ((wordEval env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 16))).toInt + 4) * 4 ≤ 134217728 ∧ (0 : Int) < 4 ∧ (4 : Int) ≤ 32) ∧
    (∀ env : Nat → Int, 0 ≤ env 0 ∧ env 0 < 4 → AllInRange env (IExpr.mulc 4 (IExpr.var 0)) ∧ (0 : Int) ≤ (wordEval env (IExpr.mulc 4 (IExpr.var 0))).toInt ∧ (wordEval env (IExpr.mulc 4 (IExpr.var 0))).toInt + 4 ≤ 32 ∧ ((wordEval env (IExpr.mulc 4 (IExpr.var 0))).toInt + 4) * 4 ≤ 134217728 ∧ (0 : Int) < 4 ∧ (4 : Int) ≤ 32) ∧
    (∀ env : Nat → Int, 0 ≤ env 0 ∧ env 0 < 4 → AllInRange env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 16)) ∧ (0 : Int) ≤ (wordEval env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 16))).toInt ∧ (wordEval env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 16))).toInt + 4 ≤ 32 ∧ ((wordEval env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 16))).toInt + 4) * 4 ≤ 134217728 ∧ (0 : Int) < 4 ∧ (4 : Int) ≤ 32) := by
  constructor
  ·
    intro env
    have hall : AllInRange env (IExpr.const 0) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.const 0) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env
    have hall : AllInRange env (IExpr.const 1) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.const 1) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env h
    have hall : AllInRange env (IExpr.mulc 4 (IExpr.var 0)) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.mulc 4 (IExpr.var 0)) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env h
    have hall : AllInRange env (IExpr.mulc 4 (IExpr.var 0)) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.mulc 4 (IExpr.var 0)) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env h
    have hall : AllInRange env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 16)) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 16)) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env h
    have hall : AllInRange env (IExpr.mulc 4 (IExpr.var 0)) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.mulc 4 (IExpr.var 0)) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  intro env h
  have hall : AllInRange env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 16)) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
  have hw := exact_eval_eq_word_eval env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 16)) hall
  refine ⟨hall, ?_⟩
  rw [hw]; dsimp [exactEval]; omega

def adsp_w2_svf16_step_0_prog : Prog :=
  (Prog.chain (Prog.chain Prog.prim Prog.prim) (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim)) (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim)))) (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain (Prog.counted 4 (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim)) (Prog.chain (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim)) Prog.prim)) Prog.prim)) (Prog.chain (Prog.chain Prog.prim Prog.prim) (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim)) (Prog.chain (Prog.chain Prog.prim Prog.prim) (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim Prog.prim) (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim)) (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim Prog.prim) Prog.prim))))) (Prog.chain (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim Prog.prim) (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim Prog.prim) Prog.prim))))) Prog.prim)))))))))))))) (Prog.chain Prog.prim Prog.prim))))))))))

/-- IR-level work-bound certificate for kernel adsp_w2_svf16: evaluates staticBound directly on each
step's Prog AST and proves the total call cost stays within the ceiling for all frames ≤ max_frames. -/
theorem adsp_w2_svf16_work_bound (frames : Nat) (hf : frames ≤ 128) :
    frames * (20 + staticBound adsp_w2_svf16_step_0_prog) + 32 * (16 + 1) + 16 * 80 + 136 ≤ 65536 := by
  have hs0 : staticBound adsp_w2_svf16_step_0_prog = 190 := by decide +kernel
  rw [hs0]
  omega

end AdspCertificates

namespace AdspCertificates

/-- Layout soundness certificate for kernel adsp_w1_delay: power-of-two base alignments cover every region,
and all slab and constant regions are aligned, positive-sized, in bounds, and pairwise disjoint. -/
theorem adsp_w1_delay_layout_ok :
    384 ≤ 37632 ∧ 37632 ≤ 67108864 ∧ 128 ≤ 128 ∧ 128 ≤ 4096 ∧ 128 = 2 ^ 7 ∧ 37632 % 128 = 0 ∧ 0 ≤ 16777216 ∧ 16 ≤ 16 ∧ 16 ≤ 4096 ∧ 16 = 2 ^ 4 ∧
    0 < 8 ∧ 16 ≤ 128 ∧ 128 % 16 = 0 ∧ 384 ≤ 384 ∧ 384 + 8 ≤ 37632 ∧ 384 % 16 = 0 ∧
    0 < 16384 ∧ 16 ≤ 128 ∧ 128 % 16 = 0 ∧ 392 ≤ 400 ∧ 400 + 16384 ≤ 37632 ∧ 400 % 16 = 0 ∧
    0 < 16384 ∧ 16 ≤ 128 ∧ 128 % 16 = 0 ∧ 16784 ≤ 16784 ∧ 16784 + 16384 ≤ 37632 ∧ 16784 % 16 = 0 ∧
    0 < 1024 ∧ 16 ≤ 128 ∧ 128 % 16 = 0 ∧ 33168 ≤ 33168 ∧ 33168 + 1024 ≤ 37632 ∧ 33168 % 16 = 0 ∧
    0 < 1024 ∧ 16 ≤ 128 ∧ 128 % 16 = 0 ∧ 34192 ≤ 34192 ∧ 34192 + 1024 ≤ 37632 ∧ 34192 % 16 = 0 ∧
    0 < 1536 ∧ 16 ≤ 128 ∧ 128 % 16 = 0 ∧ 35216 ≤ 35216 ∧ 35216 + 1536 ≤ 37632 ∧ 35216 % 16 = 0 ∧
    0 < 768 ∧ 16 ≤ 128 ∧ 128 % 16 = 0 ∧ 36752 ≤ 36752 ∧ 36752 + 768 ≤ 37632 ∧ 36752 % 16 = 0 ∧
    0 < 40 ∧ 16 ≤ 128 ∧ 128 % 16 = 0 ∧ 37520 ≤ 37520 ∧ 37520 + 40 ≤ 37632 ∧ 37520 % 16 = 0 ∧
    0 < 12 ∧ 16 ≤ 128 ∧ 128 % 16 = 0 ∧ 37560 ≤ 37568 ∧ 37568 + 12 ≤ 37632 ∧ 37568 % 16 = 0 := by
  omega

/-- IR-level memory-access bounds certificate for kernel adsp_w1_delay: for every admitted loop
environment, every IR index expression satisfies AllInRange and wrapping 32-bit wordEval
stays within its region count and below 2^27 bytes. -/
theorem adsp_w1_delay_access_in_bounds :
    (∀ env : Nat → Int, AllInRange env (IExpr.const 0) ∧ (0 : Int) ≤ (wordEval env (IExpr.const 0)).toInt ∧ (wordEval env (IExpr.const 0)).toInt + 1 ≤ 2 ∧ ((wordEval env (IExpr.const 0)).toInt + 1) * 4 ≤ 134217728 ∧ (0 : Int) < 1 ∧ (1 : Int) ≤ 2) ∧
    (∀ env : Nat → Int, AllInRange env (IExpr.const 1) ∧ (0 : Int) ≤ (wordEval env (IExpr.const 1)).toInt ∧ (wordEval env (IExpr.const 1)).toInt + 1 ≤ 2 ∧ ((wordEval env (IExpr.const 1)).toInt + 1) * 4 ≤ 134217728 ∧ (0 : Int) < 1 ∧ (1 : Int) ≤ 2) ∧
    (∀ env : Nat → Int, AllInRange env (IExpr.mask 12 (IExpr.var 0)) ∧ (0 : Int) ≤ (wordEval env (IExpr.mask 12 (IExpr.var 0))).toInt ∧ (wordEval env (IExpr.mask 12 (IExpr.var 0))).toInt + 1 ≤ 4096 ∧ ((wordEval env (IExpr.mask 12 (IExpr.var 0))).toInt + 1) * 4 ≤ 134217728 ∧ (0 : Int) < 1 ∧ (1 : Int) ≤ 4096) ∧
    (∀ env : Nat → Int, AllInRange env (IExpr.mask 12 (IExpr.var 0)) ∧ (0 : Int) ≤ (wordEval env (IExpr.mask 12 (IExpr.var 0))).toInt ∧ (wordEval env (IExpr.mask 12 (IExpr.var 0))).toInt + 1 ≤ 4096 ∧ ((wordEval env (IExpr.mask 12 (IExpr.var 0))).toInt + 1) * 4 ≤ 134217728 ∧ (0 : Int) < 1 ∧ (1 : Int) ≤ 4096) ∧
    (∀ env : Nat → Int, AllInRange env (IExpr.mask 12 (IExpr.var 0)) ∧ (0 : Int) ≤ (wordEval env (IExpr.mask 12 (IExpr.var 0))).toInt ∧ (wordEval env (IExpr.mask 12 (IExpr.var 0))).toInt + 1 ≤ 4096 ∧ ((wordEval env (IExpr.mask 12 (IExpr.var 0))).toInt + 1) * 4 ≤ 134217728 ∧ (0 : Int) < 1 ∧ (1 : Int) ≤ 4096) ∧
    (∀ env : Nat → Int, AllInRange env (IExpr.mask 12 (IExpr.var 0)) ∧ (0 : Int) ≤ (wordEval env (IExpr.mask 12 (IExpr.var 0))).toInt ∧ (wordEval env (IExpr.mask 12 (IExpr.var 0))).toInt + 1 ≤ 4096 ∧ ((wordEval env (IExpr.mask 12 (IExpr.var 0))).toInt + 1) * 4 ≤ 134217728 ∧ (0 : Int) < 1 ∧ (1 : Int) ≤ 4096) ∧
    (∀ env : Nat → Int, AllInRange env (IExpr.mask 12 (IExpr.var 0)) ∧ (0 : Int) ≤ (wordEval env (IExpr.mask 12 (IExpr.var 0))).toInt ∧ (wordEval env (IExpr.mask 12 (IExpr.var 0))).toInt + 1 ≤ 4096 ∧ ((wordEval env (IExpr.mask 12 (IExpr.var 0))).toInt + 1) * 4 ≤ 134217728 ∧ (0 : Int) < 1 ∧ (1 : Int) ≤ 4096) ∧
    (∀ env : Nat → Int, AllInRange env (IExpr.mask 12 (IExpr.var 0)) ∧ (0 : Int) ≤ (wordEval env (IExpr.mask 12 (IExpr.var 0))).toInt ∧ (wordEval env (IExpr.mask 12 (IExpr.var 0))).toInt + 1 ≤ 4096 ∧ ((wordEval env (IExpr.mask 12 (IExpr.var 0))).toInt + 1) * 4 ≤ 134217728 ∧ (0 : Int) < 1 ∧ (1 : Int) ≤ 4096) := by
  constructor
  ·
    intro env
    have hall : AllInRange env (IExpr.const 0) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.const 0) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env
    have hall : AllInRange env (IExpr.const 1) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.const 1) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env
    have hm0 := mask_range 12 (by omega) (wordEval env (IExpr.var 0))
    have hall : AllInRange env (IExpr.mask 12 (IExpr.var 0)) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.mask 12 (IExpr.var 0)) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env
    have hm0 := mask_range 12 (by omega) (wordEval env (IExpr.var 0))
    have hall : AllInRange env (IExpr.mask 12 (IExpr.var 0)) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.mask 12 (IExpr.var 0)) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env
    have hm0 := mask_range 12 (by omega) (wordEval env (IExpr.var 0))
    have hall : AllInRange env (IExpr.mask 12 (IExpr.var 0)) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.mask 12 (IExpr.var 0)) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env
    have hm0 := mask_range 12 (by omega) (wordEval env (IExpr.var 0))
    have hall : AllInRange env (IExpr.mask 12 (IExpr.var 0)) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.mask 12 (IExpr.var 0)) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env
    have hm0 := mask_range 12 (by omega) (wordEval env (IExpr.var 0))
    have hall : AllInRange env (IExpr.mask 12 (IExpr.var 0)) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.mask 12 (IExpr.var 0)) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  intro env
  have hm0 := mask_range 12 (by omega) (wordEval env (IExpr.var 0))
  have hall : AllInRange env (IExpr.mask 12 (IExpr.var 0)) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
  have hw := exact_eval_eq_word_eval env (IExpr.mask 12 (IExpr.var 0)) hall
  refine ⟨hall, ?_⟩
  rw [hw]; dsimp [exactEval]; omega

def adsp_w1_delay_step_0_prog : Prog :=
  (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim))) (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim Prog.prim) (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim)) (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim)))) (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim)) (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim)))) Prog.prim)))))))))))))))))

/-- IR-level work-bound certificate for kernel adsp_w1_delay: evaluates staticBound directly on each
step's Prog AST and proves the total call cost stays within the ceiling for all frames ≤ max_frames. -/
theorem adsp_w1_delay_work_bound (frames : Nat) (hf : frames ≤ 128) :
    frames * (28 + staticBound adsp_w1_delay_step_0_prog) + 32 * (16 + 1) + 16 * 80 + 144 ≤ 32768 := by
  have hs0 : staticBound adsp_w1_delay_step_0_prog = 34 := by decide +kernel
  rw [hs0]
  omega

end AdspCertificates

namespace AdspCertificates

/-- Layout soundness certificate for kernel adsp_w3_synth64: power-of-two base alignments cover every region,
and all slab and constant regions are aligned, positive-sized, in bounds, and pairwise disjoint. -/
theorem adsp_w3_synth64_layout_ok :
    384 ≤ 5632 ∧ 5632 ≤ 67108864 ∧ 128 ≤ 128 ∧ 128 ≤ 4096 ∧ 128 = 2 ^ 7 ∧ 5632 % 128 = 0 ∧ 0 ≤ 16777216 ∧ 16 ≤ 16 ∧ 16 ≤ 4096 ∧ 16 = 2 ^ 4 ∧
    0 < 536 ∧ 16 ≤ 128 ∧ 128 % 16 = 0 ∧ 384 ≤ 384 ∧ 384 + 536 ≤ 5632 ∧ 384 % 16 = 0 ∧
    0 < 1280 ∧ 16 ≤ 128 ∧ 128 % 16 = 0 ∧ 920 ≤ 928 ∧ 928 + 1280 ≤ 5632 ∧ 928 % 16 = 0 ∧
    0 < 1024 ∧ 16 ≤ 128 ∧ 128 % 16 = 0 ∧ 2208 ≤ 2208 ∧ 2208 + 1024 ≤ 5632 ∧ 2208 % 16 = 0 ∧
    0 < 1536 ∧ 16 ≤ 128 ∧ 128 % 16 = 0 ∧ 3232 ≤ 3232 ∧ 3232 + 1536 ≤ 5632 ∧ 3232 % 16 = 0 ∧
    0 < 768 ∧ 16 ≤ 128 ∧ 128 % 16 = 0 ∧ 4768 ≤ 4768 ∧ 4768 + 768 ≤ 5632 ∧ 4768 % 16 = 0 ∧
    0 < 40 ∧ 16 ≤ 128 ∧ 128 % 16 = 0 ∧ 5536 ≤ 5536 ∧ 5536 + 40 ≤ 5632 ∧ 5536 % 16 = 0 ∧
    0 < 4 ∧ 16 ≤ 128 ∧ 128 % 16 = 0 ∧ 5576 ≤ 5584 ∧ 5584 + 4 ≤ 5632 ∧ 5584 % 16 = 0 := by
  omega

/-- IR-level memory-access bounds certificate for kernel adsp_w3_synth64: for every admitted loop
environment, every IR index expression satisfies AllInRange and wrapping 32-bit wordEval
stays within its region count and below 2^27 bytes. -/
theorem adsp_w3_synth64_access_in_bounds :
    (∀ env : Nat → Int, AllInRange env (IExpr.const 128) ∧ (0 : Int) ≤ (wordEval env (IExpr.const 128)).toInt ∧ (wordEval env (IExpr.const 128)).toInt + 1 ≤ 134 ∧ ((wordEval env (IExpr.const 128)).toInt + 1) * 4 ≤ 134217728 ∧ (0 : Int) < 1 ∧ (1 : Int) ≤ 134) ∧
    (∀ env : Nat → Int, AllInRange env (IExpr.const 128) ∧ (0 : Int) ≤ (wordEval env (IExpr.const 128)).toInt ∧ (wordEval env (IExpr.const 128)).toInt + 1 ≤ 134 ∧ ((wordEval env (IExpr.const 128)).toInt + 1) * 4 ≤ 134217728 ∧ (0 : Int) < 1 ∧ (1 : Int) ≤ 134) ∧
    (∀ env : Nat → Int, AllInRange env (IExpr.const 128) ∧ (0 : Int) ≤ (wordEval env (IExpr.const 128)).toInt ∧ (wordEval env (IExpr.const 128)).toInt + 1 ≤ 134 ∧ ((wordEval env (IExpr.const 128)).toInt + 1) * 4 ≤ 134217728 ∧ (0 : Int) < 1 ∧ (1 : Int) ≤ 134) ∧
    (∀ env : Nat → Int, AllInRange env (IExpr.const 129) ∧ (0 : Int) ≤ (wordEval env (IExpr.const 129)).toInt ∧ (wordEval env (IExpr.const 129)).toInt + 1 ≤ 134 ∧ ((wordEval env (IExpr.const 129)).toInt + 1) * 4 ≤ 134217728 ∧ (0 : Int) < 1 ∧ (1 : Int) ≤ 134) ∧
    (∀ env : Nat → Int, AllInRange env (IExpr.const 129) ∧ (0 : Int) ≤ (wordEval env (IExpr.const 129)).toInt ∧ (wordEval env (IExpr.const 129)).toInt + 1 ≤ 134 ∧ ((wordEval env (IExpr.const 129)).toInt + 1) * 4 ≤ 134217728 ∧ (0 : Int) < 1 ∧ (1 : Int) ≤ 134) ∧
    (∀ env : Nat → Int, AllInRange env (IExpr.const 129) ∧ (0 : Int) ≤ (wordEval env (IExpr.const 129)).toInt ∧ (wordEval env (IExpr.const 129)).toInt + 1 ≤ 134 ∧ ((wordEval env (IExpr.const 129)).toInt + 1) * 4 ≤ 134217728 ∧ (0 : Int) < 1 ∧ (1 : Int) ≤ 134) ∧
    (∀ env : Nat → Int, AllInRange env (IExpr.const 130) ∧ (0 : Int) ≤ (wordEval env (IExpr.const 130)).toInt ∧ (wordEval env (IExpr.const 130)).toInt + 1 ≤ 134 ∧ ((wordEval env (IExpr.const 130)).toInt + 1) * 4 ≤ 134217728 ∧ (0 : Int) < 1 ∧ (1 : Int) ≤ 134) ∧
    (∀ env : Nat → Int, AllInRange env (IExpr.const 130) ∧ (0 : Int) ≤ (wordEval env (IExpr.const 130)).toInt ∧ (wordEval env (IExpr.const 130)).toInt + 1 ≤ 134 ∧ ((wordEval env (IExpr.const 130)).toInt + 1) * 4 ≤ 134217728 ∧ (0 : Int) < 1 ∧ (1 : Int) ≤ 134) ∧
    (∀ env : Nat → Int, AllInRange env (IExpr.const 130) ∧ (0 : Int) ≤ (wordEval env (IExpr.const 130)).toInt ∧ (wordEval env (IExpr.const 130)).toInt + 1 ≤ 134 ∧ ((wordEval env (IExpr.const 130)).toInt + 1) * 4 ≤ 134217728 ∧ (0 : Int) < 1 ∧ (1 : Int) ≤ 134) ∧
    (∀ env : Nat → Int, AllInRange env (IExpr.const 131) ∧ (0 : Int) ≤ (wordEval env (IExpr.const 131)).toInt ∧ (wordEval env (IExpr.const 131)).toInt + 1 ≤ 134 ∧ ((wordEval env (IExpr.const 131)).toInt + 1) * 4 ≤ 134217728 ∧ (0 : Int) < 1 ∧ (1 : Int) ≤ 134) ∧
    (∀ env : Nat → Int, AllInRange env (IExpr.const 131) ∧ (0 : Int) ≤ (wordEval env (IExpr.const 131)).toInt ∧ (wordEval env (IExpr.const 131)).toInt + 1 ≤ 134 ∧ ((wordEval env (IExpr.const 131)).toInt + 1) * 4 ≤ 134217728 ∧ (0 : Int) < 1 ∧ (1 : Int) ≤ 134) ∧
    (∀ env : Nat → Int, AllInRange env (IExpr.const 131) ∧ (0 : Int) ≤ (wordEval env (IExpr.const 131)).toInt ∧ (wordEval env (IExpr.const 131)).toInt + 1 ≤ 134 ∧ ((wordEval env (IExpr.const 131)).toInt + 1) * 4 ≤ 134217728 ∧ (0 : Int) < 1 ∧ (1 : Int) ≤ 134) ∧
    (∀ env : Nat → Int, AllInRange env (IExpr.const 132) ∧ (0 : Int) ≤ (wordEval env (IExpr.const 132)).toInt ∧ (wordEval env (IExpr.const 132)).toInt + 1 ≤ 134 ∧ ((wordEval env (IExpr.const 132)).toInt + 1) * 4 ≤ 134217728 ∧ (0 : Int) < 1 ∧ (1 : Int) ≤ 134) ∧
    (∀ env : Nat → Int, AllInRange env (IExpr.const 132) ∧ (0 : Int) ≤ (wordEval env (IExpr.const 132)).toInt ∧ (wordEval env (IExpr.const 132)).toInt + 1 ≤ 134 ∧ ((wordEval env (IExpr.const 132)).toInt + 1) * 4 ≤ 134217728 ∧ (0 : Int) < 1 ∧ (1 : Int) ≤ 134) ∧
    (∀ env : Nat → Int, AllInRange env (IExpr.const 132) ∧ (0 : Int) ≤ (wordEval env (IExpr.const 132)).toInt ∧ (wordEval env (IExpr.const 132)).toInt + 1 ≤ 134 ∧ ((wordEval env (IExpr.const 132)).toInt + 1) * 4 ≤ 134217728 ∧ (0 : Int) < 1 ∧ (1 : Int) ≤ 134) ∧
    (∀ env : Nat → Int, AllInRange env (IExpr.const 133) ∧ (0 : Int) ≤ (wordEval env (IExpr.const 133)).toInt ∧ (wordEval env (IExpr.const 133)).toInt + 1 ≤ 134 ∧ ((wordEval env (IExpr.const 133)).toInt + 1) * 4 ≤ 134217728 ∧ (0 : Int) < 1 ∧ (1 : Int) ≤ 134) ∧
    (∀ env : Nat → Int, AllInRange env (IExpr.const 133) ∧ (0 : Int) ≤ (wordEval env (IExpr.const 133)).toInt ∧ (wordEval env (IExpr.const 133)).toInt + 1 ≤ 134 ∧ ((wordEval env (IExpr.const 133)).toInt + 1) * 4 ≤ 134217728 ∧ (0 : Int) < 1 ∧ (1 : Int) ≤ 134) ∧
    (∀ env : Nat → Int, AllInRange env (IExpr.const 133) ∧ (0 : Int) ≤ (wordEval env (IExpr.const 133)).toInt ∧ (wordEval env (IExpr.const 133)).toInt + 1 ≤ 134 ∧ ((wordEval env (IExpr.const 133)).toInt + 1) * 4 ≤ 134217728 ∧ (0 : Int) < 1 ∧ (1 : Int) ≤ 134) ∧
    (∀ env : Nat → Int, 0 ≤ env 0 ∧ env 0 < 16 → AllInRange env (IExpr.mulc 4 (IExpr.var 0)) ∧ (0 : Int) ≤ (wordEval env (IExpr.mulc 4 (IExpr.var 0))).toInt ∧ (wordEval env (IExpr.mulc 4 (IExpr.var 0))).toInt + 4 ≤ 320 ∧ ((wordEval env (IExpr.mulc 4 (IExpr.var 0))).toInt + 4) * 4 ≤ 134217728 ∧ (0 : Int) < 4 ∧ (4 : Int) ≤ 320) ∧
    (∀ env : Nat → Int, 0 ≤ env 0 ∧ env 0 < 16 → AllInRange env (IExpr.mulc 4 (IExpr.var 0)) ∧ (0 : Int) ≤ (wordEval env (IExpr.mulc 4 (IExpr.var 0))).toInt ∧ (wordEval env (IExpr.mulc 4 (IExpr.var 0))).toInt + 4 ≤ 320 ∧ ((wordEval env (IExpr.mulc 4 (IExpr.var 0))).toInt + 4) * 4 ≤ 134217728 ∧ (0 : Int) < 4 ∧ (4 : Int) ≤ 320) ∧
    (∀ env : Nat → Int, 0 ≤ env 0 ∧ env 0 < 16 → AllInRange env (IExpr.mulc 4 (IExpr.var 0)) ∧ (0 : Int) ≤ (wordEval env (IExpr.mulc 4 (IExpr.var 0))).toInt ∧ (wordEval env (IExpr.mulc 4 (IExpr.var 0))).toInt + 4 ≤ 320 ∧ ((wordEval env (IExpr.mulc 4 (IExpr.var 0))).toInt + 4) * 4 ≤ 134217728 ∧ (0 : Int) < 4 ∧ (4 : Int) ≤ 320) ∧
    (∀ env : Nat → Int, 0 ≤ env 0 ∧ env 0 < 16 → AllInRange env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 0)) ∧ (0 : Int) ≤ (wordEval env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 0))).toInt ∧ (wordEval env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 0))).toInt + 4 ≤ 134 ∧ ((wordEval env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 0))).toInt + 4) * 4 ≤ 134217728 ∧ (0 : Int) < 4 ∧ (4 : Int) ≤ 134) ∧
    (∀ env : Nat → Int, 0 ≤ env 0 ∧ env 0 < 16 → AllInRange env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 0)) ∧ (0 : Int) ≤ (wordEval env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 0))).toInt ∧ (wordEval env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 0))).toInt + 4 ≤ 134 ∧ ((wordEval env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 0))).toInt + 4) * 4 ≤ 134217728 ∧ (0 : Int) < 4 ∧ (4 : Int) ≤ 134) ∧
    (∀ env : Nat → Int, 0 ≤ env 0 ∧ env 0 < 16 → AllInRange env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 0)) ∧ (0 : Int) ≤ (wordEval env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 0))).toInt ∧ (wordEval env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 0))).toInt + 4 ≤ 134 ∧ ((wordEval env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 0))).toInt + 4) * 4 ≤ 134217728 ∧ (0 : Int) < 4 ∧ (4 : Int) ≤ 134) ∧
    (∀ env : Nat → Int, 0 ≤ env 0 ∧ env 0 < 16 → AllInRange env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 64)) ∧ (0 : Int) ≤ (wordEval env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 64))).toInt ∧ (wordEval env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 64))).toInt + 4 ≤ 134 ∧ ((wordEval env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 64))).toInt + 4) * 4 ≤ 134217728 ∧ (0 : Int) < 4 ∧ (4 : Int) ≤ 134) ∧
    (∀ env : Nat → Int, 0 ≤ env 0 ∧ env 0 < 16 → AllInRange env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 64)) ∧ (0 : Int) ≤ (wordEval env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 64))).toInt ∧ (wordEval env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 64))).toInt + 4 ≤ 134 ∧ ((wordEval env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 64))).toInt + 4) * 4 ≤ 134217728 ∧ (0 : Int) < 4 ∧ (4 : Int) ≤ 134) ∧
    (∀ env : Nat → Int, 0 ≤ env 0 ∧ env 0 < 16 → AllInRange env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 64)) ∧ (0 : Int) ≤ (wordEval env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 64))).toInt ∧ (wordEval env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 64))).toInt + 4 ≤ 134 ∧ ((wordEval env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 64))).toInt + 4) * 4 ≤ 134217728 ∧ (0 : Int) < 4 ∧ (4 : Int) ≤ 134) ∧
    (∀ env : Nat → Int, 0 ≤ env 0 ∧ env 0 < 16 → AllInRange env (IExpr.mulc 4 (IExpr.var 0)) ∧ (0 : Int) ≤ (wordEval env (IExpr.mulc 4 (IExpr.var 0))).toInt ∧ (wordEval env (IExpr.mulc 4 (IExpr.var 0))).toInt + 4 ≤ 320 ∧ ((wordEval env (IExpr.mulc 4 (IExpr.var 0))).toInt + 4) * 4 ≤ 134217728 ∧ (0 : Int) < 4 ∧ (4 : Int) ≤ 320) ∧
    (∀ env : Nat → Int, 0 ≤ env 0 ∧ env 0 < 16 → AllInRange env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 64)) ∧ (0 : Int) ≤ (wordEval env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 64))).toInt ∧ (wordEval env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 64))).toInt + 4 ≤ 320 ∧ ((wordEval env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 64))).toInt + 4) * 4 ≤ 134217728 ∧ (0 : Int) < 4 ∧ (4 : Int) ≤ 320) ∧
    (∀ env : Nat → Int, 0 ≤ env 0 ∧ env 0 < 16 → AllInRange env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 128)) ∧ (0 : Int) ≤ (wordEval env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 128))).toInt ∧ (wordEval env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 128))).toInt + 4 ≤ 320 ∧ ((wordEval env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 128))).toInt + 4) * 4 ≤ 134217728 ∧ (0 : Int) < 4 ∧ (4 : Int) ≤ 320) ∧
    (∀ env : Nat → Int, 0 ≤ env 0 ∧ env 0 < 16 → AllInRange env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 64)) ∧ (0 : Int) ≤ (wordEval env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 64))).toInt ∧ (wordEval env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 64))).toInt + 4 ≤ 320 ∧ ((wordEval env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 64))).toInt + 4) * 4 ≤ 134217728 ∧ (0 : Int) < 4 ∧ (4 : Int) ≤ 320) ∧
    (∀ env : Nat → Int, 0 ≤ env 0 ∧ env 0 < 16 → AllInRange env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 128)) ∧ (0 : Int) ≤ (wordEval env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 128))).toInt ∧ (wordEval env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 128))).toInt + 4 ≤ 320 ∧ ((wordEval env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 128))).toInt + 4) * 4 ≤ 134217728 ∧ (0 : Int) < 4 ∧ (4 : Int) ≤ 320) ∧
    (∀ env : Nat → Int, 0 ≤ env 0 ∧ env 0 < 16 → AllInRange env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 192)) ∧ (0 : Int) ≤ (wordEval env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 192))).toInt ∧ (wordEval env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 192))).toInt + 4 ≤ 320 ∧ ((wordEval env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 192))).toInt + 4) * 4 ≤ 134217728 ∧ (0 : Int) < 4 ∧ (4 : Int) ≤ 320) ∧
    (∀ env : Nat → Int, 0 ≤ env 0 ∧ env 0 < 16 → AllInRange env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 192)) ∧ (0 : Int) ≤ (wordEval env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 192))).toInt ∧ (wordEval env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 192))).toInt + 4 ≤ 320 ∧ ((wordEval env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 192))).toInt + 4) * 4 ≤ 134217728 ∧ (0 : Int) < 4 ∧ (4 : Int) ≤ 320) ∧
    (∀ env : Nat → Int, 0 ≤ env 0 ∧ env 0 < 16 → AllInRange env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 192)) ∧ (0 : Int) ≤ (wordEval env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 192))).toInt ∧ (wordEval env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 192))).toInt + 4 ≤ 320 ∧ ((wordEval env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 192))).toInt + 4) * 4 ≤ 134217728 ∧ (0 : Int) < 4 ∧ (4 : Int) ≤ 320) ∧
    (∀ env : Nat → Int, 0 ≤ env 0 ∧ env 0 < 16 → AllInRange env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 256)) ∧ (0 : Int) ≤ (wordEval env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 256))).toInt ∧ (wordEval env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 256))).toInt + 4 ≤ 320 ∧ ((wordEval env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 256))).toInt + 4) * 4 ≤ 134217728 ∧ (0 : Int) < 4 ∧ (4 : Int) ≤ 320) ∧
    (∀ env : Nat → Int, 0 ≤ env 0 ∧ env 0 < 16 → AllInRange env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 256)) ∧ (0 : Int) ≤ (wordEval env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 256))).toInt ∧ (wordEval env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 256))).toInt + 4 ≤ 320 ∧ ((wordEval env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 256))).toInt + 4) * 4 ≤ 134217728 ∧ (0 : Int) < 4 ∧ (4 : Int) ≤ 320) ∧
    (∀ env : Nat → Int, 0 ≤ env 0 ∧ env 0 < 16 → AllInRange env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 256)) ∧ (0 : Int) ≤ (wordEval env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 256))).toInt ∧ (wordEval env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 256))).toInt + 4 ≤ 320 ∧ ((wordEval env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 256))).toInt + 4) * 4 ≤ 134217728 ∧ (0 : Int) < 4 ∧ (4 : Int) ≤ 320) ∧
    (∀ env : Nat → Int, 0 ≤ env 0 ∧ env 0 < 16 → AllInRange env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 192)) ∧ (0 : Int) ≤ (wordEval env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 192))).toInt ∧ (wordEval env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 192))).toInt + 4 ≤ 320 ∧ ((wordEval env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 192))).toInt + 4) * 4 ≤ 134217728 ∧ (0 : Int) < 4 ∧ (4 : Int) ≤ 320) ∧
    (∀ env : Nat → Int, 0 ≤ env 0 ∧ env 0 < 16 → AllInRange env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 256)) ∧ (0 : Int) ≤ (wordEval env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 256))).toInt ∧ (wordEval env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 256))).toInt + 4 ≤ 320 ∧ ((wordEval env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 256))).toInt + 4) * 4 ≤ 134217728 ∧ (0 : Int) < 4 ∧ (4 : Int) ≤ 320) := by
  constructor
  ·
    intro env
    have hall : AllInRange env (IExpr.const 128) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.const 128) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env
    have hall : AllInRange env (IExpr.const 128) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.const 128) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env
    have hall : AllInRange env (IExpr.const 128) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.const 128) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env
    have hall : AllInRange env (IExpr.const 129) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.const 129) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env
    have hall : AllInRange env (IExpr.const 129) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.const 129) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env
    have hall : AllInRange env (IExpr.const 129) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.const 129) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env
    have hall : AllInRange env (IExpr.const 130) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.const 130) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env
    have hall : AllInRange env (IExpr.const 130) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.const 130) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env
    have hall : AllInRange env (IExpr.const 130) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.const 130) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env
    have hall : AllInRange env (IExpr.const 131) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.const 131) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env
    have hall : AllInRange env (IExpr.const 131) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.const 131) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env
    have hall : AllInRange env (IExpr.const 131) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.const 131) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env
    have hall : AllInRange env (IExpr.const 132) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.const 132) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env
    have hall : AllInRange env (IExpr.const 132) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.const 132) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env
    have hall : AllInRange env (IExpr.const 132) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.const 132) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env
    have hall : AllInRange env (IExpr.const 133) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.const 133) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env
    have hall : AllInRange env (IExpr.const 133) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.const 133) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env
    have hall : AllInRange env (IExpr.const 133) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.const 133) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env h
    have hall : AllInRange env (IExpr.mulc 4 (IExpr.var 0)) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.mulc 4 (IExpr.var 0)) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env h
    have hall : AllInRange env (IExpr.mulc 4 (IExpr.var 0)) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.mulc 4 (IExpr.var 0)) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env h
    have hall : AllInRange env (IExpr.mulc 4 (IExpr.var 0)) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.mulc 4 (IExpr.var 0)) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env h
    have hall : AllInRange env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 0)) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 0)) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env h
    have hall : AllInRange env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 0)) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 0)) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env h
    have hall : AllInRange env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 0)) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 0)) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env h
    have hall : AllInRange env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 64)) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 64)) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env h
    have hall : AllInRange env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 64)) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 64)) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env h
    have hall : AllInRange env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 64)) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 64)) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env h
    have hall : AllInRange env (IExpr.mulc 4 (IExpr.var 0)) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.mulc 4 (IExpr.var 0)) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env h
    have hall : AllInRange env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 64)) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 64)) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env h
    have hall : AllInRange env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 128)) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 128)) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env h
    have hall : AllInRange env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 64)) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 64)) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env h
    have hall : AllInRange env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 128)) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 128)) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env h
    have hall : AllInRange env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 192)) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 192)) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env h
    have hall : AllInRange env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 192)) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 192)) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env h
    have hall : AllInRange env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 192)) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 192)) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env h
    have hall : AllInRange env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 256)) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 256)) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env h
    have hall : AllInRange env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 256)) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 256)) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env h
    have hall : AllInRange env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 256)) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 256)) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env h
    have hall : AllInRange env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 192)) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 192)) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  intro env h
  have hall : AllInRange env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 256)) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
  have hw := exact_eval_eq_word_eval env (IExpr.add (IExpr.mulc 4 (IExpr.var 0)) (IExpr.const 256)) hall
  refine ⟨hall, ?_⟩
  rw [hw]; dsimp [exactEval]; omega

def adsp_w3_synth64_step_0_prog : Prog :=
  (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim)) Prog.prim))))) (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim)) Prog.prim))))) (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim)))) (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim)) Prog.prim))))) (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim)) Prog.prim))))) (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim)) Prog.prim))))) (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim)) Prog.prim))))) (Prog.chain (Prog.counted 16 (Prog.chain (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim Prog.prim) (Prog.chain Prog.prim Prog.prim))) (Prog.chain (Prog.chain Prog.prim Prog.prim) Prog.prim))) Prog.prim)) Prog.prim)) (Prog.chain (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim)) (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim)))) (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim)) Prog.prim))) Prog.prim)) Prog.prim)) (Prog.chain (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim)) (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim)))) (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim)) Prog.prim))) Prog.prim)) Prog.prim)) (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim Prog.prim) Prog.prim)) Prog.prim)) (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim)) (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim))) (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim)) Prog.prim)))) (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim))) (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim Prog.prim) (Prog.chain Prog.prim Prog.prim))) Prog.prim))))) (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim)) (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim)) (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim Prog.prim) (Prog.chain (Prog.chain Prog.prim Prog.prim) (Prog.chain (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim Prog.prim) (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim)) Prog.prim))))) (Prog.chain (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim Prog.prim) (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim)) Prog.prim))))) (Prog.chain (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim)) (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim)))) (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim)) Prog.prim))) Prog.prim)) Prog.prim)) (Prog.chain (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim)) (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim)))) (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim)) Prog.prim))) Prog.prim)) Prog.prim)) (Prog.chain (Prog.chain Prog.prim Prog.prim) (Prog.chain (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim Prog.prim) (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim Prog.prim) Prog.prim))))) (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim Prog.prim) (Prog.chain Prog.prim Prog.prim))))) (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim Prog.prim) (Prog.chain (Prog.chain Prog.prim Prog.prim) (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim Prog.prim) (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim Prog.prim) (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim Prog.prim) (Prog.chain (Prog.chain Prog.prim Prog.prim) Prog.prim))))))))))) Prog.prim))) (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim Prog.prim) (Prog.chain (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim Prog.prim) (Prog.chain Prog.prim Prog.prim))) (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim Prog.prim) (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim))) (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim Prog.prim) (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim Prog.prim) (Prog.chain Prog.prim Prog.prim))))))))))) Prog.prim))) (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim)) (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim)) (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim))) (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim))))))))))))))))))))))))))))))))))) (Prog.chain (Prog.chain Prog.prim Prog.prim) (Prog.chain Prog.prim Prog.prim))))))))))))

/-- IR-level work-bound certificate for kernel adsp_w3_synth64: evaluates staticBound directly on each
step's Prog AST and proves the total call cost stays within the ceiling for all frames ≤ max_frames. -/
theorem adsp_w3_synth64_work_bound (frames : Nat) (hf : frames ≤ 128) :
    frames * (20 + staticBound adsp_w3_synth64_step_0_prog) + 32 * (16 + 1) + 16 * 80 + 136 ≤ 524288 := by
  have hs0 : staticBound adsp_w3_synth64_step_0_prog = 3644 := by decide +kernel
  rw [hs0]
  omega

end AdspCertificates

namespace AdspCertificates

/-- Layout soundness certificate for kernel adsp_w6_comp_lim: power-of-two base alignments cover every region,
and all slab and constant regions are aligned, positive-sized, in bounds, and pairwise disjoint. -/
theorem adsp_w6_comp_lim_layout_ok :
    384 ≤ 5504 ∧ 5504 ≤ 67108864 ∧ 128 ≤ 128 ∧ 128 ≤ 4096 ∧ 128 = 2 ^ 7 ∧ 5504 % 128 = 0 ∧ 0 ≤ 16777216 ∧ 16 ≤ 16 ∧ 16 ≤ 4096 ∧ 16 = 2 ^ 4 ∧
    0 < 28 ∧ 16 ≤ 128 ∧ 128 % 16 = 0 ∧ 384 ≤ 384 ∧ 384 + 28 ≤ 5504 ∧ 384 % 16 = 0 ∧
    0 < 8 ∧ 16 ≤ 128 ∧ 128 % 16 = 0 ∧ 412 ≤ 416 ∧ 416 + 8 ≤ 5504 ∧ 416 % 16 = 0 ∧
    0 < 128 ∧ 16 ≤ 128 ∧ 128 % 16 = 0 ∧ 424 ≤ 432 ∧ 432 + 128 ≤ 5504 ∧ 432 % 16 = 0 ∧
    0 < 128 ∧ 16 ≤ 128 ∧ 128 % 16 = 0 ∧ 560 ≤ 560 ∧ 560 + 128 ≤ 5504 ∧ 560 % 16 = 0 ∧
    0 < 8 ∧ 16 ≤ 128 ∧ 128 % 16 = 0 ∧ 688 ≤ 688 ∧ 688 + 8 ≤ 5504 ∧ 688 % 16 = 0 ∧
    0 < 128 ∧ 16 ≤ 128 ∧ 128 % 16 = 0 ∧ 696 ≤ 704 ∧ 704 + 128 ≤ 5504 ∧ 704 % 16 = 0 ∧
    0 < 128 ∧ 16 ≤ 128 ∧ 128 % 16 = 0 ∧ 832 ≤ 832 ∧ 832 + 128 ≤ 5504 ∧ 832 % 16 = 0 ∧
    0 < 1024 ∧ 16 ≤ 128 ∧ 128 % 16 = 0 ∧ 960 ≤ 960 ∧ 960 + 1024 ≤ 5504 ∧ 960 % 16 = 0 ∧
    0 < 1024 ∧ 16 ≤ 128 ∧ 128 % 16 = 0 ∧ 1984 ≤ 1984 ∧ 1984 + 1024 ≤ 5504 ∧ 1984 % 16 = 0 ∧
    0 < 1536 ∧ 16 ≤ 128 ∧ 128 % 16 = 0 ∧ 3008 ≤ 3008 ∧ 3008 + 1536 ≤ 5504 ∧ 3008 % 16 = 0 ∧
    0 < 768 ∧ 16 ≤ 128 ∧ 128 % 16 = 0 ∧ 4544 ≤ 4544 ∧ 4544 + 768 ≤ 5504 ∧ 4544 % 16 = 0 ∧
    0 < 40 ∧ 16 ≤ 128 ∧ 128 % 16 = 0 ∧ 5312 ≤ 5312 ∧ 5312 + 40 ≤ 5504 ∧ 5312 % 16 = 0 ∧
    0 < 20 ∧ 16 ≤ 128 ∧ 128 % 16 = 0 ∧ 5352 ≤ 5360 ∧ 5360 + 20 ≤ 5504 ∧ 5360 % 16 = 0 := by
  omega

/-- IR-level memory-access bounds certificate for kernel adsp_w6_comp_lim: for every admitted loop
environment, every IR index expression satisfies AllInRange and wrapping 32-bit wordEval
stays within its region count and below 2^27 bytes. -/
theorem adsp_w6_comp_lim_access_in_bounds :
    (∀ env : Nat → Int, AllInRange env (IExpr.mask 5 (IExpr.var 0)) ∧ (0 : Int) ≤ (wordEval env (IExpr.mask 5 (IExpr.var 0))).toInt ∧ (wordEval env (IExpr.mask 5 (IExpr.var 0))).toInt + 1 ≤ 32 ∧ ((wordEval env (IExpr.mask 5 (IExpr.var 0))).toInt + 1) * 4 ≤ 134217728 ∧ (0 : Int) < 1 ∧ (1 : Int) ≤ 32) ∧
    (∀ env : Nat → Int, AllInRange env (IExpr.mask 5 (IExpr.var 0)) ∧ (0 : Int) ≤ (wordEval env (IExpr.mask 5 (IExpr.var 0))).toInt ∧ (wordEval env (IExpr.mask 5 (IExpr.var 0))).toInt + 1 ≤ 32 ∧ ((wordEval env (IExpr.mask 5 (IExpr.var 0))).toInt + 1) * 4 ≤ 134217728 ∧ (0 : Int) < 1 ∧ (1 : Int) ≤ 32) ∧
    (∀ env : Nat → Int, AllInRange env (IExpr.mask 5 (IExpr.var 0)) ∧ (0 : Int) ≤ (wordEval env (IExpr.mask 5 (IExpr.var 0))).toInt ∧ (wordEval env (IExpr.mask 5 (IExpr.var 0))).toInt + 1 ≤ 32 ∧ ((wordEval env (IExpr.mask 5 (IExpr.var 0))).toInt + 1) * 4 ≤ 134217728 ∧ (0 : Int) < 1 ∧ (1 : Int) ≤ 32) ∧
    (∀ env : Nat → Int, AllInRange env (IExpr.mask 5 (IExpr.var 0)) ∧ (0 : Int) ≤ (wordEval env (IExpr.mask 5 (IExpr.var 0))).toInt ∧ (wordEval env (IExpr.mask 5 (IExpr.var 0))).toInt + 1 ≤ 32 ∧ ((wordEval env (IExpr.mask 5 (IExpr.var 0))).toInt + 1) * 4 ≤ 134217728 ∧ (0 : Int) < 1 ∧ (1 : Int) ≤ 32) ∧
    (∀ env : Nat → Int, AllInRange env (IExpr.const 0) ∧ (0 : Int) ≤ (wordEval env (IExpr.const 0)).toInt ∧ (wordEval env (IExpr.const 0)).toInt + 1 ≤ 7 ∧ ((wordEval env (IExpr.const 0)).toInt + 1) * 4 ≤ 134217728 ∧ (0 : Int) < 1 ∧ (1 : Int) ≤ 7) ∧
    (∀ env : Nat → Int, AllInRange env (IExpr.const 0) ∧ (0 : Int) ≤ (wordEval env (IExpr.const 0)).toInt ∧ (wordEval env (IExpr.const 0)).toInt + 1 ≤ 7 ∧ ((wordEval env (IExpr.const 0)).toInt + 1) * 4 ≤ 134217728 ∧ (0 : Int) < 1 ∧ (1 : Int) ≤ 7) ∧
    (∀ env : Nat → Int, AllInRange env (IExpr.const 0) ∧ (0 : Int) ≤ (wordEval env (IExpr.const 0)).toInt ∧ (wordEval env (IExpr.const 0)).toInt + 1 ≤ 7 ∧ ((wordEval env (IExpr.const 0)).toInt + 1) * 4 ≤ 134217728 ∧ (0 : Int) < 1 ∧ (1 : Int) ≤ 7) ∧
    (∀ env : Nat → Int, AllInRange env (IExpr.const 1) ∧ (0 : Int) ≤ (wordEval env (IExpr.const 1)).toInt ∧ (wordEval env (IExpr.const 1)).toInt + 1 ≤ 7 ∧ ((wordEval env (IExpr.const 1)).toInt + 1) * 4 ≤ 134217728 ∧ (0 : Int) < 1 ∧ (1 : Int) ≤ 7) ∧
    (∀ env : Nat → Int, AllInRange env (IExpr.const 1) ∧ (0 : Int) ≤ (wordEval env (IExpr.const 1)).toInt ∧ (wordEval env (IExpr.const 1)).toInt + 1 ≤ 7 ∧ ((wordEval env (IExpr.const 1)).toInt + 1) * 4 ≤ 134217728 ∧ (0 : Int) < 1 ∧ (1 : Int) ≤ 7) ∧
    (∀ env : Nat → Int, AllInRange env (IExpr.const 1) ∧ (0 : Int) ≤ (wordEval env (IExpr.const 1)).toInt ∧ (wordEval env (IExpr.const 1)).toInt + 1 ≤ 7 ∧ ((wordEval env (IExpr.const 1)).toInt + 1) * 4 ≤ 134217728 ∧ (0 : Int) < 1 ∧ (1 : Int) ≤ 7) ∧
    (∀ env : Nat → Int, AllInRange env (IExpr.const 2) ∧ (0 : Int) ≤ (wordEval env (IExpr.const 2)).toInt ∧ (wordEval env (IExpr.const 2)).toInt + 1 ≤ 7 ∧ ((wordEval env (IExpr.const 2)).toInt + 1) * 4 ≤ 134217728 ∧ (0 : Int) < 1 ∧ (1 : Int) ≤ 7) ∧
    (∀ env : Nat → Int, AllInRange env (IExpr.const 2) ∧ (0 : Int) ≤ (wordEval env (IExpr.const 2)).toInt ∧ (wordEval env (IExpr.const 2)).toInt + 1 ≤ 7 ∧ ((wordEval env (IExpr.const 2)).toInt + 1) * 4 ≤ 134217728 ∧ (0 : Int) < 1 ∧ (1 : Int) ≤ 7) ∧
    (∀ env : Nat → Int, AllInRange env (IExpr.const 2) ∧ (0 : Int) ≤ (wordEval env (IExpr.const 2)).toInt ∧ (wordEval env (IExpr.const 2)).toInt + 1 ≤ 7 ∧ ((wordEval env (IExpr.const 2)).toInt + 1) * 4 ≤ 134217728 ∧ (0 : Int) < 1 ∧ (1 : Int) ≤ 7) ∧
    (∀ env : Nat → Int, AllInRange env (IExpr.const 3) ∧ (0 : Int) ≤ (wordEval env (IExpr.const 3)).toInt ∧ (wordEval env (IExpr.const 3)).toInt + 1 ≤ 7 ∧ ((wordEval env (IExpr.const 3)).toInt + 1) * 4 ≤ 134217728 ∧ (0 : Int) < 1 ∧ (1 : Int) ≤ 7) ∧
    (∀ env : Nat → Int, AllInRange env (IExpr.const 3) ∧ (0 : Int) ≤ (wordEval env (IExpr.const 3)).toInt ∧ (wordEval env (IExpr.const 3)).toInt + 1 ≤ 7 ∧ ((wordEval env (IExpr.const 3)).toInt + 1) * 4 ≤ 134217728 ∧ (0 : Int) < 1 ∧ (1 : Int) ≤ 7) ∧
    (∀ env : Nat → Int, AllInRange env (IExpr.const 3) ∧ (0 : Int) ≤ (wordEval env (IExpr.const 3)).toInt ∧ (wordEval env (IExpr.const 3)).toInt + 1 ≤ 7 ∧ ((wordEval env (IExpr.const 3)).toInt + 1) * 4 ≤ 134217728 ∧ (0 : Int) < 1 ∧ (1 : Int) ≤ 7) ∧
    (∀ env : Nat → Int, AllInRange env (IExpr.const 4) ∧ (0 : Int) ≤ (wordEval env (IExpr.const 4)).toInt ∧ (wordEval env (IExpr.const 4)).toInt + 1 ≤ 7 ∧ ((wordEval env (IExpr.const 4)).toInt + 1) * 4 ≤ 134217728 ∧ (0 : Int) < 1 ∧ (1 : Int) ≤ 7) ∧
    (∀ env : Nat → Int, AllInRange env (IExpr.const 4) ∧ (0 : Int) ≤ (wordEval env (IExpr.const 4)).toInt ∧ (wordEval env (IExpr.const 4)).toInt + 1 ≤ 7 ∧ ((wordEval env (IExpr.const 4)).toInt + 1) * 4 ≤ 134217728 ∧ (0 : Int) < 1 ∧ (1 : Int) ≤ 7) ∧
    (∀ env : Nat → Int, AllInRange env (IExpr.const 4) ∧ (0 : Int) ≤ (wordEval env (IExpr.const 4)).toInt ∧ (wordEval env (IExpr.const 4)).toInt + 1 ≤ 7 ∧ ((wordEval env (IExpr.const 4)).toInt + 1) * 4 ≤ 134217728 ∧ (0 : Int) < 1 ∧ (1 : Int) ≤ 7) ∧
    (∀ env : Nat → Int, AllInRange env (IExpr.const 0) ∧ (0 : Int) ≤ (wordEval env (IExpr.const 0)).toInt ∧ (wordEval env (IExpr.const 0)).toInt + 1 ≤ 2 ∧ ((wordEval env (IExpr.const 0)).toInt + 1) * 4 ≤ 134217728 ∧ (0 : Int) < 1 ∧ (1 : Int) ≤ 2) ∧
    (∀ env : Nat → Int, AllInRange env (IExpr.const 1) ∧ (0 : Int) ≤ (wordEval env (IExpr.const 1)).toInt ∧ (wordEval env (IExpr.const 1)).toInt + 1 ≤ 2 ∧ ((wordEval env (IExpr.const 1)).toInt + 1) * 4 ≤ 134217728 ∧ (0 : Int) < 1 ∧ (1 : Int) ≤ 2) ∧
    (∀ env : Nat → Int, AllInRange env (IExpr.const 1) ∧ (0 : Int) ≤ (wordEval env (IExpr.const 1)).toInt ∧ (wordEval env (IExpr.const 1)).toInt + 1 ≤ 2 ∧ ((wordEval env (IExpr.const 1)).toInt + 1) * 4 ≤ 134217728 ∧ (0 : Int) < 1 ∧ (1 : Int) ≤ 2) ∧
    (∀ env : Nat → Int, AllInRange env (IExpr.const 1) ∧ (0 : Int) ≤ (wordEval env (IExpr.const 1)).toInt ∧ (wordEval env (IExpr.const 1)).toInt + 1 ≤ 2 ∧ ((wordEval env (IExpr.const 1)).toInt + 1) * 4 ≤ 134217728 ∧ (0 : Int) < 1 ∧ (1 : Int) ≤ 2) ∧
    (∀ env : Nat → Int, AllInRange env (IExpr.const 0) ∧ (0 : Int) ≤ (wordEval env (IExpr.const 0)).toInt ∧ (wordEval env (IExpr.const 0)).toInt + 1 ≤ 2 ∧ ((wordEval env (IExpr.const 0)).toInt + 1) * 4 ≤ 134217728 ∧ (0 : Int) < 1 ∧ (1 : Int) ≤ 2) ∧
    (∀ env : Nat → Int, AllInRange env (IExpr.const 1) ∧ (0 : Int) ≤ (wordEval env (IExpr.const 1)).toInt ∧ (wordEval env (IExpr.const 1)).toInt + 1 ≤ 2 ∧ ((wordEval env (IExpr.const 1)).toInt + 1) * 4 ≤ 134217728 ∧ (0 : Int) < 1 ∧ (1 : Int) ≤ 2) ∧
    (∀ env : Nat → Int, AllInRange env (IExpr.mask 5 (IExpr.var 0)) ∧ (0 : Int) ≤ (wordEval env (IExpr.mask 5 (IExpr.var 0))).toInt ∧ (wordEval env (IExpr.mask 5 (IExpr.var 0))).toInt + 1 ≤ 32 ∧ ((wordEval env (IExpr.mask 5 (IExpr.var 0))).toInt + 1) * 4 ≤ 134217728 ∧ (0 : Int) < 1 ∧ (1 : Int) ≤ 32) ∧
    (∀ env : Nat → Int, AllInRange env (IExpr.mask 5 (IExpr.var 0)) ∧ (0 : Int) ≤ (wordEval env (IExpr.mask 5 (IExpr.var 0))).toInt ∧ (wordEval env (IExpr.mask 5 (IExpr.var 0))).toInt + 1 ≤ 32 ∧ ((wordEval env (IExpr.mask 5 (IExpr.var 0))).toInt + 1) * 4 ≤ 134217728 ∧ (0 : Int) < 1 ∧ (1 : Int) ≤ 32) ∧
    (∀ env : Nat → Int, AllInRange env (IExpr.mask 5 (IExpr.var 0)) ∧ (0 : Int) ≤ (wordEval env (IExpr.mask 5 (IExpr.var 0))).toInt ∧ (wordEval env (IExpr.mask 5 (IExpr.var 0))).toInt + 1 ≤ 32 ∧ ((wordEval env (IExpr.mask 5 (IExpr.var 0))).toInt + 1) * 4 ≤ 134217728 ∧ (0 : Int) < 1 ∧ (1 : Int) ≤ 32) ∧
    (∀ env : Nat → Int, AllInRange env (IExpr.mask 5 (IExpr.var 0)) ∧ (0 : Int) ≤ (wordEval env (IExpr.mask 5 (IExpr.var 0))).toInt ∧ (wordEval env (IExpr.mask 5 (IExpr.var 0))).toInt + 1 ≤ 32 ∧ ((wordEval env (IExpr.mask 5 (IExpr.var 0))).toInt + 1) * 4 ≤ 134217728 ∧ (0 : Int) < 1 ∧ (1 : Int) ≤ 32) ∧
    (∀ env : Nat → Int, AllInRange env (IExpr.const 5) ∧ (0 : Int) ≤ (wordEval env (IExpr.const 5)).toInt ∧ (wordEval env (IExpr.const 5)).toInt + 1 ≤ 7 ∧ ((wordEval env (IExpr.const 5)).toInt + 1) * 4 ≤ 134217728 ∧ (0 : Int) < 1 ∧ (1 : Int) ≤ 7) ∧
    (∀ env : Nat → Int, AllInRange env (IExpr.const 5) ∧ (0 : Int) ≤ (wordEval env (IExpr.const 5)).toInt ∧ (wordEval env (IExpr.const 5)).toInt + 1 ≤ 7 ∧ ((wordEval env (IExpr.const 5)).toInt + 1) * 4 ≤ 134217728 ∧ (0 : Int) < 1 ∧ (1 : Int) ≤ 7) ∧
    (∀ env : Nat → Int, AllInRange env (IExpr.const 5) ∧ (0 : Int) ≤ (wordEval env (IExpr.const 5)).toInt ∧ (wordEval env (IExpr.const 5)).toInt + 1 ≤ 7 ∧ ((wordEval env (IExpr.const 5)).toInt + 1) * 4 ≤ 134217728 ∧ (0 : Int) < 1 ∧ (1 : Int) ≤ 7) ∧
    (∀ env : Nat → Int, AllInRange env (IExpr.const 6) ∧ (0 : Int) ≤ (wordEval env (IExpr.const 6)).toInt ∧ (wordEval env (IExpr.const 6)).toInt + 1 ≤ 7 ∧ ((wordEval env (IExpr.const 6)).toInt + 1) * 4 ≤ 134217728 ∧ (0 : Int) < 1 ∧ (1 : Int) ≤ 7) ∧
    (∀ env : Nat → Int, AllInRange env (IExpr.const 6) ∧ (0 : Int) ≤ (wordEval env (IExpr.const 6)).toInt ∧ (wordEval env (IExpr.const 6)).toInt + 1 ≤ 7 ∧ ((wordEval env (IExpr.const 6)).toInt + 1) * 4 ≤ 134217728 ∧ (0 : Int) < 1 ∧ (1 : Int) ≤ 7) ∧
    (∀ env : Nat → Int, AllInRange env (IExpr.const 6) ∧ (0 : Int) ≤ (wordEval env (IExpr.const 6)).toInt ∧ (wordEval env (IExpr.const 6)).toInt + 1 ≤ 7 ∧ ((wordEval env (IExpr.const 6)).toInt + 1) * 4 ≤ 134217728 ∧ (0 : Int) < 1 ∧ (1 : Int) ≤ 7) ∧
    (∀ env : Nat → Int, AllInRange env (IExpr.const 0) ∧ (0 : Int) ≤ (wordEval env (IExpr.const 0)).toInt ∧ (wordEval env (IExpr.const 0)).toInt + 1 ≤ 2 ∧ ((wordEval env (IExpr.const 0)).toInt + 1) * 4 ≤ 134217728 ∧ (0 : Int) < 1 ∧ (1 : Int) ≤ 2) ∧
    (∀ env : Nat → Int, AllInRange env (IExpr.const 1) ∧ (0 : Int) ≤ (wordEval env (IExpr.const 1)).toInt ∧ (wordEval env (IExpr.const 1)).toInt + 1 ≤ 2 ∧ ((wordEval env (IExpr.const 1)).toInt + 1) * 4 ≤ 134217728 ∧ (0 : Int) < 1 ∧ (1 : Int) ≤ 2) ∧
    (∀ env : Nat → Int, AllInRange env (IExpr.const 1) ∧ (0 : Int) ≤ (wordEval env (IExpr.const 1)).toInt ∧ (wordEval env (IExpr.const 1)).toInt + 1 ≤ 2 ∧ ((wordEval env (IExpr.const 1)).toInt + 1) * 4 ≤ 134217728 ∧ (0 : Int) < 1 ∧ (1 : Int) ≤ 2) ∧
    (∀ env : Nat → Int, AllInRange env (IExpr.const 1) ∧ (0 : Int) ≤ (wordEval env (IExpr.const 1)).toInt ∧ (wordEval env (IExpr.const 1)).toInt + 1 ≤ 2 ∧ ((wordEval env (IExpr.const 1)).toInt + 1) * 4 ≤ 134217728 ∧ (0 : Int) < 1 ∧ (1 : Int) ≤ 2) ∧
    (∀ env : Nat → Int, AllInRange env (IExpr.const 0) ∧ (0 : Int) ≤ (wordEval env (IExpr.const 0)).toInt ∧ (wordEval env (IExpr.const 0)).toInt + 1 ≤ 2 ∧ ((wordEval env (IExpr.const 0)).toInt + 1) * 4 ≤ 134217728 ∧ (0 : Int) < 1 ∧ (1 : Int) ≤ 2) ∧
    (∀ env : Nat → Int, AllInRange env (IExpr.const 1) ∧ (0 : Int) ≤ (wordEval env (IExpr.const 1)).toInt ∧ (wordEval env (IExpr.const 1)).toInt + 1 ≤ 2 ∧ ((wordEval env (IExpr.const 1)).toInt + 1) * 4 ≤ 134217728 ∧ (0 : Int) < 1 ∧ (1 : Int) ≤ 2) := by
  constructor
  ·
    intro env
    have hm0 := mask_range 5 (by omega) (wordEval env (IExpr.var 0))
    have hall : AllInRange env (IExpr.mask 5 (IExpr.var 0)) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.mask 5 (IExpr.var 0)) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env
    have hm0 := mask_range 5 (by omega) (wordEval env (IExpr.var 0))
    have hall : AllInRange env (IExpr.mask 5 (IExpr.var 0)) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.mask 5 (IExpr.var 0)) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env
    have hm0 := mask_range 5 (by omega) (wordEval env (IExpr.var 0))
    have hall : AllInRange env (IExpr.mask 5 (IExpr.var 0)) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.mask 5 (IExpr.var 0)) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env
    have hm0 := mask_range 5 (by omega) (wordEval env (IExpr.var 0))
    have hall : AllInRange env (IExpr.mask 5 (IExpr.var 0)) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.mask 5 (IExpr.var 0)) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env
    have hall : AllInRange env (IExpr.const 0) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.const 0) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env
    have hall : AllInRange env (IExpr.const 0) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.const 0) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env
    have hall : AllInRange env (IExpr.const 0) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.const 0) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env
    have hall : AllInRange env (IExpr.const 1) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.const 1) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env
    have hall : AllInRange env (IExpr.const 1) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.const 1) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env
    have hall : AllInRange env (IExpr.const 1) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.const 1) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env
    have hall : AllInRange env (IExpr.const 2) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.const 2) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env
    have hall : AllInRange env (IExpr.const 2) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.const 2) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env
    have hall : AllInRange env (IExpr.const 2) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.const 2) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env
    have hall : AllInRange env (IExpr.const 3) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.const 3) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env
    have hall : AllInRange env (IExpr.const 3) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.const 3) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env
    have hall : AllInRange env (IExpr.const 3) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.const 3) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env
    have hall : AllInRange env (IExpr.const 4) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.const 4) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env
    have hall : AllInRange env (IExpr.const 4) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.const 4) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env
    have hall : AllInRange env (IExpr.const 4) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.const 4) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env
    have hall : AllInRange env (IExpr.const 0) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.const 0) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env
    have hall : AllInRange env (IExpr.const 1) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.const 1) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env
    have hall : AllInRange env (IExpr.const 1) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.const 1) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env
    have hall : AllInRange env (IExpr.const 1) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.const 1) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env
    have hall : AllInRange env (IExpr.const 0) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.const 0) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env
    have hall : AllInRange env (IExpr.const 1) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.const 1) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env
    have hm0 := mask_range 5 (by omega) (wordEval env (IExpr.var 0))
    have hall : AllInRange env (IExpr.mask 5 (IExpr.var 0)) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.mask 5 (IExpr.var 0)) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env
    have hm0 := mask_range 5 (by omega) (wordEval env (IExpr.var 0))
    have hall : AllInRange env (IExpr.mask 5 (IExpr.var 0)) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.mask 5 (IExpr.var 0)) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env
    have hm0 := mask_range 5 (by omega) (wordEval env (IExpr.var 0))
    have hall : AllInRange env (IExpr.mask 5 (IExpr.var 0)) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.mask 5 (IExpr.var 0)) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env
    have hm0 := mask_range 5 (by omega) (wordEval env (IExpr.var 0))
    have hall : AllInRange env (IExpr.mask 5 (IExpr.var 0)) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.mask 5 (IExpr.var 0)) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env
    have hall : AllInRange env (IExpr.const 5) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.const 5) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env
    have hall : AllInRange env (IExpr.const 5) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.const 5) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env
    have hall : AllInRange env (IExpr.const 5) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.const 5) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env
    have hall : AllInRange env (IExpr.const 6) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.const 6) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env
    have hall : AllInRange env (IExpr.const 6) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.const 6) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env
    have hall : AllInRange env (IExpr.const 6) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.const 6) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env
    have hall : AllInRange env (IExpr.const 0) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.const 0) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env
    have hall : AllInRange env (IExpr.const 1) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.const 1) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env
    have hall : AllInRange env (IExpr.const 1) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.const 1) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env
    have hall : AllInRange env (IExpr.const 1) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.const 1) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  constructor
  ·
    intro env
    have hall : AllInRange env (IExpr.const 0) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
    have hw := exact_eval_eq_word_eval env (IExpr.const 0) hall
    refine ⟨hall, ?_⟩
    rw [hw]; dsimp [exactEval]; omega
  intro env
  have hall : AllInRange env (IExpr.const 1) := by dsimp [AllInRange, InR, exactEval, GrammarOk]; repeat (first | trivial | omega | constructor)
  have hw := exact_eval_eq_word_eval env (IExpr.const 1) hall
  refine ⟨hall, ?_⟩
  rw [hw]; dsimp [exactEval]; omega

def adsp_w6_comp_lim_step_0_prog : Prog :=
  (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim))) (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim))) (Prog.chain (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim)) (Prog.chain Prog.prim Prog.prim))) (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim)) (Prog.chain Prog.prim Prog.prim))))) (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim)) Prog.prim)))) (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim)) Prog.prim)))) (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim)) Prog.prim)))) (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim)) Prog.prim)))) (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim)) Prog.prim)))) (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim)) (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim)) Prog.prim)))) (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim)) (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim)) (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim))) (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim)))) (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim Prog.prim) (Prog.chain (Prog.chain Prog.prim Prog.prim) (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim))) (Prog.chain (Prog.chain Prog.prim Prog.prim) (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim)) (Prog.chain (Prog.chain Prog.prim Prog.prim) (Prog.chain (Prog.chain Prog.prim Prog.prim) (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim)) (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim)) (Prog.chain (Prog.chain Prog.prim Prog.prim) (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim)) Prog.prim)))) (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim)) (Prog.chain (Prog.chain Prog.prim Prog.prim) (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim Prog.prim) (Prog.chain (Prog.chain Prog.prim Prog.prim) (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim)) Prog.prim)))) (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim))) (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim))) (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim))))))))))))))))))))))))))))))))))))))))))))))))))

def adsp_w6_comp_lim_step_1_prog : Prog :=
  (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim))) (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim))) (Prog.chain (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim)) (Prog.chain Prog.prim Prog.prim))) (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim)) (Prog.chain Prog.prim Prog.prim))))) (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim)) Prog.prim)))) (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim)) Prog.prim)))) (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim)) (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim)) Prog.prim)))) (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim))))) (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim)))) (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim Prog.prim)) (Prog.chain (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim Prog.prim) Prog.prim))))) (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain Prog.prim (Prog.chain (Prog.chain Prog.prim Prog.prim) Prog.prim))))))))))))))))))))))

/-- IR-level work-bound certificate for kernel adsp_w6_comp_lim: evaluates staticBound directly on each
step's Prog AST and proves the total call cost stays within the ceiling for all frames ≤ max_frames. -/
theorem adsp_w6_comp_lim_work_bound (frames : Nat) (hf : frames ≤ 128) :
    frames * (32 + staticBound adsp_w6_comp_lim_step_0_prog + staticBound adsp_w6_comp_lim_step_1_prog) + 32 * (16 + 1) + 16 * 80 + 144 ≤ 131072 := by
  have hs0 : staticBound adsp_w6_comp_lim_step_0_prog = 156 := by decide +kernel
  have hs1 : staticBound adsp_w6_comp_lim_step_1_prog = 79 := by decide +kernel
  rw [hs0, hs1]
  omega

end AdspCertificates

-- Axiom audit: one report for every theorem above.
#print axioms AdspCertificates.bmod_of_inR
#print axioms AdspCertificates.toInt_ofInt_of_inR
#print axioms AdspCertificates.mask_toNat
#print axioms AdspCertificates.mask_range
#print axioms AdspCertificates.clamp_range
#print axioms AdspCertificates.exact_eval_eq_word_eval
#print axioms AdspCertificates.modular_range
#print axioms AdspCertificates.sum_le_length_mul
#print axioms AdspCertificates.cost_le_bound
#print axioms AdspCertificates.foldl_min_le
#print axioms AdspCertificates.foldl_min_mem
#print axioms AdspCertificates.nextEnd_bounds
#print axioms AdspCertificates.nextEnd_mem
#print axioms AdspCertificates.nextEnd_min
#print axioms AdspCertificates.segsAux_covers
#print axioms AdspCertificates.filter_length_mono
#print axioms AdspCertificates.filter_length_lt
#print axioms AdspCertificates.cutsAfter_shrink
#print axioms AdspCertificates.segsAux_length
#print axioms AdspCertificates.segsAux_starts
#print axioms AdspCertificates.segsAux_cut_starts
#print axioms AdspCertificates.segments_partition
#print axioms AdspCertificates.periodicCuts_mem
#print axioms AdspCertificates.periodicCuts_length
#print axioms AdspCertificates.blocks_partition
#print axioms AdspCertificates.spaced_mul_le
#print axioms AdspCertificates.spaced_count_le
#print axioms AdspCertificates.periodic_total_le
#print axioms AdspCertificates.fade_total_le
#print axioms AdspCertificates.segments_count_le
#print axioms AdspCertificates.segProg_bound
#print axioms AdspCertificates.covers_sum
#print axioms AdspCertificates.cost_segments_le
#print axioms AdspCertificates.cost_blocks_le
#print axioms AdspCertificates.frameAt_pos
#print axioms AdspCertificates.runCall_pos
#print axioms AdspCertificates.runCall_add
#print axioms AdspCertificates.runCall_congr
#print axioms AdspCertificates.filter_append_outside
#print axioms AdspCertificates.filter_append_outside_left
#print axioms AdspCertificates.split_invariant
#print axioms AdspCertificates.split_invariant_seq
#print axioms AdspCertificates.applyAt_none
#print axioms AdspCertificates.duePeriodic_id
#print axioms AdspCertificates.dueFades_id
#print axioms AdspCertificates.phase2_id
#print axioms AdspCertificates.roomP_adv
#print axioms AdspCertificates.roomF_adv
#print axioms AdspCertificates.roomP_mono
#print axioms AdspCertificates.roomF_mono
#print axioms AdspCertificates.applyAt_pos_ps
#print axioms AdspCertificates.runCall_succ
#print axioms AdspCertificates.quietRun_succ
#print axioms AdspCertificates.runCall_quiet
#print axioms AdspCertificates.nextStamp_bounds
#print axioms AdspCertificates.minDue_bounds
#print axioms AdspCertificates.minFade_bounds
#print axioms AdspCertificates.segLen_props
#print axioms AdspCertificates.quietRun_effects
#print axioms AdspCertificates.progLt_start
#print axioms AdspCertificates.ok_applyAt
#print axioms AdspCertificates.ctrLt_due
#print axioms AdspCertificates.progLt_due
#print axioms AdspCertificates.dueFades_length
#print axioms AdspCertificates.duePeriodic_length
#print axioms AdspCertificates.quietRun_length
#print axioms AdspCertificates.runSeg_eq_runCall
#print axioms AdspCertificates.ctrLt_room1
#print axioms AdspCertificates.progLt_room1
#print axioms AdspCertificates.schedOk_frameAt
#print axioms AdspCertificates.schedOk_runCall
#print axioms AdspCertificates.nextStamp_cases
#print axioms AdspCertificates.minDue_cases
#print axioms AdspCertificates.minFade_cases
#print axioms AdspCertificates.ctrLt_zip
#print axioms AdspCertificates.progLt_zip
#print axioms AdspCertificates.segLen_end
#print axioms AdspCertificates.duePeriodic_get
#print axioms AdspCertificates.ctrLt_get
#print axioms AdspCertificates.frameAt_ctr
#print axioms AdspCertificates.completions_count
#print axioms AdspCertificates.cost_blocks_run
#print axioms AdspCertificates.buf_step
#print axioms AdspCertificates.block_step_frames
#print axioms AdspCertificates.bufOk_due
#print axioms AdspCertificates.bufOk_adv
#print axioms AdspCertificates.bufOk_fresh
#print axioms AdspCertificates.runCall_snoc
#print axioms AdspCertificates.block_inputs
#print axioms AdspCertificates.block_step_run
#print axioms AdspCertificates.lastN_range
#print axioms AdspCertificates.hist_run
#print axioms AdspCertificates.phase2_hist
#print axioms AdspCertificates.fade_start_replays
#print axioms AdspCertificates.startFades_count
#print axioms AdspCertificates.dueFades_count
#print axioms AdspCertificates.advFades_count
#print axioms AdspCertificates.startFades_length
#print axioms AdspCertificates.applyAt_count
#print axioms AdspCertificates.filter_window_succ
#print axioms AdspCertificates.starts_count
#print axioms AdspCertificates.cost_starts_run
#print axioms AdspCertificates.ring_wrap_ok
#print axioms AdspCertificates.occ_push
#print axioms AdspCertificates.occ_pop
#print axioms AdspCertificates.ring_no_overflow
#print axioms AdspCertificates.when_delta_ok
#print axioms AdspCertificates.slot_ne
#print axioms AdspCertificates.contents_push1
#print axioms AdspCertificates.contents_pop1
#print axioms AdspCertificates.ring_fifo
#print axioms AdspCertificates.pushN_cons
#print axioms AdspCertificates.contents_pushN
#print axioms AdspCertificates.writes_at
#print axioms AdspCertificates.writes_invisible
#print axioms AdspCertificates.contents_release
#print axioms AdspCertificates.ring_protocol
#print axioms AdspCertificates.occ_refines
#print axioms AdspCertificates.slot_refines
#print axioms AdspCertificates.window_bounds
#print axioms AdspCertificates.window_length
#print axioms AdspCertificates.drain_facts
#print axioms AdspCertificates.drain_budget_stop
#print axioms AdspCertificates.drain_skipped
#print axioms AdspCertificates.applied_frames_monotone
#print axioms AdspCertificates.drain_exact
#print axioms AdspCertificates.group_atomic
#print axioms AdspCertificates.unit_atomic
#print axioms AdspCertificates.drain_within_prefix
#print axioms AdspCertificates.malformed_skipped
#print axioms AdspCertificates.schedule_on_time
#print axioms AdspCertificates.schedule_when
#print axioms AdspCertificates.schedule_staged
#print axioms AdspCertificates.adsp_w1_gain_mix_layout_ok
#print axioms AdspCertificates.adsp_w1_gain_mix_access_in_bounds
#print axioms AdspCertificates.adsp_w1_gain_mix_work_bound
#print axioms AdspCertificates.adsp_w1_biquad8_layout_ok
#print axioms AdspCertificates.adsp_w1_biquad8_access_in_bounds
#print axioms AdspCertificates.adsp_w1_biquad8_work_bound
#print axioms AdspCertificates.adsp_w2_svf16_layout_ok
#print axioms AdspCertificates.adsp_w2_svf16_access_in_bounds
#print axioms AdspCertificates.adsp_w2_svf16_work_bound
#print axioms AdspCertificates.adsp_w1_delay_layout_ok
#print axioms AdspCertificates.adsp_w1_delay_access_in_bounds
#print axioms AdspCertificates.adsp_w1_delay_work_bound
#print axioms AdspCertificates.adsp_w3_synth64_layout_ok
#print axioms AdspCertificates.adsp_w3_synth64_access_in_bounds
#print axioms AdspCertificates.adsp_w3_synth64_work_bound
#print axioms AdspCertificates.adsp_w6_comp_lim_layout_ok
#print axioms AdspCertificates.adsp_w6_comp_lim_access_in_bounds
#print axioms AdspCertificates.adsp_w6_comp_lim_work_bound
