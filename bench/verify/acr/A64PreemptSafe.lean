/- Wave 11F, Lean 4 proof #11: the AArch64 post-RA preemption verifier and its inline poll
   fast path, as an executable model of the source. Dependency-free Lean 4 (core Init only, no
   Lake, no Mathlib). It closes the Wave 10F boundary "x86-64 verifier only, AArch64 by sequence
   semantics" of `PreemptSafe.lean`.

   Source (branched from `13ba96929` on `main`):
   - `src/xa_acr_compile_a64.aln`: `xa-acr-a64-known-trap-p` (:209), `xa-acr-a64-step-jtbl`
     (:225), `xa-acr-a64-mk-raw` (:243), `xa-acr-a64-add-addr-ref` (:247),
     `xa-acr-a64-scan-cold-stubs` (:259), `xa-acr-a64-scan-addr-refs` (:282),
     `xa-acr-a64-match-inline-poll` (:295), `xa-acr-a64-cfg-split` (:322),
     `xa-acr-a64-scan-local-jtbl` (:396), `xa-acr-a64-all-jtbl-targets` (:408),
     `xa-acr-a64-add-succ` (:418), `xa-acr-a64-resolve-jtbl-lbls` (:422),
     `xa-acr-a64-cfg-resolve` (:436), `xa-acr-a64-local-lbl-p` (:485),
     `xa-acr-a64-lbls-global-p` (:490), `xa-acr-a64-collect-roots` (:510),
     `xa-acr-a64-check-entry-tail` (:519), `xa-acr-verify-post-ra-cfg-a64-opts` (:534),
     `xa-acr-verify-post-ra-cfg-a64` (:560), `xa-acr-a64-extract-jtbls` (:632) and the self-tests
     `xa-acr-a64-st-cfg-cases` (:1206) and `xa-acr-a64-st-inline-poll` (:1334).
   - `src/xa_acr_pass.aln`: `xa-acr-inline-poll-a64-loop` (:1315), `xa-acr-inline-poll-a64` (:1334),
     `xa-acr-cfg-dfs-paths` (:1673), `xa-acr-cfg-all-paths` (:1703).
   - `src/xa_be_a64_term.aln`: `xa-be-a64-emit-switch-jtbl` (:508), the `adr-lbl 16 xjtbl_*;
     ldr-rx 16 16 idx 1; br 16` dispatch.
   - `src/xa_acr_a64_switch.aln`: `xa-acr-a64-switch-ir` (`rt_acr_a64_ctx_switch`, :158),
     `xa-acr-a64-init-frame-ir` (`rt_acr_a64_ctx_init_frame`, :249) and
     `xa-acr-a64-rt-init-frame-ir` (`rt_acr_ctx_init_frame`, :298, the routine `rt_acr_init_tc`
     calls); both run the same `cbz 0; tst-bm 0 0 3; sub-i 9 0 160` alignment check.
   - `src/xa_be_a64.aln`: `xa-be-a64-cc-code` (:215), the 16 ARMv8 condition codes.
   - `src/xa_acr_runtime_sched.aln`: `guard_bytes` in `rt_acr_init` (:1512), `TC+504` in
     `rt_acr_init_tc` (:57) and its `rt_acr_ctx_init_frame` call (:72);
     `src/xa_acr_runtime_core.aln`: `rt_acr_alloc_actor_region` (:146).

   What is proved (0 sorry, 0 axiom, 0 admit, 0 native_decide):
   1. `Inline`: the matcher accepts exactly `add x16, x28, #30, lsl #12; ldr x17, [x16];
      subs x17, x17, #1; str x17, [x16]; b.le cold; res:` with a non-address-taken cold label whose
      prescan entry resumes at `res` (`matchInline_iff`); a wrong base register, offset, immediate,
      condition or missing store is rejected for all operands; a validated site has a real cold stub
      `cold: bl rt_acr_poll_slow; b res` with `cold` a `.L` label defined exactly once
      (`cold_stub_sound`, `matchInline_program_sound`). Machine semantics with exact ARMv8 `NZCV`
      of the 64-bit wrapped `subs` result: over every signed 64-bit budget, including the
      overflowing `-2^63` where `V` is set (`subs_overflow_witness`), `b.le` is the unique one of
      the 16 ARMv8 conditions entering the cold stub exactly when the decremented budget is `<= 0`;
      the fast path (budget `> 1`) changes only `x16`, `x17`, `NZCV` and the budget slot
      (`fast_path_preserves`); for every slow-path effect that respects the callee-saved contract,
      the diamond is observationally equal to the replaced `bl rt_acr_poll` (`diamond_bisim`).
   2. `Cfg`: an executable model of `xa-acr-verify-post-ra-cfg-a64-opts` (prescan, splitter with
      jump-table tracking, resolver with the `.data` table map and the label-scan fallback, entry
      roots, entry-to-tail DFS, cycle and longest-path checks). Acceptance implies: no poll-free
      cycle, every poll-free walk runs at most `100000` and at most `nb * W` instructions over at
      most `nb` blocks, and every execution trace from an entry root that reaches an external tail
      branch passes a poll block (`verify_sound`, `verify_latency`). The cycle check is exact
      (`cycle_check_iff`). Unclaimed or empty jump tables and unresolved conditional targets fail
      closed (a `.data` table entry naming a label that is not a block of the function is a
      non-local target, `jtbl_nonlocal_rejected`); table targets are graph edges (`jtbl_edges`);
      a `br` whose dispatch register was clobbered is an external tail target and fails closed on
      any unpolled root path (`brInd_reach_rejected`). Kernel-checked witnesses mirror the source
      self-tests.
   3. `Guard`: `rt_acr_a64_ctx_switch` admits only 16-byte aligned `sp` and `in_sp` and keeps both
      the saved frame and the resumed `sp` 16-byte aligned; `rt_acr_ctx_init_frame` (and
      `rt_acr_a64_ctx_init_frame`) frames and both stack tops are aligned; the AArch64 guard margin
      is 16 KiB aligned and a guarded frame stays above the `PROT_NONE` page.

   Model boundaries (documented in full in `bench/verify/acr/README.md`): labels are a typed
   classification of the source's strings; the graph theorems are about the block graph the modeled
   splitter and resolver build (that it over-approximates the machine control flow is argued, not
   mechanized); poll blocks resume at the next block; an unrecognized `br` is assumed to target
   another function's entry; the label-scan fallback used without a table map can miss `xjtb_*`
   targets (`jtbl_fallback_boundary`); unlike the x86-64 verifier, the AArch64 verifier has no
   `xa-acr-cfg-check-jtbl-covered` pass, so an `xjta_`/`xjtd_`/`xjtb_` block that no table edge
   claims is neither a root nor checked (`jtbl_uncovered_boundary`); the replaced `bl rt_acr_poll`
   is compared only for non-overflowing budgets (`diamond_bisim`); `rt_acr_poll_slow` is an
   abstract effect constrained only by the AAPCS64 callee-saved contract. -/

namespace A64PreemptSafe

/-- Point update on a function with decidable keys. -/
def upd {κ α : Type} [DecidableEq κ] (f : κ → α) (k : κ) (v : α) : κ → α :=
  fun x => if x = k then v else f x

theorem upd_same {κ α : Type} [DecidableEq κ] (f : κ → α) (k : κ) (v : α) :
    upd f k v k = v := by
  simp [upd]

theorem upd_other {κ α : Type} [DecidableEq κ] (f : κ → α) (k x : κ) (v : α) (h : x ≠ k) :
    upd f k v x = f x := by
  simp [upd, h]

theorem upd_upd {κ α : Type} [DecidableEq κ] (f : κ → α) (k : κ) (v w : α) :
    upd (upd f k v) k w = upd f k w := by
  funext x; by_cases h : x = k <;> simp [upd, h]

/-! ============================================================================
    1. AArch64 IR, the inline poll matcher and the cold-stub prescan (`Seq`)
    ============================================================================ -/

/-- AArch64 assembler-IR labels, classified exactly as the verifier's string predicates see them. -/
inductive Lbl where
  /-- An integer local label (`numberp`). -/
  | num (n : Nat)
  /-- A `.L...` string label. -/
  | loc (n : Nat)
  /-- Any other global string label (a function entry, an external `xfn_*` target). -/
  | glob (n : Nat)
  /-- Jump-table trampoline (`xjta_*`), default (`xjtd_*`), direct target (`xjtb_*`), table (`xjtbl_*`). -/
  | jta (n : Nat)
  | jtd (n : Nat)
  | jtb (n : Nat)
  | jtbl (n : Nat)
  /-- A `xa-acr-a64-known-trap-p` label (`rt_err_*`, `rt_fatal_str`, `rt_sb_stack_err`, ...). -/
  | trap (n : Nat)
  /-- `"rt_acr_poll"` and `"rt_acr_poll_slow"`. -/
  | poll
  | pollSlow
  deriving DecidableEq

namespace Lbl

/-- `xa-acr-a64-local-lbl-p`: a number or a `.L` string. -/
def isLocal : Lbl → Bool
  | num _ => true
  | loc _ => true
  | _ => false

/-- The `.L` prefix test that `xa-acr-a64-scan-cold-stubs` requires of a cold label. -/
def isDotL : Lbl → Bool
  | loc _ => true
  | _ => false

/-- `xa-acr-a64-known-trap-p`. -/
def isTrap : Lbl → Bool
  | trap _ => true
  | _ => false

/-- One label of `xa-acr-a64-lbls-global-p`: global and not an `xjta_`/`xjtd_`/`xjtb_` target. -/
def isGlobalEntry : Lbl → Bool
  | num _ => false
  | loc _ => false
  | jta _ => false
  | jtd _ => false
  | jtb _ => false
  | _ => true

def isJta : Lbl → Bool
  | jta _ => true
  | _ => false

def isJtd : Lbl → Bool
  | jtd _ => true
  | _ => false

end Lbl

/-- `bcond` condition codes: all 16 ARMv8 conditions of `xa-be-a64-cc-code`, in encoding order. -/
inductive Cond where
  | eq | ne | cs | cc | mi | pl | vs | vc | hi | ls | ge | lt | gt | le | al | nv
  deriving DecidableEq

/-- The AArch64 assembler IR the verifier reads (`src/xa_acr_compile_a64.aln`). `op` is any other
    data-processing instruction (`mov-rr`, `cmp-i`, `stp-pre`, ...): the verifier only counts it. -/
inductive Ins where
  | lbl (l : Lbl)
  /-- `(add-i12 rd rn imm)`: `add xd, xn, #imm, lsl #12`. -/
  | addI12 (rd rn imm : Nat)
  /-- `(ldr-x rt rn off)`, `(subs-i rd rn imm)`, `(str-x rt rn off)`. -/
  | ldrX (rt rn off : Nat)
  | subsI (rd rn imm : Nat)
  | strX (rt rn off : Nat)
  /-- `(bcond c l)` / `(bcond-far c l)`. -/
  | bcond (far : Bool) (c : Cond) (l : Lbl)
  /-- `cbz`/`cbnz` (and `-far`), `tbz`/`tbnz` (and `-far`). -/
  | cb (far nz : Bool) (r : Nat) (l : Lbl)
  | tb (far nz : Bool) (r bit : Nat) (l : Lbl)
  /-- `(b l)` / `(b-far l)`. -/
  | b (far : Bool) (l : Lbl)
  | bl (l : Lbl)
  | ret
  | brk
  | br (r : Nat)
  /-- `(adr-lbl rd l)` and `(ldr-rx rd rn rm s)`: the jump-table dispatch. `xa-acr-a64-step-jtbl`
      reads only `rd` and `rn` of `ldr-rx`; the index register and scale bit are not modeled. -/
  | adrLbl (rd : Nat) (l : Lbl)
  | ldrRx (rd rn rm : Nat)
  /-- Any other address-taking instruction (`adr-lbl-add`, `adr-ldr-x`, `adr-str-x`, `u64-lbl`, `addr`). -/
  | addrOf (l : Lbl)
  | op

/-- `NZCV`. -/
structure Flags where
  n : Bool
  z : Bool
  c : Bool
  v : Bool
  deriving DecidableEq

/-- AArch64 state: `x0..x30`, `sp`, the low 64 bits of `v0..v31` (`d0..d31`), memory and `NZCV`. -/
structure M where
  x : Nat → Int
  sp : Int
  d : Nat → Int
  mem : Int → Int
  fl : Flags

def TWO63 : Int := 9223372036854775808

/-- Unsigned view of a signed 64-bit value. -/
def toU (a : Int) : Int := if a < 0 then a + 2 * TWO63 else a

/-- Signed 64-bit range `[-2^63, 2^63)`. -/
def I64 (a : Int) : Prop := -TWO63 ≤ a ∧ a < TWO63

/-- The 64-bit two's-complement result of `subs xd, xn, #imm` for a signed 64-bit `xn` and a 12-bit
    `imm`: the mathematical difference, wrapped by `2^64` when it drops below `-2^63`. -/
def subsRes (a : Int) (imm : Nat) : Int :=
  if a - imm < -TWO63 then a - imm + 2 * TWO63 else a - imm

/-- Flags of `subs xd, xn, #imm` for a signed 64-bit `xn` (ARMv8 `AddWithCarry(xn, NOT imm, 1)`):
    `N`, `Z` of the wrapped 64-bit result, `C` = no unsigned borrow, `V` = signed overflow. -/
def subsFlags (a : Int) (imm : Nat) : Flags :=
  ⟨decide (subsRes a imm < 0), decide (subsRes a imm = 0), decide (toU a ≥ imm),
    decide (a - imm < -TWO63)⟩

/-- Condition-code evaluation (Arm ARM `ConditionHolds`). -/
def Cond.holds : Cond → Flags → Bool
  | .eq, f => f.z
  | .ne, f => !f.z
  | .cs, f => f.c
  | .cc, f => !f.c
  | .mi, f => f.n
  | .pl, f => !f.n
  | .vs, f => f.v
  | .vc, f => !f.v
  | .hi, f => f.c && !f.z
  | .ls, f => !f.c || f.z
  | .ge, f => f.n == f.v
  | .lt, f => f.n != f.v
  | .gt, f => !f.z && f.n == f.v
  | .le, f => f.z || f.n != f.v
  | .al, _ => true
  | .nv, _ => true

namespace Inline

/-- Cold-map entries of `xa-acr-a64-scan-cold-stubs`: `(ok . resume)` or `bad`. -/
inductive ColdSt where
  | ok (res : Lbl)
  | bad
  deriving DecidableEq

/-- The label an instruction marks address-taken (`xa-acr-a64-scan-addr-refs`: every `bl` target
    and every `xa-acr-a64-add-addr-ref` operand). -/
def insRef : Ins → Option Lbl
  | .bl l => some l
  | .adrLbl _ l => some l
  | .addrOf l => some l
  | _ => none

/-- The address-taken label set. -/
def addrRefs (p : List Ins) (l : Lbl) : Bool := p.any fun i => decide (insRef i = some l)

/-- The prescan entry for one label definition: a fresh `.L` label followed by exactly
    `bl rt_acr_poll_slow; b|b-far res` with a local `res` is `ok res`; a duplicate definition or
    anything else is `bad`. -/
def coldEntry (m : Lbl → Option ColdSt) (l : Lbl) (rest : List Ins) : ColdSt :=
  if (m l).isSome then .bad
  else if l.isDotL then
    match rest with
    | .bl .pollSlow :: .b _ r :: _ => if r.isLocal then .ok r else .bad
    | _ => .bad
  else .bad

/-- `xa-acr-a64-scan-cold-stubs`. -/
def scanCold : List Ins → (Lbl → Option ColdSt) → (Lbl → Option ColdSt)
  | [], m => m
  | .lbl l :: rest, m => scanCold rest (upd m l (some (coldEntry m l rest)))
  | _ :: rest, m => scanCold rest m

/-- Number of definitions `lbl l` in a program. -/
def defCount (l : Lbl) : List Ins → Nat
  | [] => 0
  | .lbl l' :: rest => (if l' = l then 1 else 0) + defCount l rest
  | _ :: rest => defCount l rest

theorem coldEntry_ok {m : Lbl → Option ColdSt} {l r : Lbl} {rest : List Ins}
    (h : coldEntry m l rest = .ok r) :
    m l = none ∧ l.isDotL = true ∧ r.isLocal = true ∧
      ∃ far suf, rest = .bl .pollSlow :: .b far r :: suf := by
  unfold coldEntry at h
  repeat' split at h
  all_goals try cases h
  rename_i hm hd _ far suf hr
  exact And.intro (by simpa using hm) (And.intro hd (And.intro hr (Exists.intro far (Exists.intro suf rfl))))

theorem scanCold_nonlbl {i : Ins} (hi : ∀ l, i ≠ .lbl l) (rest : List Ins)
    (m : Lbl → Option ColdSt) : scanCold (i :: rest) m = scanCold rest m := by
  cases i <;> first | rfl | exact absurd rfl (hi _)

theorem defCount_nonlbl {i : Ins} (hi : ∀ l, i ≠ .lbl l) (l : Lbl) (rest : List Ins) :
    defCount l (i :: rest) = defCount l rest := by
  cases i <;> first | rfl | exact absurd rfl (hi _)

theorem scanCold_none {p : List Ins} {m : Lbl → Option ColdSt} {l : Lbl}
    (h0 : defCount l p = 0) : scanCold p m l = m l := by
  induction p generalizing m with
  | nil => rfl
  | cons i rest ih =>
    cases i
    case lbl l' =>
      by_cases hl : l' = l <;> simp [defCount, hl] at h0
      simp only [scanCold]
      rw [ih h0, upd_other _ _ _ _ (Ne.symm hl)]
    all_goals exact ih h0

/-- A label already in the map that is defined again is poisoned to `bad`. -/
theorem scanCold_poison {p : List Ins} {m : Lbl → Option ColdSt} {l : Lbl}
    (h : (m l).isSome = true) (hc : 0 < defCount l p) : scanCold p m l = some .bad := by
  induction p generalizing m with
  | nil => simp [defCount] at hc
  | cons i rest ih =>
    cases i
    case lbl l' =>
      simp only [scanCold]
      by_cases hl : l = l'
      . subst hl
        by_cases hr : 0 < defCount l rest
        . exact ih (by rw [upd_same]; rfl) hr
        . rw [scanCold_none (by omega), upd_same]; simp [coldEntry, h]
      . simp [defCount, Ne.symm hl] at hc
        exact ih (by rw [upd_other _ _ _ _ hl]; exact h) hc
    all_goals exact ih h hc

private theorem sound_cons {l r : Lbl} {i : Ins} {rest : List Ins}
    (hc : defCount l (i :: rest) = defCount l rest) (h : defCount l rest = 1 /\ l.isDotL = true /\
      r.isLocal = true /\ exists (pre : List Ins) (far : Bool) (suf : List Ins),
        rest = pre ++ .lbl l :: .bl .pollSlow :: .b far r :: suf) :
    defCount l (i :: rest) = 1 /\ l.isDotL = true /\ r.isLocal = true /\
      exists (pre : List Ins) (far : Bool) (suf : List Ins),
        i :: rest = pre ++ .lbl l :: .bl .pollSlow :: .b far r :: suf := by
  refine And.intro (hc.trans h.1) (And.intro h.2.1 (And.intro h.2.2.1 ?_))
  exact h.2.2.2.elim fun pre e => e.elim fun far e => e.elim fun suf e =>
    Exists.intro (i :: pre) (Exists.intro far (Exists.intro suf (by rw [e]; rfl)))

private theorem cold_stub_gen (l r : Lbl) (q : List Ins) (m : Lbl -> Option ColdSt) (hm : m l = none)
    (hq : scanCold q m l = some (.ok r)) : defCount l q = 1 /\ l.isDotL = true /\ r.isLocal = true /\
      exists (pre : List Ins) (far : Bool) (suf : List Ins),
        q = pre ++ .lbl l :: .bl .pollSlow :: .b far r :: suf := by
  induction q generalizing m with
  | nil => simp [scanCold, hm] at hq
  | cons i rest ih =>
    cases i
    case lbl l' =>
      simp only [scanCold] at hq
      by_cases hl : l = l'
      . subst hl
        by_cases hr : 0 < defCount l rest
        . rw [scanCold_poison (by rw [upd_same]; rfl) hr] at hq; cases hq
        rw [scanCold_none (by omega), upd_same] at hq
        have he := coldEntry_ok (Option.some.inj hq)
        refine And.intro (by simp [defCount]; omega) (And.intro he.2.1 (And.intro he.2.2.1 ?_))
        exact he.2.2.2.elim fun far e => e.elim fun suf e =>
          Exists.intro [] (Exists.intro far (Exists.intro suf (by rw [e]; rfl)))
      . exact sound_cons (by simp [defCount, Ne.symm hl]) (ih _ (by rw [upd_other _ _ _ _ hl]; exact hm) hq)
    all_goals exact sound_cons rfl (ih m hm hq)

/-- Cold-stub soundness: starting from the verifier's empty map, an `ok res` entry exists only for a
    `.L` label defined exactly once, whose definition is followed by exactly
    `bl rt_acr_poll_slow; b res` with a local `res`. Duplicates and malformed stubs are poisoned. -/
theorem cold_stub_sound (p : List Ins) (l r : Lbl)
    (h : scanCold p (fun _ => none) l = some (.ok r)) :
    defCount l p = 1 ∧ l.isDotL = true ∧ r.isLocal = true ∧
      ∃ pre far suf, p = pre ++ .lbl l :: .bl .pollSlow :: .b far r :: suf := by
  exact cold_stub_gen l r p _ rfl h

/-- `xa-acr-a64-match-inline-poll`: exactly `(add-i12 16 28 30) (ldr-x 17 16 0) (subs-i 17 17 1)
    (str-x 17 16 0) (bcond|bcond-far "le" cold) (lbl res)`, where `cold` is not address-taken and its
    cold-map entry is `(ok . res)`. Returns the resume label and the instructions after it. -/
def matchInline (cm : Lbl → Option ColdSt) (refs : Lbl → Bool) : List Ins → Option (Lbl × List Ins)
  | .addI12 rd rn imm :: .ldrX t1 n1 o1 :: .subsI d2 n2 i2 :: .strX t3 n3 o3 ::
      .bcond _ c cold :: .lbl res :: rest =>
    if rd = 16 ∧ rn = 28 ∧ imm = 30 ∧ t1 = 17 ∧ n1 = 16 ∧ o1 = 0 ∧ d2 = 17 ∧ n2 = 17 ∧ i2 = 1 ∧
        t3 = 17 ∧ n3 = 16 ∧ o3 = 0 ∧ c = .le ∧ refs cold = false ∧ cm cold = some (.ok res) then
      some (res, rest)
    else none
  | _ => none

/-- The exact verified site for cold label `cold` and resume label `res`. -/
def site (far : Bool) (cold res : Lbl) : List Ins :=
  [.addI12 16 28 30, .ldrX 17 16 0, .subsI 17 17 1, .strX 17 16 0, .bcond far .le cold, .lbl res]

/-- Matcher characterization: a site is accepted iff it is the exact six-instruction sequence with a
    non-address-taken cold label whose prescan entry resumes at exactly this site's label. -/
theorem matchInline_iff (cm : Lbl → Option ColdSt) (refs : Lbl → Bool) (p rest : List Ins) (res : Lbl) :
    matchInline cm refs p = some (res, rest) ↔
      ∃ far cold, p = site far cold res ++ rest ∧ refs cold = false ∧ cm cold = some (.ok res) := by
  refine Iff.intro (fun h => ?_) fun h => h.elim fun far h => h.elim fun cold h => ?_
  . unfold matchInline at h
    repeat' split at h
    all_goals try cases h
    rename_i far _ cold hc
    exact Exists.intro far (Exists.intro cold (by simp [site, hc]))
  . rw [h.1]; simp [matchInline, site, h.2.1, h.2.2]

theorem matchInline_rest {cm : Lbl → Option ColdSt} {refs : Lbl → Bool} {p rest : List Ins} {res : Lbl}
    (h : matchInline cm refs p = some (res, rest)) : rest.length + 6 = p.length := by
  obtain ⟨far, cold, rfl, _, _⟩ := (matchInline_iff cm refs p rest res).1 h
  simp [site]

/-- Any non-`none` match has the exact shape of `site`. -/
theorem matchInline_none_of {cm : Lbl → Option ColdSt} {refs : Lbl → Bool} {p : List Ins}
    (h : ∀ far cold res rest, p ≠ site far cold res ++ rest) : matchInline cm refs p = none := by
  cases hm : matchInline cm refs p
  . rfl
  . rename_i v
    exact ((matchInline_iff cm refs p v.2 v.1).1 hm).elim fun far e => e.elim fun cold e =>
      absurd e.1 (h far cold v.1 v.2)

/-- A mutated base register (`add x16, xN, #30, lsl #12` with `N ≠ 28`, i.e. not the pinned TC) is
    never a verified site. -/
theorem matchInline_rejects_base (cm : Lbl → Option ColdSt) (refs : Lbl → Bool) (rn : Nat) (hrn : rn ≠ 28)
    (rest : List Ins) : matchInline cm refs (.addI12 16 rn 30 :: rest) = none :=
  matchInline_none_of fun _ _ _ _ h => by simp [site] at h; omega

/-- A mutated budget offset (`imm * 4096 ≠ 0x1e000`) is never a verified site. -/
theorem matchInline_rejects_offset (cm : Lbl → Option ColdSt) (refs : Lbl → Bool) (imm : Nat)
    (himm : imm * 4096 ≠ 0x1e000) (rest : List Ins) :
    matchInline cm refs (.addI12 16 28 imm :: rest) = none :=
  matchInline_none_of fun _ _ _ _ h => by simp [site] at h; omega

/-- A mutated decrement immediate (`subs x17, x17, #k` with `k ≠ 1`) is never a verified site. -/
theorem matchInline_rejects_imm (cm : Lbl → Option ColdSt) (refs : Lbl → Bool) (a b : Ins) (k : Nat)
    (hk : k ≠ 1) (rest : List Ins) :
    matchInline cm refs (a :: b :: .subsI 17 17 k :: rest) = none :=
  matchInline_none_of fun _ _ _ _ h => by simp [site] at h; omega

/-- A mutated branch condition (`b.gt`, `b.ge`, `b.ne`, `b.lt`, ... instead of `b.le`) is never a
    verified site. -/
theorem matchInline_rejects_cond (cm : Lbl → Option ColdSt) (refs : Lbl → Bool) (a b c d : Ins)
    (far : Bool) (cnd : Cond) (hc : cnd ≠ .le) (cold : Lbl) (rest : List Ins) :
    matchInline cm refs (a :: b :: c :: d :: .bcond far cnd cold :: rest) = none :=
  matchInline_none_of fun _ _ _ _ h => by simp [site] at h; exact hc h.2.2.2.2.1.2.1

/-- A missing store (the fourth instruction is not `str x17, [x16]`) is never a verified site. -/
theorem matchInline_rejects_missing_str (cm : Lbl → Option ColdSt) (refs : Lbl → Bool) (a b c d : Ins)
    (hd : ∀ t n o, d ≠ .strX t n o) (rest : List Ins) :
    matchInline cm refs (a :: b :: c :: d :: rest) = none :=
  matchInline_none_of fun _ _ _ _ h => by simp [site] at h; exact hd _ _ _ h.2.2.2.1

/-- An address-taken cold label (enterable without the decrement) never validates a site. -/
theorem matchInline_rejects_addr_taken (cm : Lbl → Option ColdSt) (refs : Lbl → Bool) (far : Bool)
    (cold res : Lbl) (hr : refs cold = true) (rest : List Ins) :
    matchInline cm refs (site far cold res ++ rest) = none := by
  simp [matchInline, site, hr]

/-- A cold label whose prescan entry is missing, `bad`, or resumes elsewhere never validates a site. -/
theorem matchInline_rejects_cold (cm : Lbl → Option ColdSt) (refs : Lbl → Bool) (far : Bool)
    (cold res : Lbl) (hc : cm cold ≠ some (.ok res)) (rest : List Ins) :
    matchInline cm refs (site far cold res ++ rest) = none := by
  simp [matchInline, site, hc]

/-- In a whole program, a site validated against the program's own prescan has a real cold stub:
    a `.L` label defined once, followed by `bl rt_acr_poll_slow; b res`. A missing `bl`, a wrong
    callee, a missing or wrong resume branch, or a duplicate cold label therefore never validates. -/
theorem matchInline_program_sound (p q rest : List Ins) (res : Lbl)
    (h : matchInline (scanCold p (fun _ => none)) (addrRefs p) q = some (res, rest)) :
    ∃ far cold, q = site far cold res ++ rest ∧ addrRefs p cold = false ∧ defCount cold p = 1 ∧
      ∃ pre far' suf, p = pre ++ .lbl cold :: .bl .pollSlow :: .b far' res :: suf := by
  obtain ⟨far, cold, hq, hr, hc⟩ := (matchInline_iff _ _ q rest res).1 h
  obtain ⟨h1, _, _, h2⟩ := cold_stub_sound p cold res hc
  exact ⟨far, cold, hq, hr, h1, h2⟩

/-! Machine semantics of the fast path and the cold stub. Addresses and registers are unbounded
    integers; for a signed 64-bit operand `subs` writes the 64-bit wrapped result and sets the exact
    ARMv8 `NZCV`, including signed overflow `V`. -/

/-- One data instruction of the fast path (all others are not part of the sequence). -/
def exec1 (s : M) : Ins → M
  | .addI12 rd rn imm => { s with x := upd s.x rd (s.x rn + (imm : Int) * 4096) }
  | .ldrX rt rn off => { s with x := upd s.x rt (s.mem (s.x rn + off)) }
  | .subsI rd rn imm =>
    { s with x := upd s.x rd (subsRes (s.x rn) imm), fl := subsFlags (s.x rn) imm }
  | .strX rt rn off => { s with mem := upd s.mem (s.x rn + off) (s.x rt) }
  | _ => s

/-- The four data instructions emitted by `xa-acr-inline-poll-a64`. -/
def fastSeq : List Ins := [.addI12 16 28 30, .ldrX 17 16 0, .subsI 17 17 1, .strX 17 16 0]

/-- The budget slot `[x28 + 0x1e000]`. -/
def slot (s : M) : Int := s.x 28 + 0x1e000

theorem fastSeq_effect (s : M) :
    fastSeq.foldl exec1 s =
      { s with x := upd (upd s.x 16 (slot s)) 17 (subsRes (s.mem (slot s)) 1),
               mem := upd s.mem (slot s) (subsRes (s.mem (slot s)) 1),
               fl := subsFlags (s.mem (slot s)) 1 } := by
  simp only [fastSeq, List.foldl, exec1, slot]
  simp [upd_upd]
  simp [upd]

/-- No signed overflow on the decrement: `-2^63 < budget < 2^63`. -/
def NoOvf (a : Int) : Prop := -TWO63 < a ∧ a < TWO63

theorem NoOvf.i64 {a : Int} (h : NoOvf a) : I64 a := ⟨Int.le_of_lt h.1, h.2⟩

/-- Above `-2^63` the decrement does not wrap: the 64-bit result is the mathematical difference. -/
theorem subsRes_of_gt {a : Int} (h : -TWO63 < a) : subsRes a 1 = a - 1 := by
  unfold subsRes TWO63 at *
  split <;> omega

/-- **Signed-overflow witness**: `subs x17, x17, #1` at `x17 = -2^63` wraps to `2^63 - 1` with
    `N = 0`, `Z = 0`, `C = 1`, `V = 1`, as on ARMv8 hardware, so `b.le` (`Z or N != V`) is taken. -/
theorem subs_overflow_witness :
    subsRes (-TWO63) 1 = TWO63 - 1 ∧
    subsFlags (-TWO63) 1 = { n := false, z := false, c := true, v := true } ∧
    Cond.le.holds (subsFlags (-TWO63) 1) = true := by
  decide

/-- `b.le` after `subs x17, x17, #1` is taken exactly when the decremented budget is `<= 0`, for
    every signed 64-bit budget; at `-2^63` the subtraction overflows, `V` is set and `N` is clear. -/
theorem le_iff_exhausted (a : Int) (h : I64 a) :
    Cond.le.holds (subsFlags a 1) = true ↔ a - 1 ≤ 0 := by
  unfold I64 TWO63 at h
  simp only [Cond.holds, subsFlags, subsRes, TWO63]
  by_cases h3 : a - 1 < -9223372036854775808 <;> simp [h3] <;> omega

/-- `le` is the unique one of the 16 ARMv8 condition codes with that property: every mutation (`eq`,
    `ne`, `cs`, `cc`, `mi`, `pl`, `vs`, `vc`, `hi`, `ls`, `ge`, `lt`, `gt`, `al`, `nv`) disagrees on
    some signed 64-bit budget. -/
theorem le_unique (c : Cond) :
    (∀ a : Int, I64 a → (c.holds (subsFlags a 1) = true ↔ a - 1 ≤ 0)) ↔ c = .le := by
  refine Iff.intro (fun h => ?_) fun h a ha => by subst h; exact le_iff_exhausted a ha
  have n : I64 2 /\ I64 1 /\ I64 0 /\ I64 (-1) := by unfold I64 TWO63; omega
  have := And.intro (h 2 n.1) (And.intro (h 1 n.2.1) (And.intro (h 0 n.2.2.1) (h (-1) n.2.2.2)))
  cases c <;> first | rfl | exact absurd this (by decide)

/-- Concrete mutation witnesses: `b.gt`, `b.ge` and `b.ne` all enter the cold stub on a healthy
    budget of `5` and skip it on an exhausted budget of `0`; `b.lt` skips it at budget `1`. -/
theorem mutated_cc_witness :
    Cond.gt.holds (subsFlags 5 1) = true ∧ Cond.gt.holds (subsFlags 0 1) = false ∧
    Cond.ge.holds (subsFlags 5 1) = true ∧ Cond.ge.holds (subsFlags 0 1) = false ∧
    Cond.ne.holds (subsFlags 5 1) = true ∧ Cond.ne.holds (subsFlags 1 1) = false ∧
    Cond.lt.holds (subsFlags 1 1) = false ∧ Cond.le.holds (subsFlags 1 1) = true ∧
    Cond.le.holds (subsFlags 5 1) = false := by
  decide

/-- The diamond `fastSeq; b.le cold; res:` with the cold stub `cold: bl rt_acr_poll_slow; b res`.
    `slow` is the arbitrary effect of `rt_acr_poll_slow` (it may yield and be resumed later); `lr`
    is the return address that the cold stub's `bl rt_acr_poll_slow` writes to `x30`. -/
def diamond (slow : M → M) (lr : Int) (s : M) : M :=
  let s1 := fastSeq.foldl exec1 s
  if Cond.le.holds s1.fl then slow { s1 with x := upd s1.x 30 lr } else s1

private theorem le_false {a : Int} (h : I64 a) (hr : Not (a - 1 <= 0)) :
    Cond.le.holds (subsFlags a 1) = false :=
  Bool.eq_false_iff.2 fun hc => hr ((le_iff_exhausted a h).1 hc)

/-- Fast path (`budget > 1`): only `x16`, `x17`, `NZCV` and the budget slot change. `x0..x15`,
    `x18..x30`, `sp` and `d0..d31` are preserved, and the slot is decremented by exactly one. -/
theorem fast_path_preserves (slow : M → M) (lr : Int) (s : M) (h : I64 (s.mem (slot s)))
    (hr : 1 < s.mem (slot s)) :
    let t := diamond slow lr s
    (∀ i, i ≠ 16 → i ≠ 17 → t.x i = s.x i) ∧ t.sp = s.sp ∧ t.d = s.d ∧
    t.mem (slot s) = s.mem (slot s) - 1 ∧ (∀ a, a ≠ slot s → t.mem a = s.mem a) ∧
    t.x 16 = slot s ∧ t.x 17 = s.mem (slot s) - 1 := by
  have hs : subsRes (s.mem (slot s)) 1 = s.mem (slot s) - 1 :=
    subsRes_of_gt (by unfold TWO63; omega)
  simp only [diamond, fastSeq_effect, le_false h (by omega), hs]
  refine .intro (fun i h16 h17 => ?_) (.intro rfl (.intro rfl (.intro ?_ (.intro (fun a ha => ?_) ?_))))
  all_goals simp [upd, *]

/-- Slow path (`budget <= 1`): the cold stub runs `rt_acr_poll_slow` on the decremented state with
    `x30 = lr`, then resumes at `res`. -/
theorem slow_path_enters_cold (slow : M → M) (lr : Int) (s : M) (h : I64 (s.mem (slot s)))
    (hr : s.mem (slot s) ≤ 1) :
    diamond slow lr s = slow { fastSeq.foldl exec1 s with x := upd (fastSeq.foldl exec1 s).x 30 lr } := by
  have hy : Cond.le.holds (subsFlags (s.mem (slot s)) 1) = true := (le_iff_exhausted _ h).2 (by omega)
  have : (fastSeq.foldl exec1 s).fl = subsFlags (s.mem (slot s)) 1 := by rw [fastSeq_effect]
  simp only [diamond, this, hy, ite_true]

/-- AAPCS64 callee-saved state that survives any `call.rt` safepoint: `x19..x29`, `sp`,
    `d8..d15`, and memory. Caller-saved registers (`x0..x18`, `x30`, the other `d` registers) and
    `NZCV` are dead across the call in the register allocator's model. -/
def ObsEq (s t : M) : Prop :=
  (∀ i, 19 ≤ i → i ≤ 29 → s.x i = t.x i) ∧ s.sp = t.sp ∧
  (∀ i, 8 ≤ i → i ≤ 15 → s.d i = t.d i) ∧ s.mem = t.mem

/-- `rt_acr_poll_slow` reads no caller-saved register (it takes no arguments): equal callee-saved
    state and memory in, equal callee-saved state and memory out. -/
def SlowOK (slow : M → M) : Prop := ∀ s t, ObsEq s t → ObsEq (slow s) (slow t)

/-- The replaced out-of-line poll `bl rt_acr_poll`: decrement the slot and call the slow path when it
    reaches `<= 0` (`bl` writes `x30`). -/
def origPoll (slow : M → M) (lr : Int) (s : M) : M :=
  let s1 := { s with x := upd s.x 30 lr, mem := upd s.mem (slot s) (s.mem (slot s) - 1) }
  if s.mem (slot s) - 1 ≤ 0 then slow s1 else s1

/-- Relative bisimulation of one poll step: for every slow-path effect `slow` that respects the
    callee-saved contract, the inline diamond and the replaced `bl rt_acr_poll` end in states with
    the same callee-saved registers, `sp`, `d8..d15` and memory, on both the fast path and the slow
    path (where `x30` and the other caller-saved registers are clobbered at the `call.rt` safepoint
    anyway). The two calls write different return addresses: `lr1` for the cold stub's
    `bl rt_acr_poll_slow`, `lr2` for the replaced `bl rt_acr_poll`. -/
theorem diamond_bisim (slow : M → M) (hs : SlowOK slow) (lr1 lr2 : Int) (s : M)
    (h : NoOvf (s.mem (slot s))) : ObsEq (diamond slow lr1 s) (origPoll slow lr2 s) := by
  simp only [diamond, origPoll, fastSeq_effect, subsRes_of_gt h.1]
  by_cases hr : s.mem (slot s) - 1 <= 0
  . simp only [(le_iff_exhausted _ h.i64).2 hr, hr, ite_true]
    apply hs
    refine And.intro (fun i _ _ => ?_) (And.intro rfl (And.intro (fun _ _ _ => rfl) rfl))
    simp (disch := omega) [upd_other]
  . simp only [le_false h.i64 hr, hr, Bool.false_eq_true, ite_false]
    refine And.intro (fun i _ _ => ?_) (And.intro rfl (And.intro (fun _ _ _ => rfl) rfl))
    simp (disch := omega) only [upd_other]

/-- The AAPCS64 contract of `rt_acr_poll_slow` (kept by `rt_acr_a64_ctx_switch` across a yield):
    `x19..x29`, `sp` and `d8..d15` are preserved. -/
def CalleePres (slow : M → M) : Prop :=
  ∀ s, (∀ i, 19 ≤ i → i ≤ 29 → (slow s).x i = s.x i) ∧ (slow s).sp = s.sp ∧
    (∀ i, 8 ≤ i → i ≤ 15 → (slow s).d i = s.d i)

/-- With such a slow path, the whole diamond preserves `x19..x29`, `sp` and `d8..d15` on both
    paths. -/
theorem diamond_preserves_callee_saved (slow : M → M) (hp : CalleePres slow) (lr : Int) (s : M) :
    (∀ i, 19 ≤ i → i ≤ 29 → (diamond slow lr s).x i = s.x i) ∧ (diamond slow lr s).sp = s.sp ∧
    (∀ i, 8 ≤ i → i ≤ 15 → (diamond slow lr s).d i = s.d i) := by
  simp only [diamond]
  split
  . refine .intro (fun i a b => ?_) (.intro ?_ fun i a b => ?_)
    . rw [(hp _).1 i a b, fastSeq_effect]; dsimp only; simp (disch := omega) only [upd_other]
    . rw [(hp _).2.1, fastSeq_effect]
    . rw [(hp _).2.2 i a b, fastSeq_effect]
  . refine .intro (fun i a b => ?_) (.intro ?_ fun i a b => ?_) <;> rw [fastSeq_effect]
    dsimp only; simp (disch := omega) only [upd_other]

end Inline

/-! ============================================================================
    2. The post-RA AArch64 CFG verifier (`Cfg`)
    ============================================================================ -/

namespace Cfg

open Inline

/-- Jump-table register tracking of `xa-acr-a64-step-jtbl`. -/
inductive Jst where
  | none
  | base (r : Nat) (t : Lbl)
  | loaded (r : Nat) (t : Lbl)

/-- `xa-acr-a64-step-jtbl`: `adr-lbl r xjtbl_*` starts a dispatch, `ldr-rx rd r ...` from that base
    loads it, and every other non-terminating instruction resets the state. -/
def stepJtbl : Ins → Jst → Jst
  | .adrLbl rd (.jtbl n), _ => .base rd (.jtbl n)
  | .ldrRx rd rn _, .base r t => if rn = r then .loaded rd t else .none
  | _, _ => .none

/-- Block terminators (`tkind` of `xa-acr-a64-mk-raw`). -/
inductive Term where
  | none
  | fall
  | jcc (l : Lbl)
  | jmp (l : Lbl)
  | ret
  | trap
  | jtbl (t : Lbl)
  | brInd

/-- `fall-p` of `xa-acr-a64-mk-raw`: set for `fall` and conditional branches. -/
def Term.fallP : Term → Bool
  | .fall => true
  | .jcc _ => true
  | _ => false

/-- A raw machine block `(bid icnt poll-p tkind targ fall-p lbls-rev)`. -/
structure RB where
  icnt : Nat
  poll : Bool
  kind : Term
  lbls : List Lbl

structure SplitSt where
  bid : Nat
  icnt : Nat
  jst : Jst
  lbls : List Lbl
  lm : Lbl → Option Nat
  acc : List RB

def SplitSt.init : SplitSt := ⟨0, 0, .none, [], fun _ => none, []⟩

/-- Close the current block (`xa-acr-a64-mk-raw`) and open the next one with no labels. -/
def SplitSt.close (st : SplitSt) (icnt : Nat) (poll : Bool) (k : Term) : SplitSt :=
  { st with bid := st.bid + 1, icnt := 0, jst := .none, lbls := [],
            acc := ⟨icnt, poll, k, st.lbls⟩ :: st.acc }

/-- A label: closes a non-empty block with a fallthrough, else joins the current block. -/
def SplitSt.label (st : SplitSt) (l : Lbl) : SplitSt :=
  if st.icnt > 0 then
    { st.close st.icnt false .fall with lbls := [l], lm := upd st.lm l (some (st.bid + 1)) }
  else { st with jst := .none, lbls := l :: st.lbls, lm := upd st.lm l (some st.bid) }

/-- A verified inline site closes a poll block of `icnt + 5` and opens the `res:` block. -/
def SplitSt.inlinePoll (st : SplitSt) (res : Lbl) : SplitSt :=
  { st.close (st.icnt + 5) true .none with lbls := [res], lm := upd st.lm res (some (st.bid + 1)) }

def SplitSt.finish (st : SplitSt) : SplitSt :=
  if st.icnt > 0 || !st.lbls.isEmpty then st.close st.icnt false .none else st

/-- `xa-acr-a64-cfg-split` (fuel only guards termination; one instruction is consumed per step). -/
def splitF (cm : Lbl → Option ColdSt) (refs : Lbl → Bool) : Nat → List Ins → SplitSt → Option SplitSt
  | _, [], st => some st.finish
  | 0, _ :: _, _ => none
  | f + 1, i :: rest, st =>
    match matchInline cm refs (i :: rest) with
    | some (res, rest') => splitF cm refs f rest' (st.inlinePoll res)
    | none =>
      match i with
      | .lbl l => splitF cm refs f rest (st.label l)
      | .bl t =>
        if t = .poll then splitF cm refs f rest (st.close (st.icnt + 1) true .none)
        else if t.isTrap then
          match rest with
          | .brk :: rest1 => splitF cm refs f rest1 (st.close (st.icnt + 2) false .trap)
          | _ => splitF cm refs f rest (st.close (st.icnt + 1) false .trap)
        else splitF cm refs f rest { st with icnt := st.icnt + 1, jst := .none }
      | .bcond _ _ l => splitF cm refs f rest (st.close (st.icnt + 1) false (.jcc l))
      | .cb _ _ _ l => splitF cm refs f rest (st.close (st.icnt + 1) false (.jcc l))
      | .tb _ _ _ _ l => splitF cm refs f rest (st.close (st.icnt + 1) false (.jcc l))
      | .b _ l => splitF cm refs f rest (st.close (st.icnt + 1) false (.jmp l))
      | .ret => splitF cm refs f rest (st.close (st.icnt + 1) false .ret)
      | .brk => splitF cm refs f rest (st.close (st.icnt + 1) false .trap)
      | .br r =>
        match st.jst with
        | .loaded r' t =>
          if r' = r then splitF cm refs f rest (st.close (st.icnt + 1) false (.jtbl t))
          else splitF cm refs f rest (st.close (st.icnt + 1) false .brInd)
        | _ => splitF cm refs f rest (st.close (st.icnt + 1) false .brInd)
      | _ => splitF cm refs f rest { st with icnt := st.icnt + 1, jst := stepJtbl i st.jst }

/-- The external target recorded for a block (`ext-v`). -/
inductive Ext where
  | lbl (l : Lbl)
  | indirect

/-- A resolved block: instruction count, poll flag, poll-free successors, external tail target. -/
structure Blk where
  icnt : Nat
  poll : Bool
  succs : List Nat
  ext : Option Ext

/-- `xa-acr-a64-add-succ`. -/
def addSucc (d : Nat) (ss : List Nat) : List Nat := if d ∈ ss then ss else d :: ss

/-- `xa-acr-a64-resolve-jtbl-lbls`: every table label must be a local block label (else error). -/
def resolveJt (lm : Lbl → Option Nat) : List Lbl → List Nat → Option (List Nat)
  | [], acc => some acc
  | l :: ls, acc =>
    match lm l with
    | none => none
    | some b => resolveJt lm ls (if b ∈ acc then acc else b :: acc)

/-- `xa-acr-a64-scan-local-jtbl`: consecutive `xjta_*` blocks, ending at the first `xjtd_*` block. -/
def scanLocalJt : Nat → List RB → List Nat
  | _, [] => []
  | i, rb :: rest =>
    if rb.lbls.any Lbl.isJta then i :: scanLocalJt (i + 1) rest
    else if rb.lbls.any Lbl.isJtd then [i] else []

/-- `xa-acr-a64-all-jtbl-targets`: every block carrying an `xjta_*` or `xjtd_*` label. -/
def allJt : Nat → List RB → List Nat
  | _, [] => []
  | i, rb :: rest =>
    if rb.lbls.any (fun l => l.isJta || l.isJtd) then i :: allJt (i + 1) rest else allJt (i + 1) rest

/-- `xa-acr-a64-cfg-resolve` for block `i` of `nb` (`none` = the source's fail-closed `error`). The
    jump-table map `jm` is the function's `.data` tables (`xa-acr-a64-extract-jtbls`). -/
def resolve1 (raws : List RB) (jm : Lbl → Option (List Lbl)) (lm : Lbl → Option Nat) (nb i : Nat)
    (rb : RB) : Option Blk :=
  let s0 : List Nat := if rb.kind.fallP && decide (i + 1 < nb) then [i + 1] else []
  if rb.poll then some ⟨rb.icnt, true, [], none⟩ else
  match rb.kind with
  | .none => some ⟨rb.icnt, false, [], none⟩
  | .ret => some ⟨rb.icnt, false, [], none⟩
  | .trap => some ⟨rb.icnt, false, [], none⟩
  | .fall => some ⟨rb.icnt, false, s0, none⟩
  | .jcc l =>
    match lm l with
    | some t => some ⟨rb.icnt, false, addSucc t s0, none⟩
    | none => if l.isTrap then some ⟨rb.icnt, false, s0, none⟩ else none
  | .jmp l =>
    match lm l with
    | some t => some ⟨rb.icnt, false, [t], none⟩
    | none => if l.isTrap then some ⟨rb.icnt, false, [], none⟩ else some ⟨rb.icnt, false, [], some (.lbl l)⟩
  | .jtbl t =>
    match jm t with
    | some ls =>
      match resolveJt lm ls [] with
      | some ts => if ts.isEmpty then none else some ⟨rb.icnt, false, ts, none⟩
      | none => none
    | none =>
      let t1 := scanLocalJt (i + 1) (raws.drop (i + 1))
      let ts := if t1.isEmpty then allJt 0 raws else t1
      if ts.isEmpty then none else some ⟨rb.icnt, false, ts, none⟩
  | .brInd => some ⟨rb.icnt, false, [], some .indirect⟩

def resolveAll (raws : List RB) (jm : Lbl → Option (List Lbl)) (lm : Lbl → Option Nat) (nb : Nat) :
    Nat → List RB → Option (List Blk)
  | _, [] => some []
  | i, rb :: rest =>
    match resolve1 raws jm lm nb i rb, resolveAll raws jm lm nb (i + 1) rest with
    | some b, some bs => some (b :: bs)
    | _, _ => none

/-- `xa-acr-a64-collect-roots`: block 0, every block with a global entry label, and every block with
    an address-taken label. -/
def isRoot (refs : Lbl → Bool) (i : Nat) (rb : RB) : Bool :=
  i == 0 || rb.lbls.any Lbl.isGlobalEntry || rb.lbls.any refs

def rootsAux (refs : Lbl → Bool) : Nat → List RB → List Nat
  | _, [] => []
  | i, rb :: rest => if isRoot refs i rb then i :: rootsAux refs (i + 1) rest else rootsAux refs (i + 1) rest

/-- Block lookup (out of range: an inert poll block). -/
def blk (g : List Blk) (i : Nat) : Blk := g.getD i ⟨0, true, [], none⟩

/-- `xa-acr-a64-check-entry-tail`: DFS from the roots over poll-free edges; any reached block with an
    external target fails. Fuel only guards termination (exhaustion fails closed). -/
def tailDfs (g : List Blk) : Nat → List Nat → List Nat → Bool
  | _, [], _ => true
  | 0, _ :: _, _ => false
  | f + 1, u :: rest, seen =>
    if u ∈ seen then tailDfs g f rest seen
    else if (blk g u).ext.isSome then false
    else tailDfs g f ((blk g u).succs ++ rest) (u :: seen)

def sumL : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumL xs

/-- Enough fuel for the DFS: every block is expanded at most once. -/
def tailFuel (g : List Blk) (rs : List Nat) : Nat := rs.length + sumL (g.map fun b => b.succs.length) + 1

/-- A poll-free walk of `k` edges starts at `u`. -/
def canWalk (g : List Blk) : Nat → Nat → Bool
  | 0, u => decide (u < g.length)
  | k + 1, u => decide (u < g.length) && !(blk g u).poll && (blk g u).succs.any (canWalk g k)

def maxL : List Nat → Nat
  | [] => 0
  | x :: xs => max x (maxL xs)

/-- Longest poll-free path of at most `k` blocks (`du = icnt u + max dv` of `xa-acr-cfg-dfs-paths`). -/
def best (g : List Blk) : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, u => (blk g u).icnt + maxL ((blk g u).succs.map (best g k))

/-- `straight-line non-poll bound` of `xa-acr-verify-post-ra-cfg-a64-opts`. -/
def MAX_PATH : Nat := 100000

/-- The graph checks: non-empty, entry-to-tail DFS, no poll-free cycle (no walk of `nb` edges), and
    every longest poll-free path `<= MAX_PATH` (`xa-acr-cfg-all-paths`). -/
def verifyGraph (g : List Blk) (rs : List Nat) : Bool :=
  decide (0 < g.length) && tailDfs g (tailFuel g rs) rs [] &&
    (List.range g.length).all (fun u => !canWalk g g.length u) &&
    (List.range g.length).all (fun u => decide (best g g.length u ≤ MAX_PATH))

/-- Prescan and split. -/
def splitOf (p : List Ins) : Option SplitSt :=
  splitF (scanCold p (fun _ => none)) (addrRefs p) (p.length + 1) p SplitSt.init

def SplitSt.raws (st : SplitSt) : List RB := st.acc.reverse

def graphOf (jm : Lbl → Option (List Lbl)) (st : SplitSt) : Option (List Blk) :=
  resolveAll st.raws jm st.lm st.raws.length 0 st.raws

/-- `xa-acr-verify-post-ra-cfg-a64-opts fn-name ir-list jtbl-map`, `true` iff it returns `(t . mx)`. -/
def verifyFn (jm : Lbl → Option (List Lbl)) (p : List Ins) : Bool :=
  match splitOf p with
  | none => false
  | some st =>
    match graphOf jm st with
    | none => false
    | some g => verifyGraph g (rootsAux (addrRefs p) 0 st.raws)

/-- The empty jump-table map (`xa-acr-verify-post-ra-cfg-a64`, nil map). -/
def noJt : Lbl → Option (List Lbl) := fun _ => none

/-! Jump-table dispatch tracking fails closed. -/

/-- Any instruction other than `adr-lbl` / `ldr-rx` between the table load and `br` (a register move,
    a reload, a label, a call) clears the dispatch state, so the `br` becomes an indirect branch. -/
theorem stepJtbl_reset (i : Ins) (j : Jst) (h1 : ∀ rd l, i ≠ .adrLbl rd l)
    (h2 : ∀ rd rn rm, i ≠ .ldrRx rd rn rm) : stepJtbl i j = .none := by
  cases i <;> first | rfl | exact absurd rfl (h1 _ _) | exact absurd rfl (h2 _ _ _)

/-- A table load from any register other than the `adr-lbl` base clears the dispatch state. -/
theorem stepJtbl_wrong_base (rd rn rm r : Nat) (t : Lbl) (h : rn ≠ r) :
    stepJtbl (.ldrRx rd rn rm) (.base r t) = .none := by
  simp [stepJtbl, h]

/-- Only an `xjtbl_*` address starts a dispatch. -/
theorem stepJtbl_non_table (rd : Nat) (l : Lbl) (j : Jst) (h : ∀ n, l ≠ .jtbl n) :
    stepJtbl (.adrLbl rd l) j = .none := by
  cases l <;> first | rfl | exact absurd rfl (h _)

/-! Walks over the resolved graph. -/

/-- A poll-free walk: every block but the last is a non-poll block with an edge to the next. -/
inductive PFWalk (g : List Blk) : Nat → List Nat → Prop where
  | single (b : Nat) : b < g.length → PFWalk g b []
  | cons (b s : Nat) (rest : List Nat) : b < g.length → (blk g b).poll = false →
      s ∈ (blk g b).succs → PFWalk g s rest → PFWalk g b (s :: rest)

/-- An execution trace at block granularity: a non-poll block follows its resolved successors, and a
    poll block (`bl rt_acr_poll` or a verified inline site, whose cold stub returns to `res`) resumes
    at the next block. -/
inductive ExecWalk (g : List Blk) : Nat → List Nat → Prop where
  | single (b : Nat) : b < g.length → ExecWalk g b []
  | edge (b s : Nat) (rest : List Nat) : b < g.length → (blk g b).poll = false →
      s ∈ (blk g b).succs → ExecWalk g s rest → ExecWalk g b (s :: rest)
  | resume (b : Nat) (rest : List Nat) : b < g.length → (blk g b).poll = true →
      ExecWalk g (b + 1) rest → ExecWalk g b ((b + 1) :: rest)

def lastOf : Nat → List Nat → Nat
  | b, [] => b
  | _, s :: rest => lastOf s rest

/-- Instructions executed along a walk (every block, the last included). -/
def walkInstrs (g : List Blk) : Nat → List Nat → Nat
  | b, [] => (blk g b).icnt
  | b, s :: rest => (blk g b).icnt + walkInstrs g s rest

/-- No poll block before the last block of a trace. -/
def NoPollBeforeLast (g : List Blk) : Nat → List Nat → Prop
  | _, [] => True
  | b, s :: rest => (blk g b).poll = false ∧ NoPollBeforeLast g s rest

theorem PFWalk.start_lt {g : List Blk} {b : Nat} {rest : List Nat} (w : PFWalk g b rest) :
    b < g.length := by
  cases w <;> assumption

theorem PFWalk.last_lt {g : List Blk} {b : Nat} {rest : List Nat} (w : PFWalk g b rest) :
    lastOf b rest < g.length := by
  induction w <;> assumption

theorem lastOf_append (b : Nat) (r1 r2 : List Nat) :
    lastOf b (r1 ++ r2) = lastOf (lastOf b r1) r2 := by
  induction r1 generalizing b with
  | nil => rfl
  | cons s r ih => exact ih s

theorem PFWalk.append {g : List Blk} {b : Nat} {r1 r2 : List Nat} (w1 : PFWalk g b r1)
    (w2 : PFWalk g (lastOf b r1) r2) : PFWalk g b (r1 ++ r2) := by
  induction w1 with
  | single _ _ => exact w2
  | cons b s rest hb hp hs _ ih => exact PFWalk.cons b s (rest ++ r2) hb hp hs (ih w2)

/-- An execution segment with no poll before its last block is a poll-free walk. -/
theorem ExecWalk.toPF {g : List Blk} {b : Nat} {rest : List Nat} (w : ExecWalk g b rest)
    (h : NoPollBeforeLast g b rest) : PFWalk g b rest := by
  induction w with
  | single b hb => exact PFWalk.single b hb
  | edge b s rest hb hp hs _ ih => exact PFWalk.cons b s rest hb hp hs (ih h.2)
  | resume b rest _ hp _ _ => simp [NoPollBeforeLast, hp] at h

theorem npl_of_all {g : List Blk} {b : Nat} {rest : List Nat}
    (h : ∀ x, x ∈ b :: rest → (blk g x).poll = false) : NoPollBeforeLast g b rest := by
  induction rest generalizing b with
  | nil => trivial
  | cons s r ih =>
    exact ⟨h b (List.mem_cons_self), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))⟩

/-! Acyclicity via `canWalk`. -/

theorem canWalk_succ_iff (g : List Blk) (k u : Nat) :
    canWalk g (k + 1) u = true ↔
      (u < g.length ∧ (blk g u).poll = false) ∧ ∃ s, s ∈ (blk g u).succs ∧ canWalk g k s = true := by
  show (decide (u < g.length) && !(blk g u).poll && (blk g u).succs.any (canWalk g k)) = true ↔ _
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.any_eq_true]

theorem canWalk_of_walk {g : List Blk} {b : Nat} {rest : List Nat} (w : PFWalk g b rest) :
    canWalk g rest.length b = true := by
  induction w with
  | single b h => simp [canWalk, h]
  | cons b s rest hb hp hs _ ih =>
    rw [List.length_cons, canWalk_succ_iff]
    exact ⟨⟨hb, hp⟩, s, hs, ih⟩

theorem canWalk_succ {g : List Blk} (k u : Nat) (h : canWalk g (k + 1) u = true) :
    canWalk g k u = true := by
  induction k generalizing u with
  | zero => simp only [canWalk, decide_eq_true_eq]; exact ((canWalk_succ_iff g 0 u).1 h).1.1
  | succ k ih =>
    rw [canWalk_succ_iff] at h |-
    exact And.intro h.1 (h.2.elim fun s hs => Exists.intro s (And.intro hs.1 (ih s hs.2)))

theorem canWalk_le {g : List Blk} {j k u : Nat} (hjk : j ≤ k) (h : canWalk g k u = true) :
    canWalk g j u = true := by
  induction hjk with
  | refl => exact h
  | step _ ih => exact ih (canWalk_succ _ u h)

/-- A poll-free cycle through `b` yields poll-free walks from `b` of every length. -/
theorem cycle_pump {g : List Blk} {b : Nat} {r : List Nat} (w : PFWalk g b r) (hne : r ≠ [])
    (hc : lastOf b r = b) (n : Nat) : ∃ r', PFWalk g b r' ∧ lastOf b r' = b ∧ n ≤ r'.length := by
  induction n with
  | zero => exact ⟨r, w, hc, Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨r', w', hc', hl⟩ := ih
    refine ⟨r' ++ r, w'.append (by rw [hc']; exact w), ?_, ?_⟩
    · rw [lastOf_append, hc', hc]
    . have : 0 < r.length := List.length_pos_iff.2 hne
      simp; omega

theorem noWalk_short {g : List Blk} (hc : ∀ u, u < g.length → canWalk g g.length u = false)
    {b : Nat} {r : List Nat} (w : PFWalk g b r) : r.length < g.length := by
  apply Classical.byContradiction
  intro hlt
  have h1 := canWalk_le (Nat.le_of_not_lt hlt) (canWalk_of_walk w)
  rw [hc b w.start_lt] at h1
  cases h1

theorem noWalk_acyclic {g : List Blk} (hc : ∀ u, u < g.length → canWalk g g.length u = false)
    {b : Nat} {r : List Nat} (w : PFWalk g b r) (hne : r ≠ []) : lastOf b r ≠ b := by
  intro heq
  obtain ⟨r', w', _, hl⟩ := cycle_pump w hne heq g.length
  have := noWalk_short hc w'
  omega

/-! Longest poll-free paths. -/

theorem le_maxL {x : Nat} {l : List Nat} (h : x ∈ l) : x ≤ maxL l := by
  induction l with
  | nil => cases h
  | cons y ys ih =>
    simp only [maxL]
    rcases List.mem_cons.1 h with h | h
    · subst h; exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

theorem maxL_map_mono {α : Type} (l : List α) (f h : α → Nat) (hf : ∀ x, x ∈ l → f x ≤ h x) :
    maxL (l.map f) ≤ maxL (l.map h) := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons y ys ih =>
    simp only [List.map, maxL]
    have h1 := hf y List.mem_cons_self
    have h2 := ih (fun x hx => hf x (List.mem_cons_of_mem _ hx))
    omega

theorem best_eq (g : List Blk) (k u : Nat) :
    best g (k + 1) u = (blk g u).icnt + maxL ((blk g u).succs.map (best g k)) := rfl

theorem best_succ (g : List Blk) (k u : Nat) : best g k u ≤ best g (k + 1) u := by
  induction k generalizing u with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [best_eq g k u, best_eq g (k + 1) u]
    have := maxL_map_mono (blk g u).succs (best g k) (best g (k + 1)) (fun x _ => ih x)
    omega

theorem best_le (g : List Blk) {j k : Nat} (u : Nat) (h : j ≤ k) : best g j u ≤ best g k u := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (best_succ g _ u)

theorem walk_best {g : List Blk} {b : Nat} {r : List Nat} (w : PFWalk g b r) :
    walkInstrs g b r ≤ best g (r.length + 1) b := by
  induction w with
  | single b _ => simp [walkInstrs, best]
  | cons b s rest _ _ hs _ ih =>
    have := le_maxL (List.mem_map_of_mem (f := best g (rest.length + 1)) hs)
    simp only [walkInstrs, List.length_cons, best_eq g (rest.length + 1) b]
    omega

/-- The largest block (`W`). -/
def maxIcnt (g : List Blk) : Nat := maxL (g.map Blk.icnt)

theorem icnt_le_max {g : List Blk} {b : Nat} (h : b < g.length) : (blk g b).icnt ≤ maxIcnt g := by
  have : blk g b = g[b] := by simp [blk, List.getD_eq_getElem?_getD, h]
  rw [this]
  exact le_maxL (List.mem_map.2 ⟨g[b], List.getElem_mem h, rfl⟩)

theorem walk_le_width {g : List Blk} {b : Nat} {r : List Nat} (w : PFWalk g b r) :
    walkInstrs g b r ≤ (r.length + 1) * maxIcnt g := by
  induction w with
  | single b hb => simpa [walkInstrs] using icnt_le_max hb
  | cons b s rest hb _ _ _ ih =>
    have := icnt_le_max hb
    simp only [walkInstrs, List.length_cons, Nat.succ_mul] at ih |-
    omega

/-! The entry-to-tail DFS. -/

/-- DFS soundness: on success, some set containing the stack and the visited blocks is closed under
    poll-free successors and holds no block with an external target. -/
theorem tailDfs_sound (g : List Blk) (f : Nat) (stk seen : List Nat)
    (h : tailDfs g f stk seen = true)
    (inv : ∀ u, u ∈ seen → (blk g u).ext = none ∧ ∀ v, v ∈ (blk g u).succs → v ∈ seen ∨ v ∈ stk) :
    ∃ F : List Nat, (∀ x, x ∈ stk → x ∈ F) ∧ (∀ x, x ∈ seen → x ∈ F) ∧
      ∀ u, u ∈ F → (blk g u).ext = none ∧ ∀ v, v ∈ (blk g u).succs → v ∈ F := by
  induction f generalizing stk seen <;> cases stk
  case zero.cons => simp [tailDfs] at h
  case succ.cons f ih u rest =>
    simp only [tailDfs] at h
    split at h
    . rename_i hu
      have H := ih rest seen h fun w hw => (inv w hw).imp_right fun H v hv => (H v hv).elim Or.inl
        fun h4 => (List.mem_cons.1 h4).elim (fun e => Or.inl (by rw [e]; exact hu)) Or.inr
      exact H.elim fun F hF => Exists.intro F (And.intro (fun x hx => (List.mem_cons.1 hx).elim
        (fun e => by rw [e]; exact hF.2.1 _ hu) (hF.1 x)) hF.2)
    split at h
    . cases h
    rename_i hext
    have he : (blk g u).ext = none := by simpa using hext
    have H := ih _ _ h fun w hw => (List.mem_cons.1 hw).elim
      (fun e => by rw [e]; exact And.intro he fun v hv => Or.inr (List.mem_append_left _ hv))
      fun h4 => (inv w h4).imp_right fun H v hv => (H v hv).elim (fun h5 => Or.inl (List.mem_cons_of_mem _ h5))
        fun h5 => (List.mem_cons.1 h5).elim (fun e => Or.inl (by rw [e]; exact List.mem_cons_self))
          fun h6 => Or.inr (List.mem_append_right _ h6)
    exact H.elim fun F hF => Exists.intro F (And.intro (fun x hx => (List.mem_cons.1 hx).elim
      (fun e => by rw [e]; exact hF.2.1 _ List.mem_cons_self) fun h4 => hF.1 x (List.mem_append_right _ h4))
      (And.intro (fun x hx => hF.2.1 x (List.mem_cons_of_mem _ hx)) hF.2.2))
  all_goals exact Exists.intro seen (And.intro (fun x hx => by cases hx) (And.intro (fun x hx => hx)
    fun u hu => (inv u hu).imp_right fun H v hv => (H v hv).resolve_right fun h => by cases h))

theorem closed_walk {g : List Blk} {F : List Nat}
    (hF : ∀ u, u ∈ F → (blk g u).ext = none ∧ ∀ v, v ∈ (blk g u).succs → v ∈ F)
    {b : Nat} {r : List Nat} (w : PFWalk g b r) (hb : b ∈ F) : lastOf b r ∈ F := by
  induction w with
  | single _ _ => exact hb
  | cons b s rest _ _ hs _ ih => exact ih ((hF b hb).2 s hs)

/-! Soundness of the graph checks. -/

/-- Everything an accepted graph guarantees. -/
structure Sound (g : List Blk) (rs : List Nat) : Prop where
  /-- No poll-free cycle. -/
  acyclic : ∀ b r, PFWalk g b r → r ≠ [] → lastOf b r ≠ b
  /-- Every poll-free walk visits fewer than `nb + 1` blocks and runs at most `MAX_PATH` and at most
      `nb * W` instructions. -/
  bounded : ∀ b r, PFWalk g b r →
    r.length + 1 ≤ g.length ∧ walkInstrs g b r ≤ MAX_PATH ∧ walkInstrs g b r ≤ g.length * maxIcnt g
  /-- Every execution trace from a root that reaches a block with an external tail target passes a
      poll block. -/
  covered : ∀ x, x ∈ rs → ∀ r, ExecWalk g x r → (blk g (lastOf x r)).ext.isSome = true →
    ∃ y, y ∈ x :: r ∧ (blk g y).poll = true
  /-- No block reachable from a root over poll-free edges has an external tail target. -/
  reach : ∀ x, x ∈ rs → ∀ r, PFWalk g x r → (blk g (lastOf x r)).ext = none

theorem verifyGraph_sound {g : List Blk} {rs : List Nat} (h : verifyGraph g rs = true) : Sound g rs := by
  unfold verifyGraph at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.not_eq_true'] at h
  obtain ⟨⟨⟨_, ht⟩, hc⟩, hb⟩ := h
  obtain ⟨F, hF1, _, hF3⟩ := tailDfs_sound g _ rs [] ht (fun u hu => by cases hu)
  refine ⟨fun b r w hne => noWalk_acyclic hc w hne, fun b r w => ?_, ?_,
    fun x hx r w => (hF3 _ (closed_walk hF3 w (hF1 x hx))).1⟩
  · have h1 := noWalk_short hc w
    have h2 := walk_best w
    have h3 := best_le g b (show r.length + 1 ≤ g.length by omega)
    have h4 := hb b w.start_lt
    have h5 := walk_le_width w
    have h6 : (r.length + 1) * maxIcnt g ≤ g.length * maxIcnt g := Nat.mul_le_mul_right _ (by omega)
    unfold MAX_PATH at h4 ⊢
    omega
  . intro x hx r w hext
    apply Classical.byContradiction
    intro hno
    have pf := w.toPF (npl_of_all fun y hy =>
      Bool.eq_false_iff.2 fun hp => hno (Exists.intro y (And.intro hy hp)))
    rw [(hF3 _ (closed_walk hF3 pf (hF1 x hx))).1] at hext
    cases hext

/-! From the instruction list to the graph. -/

theorem resolveAll_length {raws : List RB} {jm : Lbl → Option (List Lbl)} {lm : Lbl → Option Nat}
    {nb i : Nat} {rs : List RB} {g : List Blk} (h : resolveAll raws jm lm nb i rs = some g) :
    g.length = rs.length := by
  induction rs generalizing i g with
  | nil => simp [resolveAll] at h; subst h; rfl
  | cons rb rest ih =>
    simp only [resolveAll] at h
    split at h
    . rename_i h2; cases h; simp [ih h2]
    . cases h

theorem resolveAll_get {raws : List RB} {jm : Lbl → Option (List Lbl)} {lm : Lbl → Option Nat}
    {nb i : Nat} {rs : List RB} {g : List Blk} (h : resolveAll raws jm lm nb i rs = some g)
    (k : Nat) (hk : k < rs.length) : resolve1 raws jm lm nb (i + k) rs[k] = some (blk g k) := by
  induction rs generalizing i g k with
  | nil => cases hk
  | cons rb rest ih =>
    simp only [resolveAll] at h
    split at h
    · rename_i b bs h1 h2
      cases h
      cases k with
      | zero => simpa [blk] using h1
      | succ k =>
        rw [List.getElem_cons_succ, show i + (k + 1) = i + 1 + k by omega, ih h2 k (by simpa using hk)]
        simp [blk]
    · cases h

theorem resolveAll_none_of_mem {raws : List RB} {jm : Lbl → Option (List Lbl)} {lm : Lbl → Option Nat}
    {nb : Nat} {rb : RB} (hb : ∀ j, resolve1 raws jm lm nb j rb = none) :
    ∀ (rs : List RB) (i : Nat), rb ∈ rs → resolveAll raws jm lm nb i rs = none := by
  intro rs
  induction rs with
  | nil => intro i h; cases h
  | cons r rest ih =>
    intro i h
    simp only [resolveAll]
    rcases List.mem_cons.1 h with h1 | h1
    · subst h1; rw [hb i]
    · rw [ih (i + 1) h1]; cases resolve1 raws jm lm nb i r <;> rfl

theorem mem_rootsAux (refs : Lbl → Bool) :
    ∀ (rs : List RB) (i k : Nat) (hk : k < rs.length), isRoot refs (i + k) rs[k] = true →
      i + k ∈ rootsAux refs i rs := by
  intro rs
  induction rs with
  | nil => intro i k hk; cases hk
  | cons rb rest ih =>
    intro i k hk hr
    cases k with
    | zero =>
      simp only [Nat.add_zero, List.getElem_cons_zero] at hr
      simp [rootsAux, hr]
    | succ k =>
      have := ih (i + 1) k (by simpa using hk) (by
        rw [show i + 1 + k = i + (k + 1) by omega]; simpa using hr)
      rw [show i + (k + 1) = i + 1 + k by omega]
      simp only [rootsAux]
      split <;> first | exact this | exact List.mem_cons_of_mem _ this

/-- A block is an entry root of the verifier: block 0, a block with a global entry label, or a block
    with an address-taken label (runtime unwind or a handler may enter it directly). -/
def EntryRoot (refs : Lbl → Bool) (raws : List RB) (k : Nat) : Prop :=
  ∃ hk : k < raws.length, isRoot refs k raws[k] = true

/-- **Soundness of the AArch64 post-RA verifier.** If `xa-acr-verify-post-ra-cfg-a64-opts` accepts
    (model), then its block graph has no poll-free cycle, every poll-free walk is bounded by
    `MAX_PATH` instructions, by `nb * W` instructions and by `nb` blocks, and every execution trace
    from any entry root that reaches an external tail branch (`b xfn_*`, an unresolved `b`, or an
    unrecognized indirect `br`) passes a poll block. -/
theorem verify_sound {jm : Lbl → Option (List Lbl)} {p : List Ins} (h : verifyFn jm p = true) :
    ∃ st g, splitOf p = some st ∧ graphOf jm st = some g ∧ g.length = st.raws.length ∧
      (∀ b r, PFWalk g b r → r ≠ [] → lastOf b r ≠ b) ∧
      (∀ b r, PFWalk g b r → r.length + 1 ≤ g.length ∧ walkInstrs g b r ≤ MAX_PATH ∧
        walkInstrs g b r ≤ g.length * maxIcnt g) ∧
      (∀ k, EntryRoot (addrRefs p) st.raws k → ∀ r, ExecWalk g k r →
        (blk g (lastOf k r)).ext.isSome = true → ∃ y, y ∈ k :: r ∧ (blk g y).poll = true) ∧
      (∀ k, EntryRoot (addrRefs p) st.raws k → ∀ r, PFWalk g k r →
        (blk g (lastOf k r)).ext = none) := by
  unfold verifyFn at h
  repeat' split at h
  all_goals try cases h
  rename_i st hst _ g hg
  have S := verifyGraph_sound h
  have hroot := fun k (hk : EntryRoot (addrRefs p) st.raws k) =>
    by simpa using mem_rootsAux (addrRefs p) st.raws 0 k hk.1 (by simpa using hk.2)
  refine Exists.intro st (Exists.intro g (And.intro hst (And.intro hg (And.intro (resolveAll_length hg)
    (And.intro S.acyclic (And.intro S.bounded (And.intro ?_ ?_)))))))
  . exact fun k hk => S.covered k (hroot k hk)
  . exact fun k hk => S.reach k (hroot k hk)

/-- Preemption liveness of one function: an execution segment with no poll block before its last
    block runs at most `MAX_PATH` and at most `nb * W` instructions over at most `nb` blocks, so
    within `B * W` instructions the actor either leaves the function or reaches a poll block, which
    decrements `[x28 + 0x1e000]` (`fast_path_preserves`, `slow_path_enters_cold`). -/
theorem verify_latency {jm : Lbl → Option (List Lbl)} {p : List Ins} (h : verifyFn jm p = true) :
    ∃ st g, splitOf p = some st ∧ graphOf jm st = some g ∧
      ∀ b r, ExecWalk g b r → NoPollBeforeLast g b r →
        r.length + 1 ≤ g.length ∧ walkInstrs g b r ≤ MAX_PATH ∧
        walkInstrs g b r ≤ g.length * maxIcnt g := by
  obtain ⟨st, g, h1, h2, _, _, hb, _, _⟩ := verify_sound h
  exact ⟨st, g, h1, h2, fun b r w hn => hb b r (w.toPF hn)⟩

/-- Fail closed: a function whose graph has a poll-free cycle is rejected. -/
theorem cycle_rejected {jm : Lbl → Option (List Lbl)} {p : List Ins} {st : SplitSt} {g : List Blk}
    (hs : splitOf p = some st) (hg : graphOf jm st = some g) {b : Nat} {r : List Nat}
    (w : PFWalk g b r) (hne : r ≠ []) (hc : lastOf b r = b) : verifyFn jm p = false := by
  refine Bool.eq_false_iff.2 fun hv => (verify_sound hv).elim fun st' e => e.elim fun g' e => ?_
  cases hs.symm.trans e.1
  cases hg.symm.trans e.2.1
  exact e.2.2.2.1 b r w hne hc

/-- Fail closed: a poll-free path from an entry root to a block with an external tail target (an
    unpolled `b xfn_*` or an unrecognized `br`) is rejected. -/
theorem tail_reach_rejected {jm : Lbl → Option (List Lbl)} {p : List Ins} {st : SplitSt}
    {g : List Blk} (hs : splitOf p = some st) (hg : graphOf jm st = some g) {k : Nat}
    (hk : EntryRoot (addrRefs p) st.raws k) {r : List Nat} (w : PFWalk g k r)
    (he : (blk g (lastOf k r)).ext.isSome = true) : verifyFn jm p = false := by
  refine Bool.eq_false_iff.2 fun hv => (verify_sound hv).elim fun st' e => e.elim fun g' e => ?_
  cases hs.symm.trans e.1
  cases hg.symm.trans e.2.1
  rw [e.2.2.2.2.2.2 k hk r w] at he
  cases he

/-! Jump-table target soundness. -/

theorem resolveJt_sound (lm : Lbl → Option Nat) :
    ∀ (ls : List Lbl) (acc ts : List Nat), resolveJt lm ls acc = some ts →
      (∀ l, l ∈ ls → ∃ b, lm l = some b ∧ b ∈ ts) ∧ (∀ b, b ∈ acc → b ∈ ts) := by
  intro ls
  induction ls with
  | nil => intro acc ts h; simp [resolveJt] at h; subst h; exact ⟨fun _ h => (by cases h), fun _ h => h⟩
  | cons l ls ih =>
    intro acc ts h
    simp only [resolveJt] at h
    split at h
    . cases h
    rename_i b hb
    have H := ih _ ts h
    refine And.intro (fun l' hl' => (List.mem_cons.1 hl').elim (fun e => ?_) (H.1 l'))
      fun b' hb' => H.2 b' (by split <;> simp_all)
    rw [e]; exact Exists.intro b (And.intro hb (H.2 b (by split <;> simp_all)))

/-- A non-local table entry (a label that is not a block of this function) fails closed, as in
    `xa-acr-a64-resolve-jtbl-lbls` ("jump table target not local"). -/
theorem resolveJt_nonlocal (lm : Lbl → Option Nat) (l : Lbl) (hl : lm l = none) :
    ∀ (ls : List Lbl) (acc : List Nat), l ∈ ls → resolveJt lm ls acc = none := by
  intro ls
  induction ls with
  | nil => intro acc h; cases h
  | cons l' ls ih =>
    intro acc h
    simp only [resolveJt]
    rcases List.mem_cons.1 h with rfl | h1
    . rw [hl]
    . split <;> first | rfl | exact ih _ h1

theorem resolve1_jtbl_nonlocal (raws : List RB) (jm : Lbl → Option (List Lbl)) (lm : Lbl → Option Nat)
    (nb j : Nat) (rb : RB) (t : Lbl) (ls : List Lbl) (l : Lbl) (hp : rb.poll = false)
    (hk : rb.kind = .jtbl t) (hj : jm t = some ls) (hl : l ∈ ls) (hn : lm l = none) :
    resolve1 raws jm lm nb j rb = none := by
  simp [resolve1, hp, hk, hj, resolveJt_nonlocal lm l hn ls [] hl]

/-- **Non-local jump-table entries fail closed**: if the function's table (from `.data`) names a
    label that is not a block of this function, the verifier rejects (`xa-acr-a64-resolve-jtbl-lbls`,
    "jump table target not local"). This is not the x86-64 "unclaimed jump-table target" check
    (`xa-acr-cfg-check-jtbl-covered`: every `xjta_`/`xjtd_` code block must be claimed by some table
    edge), which the AArch64 verifier does not run; see `jtbl_uncovered_boundary`. -/
theorem jtbl_nonlocal_rejected {jm : Lbl → Option (List Lbl)} {p : List Ins} {st : SplitSt}
    (hs : splitOf p = some st) {rb : RB} (hrb : rb ∈ st.raws) (hp : rb.poll = false) {t : Lbl}
    (hk : rb.kind = .jtbl t) {ls : List Lbl} (hj : jm t = some ls) {l : Lbl} (hl : l ∈ ls)
    (hn : st.lm l = none) : verifyFn jm p = false := by
  have : graphOf jm st = none :=
    resolveAll_none_of_mem (fun j => resolve1_jtbl_nonlocal _ _ _ _ j rb t ls l hp hk hj hl hn)
      _ _ hrb
  simp [verifyFn, hs, this]

/-- An empty table fails closed. -/
theorem jtbl_empty_rejected {jm : Lbl → Option (List Lbl)} {p : List Ins} {st : SplitSt}
    (hs : splitOf p = some st) {rb : RB} (hrb : rb ∈ st.raws) (hp : rb.poll = false) {t : Lbl}
    (hk : rb.kind = .jtbl t) (hj : jm t = some []) : verifyFn jm p = false := by
  have : graphOf jm st = none :=
    resolveAll_none_of_mem (fun j => by simp [resolve1, hp, hk, hj, resolveJt]) _ _ hrb
  simp [verifyFn, hs, this]

/-- An unresolved conditional branch target (not a block of this function and not a known trap)
    fails closed. -/
theorem jcc_unresolved_rejected {jm : Lbl → Option (List Lbl)} {p : List Ins} {st : SplitSt}
    (hs : splitOf p = some st) {rb : RB} (hrb : rb ∈ st.raws) (hp : rb.poll = false) {l : Lbl}
    (hk : rb.kind = .jcc l) (hn : st.lm l = none) (ht : l.isTrap = false) : verifyFn jm p = false := by
  have : graphOf jm st = none :=
    resolveAll_none_of_mem (fun j => by simp [resolve1, hp, hk, hn, ht]) _ _ hrb
  simp [verifyFn, hs, this]

/-- **Jump-table target soundness**: in an accepted function, every label of a dispatched table is a
    block of the function and a poll-free successor of the dispatch block, so the cycle, bound and
    coverage guarantees of `verify_sound` hold across every table edge. -/
theorem jtbl_edges {jm : Lbl → Option (List Lbl)} {p : List Ins} (h : verifyFn jm p = true) :
    ∃ st g, splitOf p = some st ∧ graphOf jm st = some g ∧
      ∀ k (hk : k < st.raws.length) t ls, st.raws[k].poll = false → st.raws[k].kind = .jtbl t →
        jm t = some ls → ∀ l, l ∈ ls → ∃ b, st.lm l = some b ∧ b ∈ (blk g k).succs := by
  obtain ⟨st, g, hs, hg, _⟩ := verify_sound h
  refine ⟨st, g, hs, hg, fun k hk t ls hp hkind hj l hl => ?_⟩
  have hr := resolveAll_get hg k hk
  simp only [resolve1, hp, hkind, hj, Bool.false_eq_true, ite_false] at hr
  split at hr
  · rename_i ts hts
    split at hr
    · cases hr
    . injection hr with hr
      exact ((resolveJt_sound st.lm ls [] ts hts).1 l hl).elim fun b hb =>
        Exists.intro b (And.intro hb.1 (by rw [<- hr]; exact hb.2))
  · cases hr

/-- **Clobbered dispatch registers fail closed**: a `br` that is not recognized as a table dispatch
    (`brInd`) is an external tail target, so any poll-free path from an entry root to it is
    rejected. -/
theorem brInd_reach_rejected {jm : Lbl → Option (List Lbl)} {p : List Ins} {st : SplitSt}
    {g : List Blk} (hs : splitOf p = some st) (hg : graphOf jm st = some g) {k j : Nat}
    (hk : EntryRoot (addrRefs p) st.raws k) (hj : j < st.raws.length) (hp : st.raws[j].poll = false)
    (hb : st.raws[j].kind = .brInd) {r : List Nat} (w : PFWalk g k r) (hl : lastOf k r = j) :
    verifyFn jm p = false := by
  have hr := resolveAll_get hg j hj
  simp only [resolve1, hp, hb, Bool.false_eq_true, ite_false] at hr
  have he : (blk g j).ext.isSome = true := by
    injection hr with hr; rw [← hr]; rfl
  exact tail_reach_rejected hs hg hk w (by rw [hl]; exact he)

/-! The inline rewriter `xa-acr-inline-poll-a64`. -/

/-- `xa-acr-inline-poll-a64-loop` with labels `.loc (tag + 2 idx)` (cold) and `.loc (tag + 2 idx + 1)`
    (resume) standing for the function-unique `.Lacr_p_<tag>_<idx>` / `.Lacr_pr_<tag>_<idx>`. -/
def rewriteAux (tag : Nat) : Nat → List Ins → List Ins × List Ins
  | _, [] => ([], [])
  | idx, i :: rest =>
    match i with
    | .bl .poll =>
      let r := rewriteAux tag (idx + 1) rest
      (site false (.loc (tag + 2 * idx)) (.loc (tag + 2 * idx + 1)) ++ r.1,
       .lbl (.loc (tag + 2 * idx)) :: .bl .pollSlow :: .b false (.loc (tag + 2 * idx + 1)) :: r.2)
    | _ =>
      let r := rewriteAux tag idx rest
      (i :: r.1, r.2)

/-- The rewritten body followed by the cold stubs; unchanged when there is no poll. -/
def rewriteA64 (tag : Nat) (p : List Ins) : List Ins :=
  let r := rewriteAux tag 0 p
  if r.2.isEmpty then p else r.1 ++ r.2

def pollCount : List Ins → Nat
  | [] => 0
  | .bl .poll :: rest => pollCount rest + 1
  | _ :: rest => pollCount rest

theorem rewriteAux_spec (tag : Nat) (p : List Ins) (idx : Nat) :
    Ins.bl .poll ∉ (rewriteAux tag idx p).1 ∧ Ins.bl .poll ∉ (rewriteAux tag idx p).2 ∧
    (rewriteAux tag idx p).2.length = 3 * pollCount p := by
  induction p generalizing idx with
  | nil => simp [rewriteAux, pollCount]
  | cons i rest ih =>
    by_cases hi : i = .bl .poll
    . subst hi
      simp [rewriteAux, site, pollCount, ih (idx + 1)]
      omega
    . have hr : rewriteAux tag idx (i :: rest) = (i :: (rewriteAux tag idx rest).1, (rewriteAux tag idx rest).2) /\
          pollCount (i :: rest) = pollCount rest := by
        cases i
        case bl l => cases l <;> first | exact absurd rfl hi | exact And.intro rfl rfl
        all_goals exact And.intro rfl rfl
      rw [hr.1, hr.2]
      exact And.intro (fun hm => (List.mem_cons.1 hm).elim (fun e => hi e.symm) (ih idx).1) (ih idx).2

theorem pollCount_pos (q : List Ins) (h : Ins.bl .poll ∈ q) : 0 < pollCount q := by
  induction q with
  | nil => cases h
  | cons j q ihq =>
    rcases List.mem_cons.1 h with h | h
    · subst h; simp [pollCount]
    · have := ihq h
      cases j with
      | bl l => cases l <;> simp [pollCount] <;> omega
      | _ => simpa [pollCount] using this

/-- Every `bl rt_acr_poll` is inlined: none remains in the rewritten function. -/
theorem rewrite_no_poll_left (tag : Nat) (p : List Ins) : Ins.bl .poll ∉ rewriteA64 tag p := by
  have hs := rewriteAux_spec tag p 0
  simp only [rewriteA64]
  split
  . rename_i h
    intro hm
    have := pollCount_pos p hm
    have := hs.2.2; rw [List.isEmpty_iff.1 h] at this; simp at this; omega
  . exact fun hm => (List.mem_append.1 hm).elim hs.1 hs.2.1

/-- One three-instruction cold stub per poll site. -/
theorem rewrite_stub_count (tag : Nat) (p : List Ins) :
    (rewriteAux tag 0 p).2.length = 3 * pollCount p :=
  (rewriteAux_spec tag p 0).2.2

/-! Concrete kernel-checked witnesses, mirroring `xa-acr-a64-st-cfg-cases` and
    `xa-acr-a64-st-inline-poll` (labels: entry `F` = `"xfn_..."`, external `X` = `"xfn_other"`,
    loop header `H` = `".Lhdr"`, cold `.L50`, resume `.L51`, numeric labels `90000001` and up). -/

def F : Lbl := .glob 0
def X : Lbl := .glob 9
def H : Lbl := .loc 1

/-- `loop-src` of `xa-acr-a64-st-inline-poll`: entry poll, then a polled counting loop. -/
def loopSrc : List Ins := [.lbl F, .bl .poll, .lbl H, .bl .poll, .op, .bcond false .ne H, .ret]

theorem plain_poll_loop_accepted : verifyFn noJt loopSrc = true := by decide

/-- The rewriter output (`xa-acr-inline-poll-a64 loop-src`) is accepted: the verified inline sites
    split the loop exactly like the calls they replace. -/
theorem inline_loop_accepted : verifyFn noJt (rewriteA64 100 loopSrc) = true := by decide

/-- A loop whose back edge bypasses the poll is rejected. -/
theorem skipped_poll_loop_rejected :
    verifyFn noJt [.lbl F, .bl .poll, .lbl H, .op, .bcond false .ne H, .ret] = false := by decide

def goodStub : List Ins := [.lbl (.loc 50), .bl .pollSlow, .b false (.loc 51)]

/-- A loop guarded by one hand-placed inline site with base register `base`, offset `off`,
    decrement `imm`, condition `c` and cold stub `stub`. -/
def siteLoop (base off imm : Nat) (c : Cond) (stub : List Ins) : List Ins :=
  [.lbl F, .bl .poll, .lbl H, .addI12 16 base off, .ldrX 17 16 0, .subsI 17 17 imm, .strX 17 16 0,
    .bcond false c (.loc 50), .lbl (.loc 51), .op, .bcond false .ne H, .ret] ++ stub

theorem site_loop_accepted : verifyFn noJt (siteLoop 28 30 1 .le goodStub) = true := by decide

/-- `b.gt` (and every other mutated condition) instead of `b.le` leaves the loop poll-free. -/
theorem mutated_cond_loop_rejected (c : Cond) (hc : c ≠ .le) :
    verifyFn noJt (siteLoop 28 30 1 c goodStub) = false := by
  cases c <;> first | exact absurd rfl hc | decide

/-- A base register other than the pinned TC `x28`, and an offset other than `0x1e000`
    (`a64-inline-wrong-off`: `#31, lsl #12`), are rejected. -/
theorem wrong_base_offset_rejected :
    verifyFn noJt (siteLoop 27 30 1 .le goodStub) = false ∧
    verifyFn noJt (siteLoop 29 30 1 .le goodStub) = false ∧
    verifyFn noJt (siteLoop 28 31 1 .le goodStub) = false ∧
    verifyFn noJt (siteLoop 28 29 1 .le goodStub) = false := by decide

/-- A decrement other than `#1` (`#0` never counts a reduction) is rejected. -/
theorem wrong_imm_rejected :
    verifyFn noJt (siteLoop 28 30 0 .le goodStub) = false ∧
    verifyFn noJt (siteLoop 28 30 2 .le goodStub) = false := by decide

/-- `a64-inline-missing-str`: no `str x17, [x16]`. -/
theorem missing_str_rejected :
    verifyFn noJt ([.lbl F, .bl .poll, .lbl H, .addI12 16 28 30, .ldrX 17 16 0, .subsI 17 17 1,
      .bcond false .le (.loc 50), .lbl (.loc 51), .op, .bcond false .ne H, .ret] ++ goodStub) = false := by
  decide

/-- Cold-stub mutations: wrong callee (`a64-inline-wrong-callee`), missing `bl`, returning instead of
    branching back, an extra instruction before or after the `bl`, resuming at another label
    (`a64-inline-wrong-res`), a duplicate cold label, a
    non-`.L` cold label, and an address-taken cold label are all rejected. -/
theorem cold_stub_mutations_rejected :
    verifyFn noJt (siteLoop 28 30 1 .le [.lbl (.loc 50), .bl (.glob 7), .b false (.loc 51)]) = false ∧
    verifyFn noJt (siteLoop 28 30 1 .le [.lbl (.loc 50), .b false (.loc 51)]) = false ∧
    verifyFn noJt (siteLoop 28 30 1 .le [.lbl (.loc 50), .bl .pollSlow, .ret]) = false ∧
    verifyFn noJt (siteLoop 28 30 1 .le [.lbl (.loc 50), .op, .bl .pollSlow, .b false (.loc 51)]) = false ∧
    verifyFn noJt (siteLoop 28 30 1 .le [.lbl (.loc 50), .bl .pollSlow, .op, .b false (.loc 51)]) = false ∧
    verifyFn noJt (siteLoop 28 30 1 .le
      [.lbl (.loc 50), .bl .pollSlow, .b false (.loc 52), .lbl (.loc 52), .ret]) = false ∧
    verifyFn noJt (siteLoop 28 30 1 .le (goodStub ++ [.lbl (.loc 50), .ret])) = false ∧
    verifyFn noJt ([.lbl F, .bl .poll, .lbl H, .addI12 16 28 30, .ldrX 17 16 0, .subsI 17 17 1,
      .strX 17 16 0, .bcond false .le (.glob 50), .lbl (.loc 51), .op, .bcond false .ne H, .ret,
      .lbl (.glob 50), .bl .pollSlow, .b false (.loc 51)]) = false ∧
    verifyFn noJt (.lbl F :: .adrLbl 0 (.loc 50) :: (siteLoop 28 30 1 .le goodStub).tail) = false := by
  decide

/-- `f_bad_tail`: an external tail branch with no poll on the path is rejected. -/
theorem unpolled_tail_rejected : verifyFn noJt [.lbl F, .b false X] = false := by decide

/-- A non-poll entry block that polls before its external tail branch is accepted, through a call
    or through a verified inline site. -/
theorem polled_tail_accepted :
    verifyFn noJt [.lbl F, .op, .op, .bl .poll, .b false X] = true ∧
    verifyFn noJt ([.lbl F, .op] ++ site false (.loc 50) (.loc 51) ++ [.b false X] ++ goodStub) = true := by
  decide

/-- An inline site whose condition is mutated no longer covers the tail branch. -/
theorem mutated_cond_tail_rejected :
    verifyFn noJt [.lbl F, .addI12 16 28 30, .ldrX 17 16 0, .subsI 17 17 1, .strX 17 16 0,
      .bcond false .gt (.loc 50), .lbl (.loc 51), .b false X,
      .lbl (.loc 50), .bl .pollSlow, .b false (.loc 51)] = false := by decide

/-- `shield-bypass-dead-edge-into-pad` and `polled-edge-into-pad`: an address-taken landing pad is an
    entry root even when a dead block or a polled path jumps into it. -/
theorem address_taken_pad_rejected :
    verifyFn noJt [.lbl F, .adrLbl 0 (.num 2), .bl .poll, .ret, .lbl (.num 1), .b false (.num 2),
      .lbl (.num 2), .b false X] = false ∧
    verifyFn noJt [.lbl F, .adrLbl 0 (.num 2), .bl .poll, .b false (.num 2), .lbl (.num 2),
      .b false X] = false := by decide

/-- `f_dead_tramp`: an unreferenced local trampoline is dead code, not an entry root, so its
    unpolled path to the tail does not reject the function. -/
theorem dead_trampoline_accepted :
    verifyFn noJt [.lbl F, .bl .poll, .op, .bcond false .ne (.num 40), .b false (.num 42),
      .lbl (.num 39), .b false (.num 40), .lbl (.num 42), .b false X, .lbl (.num 40), .bl (.glob 5),
      .b false (.num 42)] = true := by decide

/-- A branch to a known noreturn trap (`b.ls rt_sb_stack_err`) needs no poll. -/
theorem trap_branch_accepted :
    verifyFn noJt [.lbl F, .op, .bcond false .ls (.trap 0), .op, .ret] = true := by decide

/-- The table `xjtbl_1 = [xjtb_2, xjtb_3]`. -/
def jm1 : Lbl → Option (List Lbl) := fun l => if l = .jtbl 1 then some [.jtb 2, .jtb 3] else none

/-- `f_jt`: a polled dispatch whose direct `xjtb_*` target tail-branches is accepted (the target
    is reached only through the table edge, so it is not an entry root). -/
theorem jtbl_polled_accepted :
    verifyFn jm1 [.lbl F, .bl .poll, .adrLbl 16 (.jtbl 1), .ldrRx 16 16 0, .br 16, .lbl (.jtb 2),
      .b false X, .lbl (.jtb 3), .ret] = true := by decide

/-- Without the poll, the table edge carries the unpolled tail branch to the entry: rejected. -/
theorem jtbl_unpolled_tail_rejected :
    verifyFn jm1 [.lbl F, .adrLbl 16 (.jtbl 1), .ldrRx 16 16 0, .br 16, .lbl (.jtb 2),
      .b false X, .lbl (.jtb 3), .ret] = false := by decide

/-- A clean unpolled dispatch to returning targets is accepted; clobbering the dispatch register
    between `ldr-rx` and `br`, branching through another register, or loading from another base
    makes the `br` indirect, which is rejected on an unpolled path from the entry. -/
theorem jtbl_clobber_rejected :
    verifyFn jm1 [.lbl F, .adrLbl 16 (.jtbl 1), .ldrRx 16 16 0, .br 16, .lbl (.jtb 2), .ret,
      .lbl (.jtb 3), .ret] = true ∧
    verifyFn jm1 [.lbl F, .adrLbl 16 (.jtbl 1), .ldrRx 16 16 0, .op, .br 16, .lbl (.jtb 2), .ret,
      .lbl (.jtb 3), .ret] = false ∧
    verifyFn jm1 [.lbl F, .adrLbl 16 (.jtbl 1), .ldrRx 16 16 0, .br 17, .lbl (.jtb 2), .ret,
      .lbl (.jtb 3), .ret] = false ∧
    verifyFn jm1 [.lbl F, .adrLbl 16 (.jtbl 1), .ldrRx 16 17 0, .br 16, .lbl (.jtb 2), .ret,
      .lbl (.jtb 3), .ret] = false := by decide

/-- A table naming a non-local label, one that is not a block of the function (`xjtb_7`), fails
    closed, as does an empty table. -/
theorem jtbl_nonlocal_witness :
    verifyFn (fun l => if l = .jtbl 1 then some [.jtb 2, .jtb 7] else none)
      [.lbl F, .bl .poll, .adrLbl 16 (.jtbl 1), .ldrRx 16 16 0, .br 16, .lbl (.jtb 2), .ret,
        .lbl (.jtb 3), .ret] = false ∧
    verifyFn (fun l => if l = .jtbl 1 then some [] else none)
      [.lbl F, .bl .poll, .adrLbl 16 (.jtbl 1), .ldrRx 16 16 0, .br 16, .lbl (.jtb 2), .ret,
        .lbl (.jtb 3), .ret] = false := by decide

/-- A table target that branches back to the dispatch header without a poll closes a poll-free
    cycle through the table edge: rejected; with a poll in the header it is accepted. -/
theorem jtbl_loop_witness :
    verifyFn jm1 [.lbl F, .bl .poll, .lbl H, .adrLbl 16 (.jtbl 1), .ldrRx 16 16 0, .br 16,
      .lbl (.jtb 2), .b false H, .lbl (.jtb 3), .ret] = false ∧
    verifyFn jm1 [.lbl F, .bl .poll, .lbl H, .bl .poll, .adrLbl 16 (.jtbl 1), .ldrRx 16 16 0, .br 16,
      .lbl (.jtb 2), .b false H, .lbl (.jtb 3), .ret] = true := by decide

/-- A dispatch with mixed `xjta_*` / `xjtb_*` targets whose `xjtb_2` target loops back to the
    header without a poll. -/
def mixedJt : List Ins :=
  [.lbl F, .bl .poll, .lbl H, .adrLbl 16 (.jtbl 1), .ldrRx 16 16 0, .br 16, .lbl (.jta 1), .ret,
    .lbl (.jtb 2), .b false H]

/-- **Fallback boundary** (modeled faithfully, documented in the README): with the function's
    `.data` table map (`xa-acr-a64-extract-jtbls`, always supplied by the compile path) the poll-free
    cycle through `xjtb_2` is rejected, but with the nil map of `xa-acr-verify-post-ra-cfg-a64` the
    label-scan fallback (`xa-acr-a64-scan-local-jtbl`) only finds the `xjta_1` trampoline and the
    function is accepted. -/
theorem jtbl_fallback_boundary :
    verifyFn (fun l => if l = .jtbl 1 then some [.jta 1, .jtb 2] else none) mixedJt = false ∧
    verifyFn noJt mixedJt = true := by decide

/-- **Indirect-branch boundary**: a clobbered dispatch after a poll is accepted, because an
    unrecognized `br` is treated as an external tail branch (its target is assumed to be another
    function's entry), and the poll precedes it on every root path. -/
theorem indirect_after_poll_accepted :
    verifyFn jm1 [.lbl F, .bl .poll, .adrLbl 16 (.jtbl 1), .ldrRx 16 16 0, .op, .br 16,
      .lbl (.jtb 2), .ret, .lbl (.jtb 3), .ret] = true := by decide

/-- **Uncovered jump-table target boundary** (modeled faithfully, documented in the README): the
    AArch64 verifier excludes `xjta_`/`xjtd_`/`xjtb_` blocks from the entry roots on the assumption
    that they are entered only through a table edge, but unlike the x86-64 verifier it runs no
    `xa-acr-cfg-check-jtbl-covered` pass, so it never checks that some edge claims them. An unpolled
    tail branch in an `xjta_` block with no table at all, and one in an `xjtb_` target whose only
    dispatch was clobbered into an indirect `br` after a poll, are both accepted. The compiler emits
    each table target with its `adr-lbl`, `ldr-rx`, `br` dispatch (`xa-be-a64-emit-switch-jtbl`), so
    an unclaimed target only arises in mutated code. -/
theorem jtbl_uncovered_boundary :
    verifyFn noJt [.lbl F, .bl .poll, .ret, .lbl (.jta 1), .b false X] = true ∧
    verifyFn jm1 [.lbl F, .bl .poll, .adrLbl 16 (.jtbl 1), .ldrRx 16 16 0, .op, .br 16,
      .lbl (.jtb 2), .b false X, .lbl (.jtb 3), .ret] = true := by decide

/-- The splitter's view of the clobbered dispatch: its `br` block is `brInd`, and the verified
    dispatch's block is `jtbl`. -/
theorem clobber_split_kind :
    ((splitOf [.lbl F, .adrLbl 16 (.jtbl 1), .ldrRx 16 16 0, .op, .br 16]).map
      fun st => st.raws.map fun rb => match rb.kind with | .brInd => true | _ => false) =
      some [true] ∧
    ((splitOf [.lbl F, .adrLbl 16 (.jtbl 1), .ldrRx 16 16 0, .br 16]).map
      fun st => st.raws.map fun rb => match rb.kind with | .jtbl _ => true | _ => false) =
      some [true] := by decide

/-! Completeness of the cycle check: it rejects only genuine poll-free cycles, matching the source
    DFS (`xa-acr-cfg-all-paths`), which rejects exactly the graphs with a cycle. -/

theorem walk_of_canWalk {g : List Blk} (k u : Nat) (h : canWalk g k u = true) :
    ∃ r, PFWalk g u r ∧ r.length = k := by
  induction k generalizing u with
  | zero => exact Exists.intro [] (And.intro (PFWalk.single u (by simpa [canWalk] using h)) rfl)
  | succ k ih =>
    rw [canWalk_succ_iff] at h
    exact h.2.elim fun s hs => (ih s hs.2).elim fun r w =>
      Exists.intro (s :: r) (And.intro (PFWalk.cons u s r h.1.1 h.1.2 hs.1 w.1) (by simp [w.2]))

theorem walk_prefix {g : List Blk} {b : Nat} {r : List Nat} (w : PFWalk g b r) {x : Nat}
    (hx : x ∈ r) : ∃ r1, r1 ≠ [] ∧ lastOf b r1 = x ∧ PFWalk g b r1 := by
  induction w with
  | single _ _ => cases hx
  | cons b s rest hb hp hs ws ih =>
    rcases List.mem_cons.1 hx with h | h
    · subst h
      exact ⟨[x], by simp, rfl, PFWalk.cons b x [] hb hp hs (PFWalk.single x ws.start_lt)⟩
    · obtain ⟨r1, _, hl, w1⟩ := ih h
      exact ⟨s :: r1, by simp, hl, PFWalk.cons b s r1 hb hp hs w1⟩

theorem cycle_of_dup {g : List Blk} {b : Nat} {r : List Nat} (w : PFWalk g b r)
    (hd : ¬ (b :: r).Nodup) : ∃ c rc, PFWalk g c rc ∧ rc ≠ [] ∧ lastOf c rc = c := by
  induction w with
  | single b _ => exact absurd (List.nodup_cons.2 ⟨by simp, List.nodup_nil⟩) hd
  | cons b s rest hb hp hs ws ih =>
    by_cases hm : b ∈ s :: rest
    . exact (walk_prefix (PFWalk.cons b s rest hb hp hs ws) hm).elim fun r1 h =>
        Exists.intro b (Exists.intro r1 (And.intro h.2.2 (And.intro h.1 h.2.1)))
    . exact ih fun hn => hd (List.nodup_cons.2 (And.intro hm hn))

theorem walk_nodup_len {g : List Blk} {b : Nat} {r : List Nat} (w : PFWalk g b r)
    (hn : (b :: r).Nodup) : r.length + 1 ≤ g.length := by
  have hsub : (b :: r) ⊆ List.range g.length := by
    intro x hx
    rw [List.mem_range]
    induction w with
    | single b hb => simp at hx; omega
    | cons b s rest hb _ _ _ ih =>
      rcases List.mem_cons.1 hx with h | h
      · omega
      · exact ih (List.nodup_cons.1 hn).2 h
  simpa using List.Nodup.length_le_of_subset hn hsub

/-- **Completeness**: a graph with no poll-free cycle always passes the cycle check, so (as in the
    source DFS) only a genuine poll-free cycle is rejected by it. -/
theorem acyclic_passes {g : List Blk}
    (hac : ∀ c rc, PFWalk g c rc → rc ≠ [] → lastOf c rc ≠ c) :
    ∀ u, u < g.length → canWalk g g.length u = false := by
  intro u _
  refine Bool.eq_false_iff.2 fun hc => (walk_of_canWalk _ _ hc).elim fun r w => ?_
  by_cases hn : (u :: r).Nodup
  . have := walk_nodup_len w.1 hn; omega
  . exact (cycle_of_dup w.1 hn).elim fun c e => e.elim fun rc h => hac c rc h.1 h.2.1 h.2.2

/-- The cycle check is exact: it passes iff the graph has no poll-free cycle. -/
theorem cycle_check_iff (g : List Blk) :
    (∀ u, u < g.length → canWalk g g.length u = false) ↔
      ∀ c rc, PFWalk g c rc → rc ≠ [] → lastOf c rc ≠ c :=
  ⟨fun h _ _ w hne => noWalk_acyclic h w hne, acyclic_passes⟩

end Cfg

/-! ============================================================================
    3. AArch64 16-byte `sp` alignment and the 16 KiB guard margin (`Guard`)
    ============================================================================ -/

namespace Guard

/-- `(and (+ x (a - 1)) (- a))` for a power-of-two `a` (the `rt_acr_init` rounding). -/
def roundUp (x a : Nat) : Nat := (x + a - 1) / a * a

def PAGE : Nat := 16384

/-- 256 KiB of noguard runtime headroom. -/
def HEADROOM : Nat := 262144

/-- AArch64 `guard_bytes = 278528 + roundUp(acr_max_frame, 16384)` (`rt_acr_init`). -/
def guardA64 (mf : Nat) : Nat := 278528 + roundUp mf PAGE

/-- `acr_stack_bytes = roundUp(stk_kb * 1024, 16384) + guard_bytes`. -/
def stackA64 (kb mf : Nat) : Nat := roundUp (kb * 1024) PAGE + guardA64 mf

theorem roundUp_ge (x : Nat) : x ≤ roundUp x PAGE := by
  unfold roundUp PAGE
  omega

theorem roundUp_dvd (x : Nat) : roundUp x PAGE % PAGE = 0 := by
  unfold roundUp
  exact Nat.mul_mod_left _ _

/-- `278528 = 17 * 16384`: the AArch64 guard margin is a whole number of 16 KiB pages. -/
theorem guard_page_aligned (mf : Nat) : guardA64 mf % PAGE = 0 := by
  unfold guardA64
  have := roundUp_dvd mf
  unfold PAGE at *
  omega

theorem stack_page_aligned (kb mf : Nat) : stackA64 kb mf % PAGE = 0 := by
  unfold stackA64
  have h1 := roundUp_dvd (kb * 1024)
  have h2 := guard_page_aligned mf
  unfold PAGE at *
  omega

/-- The usable stack above the `TC+504` limit is at least `ALIEN_ACR_STACK_KB`, and the margin
    covers the 16 KiB `PROT_NONE` page, the headroom and the largest user frame. -/
theorem guard_covers (kb mf : Nat) :
    kb * 1024 ≤ stackA64 kb mf - guardA64 mf ∧ PAGE + HEADROOM + mf ≤ guardA64 mf := by
  have h1 := roundUp_ge (kb * 1024)
  have h2 := roundUp_ge mf
  unfold stackA64 guardA64 PAGE HEADROOM at *
  omega

/-- Legacy layout (`rt_acr_alloc_actor_region`): the mapping `m` starts with the 16 KiB `PROT_NONE`
    page, `TC+504 = m + guard_bytes`, and the stack top is the TC at `m + acr_stack_bytes`. A guarded
    entry that passed `cmp sp, x16; b.ls rt_sb_stack_err` (`sp > limit`), then claims a frame of at
    most `acr_max_frame` and noguard runtime work of at most `HEADROOM`, stays above the guard page;
    the limit and the TC are 16 KiB aligned. -/
theorem guarded_frame_above_guard (m kb mf sp frame rt : Nat) (hm : m % PAGE = 0)
    (hsp : m + guardA64 mf < sp) (hf : frame ≤ mf) (hr : rt ≤ HEADROOM) :
    m + PAGE ≤ sp - frame - rt ∧ (m + guardA64 mf) % PAGE = 0 ∧ (m + stackA64 kb mf) % PAGE = 0 := by
  have h1 := guard_covers kb mf
  have h2 := guard_page_aligned mf
  have h3 := stack_page_aligned kb mf
  unfold PAGE HEADROOM at *
  omega

/-- The bitmask test `tst xN, #(2^k - 1)` reads the low `k` bits. -/
theorem tst_mask (a k : Nat) : (a &&& (2 ^ k - 1) = 0) ↔ a % 2 ^ k = 0 := by
  rw [Nat.and_two_pow_sub_one_eq_mod]

/-- `orr x9, a, b; tst x9, #(2^k - 1)` passes iff both operands are `2^k`-aligned. -/
theorem orr_tst_aligned (a b k : Nat) : ((a ||| b) &&& (2 ^ k - 1) = 0) ↔ a % 2 ^ k = 0 ∧ b % 2 ^ k = 0 := by
  rw [tst_mask, Nat.or_mod_two_pow, Nat.or_eq_zero_iff]

/-- The entry checks of `rt_acr_a64_ctx_switch(x0 = out_sp_ptr, x1 = in_sp, x2 = in_tc)`:
    `cbz x0/x1/x2`, `orr x9, x0, x2; tst x9, #7` (`tst-bm 9 0 2`) and
    `mov x9, sp; orr x9, x9, x1; tst x9, #15` (`tst-bm 9 0 3`); failure is `exit_group(125)`. -/
def switchOk (x0 x1 x2 sp : Nat) : Bool :=
  x0 != 0 && x1 != 0 && x2 != 0 && ((x0 ||| x2) &&& 7 == 0) && ((sp ||| x1) &&& 15 == 0)

theorem switchOk_iff (x0 x1 x2 sp : Nat) :
    switchOk x0 x1 x2 sp = true ↔
      x0 ≠ 0 ∧ x1 ≠ 0 ∧ x2 ≠ 0 ∧ x0 % 8 = 0 ∧ x2 % 8 = 0 ∧ sp % 16 = 0 ∧ x1 % 16 = 0 := by
  have h8 := orr_tst_aligned x0 x2 3
  have h16 := orr_tst_aligned sp x1 4
  simp only [show (2 : Nat) ^ 3 - 1 = 7 from rfl, show (2 : Nat) ^ 4 - 1 = 15 from rfl,
    show (2 : Nat) ^ 3 = 8 from rfl, show (2 : Nat) ^ 4 = 16 from rfl] at h8 h16
  simp only [switchOk, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, h8, h16, and_assoc]

/-- **16-byte `sp` invariant across a switch**: when the checks pass, the outgoing frame pushed by
    `stp x29, x30, [sp, #-160]!` (`stp-pre 29 30 31 -20`) is saved 16-byte aligned, and the incoming
    side resumes with `sp = in_sp + 160` (`ldp x29, x30, [sp], #160`) 16-byte aligned. A misaligned
    `sp` or `in_sp` fails the check before any frame is published. -/
theorem switch_sp_aligned (x0 x1 x2 sp : Nat) (h : switchOk x0 x1 x2 sp = true) (hsp : 160 ≤ sp) :
    (sp - 160) % 16 = 0 ∧ (x1 + 160) % 16 = 0 := by
  obtain ⟨_, _, _, _, _, h1, h2⟩ := (switchOk_iff x0 x1 x2 sp).1 h
  omega

theorem switch_rejects_misaligned (x0 x1 x2 sp : Nat) (h : sp % 16 ≠ 0 ∨ x1 % 16 ≠ 0) :
    switchOk x0 x1 x2 sp = false := by
  refine Bool.eq_false_iff.2 fun hs => ?_
  have := (switchOk_iff x0 x1 x2 sp).1 hs
  omega

/-- `rt_acr_ctx_init_frame` (`:298`, called by `rt_acr_init_tc`) and `rt_acr_a64_ctx_init_frame`
    (`:249`) accept only a non-null 16-byte aligned `stack_top` (`tst-bm 0 0 3`); the synthesized frame is at `stack_top - 160`, and the trampoline starts with
    `sp = stack_top`, both 16-byte aligned. -/
theorem init_frame_aligned (top : Nat) (h : top &&& 15 = 0) (ht : 160 ≤ top) :
    (top - 160) % 16 = 0 ∧ (top - 160 + 160) % 16 = 0 := by
  have := (tst_mask top 4).1 h
  simp only [show (2 : Nat) ^ 4 = 16 from rfl] at this
  omega

/-- Both stack tops of `rt_acr_init_tc` are 16-byte aligned: the legacy TC `m + acr_stack_bytes`
    and the slab top `stk + acr_stack_bytes + 2560` (for a 16-byte aligned slot base). -/
theorem stack_tops_aligned (m stk kb mf : Nat) (hm : m % PAGE = 0) (hs : stk % 16 = 0) :
    (m + stackA64 kb mf) % 16 = 0 ∧ (stk + stackA64 kb mf + 2560) % 16 = 0 := by
  have := stack_page_aligned kb mf
  unfold PAGE at *
  omega

end Guard

end A64PreemptSafe
