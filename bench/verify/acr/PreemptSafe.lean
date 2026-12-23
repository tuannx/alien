/- Wave 10A ACR inline preemption fast path, cold slow stub, post-RA machine-CFG
   preemption verifier and green-stack frame guard: formal verification models for
   the Alien Concurrent Runtime (ACR). Dependency-free Lean 4 (core Init only, no
   Lake, no Mathlib).

   Source (Wave 10A, `c505b2b01` on `main`):
   - `xa-acr-inline-dec-bytes-gs`, `xa-acr-inline-dec-bytes-r15`,
     `xa-acr-inline-poll-x64`, `xa-acr-inline-poll-a64`,
     `xa-acr-cfg-scan-cold-stubs`, `xa-acr-cfg-match-inline-poll`,
     `xa-acr-cfg-split`, `xa-acr-cfg-resolve`, `xa-acr-cfg-all-paths` and
     `xa-acr-verify-post-ra-cfg-norm` in `src/xa_acr_pass.aln`;
     `xa-acr-a64-match-inline-poll` in `src/xa_acr_compile_a64.aln`.
   - `rt_acr_poll` (`xa-acr-x64-poll-ir`, `xa-acr-x64-poll-ir-r15`) in
     `src/xa_acr_runtime.aln`; `rt_acr_poll_slow` and the worker dispatch budget
     refill in `src/xa_acr_runtime_sched.aln`; the green-stack guard margin
     (`acr_max_frame`, `guard_bytes`) in `rt_acr_init` (`src/xa_acr_runtime_sched.aln`).

   What is proved (0 sorry, 0 axiom, 0 admit, 0 native_decide):
   1. `Encoding`: the exact 10-byte GS (`65 48 83 2C 25 00 E0 01 00 01`) and 8-byte
      tc-r15 (`49 83 AF 00 E0 01 00 01`) `sub qword [TC + 0x1e000], 1` encodings;
      any other displacement or immediate is not an accepted decrement; the AArch64
      `add x16, x28, #30, lsl #12` addresses the same `TC + 0x1e000` slot; the
      verifier accepts only the active mode's encoding (GS bytes are rejected in tc-r15 mode
      and vice versa); the decrement sequences touch exactly that slot (AArch64 clobbers only the
      IP0/IP1 scratch registers `x16`/`x17`); `le` is the unique condition code
      that takes the slow path exactly when the decremented budget is `<= 0`.
   2. `Budget`: the per-actor reduction budget state machine (fast path, main-thread
      `2^50` refill, suppressed deferral, preemptive yield, scheduler slice refill)
      keeps `budget + polls = slice`; an unsuppressed actor yields after exactly
      `budget` polls; main is never preempted; and, separately, a run with at most
      `slice` polls and at most `M` consecutive non-poll instructions executes at most
      `M * (slice + 1)` of them (the step from the per-function verifier bound to
      whole-program traces is not mechanized).
   3. `Cfg`: an executable model of the x86-64 post-RA verifier (cold-stub prescan, inline
      fast-path matcher, block splitter, label resolution; the source's longest-path DFS is
      modeled as a checked height certificate): model acceptance implies every poll-free walk is bounded (`<= 100000` instructions)
      and there is no poll-free cycle; graphs with a poll-free cycle are rejected;
      the generated GS and tc-r15 rewrites are accepted in their own mode and rejected in the
      other; mutated condition codes,
      wrong `TC` offset, wrong immediate, missing decrement, missing or wrong cold-stub
      return jump, wrong callee, duplicate or address-taken cold label, and a
      skipped-poll loop backedge are all rejected.
   4. `Guard`: `max_frame + guard_margin <= stack_size`, and guarded frames stay
      above the `PROT_NONE` guard page while a descending overflow with probe step
      `<= page` hits the guard page before any memory below the mapping.

   Model assumptions (documented in full in `bench/verify/acr/README.md`): no signed
   overflow of the budget (it never reaches `-2^63`); the forced-exit branch of
   `rt_acr_poll_slow` (`act+192 == 2`, `rt_fatal_str`) ends the actor and is not modeled;
   the AArch64 verifier is covered only by the exact sequence semantics of `a64_seq_effect`;
   the model verifier rejects every unresolved branch target and omits jump tables, `jmp-r`,
   traps, alignment directives and the `.L` locality checks; labels are naturals, so the
   source's function-unique string labels are not modeled. -/

namespace PreemptSafe

/-- Point update on a function with decidable keys. -/
def upd {κ α : Type} [DecidableEq κ] (f : κ → α) (k : κ) (v : α) : κ → α :=
  fun x => if x = k then v else f x

theorem upd_same {κ α : Type} [DecidableEq κ] (f : κ → α) (k : κ) (v : α) :
    upd f k v k = v := by
  simp [upd]

theorem upd_other {κ α : Type} [DecidableEq κ] (f : κ → α) (k x : κ) (v : α) (h : x ≠ k) :
    upd f k v x = f x := by
  simp [upd, h]

/-! ============================================================================
    1. Exact fast-path encodings and their machine effect (`Encoding`)
    ============================================================================ -/

namespace Encoding

/-- Per-actor reduction budget slot `TC + 0x1e000` (`gs:[122880]`, `[r15 + 122880]`,
    `[x28 + 122880]`). -/
def REDS_OFF : Nat := 122880

theorem reds_off_hex : REDS_OFF = 0x1e000 := rfl

/-- Little-endian 32-bit encoding (`bytes-u32`). -/
def le32 (d : Nat) : List Nat :=
  [d % 256, d / 256 % 256, d / 65536 % 256, d / 16777216 % 256]

/-- `bytes-u32 746801253` is the `65 48 83 2C` prefix (`gs`, `REX.W`, `83 /5`, ModRM `2C`). -/
theorem gs_opcode_word : le32 746801253 = [0x65, 0x48, 0x83, 0x2C] := by decide

/-- GS-mode `sub qword ptr gs:[disp32], imm8` exactly as `xa-acr-inline-dec-bytes-gs` builds it. -/
def encGs (disp imm : Nat) : List Nat := le32 746801253 ++ [37] ++ le32 disp ++ [imm]

/-- tc-r15 `sub qword ptr [r15 + disp32], imm8` exactly as `xa-acr-inline-dec-bytes-r15` builds it. -/
def encR15 (disp imm : Nat) : List Nat := [73, 131, 175] ++ le32 disp ++ [imm]

def decGs : List Nat := encGs REDS_OFF 1
def decR15 : List Nat := encR15 REDS_OFF 1

theorem decGs_bytes : decGs = [0x65, 0x48, 0x83, 0x2C, 0x25, 0x00, 0xE0, 0x01, 0x00, 0x01] := by
  decide

theorem decR15_bytes : decR15 = [0x49, 0x83, 0xAF, 0x00, 0xE0, 0x01, 0x00, 0x01] := by
  decide

theorem decGs_length : decGs.length = 10 := by decide

theorem decR15_length : decR15.length = 8 := by decide

theorem le32_inj {a b : Nat} (ha : a < 4294967296) (hb : b < 4294967296)
    (h : le32 a = le32 b) : a = b := by
  simp only [le32, List.cons.injEq] at h
  obtain ⟨h1, h2, h3, h4, _⟩ := h
  omega

/-- A GS-mode `sub` is the accepted decrement iff its displacement is `0x1e000` and its
    immediate is `1`. -/
theorem encGs_accept_iff {disp imm : Nat} (hd : disp < 4294967296) :
    encGs disp imm = decGs ↔ disp = REDS_OFF ∧ imm = 1 := by
  refine Iff.intro (fun h => ?_) (fun h => by rw [h.1, h.2]; rfl)
  simp only [decGs, encGs, le32, REDS_OFF, List.cons_append, List.nil_append, List.cons.injEq] at h
  unfold REDS_OFF
  exact And.intro (by omega) (by omega)

/-- A tc-r15 `sub` is the accepted decrement iff its displacement is `0x1e000` and its
    immediate is `1`. -/
theorem encR15_accept_iff {disp imm : Nat} (hd : disp < 4294967296) :
    encR15 disp imm = decR15 ↔ disp = REDS_OFF ∧ imm = 1 := by
  refine Iff.intro (fun h => ?_) (fun h => by rw [h.1, h.2]; rfl)
  simp only [decR15, encR15, le32, REDS_OFF, List.cons_append, List.nil_append, List.cons.injEq] at h
  unfold REDS_OFF
  exact And.intro (by omega) (by omega)

/-- A GS-mode byte string is never the tc-r15 decrement (and vice versa): lengths differ. -/
theorem gs_never_r15 (disp imm : Nat) : encGs disp imm ≠ decR15 ∧ encR15 disp imm ≠ decGs := by
  constructor <;> intro h <;> have := congrArg List.length h <;>
    simp [encGs, decR15, encR15, decGs, le32] at this

/-- The sole accepted decrement for a compile's TC-addressing mode (`r15 = false`: GS-mode
    ELF, `r15 = true`: tc-r15 Android object), as selected by `xa-acr-verify-post-ra-cfg-norm`. -/
def decOf (r15 : Bool) : List Nat := if r15 then decR15 else decGs

/-- The verifier's byte-level decrement recognizer (`xa-acr-cfg-inline-dec-p ins dec-b`). -/
def isDec (r15 : Bool) (bs : List Nat) : Bool := bs == decOf r15

theorem isDec_iff (r15 : Bool) (bs : List Nat) : isDec r15 bs = true ↔ bs = decOf r15 := by
  simp [isDec]

/-- Cross-mode fail closed: tc-r15 bytes are rejected in GS mode and GS bytes in tc-r15 mode. -/
theorem cross_mode_never_dec : isDec false decR15 = false ∧ isDec true decGs = false := by
  decide

theorem isDec_cases {r15 : Bool} {bs : List Nat} (h : isDec r15 bs = true) :
    bs = decGs ∨ bs = decR15 := by
  have := (isDec_iff r15 bs).1 h
  cases r15 <;> simp [decOf] at this <;> simp [this]

private theorem isDec_false {r15 : Bool} {bs : List Nat} (h1 : bs = decGs -> False)
    (h2 : bs = decR15 -> False) : isDec r15 bs = false := by
  cases r15 <;> simp [isDec, decOf] <;> assumption

/-- A wrong `TC` offset (any `disp ≠ 0x1e000`) is never an accepted decrement in either mode. -/
theorem wrong_offset_never_dec (r15 : Bool) {disp imm : Nat} (hd : disp < 4294967296)
    (hne : disp ≠ REDS_OFF) :
    isDec r15 (encGs disp imm) = false ∧ isDec r15 (encR15 disp imm) = false := by
  exact And.intro (isDec_false (fun h => hne ((encGs_accept_iff hd).1 h).1) (gs_never_r15 _ _).1)
    (isDec_false (gs_never_r15 _ _).2 fun h => hne ((encR15_accept_iff hd).1 h).1)

/-- A wrong immediate (any `imm ≠ 1`, e.g. `sub ..., 0`) is never an accepted decrement. -/
theorem wrong_imm_never_dec (r15 : Bool) {disp imm : Nat} (hd : disp < 4294967296) (hne : imm ≠ 1) :
    isDec r15 (encGs disp imm) = false ∧ isDec r15 (encR15 disp imm) = false := by
  exact And.intro (isDec_false (fun h => hne ((encGs_accept_iff hd).1 h).2) (gs_never_r15 _ _).1)
    (isDec_false (gs_never_r15 _ _).2 fun h => hne ((encR15_accept_iff hd).1 h).2)

/-- AArch64 `add-i12 16 28 30` (`add x16, x28, #30, lsl #12`) addresses `TC + 0x1e000`. -/
theorem a64_offset_eq : 30 * 4096 = REDS_OFF := rfl

/-- x86-64 machine state for the decrement (flags result returned separately). -/
structure X64 where
  gsBase : Int
  regs : Nat → Int
  mem : Int → Int

/-- GS mode: `sub qword gs:[0x1e000], 1`; returns the new state and the flag result. -/
def execGs (m : X64) : X64 × Int :=
  let a := m.gsBase + (REDS_OFF : Int)
  ({ m with mem := upd m.mem a (m.mem a - 1) }, m.mem a - 1)

/-- tc-r15 mode: `sub qword [r15 + 0x1e000], 1` (`r15` = register 15 pins the TC). -/
def execR15 (m : X64) : X64 × Int :=
  let a := m.regs 15 + (REDS_OFF : Int)
  ({ m with mem := upd m.mem a (m.mem a - 1) }, m.mem a - 1)

/-- The GS decrement clobbers no register and changes only the budget slot. -/
theorem x86_gs_dec_effect (m : X64) :
    (execGs m).1.regs = m.regs ∧ (execGs m).1.gsBase = m.gsBase ∧
    (execGs m).1.mem (m.gsBase + REDS_OFF) = m.mem (m.gsBase + REDS_OFF) - 1 ∧
    (execGs m).2 = m.mem (m.gsBase + REDS_OFF) - 1 ∧
    (∀ a, a ≠ m.gsBase + REDS_OFF → (execGs m).1.mem a = m.mem a) := by
  refine .intro rfl (.intro rfl (.intro (by simp [execGs, upd]) (.intro rfl fun a ha => ?_)))
  simp [execGs, upd, ha]

/-- The tc-r15 decrement clobbers no register and changes only the budget slot. -/
theorem x86_r15_dec_effect (m : X64) :
    (execR15 m).1.regs = m.regs ∧
    (execR15 m).1.mem (m.regs 15 + REDS_OFF) = m.mem (m.regs 15 + REDS_OFF) - 1 ∧
    (execR15 m).2 = m.mem (m.regs 15 + REDS_OFF) - 1 ∧
    (∀ a, a ≠ m.regs 15 + REDS_OFF → (execR15 m).1.mem a = m.mem a) := by
  refine .intro rfl (.intro (by simp [execR15, upd]) (.intro rfl fun a ha => ?_))
  simp [execR15, upd, ha]

/-- When `r15` pins the same TC as `%gs`, both modes update the same budget slot identically. -/
theorem gs_r15_same_slot (m : X64) (h : m.regs 15 = m.gsBase) :
    (execGs m).1.mem = (execR15 m).1.mem ∧ (execGs m).2 = (execR15 m).2 := by
  simp [execGs, execR15, h]

/-- AArch64 machine state: general registers `x0..x30` and memory. -/
structure A64 where
  x : Nat → Int
  mem : Int → Int

/-- The AArch64 instructions of the inline sequence (`xa-acr-inline-poll-a64`). -/
inductive AIns where
  | addI12 (rd rn imm : Nat)
  | ldrX (rt rn : Nat)
  | subsI (rd rn imm : Nat)
  | strX (rt rn : Nat)

/-- One instruction; the `Int` carries the NZCV source of the last `subs`. -/
def aexec : A64 × Int → AIns → A64 × Int
  | (s, f), .addI12 rd rn imm => ({ s with x := upd s.x rd (s.x rn + (imm : Int) * 4096) }, f)
  | (s, f), .ldrX rt rn => ({ s with x := upd s.x rt (s.mem (s.x rn)) }, f)
  | (s, _), .subsI rd rn imm => ({ s with x := upd s.x rd (s.x rn - imm) }, s.x rn - imm)
  | (s, f), .strX rt rn => ({ s with mem := upd s.mem (s.x rn) (s.x rt) }, f)

/-- `add x16, x28, #30, lsl #12; ldr x17, [x16]; subs x17, x17, #1; str x17, [x16]`. -/
def inlineA64 : List AIns := [.addI12 16 28 30, .ldrX 17 16, .subsI 17 17 1, .strX 17 16]

/-- The AArch64 sequence decrements exactly `[x28 + 0x1e000]`, sets the flags from the new
    budget, and clobbers only `x16`/`x17` (IP0/IP1, caller-scratch at every `bl`). -/
theorem a64_seq_effect (s : A64) (f : Int) :
    let r := inlineA64.foldl aexec (s, f)
    let a := s.x 28 + REDS_OFF
    r.1.mem a = s.mem a - 1 ∧ r.2 = s.mem a - 1 ∧
    (∀ b, b ≠ a → r.1.mem b = s.mem b) ∧
    (∀ i, i ≠ 16 → i ≠ 17 → r.1.x i = s.x i) := by
  simp only [inlineA64, List.foldl, aexec, REDS_OFF]
  refine .intro (by simp [upd]) (.intro (by simp [upd]) (.intro (fun b hb => ?_) fun i h16 h17 => ?_))
  . simp_all [upd]
  . simp [upd, h16, h17]

/-- Branch conditions the verifier could see after the `sub`/`subs` (no signed overflow). -/
inductive Cond where
  | le | l | g | ge | e | ne
  deriving DecidableEq, Repr

def Cond.taken : Cond → Int → Bool
  | .le, r => decide (r ≤ 0)
  | .l, r => decide (r < 0)
  | .g, r => decide (r > 0)
  | .ge, r => decide (r ≥ 0)
  | .e, r => decide (r = 0)
  | .ne, r => decide (r ≠ 0)

/-- `le` is the unique condition code that enters the cold stub exactly when the decremented
    budget is `<= 0`; every mutation (`l`, `g`, `ge`, `e`, `ne`) disagrees on some budget. -/
theorem le_unique_slow_cond (c : Cond) :
    (∀ r : Int, c.taken r = decide (r ≤ 0)) ↔ c = .le := by
  refine Iff.intro (fun h => ?_) (fun h r => by subst h; rfl)
  cases c <;> first | rfl | exact absurd (And.intro (h 0) (And.intro (h 1) (h (-1)))) (by decide)

/-- A mutated `jg`/`jge`/`jne` takes the "slow" branch on a healthy positive budget and skips
    it on an exhausted one, so the actor could run without ever yielding. -/
theorem mutated_cc_skips_exhausted (c : Cond) (hc : c = .g ∨ c = .ge ∨ c = .ne) :
    c.taken 1 = true ∧ (c = .ge → c.taken 0 = true) ∧ (c ≠ .ge → c.taken 0 = false) ∧
    (c = .g → c.taken (-1) = false) := by
  rcases hc with rfl | rfl | rfl <;> decide

end Encoding

/-! ============================================================================
    2. Reduction budget state machine (`Budget`)
    ============================================================================ -/

namespace Budget

/-- Main-thread refill in `rt_acr_poll_slow` (`1125899906842624 = 2^50`). -/
def MAIN_BUDGET : Int := 1125899906842624

theorem main_budget_pow : MAIN_BUDGET = 2 ^ 50 := by decide

/-- One green actor or the native main thread. -/
structure PS where
  /-- `TC+122880` (signed). -/
  budget : Int
  /-- `TC+122888 == 0` (native main). -/
  isMain : Bool
  /-- On a worker CPU (vs. parked/runnable in a queue). -/
  running : Bool
  /-- `TC+122904` (preemption suppression depth). -/
  suppress : Nat
  /-- `TC+122912` (deferred preemption request). -/
  deferred : Bool
  /-- Ghost: slice loaded at the last dispatch. -/
  slice : Int
  /-- Ghost: polls since the last dispatch. -/
  polls : Nat
  /-- Ghost: preemptive yields taken. -/
  yields : Nat

/-- Transitions: the 2-instruction fast path, the three `rt_acr_poll_slow` outcomes, the
    worker dispatch refill (`acr_slice_budget`, or a random `1..budget` slice in sim mode),
    and suppression scope entry/exit. -/
inductive PStep : PS → PS → Prop where
  | fast (s : PS) : s.running = true → s.budget - 1 > 0 →
      PStep s { s with budget := s.budget - 1, polls := s.polls + 1 }
  | slowMain (s : PS) : s.running = true → s.isMain = true → s.budget - 1 ≤ 0 →
      PStep s { s with budget := MAIN_BUDGET }
  | slowDefer (s : PS) : s.running = true → s.isMain = false → s.suppress > 0 →
      s.budget - 1 ≤ 0 →
      PStep s { s with budget := s.budget - 1, deferred := true, polls := s.polls + 1 }
  | slowYield (s : PS) : s.running = true → s.isMain = false → s.suppress = 0 →
      s.budget - 1 ≤ 0 →
      PStep s { s with budget := s.budget - 1, deferred := false, running := false,
                       polls := s.polls + 1, yields := s.yields + 1 }
  | dispatch (s : PS) (sl : Int) : s.running = false → s.isMain = false → 1 ≤ sl →
      PStep s { s with running := true, budget := sl, slice := sl, deferred := false, polls := 0 }
  | suppIn (s : PS) : PStep s { s with suppress := s.suppress + 1 }
  | suppOut (s : PS) : s.suppress > 0 → PStep s { s with suppress := s.suppress - 1 }

def initActor : PS :=
  { budget := 0, isMain := false, running := false, suppress := 0, deferred := false,
    slice := 0, polls := 0, yields := 0 }

def initMain : PS :=
  { budget := MAIN_BUDGET, isMain := true, running := true, suppress := 0, deferred := false,
    slice := MAIN_BUDGET, polls := 0, yields := 0 }

inductive Reachable : PS → Prop where
  | actor : Reachable initActor
  | main : Reachable initMain
  | step {s t : PS} : Reachable s → PStep s t → Reachable t

structure Inv (s : PS) : Prop where
  mainRunning : s.isMain = true → s.running = true
  mainNoYield : s.isMain = true → s.yields = 0
  conserve : s.isMain = false → s.running = true → s.budget + s.polls = s.slice
  sliceGe1 : s.isMain = false → s.running = true → 1 ≤ s.slice
  undeferredPos : s.isMain = false → s.running = true → s.deferred = false → 1 ≤ s.budget
  deferredNonpos : s.isMain = false → s.running = true → s.deferred = true → s.budget ≤ 0

theorem init_inv : Inv initActor ∧ Inv initMain := by
  constructor <;> constructor <;> simp [initActor, initMain]

private theorem inv_main {s : PS} (hm : s.isMain = true) (hr : s.running = true) (hy : s.yields = 0) :
    Inv s := by
  constructor <;> intros <;> simp_all

private theorem inv_parked {s : PS} (hm : s.isMain = false) (hr : s.running = false) : Inv s := by
  constructor <;> intros <;> simp_all

theorem step_inv {s t : PS} (hi : Inv s) (hs : PStep s t) : Inv t := by
  cases hs with
  | fast _ hb =>
    exact { hi with conserve := fun a b => by have := hi.3 a b; simp only at this |-; omega
                    undeferredPos := fun _ _ _ => by simp only; omega
                    deferredNonpos := fun a b c => by have := hi.6 a b c; simp only; omega }
  | slowMain hr hm _ => exact inv_main hm hr (hi.2 hm)
  | slowDefer _ _ _ hb =>
    exact { hi with conserve := fun a b => by have := hi.3 a b; simp only at this |-; omega
                    undeferredPos := fun _ _ h => nomatch h
                    deferredNonpos := fun _ _ _ => by simp only; omega }
  | slowYield _ hm _ _ => exact inv_parked hm rfl
  | dispatch sl _ hm hsl => constructor <;> intros <;> simp_all
  | suppIn | suppOut _ => exact { hi with }

theorem reachable_inv {s : PS} (h : Reachable s) : Inv s := by
  induction h with
  | actor => exact init_inv.1
  | main => exact init_inv.2
  | step _ hs ih => exact step_inv ih hs

/-- Between two dispatches, an undeferred actor has taken fewer polls than its slice. -/
theorem fast_polls_lt_slice {s : PS} (h : Reachable s) (hm : s.isMain = false)
    (hr : s.running = true) (hd : s.deferred = false) : (s.polls : Int) < s.slice := by
  have h1 := (reachable_inv h).conserve hm hr
  have h2 := (reachable_inv h).undeferredPos hm hr hd
  omega

/-- An exhausted, unsuppressed green actor has exactly one enabled poll outcome: yield. -/
theorem unsuppressed_exhausted_must_yield {s t : PS} (hm : s.isMain = false)
    (hsup : s.suppress = 0) (hb : s.budget - 1 ≤ 0) (hs : PStep s t)
    (hpoll : t.polls = s.polls + 1) : t.running = false ∧ t.yields = s.yields + 1 := by
  cases hs <;> simp_all <;> omega

/-- A deferred preemption keeps the budget non-positive, so the next poll that runs with
    `TC+122904 = 0` yields. -/
theorem deferred_then_unsuppressed_yields {s : PS} (h : Reachable s) (hm : s.isMain = false)
    (hr : s.running = true) (hd : s.deferred = true) (hsup : s.suppress = 0) :
    s.budget - 1 ≤ 0 ∧
    PStep s { s with budget := s.budget - 1, deferred := false, running := false,
                     polls := s.polls + 1, yields := s.yields + 1 } := by
  have hb := (reachable_inv h).deferredNonpos hm hr hd
  exact ⟨by omega, PStep.slowYield s hr hm hsup (by omega)⟩

/-- The native main thread is never preempted: no step stops it or counts a yield. -/
theorem main_never_preempted {s t : PS} (h : Reachable s) (hm : s.isMain = true)
    (hs : PStep s t) : t.running = true ∧ t.isMain = true ∧ t.yields = 0 := by
  have hr := (reachable_inv h).mainRunning hm
  have hy := (reachable_inv h).mainNoYield hm
  cases hs <;> simp_all

/-- Deterministic poll outcome for a running thread (fast path, then `rt_acr_poll_slow`). -/
def pollStep (s : PS) : PS :=
  if s.budget - 1 > 0 then { s with budget := s.budget - 1, polls := s.polls + 1 }
  else if s.isMain = true then { s with budget := MAIN_BUDGET }
  else if s.suppress > 0 then { s with budget := s.budget - 1, deferred := true, polls := s.polls + 1 }
  else { s with budget := s.budget - 1, deferred := false, running := false,
                polls := s.polls + 1, yields := s.yields + 1 }

theorem pollStep_is_step (s : PS) (hr : s.running = true) : PStep s (pollStep s) := by
  unfold pollStep
  repeat' split
  . exact PStep.fast s hr (by assumption)
  . exact PStep.slowMain s hr (by assumption) (by omega)
  . exact PStep.slowDefer s hr (by simp_all) (by assumption) (by omega)
  . exact PStep.slowYield s hr (by simp_all) (by omega) (by omega)

/-- The main-thread slow path refills `2^50`, leaving `2^50 - 1` fast polls before the next. -/
theorem main_reload_positive (s : PS) (hm : s.isMain = true) (hb : s.budget - 1 ≤ 0) :
    pollStep s = { s with budget := MAIN_BUDGET } ∧ MAIN_BUDGET - 1 > 0 := by
  exact And.intro (by unfold pollStep; split; omega; rfl) (by decide)

def iter (f : PS → PS) : Nat → PS → PS
  | 0, s => s
  | n + 1, s => iter f n (f s)

/-- An unsuppressed actor dispatched with budget `k + 1` takes exactly `k` fast polls and
    yields on poll `k + 1` (bounded preemption latency, no starvation of its peers). -/
theorem yield_after_exactly_budget_polls (k : Nat) (s : PS) (hr : s.running = true)
    (hm : s.isMain = false) (hsup : s.suppress = 0) (hb : s.budget = (k : Int) + 1) :
    (iter pollStep k s).running = true ∧ (iter pollStep k s).budget = 1 ∧
    (iter pollStep (k + 1) s).running = false ∧
    (iter pollStep (k + 1) s).yields = s.yields + 1 := by
  induction k generalizing s with
  | zero =>
    simp only [iter]
    refine ⟨hr, by simpa using hb, ?_, ?_⟩ <;>
      simp [pollStep, hm, hsup, hb]
  | succ n ih =>
    have hfast : pollStep s = { s with budget := s.budget - 1, polls := s.polls + 1 } := by
      unfold pollStep; split; rfl; omega
    have := ih { s with budget := s.budget - 1, polls := s.polls + 1 } hr hm hsup (by simp only; omega)
    simpa only [iter, hfast] using this

/-- Dispatch always installs a positive budget equal to the ghost slice. -/
theorem dispatch_reload_positive {s t : PS} (hs : PStep s t) (hr : s.running = false)
    (ht : t.running = true) : 1 ≤ t.budget ∧ t.budget = t.slice ∧ t.polls = 0 ∧ t.deferred = false := by
  cases hs <;> simp_all

/-! Instruction-level latency: every poll-free segment of an execution is bounded by the
    verifier's per-function bound `M`, so a run of `p` polls executes at most `M * (p + 1)`
    non-poll instructions. -/

inductive Ev where
  | instr
  | poll
  deriving DecidableEq

/-- No more than `M` consecutive non-poll instructions (`c` is the current run). -/
def segOK (M : Nat) : Nat → List Ev → Prop
  | _, [] => True
  | c, .instr :: t => c + 1 ≤ M ∧ segOK M (c + 1) t
  | _, .poll :: t => segOK M 0 t

def instrs : List Ev → Nat
  | [] => 0
  | .instr :: t => instrs t + 1
  | .poll :: t => instrs t

def polls : List Ev → Nat
  | [] => 0
  | .instr :: t => polls t
  | .poll :: t => polls t + 1

theorem instrs_le_of_segOK (M : Nat) (t : List Ev) (c : Nat) (hc : c ≤ M) (h : segOK M c t) :
    c + instrs t ≤ M * (polls t + 1) := by
  induction t generalizing c with
  | nil => simp [instrs, polls]; omega
  | cons e t ih =>
    cases e <;> simp only [segOK, instrs, polls] at h |-
    . have := ih (c + 1) h.1 h.2; omega
    . have := ih 0 (Nat.zero_le _) h; simp only [Nat.mul_succ] at this |-; omega

/-- Preemption latency: an unsuppressed actor that yields after at most `slice` polls runs at
    most `M * (slice + 1)` non-poll instructions between dispatch and yield. -/
theorem preemption_latency_bound (M slice : Nat) (t : List Ev) (h : segOK M 0 t)
    (hp : polls t ≤ slice) : instrs t ≤ M * (slice + 1) := by
  have h1 := instrs_le_of_segOK M t 0 (Nat.zero_le _) h
  have h2 : M * (polls t + 1) ≤ M * (slice + 1) := Nat.mul_le_mul_left M (by omega)
  omega

end Budget

/-! ============================================================================
    3. Post-RA machine-CFG preemption verifier (`Cfg`)
    ============================================================================ -/

namespace Cfg

open Encoding

/-- Call targets: `rt_acr_poll`, `rt_acr_poll_slow`, or anything else. -/
inductive Tgt where
  | poll
  | pollSlow
  | other (n : Nat)
  deriving DecidableEq

/-- Normalized x86-64 IR (function-local labels are naturals). -/
inductive Ins where
  | lbl (l : Nat)
  | raw (bs : List Nat)
  | jcc (c : Cond) (l : Nat)
  | jmp (l : Nat)
  | call (t : Tgt)
  | lea (l : Nat)
  | ret
  | op
  deriving DecidableEq

/-- `xa-acr-cfg-addr-refs`: labels whose address is taken. -/
def addrRefs : List Ins → Nat → Bool
  | [], _ => false
  | .lea l :: rest, x => x == l || addrRefs rest x
  | _ :: rest, x => addrRefs rest x

inductive ColdSt where
  | ok (res : Nat)
  | bad
  deriving DecidableEq

/-- The prescan entry for a label definition: a fresh, non-address-taken label followed by
    `call rt_acr_poll_slow; jmp res` is `ok res`; anything else, or a duplicate, is `bad`. -/
def coldEntry (refs : Nat → Bool) (m : Nat → Option ColdSt) (l : Nat) (rest : List Ins) : ColdSt :=
  if (m l).isSome then .bad
  else match rest with
    | .call .pollSlow :: .jmp r :: _ => if refs l then .bad else .ok r
    | _ => .bad

/-- `xa-acr-cfg-scan-cold-stubs`. -/
def scanCold (refs : Nat → Bool) : List Ins → (Nat → Option ColdSt) → (Nat → Option ColdSt)
  | [], m => m
  | .lbl l :: rest, m => scanCold refs rest (upd m l (some (coldEntry refs m l rest)))
  | _ :: rest, m => scanCold refs rest m

theorem coldEntry_ok {refs : Nat → Bool} {m : Nat → Option ColdSt} {l r : Nat} {rest : List Ins}
    (h : coldEntry refs m l rest = .ok r) :
    refs l = false ∧ ∃ suf, rest = .call .pollSlow :: .jmp r :: suf := by
  unfold coldEntry at h
  repeat' split at h
  all_goals try cases h
  rename_i suf hr
  exact And.intro (by simpa using hr) (Exists.intro suf rfl)

private theorem stub_cons {refs : Nat -> Bool} {l r : Nat} {rest : List Ins} (i : Ins)
    (h : refs l = false /\ exists (pre suf : List Ins), rest = pre ++ .lbl l :: .call .pollSlow :: .jmp r :: suf) :
    refs l = false /\ exists (pre suf : List Ins), i :: rest = pre ++ .lbl l :: .call .pollSlow :: .jmp r :: suf :=
  And.intro h.1 (h.2.elim fun pre e => e.elim fun suf e => Exists.intro (i :: pre) (Exists.intro suf (by rw [e]; rfl)))

/-- A cold-map `ok res` entry is only ever produced by a real, non-address-taken
    `lbl cold; call rt_acr_poll_slow; jmp res` stub in the function body. -/
theorem cold_stub_sound (refs : Nat → Bool) (p : List Ins) (m : Nat → Option ColdSt) (l r : Nat)
    (h : scanCold refs p m l = some (.ok r)) :
    m l = some (.ok r) ∨
    (refs l = false ∧ ∃ pre suf, p = pre ++ .lbl l :: .call .pollSlow :: .jmp r :: suf) := by
  induction p generalizing m with
  | nil => exact Or.inl h
  | cons i rest ih =>
    cases i
    case lbl l' =>
      simp only [scanCold] at h
      refine (ih _ h).elim (fun h1 => ?_) (fun h1 => Or.inr (stub_cons _ h1))
      by_cases hl : l = l'
      . subst hl
        have he : coldEntry refs m l rest = .ok r := by rw [upd_same] at h1; injection h1
        have := coldEntry_ok he
        exact Or.inr (And.intro this.1 (this.2.elim fun suf hs => Exists.intro [] (Exists.intro suf (by rw [hs]; rfl))))
      . exact Or.inl (by rwa [upd_other _ _ _ _ hl] at h1)
    all_goals exact (ih _ h).imp_right (stub_cons _)

/-- With the verifier's empty initial map, every `ok res` cold-map entry is a real stub. -/
theorem cold_stub_sound_init (refs : Nat → Bool) (p : List Ins) (l r : Nat)
    (h : scanCold refs p (fun _ => none) l = some (.ok r)) :
    refs l = false ∧ ∃ pre suf, p = pre ++ .lbl l :: .call .pollSlow :: .jmp r :: suf := by
  exact (cold_stub_sound refs p _ l r h).resolve_left fun h1 => by cases h1

/-- `xa-acr-cfg-match-inline-poll`: exact decrement, `jle cold`, `resume:` label, and a
    verified cold stub returning to exactly that resume label. -/
def matchInline (r15 : Bool) (cm : Nat → Option ColdSt) : List Ins → Option (Nat × List Ins)
  | .raw bs :: .jcc c cold :: .lbl res :: rest =>
    if isDec r15 bs = true ∧ c = .le ∧ cm cold = some (.ok res) then some (res, rest) else none
  | _ => none

theorem matchInline_accepts (r15 : Bool) (cm : Nat → Option ColdSt) (cold res : Nat)
    (rest : List Ins) (hc : cm cold = some (.ok res)) :
    matchInline r15 cm (.raw (decOf r15) :: .jcc .le cold :: .lbl res :: rest) = some (res, rest) := by
  have : isDec r15 (decOf r15) = true := (isDec_iff r15 _).2 rfl
  simp [matchInline, this, hc]

theorem matchInline_sound {r15 : Bool} {cm : Nat → Option ColdSt} {p rest : List Ins} {res : Nat}
    (h : matchInline r15 cm p = some (res, rest)) :
    ∃ bs cold, p = .raw bs :: .jcc .le cold :: .lbl res :: rest ∧
      bs = decOf r15 ∧ cm cold = some (.ok res) := by
  unfold matchInline at h
  repeat' split at h
  all_goals try cases h
  rename_i bs c cold hc
  rw [hc.2.1]
  exact Exists.intro bs (Exists.intro cold (And.intro rfl (And.intro ((isDec_iff r15 bs).1 hc.1) hc.2.2)))

/-- Mutated condition (`jl`, `jg`, `jge`, `je`, `jne` instead of `jle`) is never an inline poll. -/
theorem matchInline_rejects_cc (r15 : Bool) (cm : Nat → Option ColdSt) (bs : List Nat) (c : Cond)
    (cold res : Nat) (rest : List Ins) (hc : c ≠ .le) :
    matchInline r15 cm (.raw bs :: .jcc c cold :: .lbl res :: rest) = none := by
  simp [matchInline, hc]

/-- A decrement of any slot other than `TC + 0x1e000` is never an inline poll. -/
theorem matchInline_rejects_wrong_offset (r15 : Bool) (cm : Nat → Option ColdSt) (disp imm : Nat) (c : Cond)
    (cold res : Nat) (rest : List Ins) (hd : disp < 4294967296) (hne : disp ≠ REDS_OFF) :
    matchInline r15 cm (.raw (encGs disp imm) :: .jcc c cold :: .lbl res :: rest) = none ∧
    matchInline r15 cm (.raw (encR15 disp imm) :: .jcc c cold :: .lbl res :: rest) = none := by
  obtain ⟨h1, h2⟩ := wrong_offset_never_dec r15 (imm := imm) hd hne
  constructor <;> simp [matchInline, h1, h2]

/-- A cold label whose prescan entry is missing or `bad` (missing return jump, wrong callee,
    duplicate or address-taken label) never validates a site. -/
theorem matchInline_rejects_bad_cold (r15 : Bool) (cm : Nat → Option ColdSt) (bs : List Nat) (c : Cond)
    (cold res : Nat) (rest : List Ins) (hc : cm cold = none ∨ cm cold = some .bad) :
    matchInline r15 cm (.raw bs :: .jcc c cold :: .lbl res :: rest) = none := by
  rcases hc with hc | hc <;> simp [matchInline, hc]

/-- A cold stub returning anywhere but the site's own resume label never validates it. -/
theorem matchInline_rejects_mismatched_resume (r15 : Bool) (cm : Nat → Option ColdSt) (bs : List Nat)
    (c : Cond) (cold res r' : Nat) (rest : List Ins) (hc : cm cold = some (.ok r'))
    (hne : r' ≠ res) :
    matchInline r15 cm (.raw bs :: .jcc c cold :: .lbl res :: rest) = none := by
  simp [matchInline, hc, hne]

/-- Block terminators (`xa-acr-cfg-mk-raw` term kinds). -/
inductive Term where
  | fall
  | jcc (l : Nat)
  | jmp (l : Nat)
  | ret
  | none

/-- Raw machine block: instruction count, poll flag, terminator. -/
structure RB where
  icnt : Nat
  poll : Bool
  kind : Term

structure SplitSt where
  bid : Nat
  icnt : Nat
  hasLbl : Bool
  lm : Nat → Option Nat
  acc : List RB
  err : Bool

def SplitSt.close (st : SplitSt) (icnt : Nat) (poll : Bool) (k : Term) : SplitSt :=
  { st with bid := st.bid + 1, icnt := 0, hasLbl := false, acc := ⟨icnt, poll, k⟩ :: st.acc }

/-- One non-inline instruction of `xa-acr-cfg-split`. -/
def SplitSt.step (st : SplitSt) : Ins → SplitSt
  | .lbl l =>
    if st.icnt > 0 then
      { st.close st.icnt false .fall with hasLbl := true, lm := upd st.lm l (some (st.bid + 1)) }
    else { st with hasLbl := true, lm := upd st.lm l (some st.bid) }
  | .call .poll => st.close (st.icnt + 1) true .none
  | .jcc _ l => st.close (st.icnt + 1) false (.jcc l)
  | .jmp l => st.close (st.icnt + 1) false (.jmp l)
  | .ret => st.close (st.icnt + 1) false .ret
  | _ => { st with icnt := st.icnt + 1 }

/-- A verified inline fast path closes a poll block of `icnt + 2` and opens `resume:`. -/
def SplitSt.inlinePoll (st : SplitSt) (res : Nat) : SplitSt :=
  { st.close (st.icnt + 2) true .none with hasLbl := true, lm := upd st.lm res (some (st.bid + 1)) }

def SplitSt.finish (st : SplitSt) : SplitSt :=
  if st.icnt > 0 || st.hasLbl then st.close st.icnt false .none else st

def splitF (r15 : Bool) (cm : Nat → Option ColdSt) : Nat → List Ins → SplitSt → SplitSt
  | _, [], st => st.finish
  | 0, _ :: _, st => { st with err := true }
  | f + 1, i :: rest, st =>
    match matchInline r15 cm (i :: rest) with
    | some (res, rest') => splitF r15 cm f rest' (st.inlinePoll res)
    | none => splitF r15 cm f rest (st.step i)

/-- Resolved block: poll-free successors (none for a poll block). -/
structure Blk where
  icnt : Nat
  poll : Bool
  succs : List Nat

def resolve1 (lm : Nat → Option Nat) (nb i : Nat) (rb : RB) : Option Blk :=
  let fall : List Nat := if i + 1 < nb then [i + 1] else []
  if rb.poll then some ⟨rb.icnt, true, []⟩ else
  match rb.kind with
  | .fall => some ⟨rb.icnt, false, fall⟩
  | .jcc l => (lm l).map fun t => ⟨rb.icnt, false, t :: fall⟩
  | .jmp l => (lm l).map fun t => ⟨rb.icnt, false, [t]⟩
  | .ret => some ⟨rb.icnt, false, []⟩
  | .none => some ⟨rb.icnt, false, []⟩

def resolveAll (lm : Nat → Option Nat) (nb : Nat) : Nat → List RB → Option (List Blk)
  | _, [] => some []
  | i, rb :: rest =>
    match resolve1 lm nb i rb, resolveAll lm nb (i + 1) rest with
    | some b, some bs => some (b :: bs)
    | _, _ => none

/-- Prescan, split and resolve one function (unresolved branch targets fail closed). -/
def buildGraph (r15 : Bool) (p : List Ins) : Option (List Blk) :=
  let cm := scanCold (addrRefs p) p (fun _ => none)
  let st := splitF r15 cm (p.length + 1) p ⟨0, 0, false, fun _ => none, [], false⟩
  if st.err then none
  else
    let rbs := st.acc.reverse
    resolveAll st.lm rbs.length 0 rbs

def blk (g : List Blk) (i : Nat) : Blk := g.getD i ⟨0, true, []⟩

/-- Block weight: its instructions plus one (strict progress per block). -/
def wt (b : Blk) : Nat := b.icnt + 1

def maxL : List Nat → Nat
  | [] => 0
  | x :: xs => max x (maxL xs)

/-- Longest weighted poll-free path from block `i` (`xa-acr-cfg-dfs-paths`), with fuel. -/
def hgtF (g : List Blk) : Nat → Nat → Nat
  | 0, _ => 0
  | f + 1, i =>
    let b := blk g i
    if b.poll then wt b else wt b + maxL (b.succs.map (hgtF g f))

def hgt (g : List Blk) (i : Nat) : Nat := hgtF g (g.length + 1) i

/-- Certificate check: every poll-free edge strictly decreases the height by the source weight. -/
def certB (g : List Blk) (h : Nat → Nat) : Bool :=
  (List.range g.length).all fun i =>
    decide (wt (blk g i) ≤ h i) &&
      ((blk g i).poll || (blk g i).succs.all fun s => decide (s < g.length) && decide (h s + wt (blk g i) ≤ h i))

/-- `straight-line non-poll bound` of `xa-acr-verify-post-ra-cfg-norm`. -/
def MAX_PATH : Nat := 100000

def verifyGraph (g : List Blk) : Bool :=
  decide (0 < g.length) && certB g (hgt g) &&
    (List.range g.length).all fun i => decide (hgt g i ≤ MAX_PATH)

def verifyFn (r15 : Bool) (p : List Ins) : Bool :=
  match buildGraph r15 p with
  | some g => verifyGraph g
  | none => false

/-- Certificate as a proposition. -/
def CertOK (g : List Blk) (h : Nat → Nat) : Prop :=
  ∀ i, i < g.length → wt (blk g i) ≤ h i ∧
    ((blk g i).poll = false → ∀ s, s ∈ (blk g i).succs → s < g.length ∧ h s + wt (blk g i) ≤ h i)

theorem certB_sound {g : List Blk} {h : Nat → Nat} (hc : certB g h = true) : CertOK g h := by
  intro i hi
  have := List.all_eq_true.1 hc i (List.mem_range.2 hi)
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, List.all_eq_true] at this
  exact And.intro this.1 fun hp => this.2.resolve_left (by simp [hp])

/-- A poll-free walk: every block but the last is a non-poll block with an edge to the next. -/
inductive PFWalk (g : List Blk) : Nat → List Nat → Prop where
  | single (b : Nat) : b < g.length → PFWalk g b []
  | cons (b s : Nat) (rest : List Nat) : b < g.length → (blk g b).poll = false →
      s ∈ (blk g b).succs → PFWalk g s rest → PFWalk g b (s :: rest)

def walkCost (g : List Blk) : Nat → List Nat → Nat
  | _, [] => 0
  | b, s :: rest => wt (blk g b) + walkCost g s rest

def walkInstrs (g : List Blk) : Nat → List Nat → Nat
  | b, [] => (blk g b).icnt
  | b, s :: rest => (blk g b).icnt + walkInstrs g s rest

def lastOf : Nat → List Nat → Nat
  | b, [] => b
  | _, s :: rest => lastOf s rest

theorem PFWalk.start_lt {g : List Blk} {b : Nat} {rest : List Nat} (w : PFWalk g b rest) :
    b < g.length := by
  cases w <;> assumption

theorem PFWalk.last_lt {g : List Blk} {b : Nat} {rest : List Nat} (w : PFWalk g b rest) :
    lastOf b rest < g.length := by
  induction w <;> assumption

/-- Heights bound every poll-free walk: cost so far plus the height of the last block. -/
theorem cert_walk_bound {g : List Blk} {h : Nat → Nat} (hc : CertOK g h) {b : Nat}
    {rest : List Nat} (w : PFWalk g b rest) : walkCost g b rest + h (lastOf b rest) ≤ h b := by
  induction w with
  | single _ _ => simp [walkCost, lastOf]
  | cons b s rest hb hp hs _ ih =>
    have := (hc b hb).2 hp s hs
    simp only [walkCost, lastOf]
    omega

theorem walkInstrs_le {g : List Blk} (b : Nat) (rest : List Nat) :
    walkInstrs g b rest + rest.length + 1 = walkCost g b rest + wt (blk g (lastOf b rest)) := by
  induction rest generalizing b with
  | nil => simp [walkInstrs, walkCost, lastOf, wt]
  | cons s rest ih =>
    have := ih s
    simp only [walkInstrs, walkCost, lastOf, List.length_cons, wt] at this ⊢
    omega

/-- Every poll-free walk executes at most `h b` instructions and visits at most `h b` blocks. -/
theorem cert_walk_instr_bound {g : List Blk} {h : Nat → Nat} (hc : CertOK g h) {b : Nat}
    {rest : List Nat} (w : PFWalk g b rest) :
    walkInstrs g b rest ≤ h b ∧ rest.length + 1 ≤ h b := by
  have h1 := cert_walk_bound hc w
  have h2 := (hc _ w.last_lt).1
  have h3 := walkInstrs_le (g := g) b rest
  omega

/-- A certificate rules out every poll-free cycle (skipped-poll backedge). -/
theorem cert_no_pollfree_cycle {g : List Blk} {h : Nat → Nat} (hc : CertOK g h) {b : Nat}
    {rest : List Nat} (w : PFWalk g b rest) (hne : rest ≠ []) : lastOf b rest ≠ b := by
  intro heq
  have h1 := cert_walk_bound hc w
  rw [heq] at h1
  cases rest
  . exact hne rfl
  . simp only [walkCost, wt] at h1; omega

/-- Soundness of acceptance: an accepted function has no poll-free cycle and every poll-free
    walk runs at most `MAX_PATH` instructions (bounded preemption latency, no starvation). -/
theorem verify_sound {r15 : Bool} {p : List Ins} (hv : verifyFn r15 p = true) :
    ∃ g, buildGraph r15 p = some g ∧
      ∀ b rest, PFWalk g b rest →
        walkInstrs g b rest ≤ MAX_PATH ∧ rest.length + 1 ≤ MAX_PATH ∧
        (rest ≠ [] → lastOf b rest ≠ b) := by
  unfold verifyFn at hv
  split at hv
  . rename_i g hg
    refine Exists.intro g (And.intro hg fun b rest w => ?_)
    simp only [verifyGraph, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hv
    have hc := certB_sound hv.1.2
    have := cert_walk_instr_bound hc w
    have := hv.2 b (List.mem_range.2 w.start_lt)
    exact And.intro (by omega) (And.intro (by omega) (cert_no_pollfree_cycle hc w))
  . cases hv

/-- Fail closed: a function whose graph contains a poll-free cycle is always rejected. -/
theorem cycle_rejected {r15 : Bool} {p : List Ins} {g : List Blk} (hg : buildGraph r15 p = some g) {b : Nat}
    {rest : List Nat} (w : PFWalk g b rest) (hne : rest ≠ []) (hcyc : lastOf b rest = b) :
    verifyFn r15 p = false := by
  refine Bool.eq_false_iff.2 fun hv => (verify_sound hv).elim fun g' h' => ?_
  cases hg.symm.trans h'.1
  exact (h'.2 b rest w).2.2 hne hcyc

/-! The inline rewriter (`xa-acr-inline-poll-x64-loop`). -/

def rewriteAux (dec : List Nat) (tag : Nat) : Nat → List Ins → List Ins × List Ins
  | _, [] => ([], [])
  | idx, i :: rest =>
    if i = .call .poll then
      let r := rewriteAux dec tag (idx + 1) rest
      (.raw dec :: .jcc .le (tag + 2 * idx) :: .lbl (tag + 2 * idx + 1) :: r.1,
       .lbl (tag + 2 * idx) :: .call .pollSlow :: .jmp (tag + 2 * idx + 1) :: r.2)
    else
      let r := rewriteAux dec tag idx rest
      (i :: r.1, r.2)

/-- Body with inline fast paths followed by the cold stubs; unchanged when there is no poll. -/
def rewriteX64 (dec : List Nat) (tag : Nat) (p : List Ins) : List Ins :=
  let r := rewriteAux dec tag 0 p
  if r.2 = [] then p else r.1 ++ r.2

def pollCount : List Ins → Nat
  | [] => 0
  | i :: rest => (if i = .call .poll then 1 else 0) + pollCount rest

theorem rewriteAux_spec (dec : List Nat) (tag : Nat) (p : List Ins) (idx : Nat) :
    Ins.call .poll ∉ (rewriteAux dec tag idx p).1 ∧ Ins.call .poll ∉ (rewriteAux dec tag idx p).2 ∧
    (rewriteAux dec tag idx p).2.length = 3 * pollCount p := by
  induction p generalizing idx with
  | nil => simp [rewriteAux, pollCount]
  | cons i rest ih =>
    by_cases hi : i = .call .poll
    . subst hi; simp [rewriteAux, pollCount, ih (idx + 1)]; omega
    . simp [rewriteAux, pollCount, hi, ih idx, Ne.symm hi]

theorem pollCount_pos (q : List Ins) (h : Ins.call .poll ∈ q) : 0 < pollCount q := by
  induction q with
  | nil => cases h
  | cons j q ihq =>
    simp only [pollCount]
    rcases List.mem_cons.1 h with h | h
    . subst h; simp; omega
    . have := ihq h; omega

/-- Every `call rt_acr_poll` is inlined: none remains in the rewritten function. -/
theorem rewrite_no_poll_left (dec : List Nat) (tag : Nat) (p : List Ins) :
    Ins.call .poll ∉ rewriteX64 dec tag p := by
  have hs := rewriteAux_spec dec tag p 0
  simp only [rewriteX64]
  split
  . rename_i h
    rw [h] at hs
    intro hm
    have := pollCount_pos p hm
    simp at hs; omega
  . exact fun hm => (List.mem_append.1 hm).elim hs.1 hs.2.1

/-- One cold stub (three instructions) per poll site. -/
theorem rewrite_stub_count (dec : List Nat) (tag : Nat) (p : List Ins) :
    (rewriteAux dec tag 0 p).2.length = 3 * pollCount p :=
  (rewriteAux_spec dec tag p 0).2.2

/-! Concrete functions mirroring `xa-acr-st-inline-poll-cases` (labels: entry 0, loop
    header 1, cold stubs 100/102, resumes 101/103). -/

/-- `xfn_ip_ok`: entry poll, then a polled counting loop (`loop-src` of the self-test). -/
def loopSrc : List Ins :=
  [.lbl 0, .call .poll, .lbl 1, .call .poll, .op, .op, .jcc .ne 1, .ret]

/-- A loop whose backedge skips the poll. -/
def skippedPollLoop : List Ins :=
  [.lbl 0, .call .poll, .lbl 1, .op, .op, .jcc .ne 1, .ret]

/-- A loop guarded by one hand-placed inline site with condition `c`, decrement `bs` and
    cold stub `stub`. -/
def inlineLoop (bs : List Nat) (c : Cond) (stub : List Ins) : List Ins :=
  [.lbl 0, .call .poll, .lbl 1, .raw bs, .jcc c 100, .lbl 101, .op, .op, .jcc .ne 1, .ret] ++ stub

def goodStub : List Ins := [.lbl 100, .call .pollSlow, .jmp 101]

theorem plain_poll_loop_accepted : verifyFn false loopSrc = true ∧ verifyFn true loopSrc = true := by
  decide

/-- `xa-acr-inline-poll-x64` output is accepted in its own TC-addressing mode. -/
theorem rewrite_accepted :
    verifyFn false (rewriteX64 (decOf false) 1000 loopSrc) = true ∧
    verifyFn true (rewriteX64 (decOf true) 1000 loopSrc) = true := by
  decide

/-- `inline-r15-loop-in-gs-mode` / `inline-gs-loop-in-r15-mode`: the other mode's bytes leave
    the loop poll-free and are rejected. -/
theorem cross_mode_rewrite_rejected :
    verifyFn false (rewriteX64 decR15 1000 loopSrc) = false ∧
    verifyFn true (rewriteX64 decGs 1000 loopSrc) = false := by
  decide

theorem inline_loop_accepted (r15 : Bool) :
    verifyFn r15 (inlineLoop (decOf r15) .le goodStub) = true := by
  cases r15 <;> decide

theorem skipped_poll_loop_rejected (r15 : Bool) : verifyFn r15 skippedPollLoop = false := by
  cases r15 <;> decide

/-- `inline-loop-bad-cc`: every mutated condition makes the loop poll-free and is rejected. -/
theorem mutated_cc_loop_rejected (r15 : Bool) (c : Cond) (hc : c ≠ .le) :
    verifyFn r15 (inlineLoop (decOf r15) c goodStub) = false := by
  cases c <;> first | exact absurd rfl hc | cases r15 <;> decide

/-- `inline-wrong-off`: `gs:[122888]` / `[r15 + 122888]` instead of `0x1e000`. -/
theorem wrong_offset_loop_rejected :
    verifyFn false (inlineLoop (encGs 122888 1) .le goodStub) = false ∧
    verifyFn true (inlineLoop (encR15 122888 1) .le goodStub) = false := by
  decide

/-- `inline-wrong-imm`: `sub ..., 0` never counts a reduction. -/
theorem wrong_imm_loop_rejected :
    verifyFn false (inlineLoop (encGs REDS_OFF 0) .le goodStub) = false ∧
    verifyFn true (inlineLoop (encR15 REDS_OFF 0) .le goodStub) = false := by
  decide

/-- `inline-missing-dec`: a bare `jle cold` with no decrement is an ordinary branch. -/
theorem missing_dec_rejected (r15 : Bool) :
    verifyFn r15 ([.lbl 0, .call .poll, .lbl 1, .jcc .le 100, .lbl 101, .op, .jcc .ne 1, .ret] ++ goodStub) = false := by
  cases r15 <;> decide

/-- `inline-missing-resume-jmp`: the cold stub returns instead of jumping back. -/
theorem missing_resume_jmp_rejected (r15 : Bool) :
    verifyFn r15 (inlineLoop (decOf r15) .le [.lbl 100, .call .pollSlow, .ret]) = false := by
  cases r15 <;> decide

/-- `inline-wrong-resume-target`: the cold stub jumps to some other label. -/
theorem wrong_resume_target_rejected (r15 : Bool) :
    verifyFn r15 (inlineLoop (decOf r15) .le [.lbl 100, .call .pollSlow, .jmp 102, .lbl 102, .ret]) = false := by
  cases r15 <;> decide

/-- `inline-wrong-callee`: the cold stub calls something other than `rt_acr_poll_slow`. -/
theorem wrong_callee_rejected (r15 : Bool) :
    verifyFn r15 (inlineLoop (decOf r15) .le [.lbl 100, .call (.other 7), .jmp 101]) = false := by
  cases r15 <;> decide

/-- `inline-dup-cold-lbl`: a second definition of the cold label poisons it. -/
theorem dup_cold_rejected (r15 : Bool) :
    verifyFn r15 (inlineLoop (decOf r15) .le (goodStub ++ [.lbl 100, .ret])) = false := by
  cases r15 <;> decide

/-- An address-taken cold label (enterable from outside the diamond) never validates a site. -/
theorem addr_taken_cold_rejected (r15 : Bool) :
    verifyFn r15 (.lea 100 :: inlineLoop (decOf r15) .le goodStub) = false := by
  cases r15 <;> decide

end Cfg

/-! ============================================================================
    4. Green-stack frame guard (`Guard`)
    ============================================================================ -/

namespace Guard

/-- `(and (+ x (a - 1)) (- a))` for a power-of-two page size `a`. -/
def roundUp (x a : Nat) : Nat := (x + a - 1) / a * a

/-- Noguard headroom for stock runtime routines (256 KiB). -/
def HEADROOM : Nat := 262144

/-- x86-64 `guard_bytes = 266240 + roundUp(acr_max_frame, 4096)` (4 KiB page + headroom). -/
def guardX64 (mf : Nat) : Nat := 266240 + roundUp mf 4096

/-- AArch64 `guard_bytes = 278528 + roundUp(acr_max_frame, 16384)` (16 KiB page + headroom). -/
def guardA64 (mf : Nat) : Nat := 278528 + roundUp mf 16384

def stackX64 (kb mf : Nat) : Nat := roundUp (kb * 1024) 4096 + guardX64 mf

def stackA64 (kb mf : Nat) : Nat := roundUp (kb * 1024) 16384 + guardA64 mf

theorem roundUp_ge (x a : Nat) (ha : 0 < a) : x ≤ roundUp x a := by
  unfold roundUp
  have h1 := Nat.div_add_mod (x + a - 1) a
  have h2 := Nat.mod_lt (x + a - 1) ha
  have : (x + a - 1) / a * a = a * ((x + a - 1) / a) := Nat.mul_comm _ _
  omega

theorem guard_x64_covers (mf : Nat) : 4096 + HEADROOM + mf ≤ guardX64 mf := by
  have := roundUp_ge mf 4096 (by decide)
  unfold guardX64 HEADROOM; omega

theorem guard_a64_covers (mf : Nat) : 16384 + HEADROOM + mf ≤ guardA64 mf := by
  have := roundUp_ge mf 16384 (by decide)
  unfold guardA64 HEADROOM; omega

/-- `max_frame + guard_margin <= stack_size` on both targets, for every configured stack size. -/
theorem frame_guard_fits (kb mf : Nat) :
    mf + 4096 + HEADROOM ≤ stackX64 kb mf ∧ mf + 16384 + HEADROOM ≤ stackA64 kb mf := by
  have := guard_x64_covers mf
  have := guard_a64_covers mf
  unfold stackX64 stackA64; omega

/-- A guarded entry that passed the `sp >= limit` check (`limit = base + guard_bytes`, TC+504)
    and then allocates any user frame `<= acr_max_frame` plus noguard runtime work `<= 256 KiB`
    never touches the guard page `[base, base + page)`. -/
theorem guarded_frame_stays_above_guard (base sp f extra mf page : Nat)
    (hsp : sp ≥ base + (if page = 4096 then guardX64 mf else guardA64 mf))
    (hpg : page = 4096 ∨ page = 16384) (hf : f ≤ mf) (he : extra ≤ HEADROOM) :
    base + page ≤ sp - f - extra := by
  have h1 := guard_x64_covers mf
  have h2 := guard_a64_covers mf
  rcases hpg with rfl | rfl <;> simp at hsp <;> omega

/-- The first touch in a descending probe sequence that leaves `[base + page, ∞)` lands in
    the guard page. -/
def firstBelow (lim : Nat) : List Nat → Option Nat
  | [] => none
  | t :: ts => if t < lim then some t else firstBelow lim ts

/-- Successive probes descend by at most `page`. -/
def Probes (page : Nat) : Nat → List Nat → Prop
  | _, [] => True
  | a, t :: ts => t ≤ a ∧ a ≤ t + page ∧ Probes page t ts

theorem first_touch_below_guard_is_guard (base page : Nat) (ts : List Nat) (a : Nat)
    (ha : base + page ≤ a) (hp : Probes page a ts) (t : Nat)
    (hf : firstBelow (base + page) ts = some t) : base ≤ t ∧ t < base + page := by
  induction ts generalizing a with
  | nil => cases hf
  | cons x xs ih =>
    simp only [Probes, firstBelow] at hp hf
    split at hf
    · cases hf; omega
    · exact ih x (by omega) hp.2.2 hf

end Guard

end PreemptSafe
