-- Alien Actor Binary Codec, Cross-Actor Heap Isolation, W^X JIT Sandbox Evacuation / Unmap Safety
-- & AF_UNIX FD Table Isolation -- Kernel-Checked Lean 4.36.0 Formal Proofs
--
-- Self-contained using Lean 4 Init only: zero Mathlib, zero custom axioms, zero sorry / sorryAx.
--
-- Grounded in:
--   * Part A: `src/xa_air_rt_w2_par.aln`
--       - 64-bit `[msg+16]` remote-flag bit 62 & 16 MiB TCP frame cap (`rt_tcl_loop`)
--       - Binary codec opcodes `0..8, 10` (`rt_msg_encode` / `rt_msg_decode`)
--       - Remote opcode-10 (raw shared-binary pointer) rejection (`rt_mdv_chk10`)
--       - BigInt canonicality validation (`rt_mdec_big`: sign ∈ {1, -1}, 1 ≤ nlimbs ≤ 65536, top ≠ 0)
--       - Recursion depth cap `MAX_DEC_DEPTH = 256` (`gs:[456]`)
--       - Strict cross-actor heap isolation (remote & local sends) + encode/decode roundtrip
--   * Part B: `src/xa_air_rt*.aln`
--       - 32 MiB W^X JIT span evacuation (`rt_jit_evacuate_val`, depth cap `256` in `gs:[448]`)
--       - Closure escape rejection (`rt_jev_clo`), zero dangling JIT pointers & `munmap` safety
--       - Logical value preservation across all non-closure sandbox value representations
--       - TLS `gs:[320]` trap-unwind state machine (`rt_fatal` / `rt_sb_unwind_cstr` / `rt_sb_catch`)
--       - `rt_unix_fd_tab` (4096-slot table) AF_UNIX FD isolation from host FDs & stdio `0/1/2`

namespace AlienActorSandboxProofs

/-! ============================================================================
    PART A: Binary Actor Message Codec & Cross-Actor Heap Isolation
            (`src/xa_air_rt_w2_par.aln`)
    ============================================================================ -/

/-- Exact runtime caps from `src/xa_air_rt_w2_par.aln`. -/
abbrev MAX_TCP_FRAME : Nat := 16777216  -- 16 MiB
abbrev MAX_DEC_DEPTH : Nat := 256       -- `gs:[456]` cap
abbrev MAX_BIG_LIMBS : Nat := 65536     -- BigInt limb cap

/-- Heap ownership regions in the Alien multicore actor runtime. -/
inductive Region where
  | actorHeap (id : Nat)
  | sharedImmutable
  | jitRegion
  deriving DecidableEq, Repr

/-- Tagged heap pointer carrying its ownership region and address. -/
structure HeapPtr where
  region : Region
  addr   : Nat
  deriving DecidableEq, Repr

/-- Runtime value model for Alien actor messages (`src/xa_air_rt_w2_par.aln`).
    `sharedBin p len` models zero-copy refcounted immutable binaries (`hdr | 128`,
    allocated in `Region.sharedImmutable`). -/
inductive ActorVal where
  | nil
  | fix61 (n : Int)
  | big (p : HeapPtr) (sign : Int) (limbs : List UInt32)
  | str (p : HeapPtr) (s : String)
  | sym (s : String)
  | pid (nodeId localId : Nat)
  | pair (p : HeapPtr) (a b : ActorVal)
  | vec (p : HeapPtr) (xs : List ActorVal)
  | map (p : HeapPtr) (kvs : List (ActorVal × ActorVal))
  | sharedBin (p : HeapPtr) (len : Nat)

/-- Canonical byte payload abstraction for a length-`len` immutable shared binary
    when serialized across a remote TCP boundary as opcode 3 (`rt_mev_str_copy`). -/
def mkSharedBytes (len : Nat) : String :=
  String.ofList (List.replicate len 'B')

private theorem mkSharedBytes_length (len : Nat) :
    (mkSharedBytes len).length = len := by
  simp [mkSharedBytes, String.length_ofList, List.length_replicate]

private theorem mkSharedBytes_injective {l1 l2 : Nat}
    (h : mkSharedBytes l1 = mkSharedBytes l2) : l1 = l2 := by
  have hl := congrArg String.length h; rw [mkSharedBytes_length, mkSharedBytes_length] at hl; exact hl

-- Every heap pointer anywhere in an `ActorVal` satisfies `allowed`.
mutual
  /-- Every heap pointer anywhere in an `ActorVal` satisfies `allowed`. -/
  def onlyRegions (allowed : Region → Prop) : ActorVal → Prop
    | .nil            => True
    | .fix61 _        => True
    | .big p _ _      => allowed p.region
    | .str p _        => allowed p.region
    | .sym _          => True
    | .pid _ _        => True
    | .pair p a b     => allowed p.region ∧ onlyRegions allowed a ∧ onlyRegions allowed b
    | .vec p xs       => allowed p.region ∧ onlyRegionsList allowed xs
    | .map p kvs      => allowed p.region ∧ onlyRegionsMap allowed kvs
    | .sharedBin p _  => allowed p.region

  def onlyRegionsList (allowed : Region → Prop) : List ActorVal → Prop
    | []      => True
    | x :: xs => onlyRegions allowed x ∧ onlyRegionsList allowed xs

  def onlyRegionsMap (allowed : Region → Prop) : List (ActorVal × ActorVal) → Prop
    | []            => True
    | (k, v) :: kvs => onlyRegions allowed k ∧ onlyRegions allowed v ∧ onlyRegionsMap allowed kvs
end

-- Monotonicity of `onlyRegions` under region-predicate implication.
mutual
  theorem onlyRegions_mono {P Q : Region → Prop} (hPQ : ∀ r, P r → Q r) :
      ∀ v : ActorVal, onlyRegions P v → onlyRegions Q v
    | .nil, _            => trivial
    | .fix61 _, _        => trivial
    | .big _ _ _, h      => hPQ _ h
    | .str _ _, h        => hPQ _ h
    | .sym _, _          => trivial
    | .pid _ _, _        => trivial
    | .pair _ a b, ⟨hp, ha, hb⟩ =>
        ⟨hPQ _ hp, onlyRegions_mono hPQ a ha, onlyRegions_mono hPQ b hb⟩
    | .vec _ xs, .intro hp hxs => .intro (hPQ _ hp) (onlyRegionsList_mono hPQ xs hxs)
    | .map _ kvs, .intro hp hkvs => .intro (hPQ _ hp) (onlyRegionsMap_mono hPQ kvs hkvs)
    | .sharedBin _ _, h  => hPQ _ h

  theorem onlyRegionsList_mono {P Q : Region → Prop} (hPQ : ∀ r, P r → Q r) :
      ∀ xs : List ActorVal, onlyRegionsList P xs → onlyRegionsList Q xs
    | [], _           => trivial
    | x :: xs, .intro hx hrest => .intro (onlyRegions_mono hPQ x hx) (onlyRegionsList_mono hPQ xs hrest)

  theorem onlyRegionsMap_mono {P Q : Region → Prop} (hPQ : ∀ r, P r → Q r) :
      ∀ kvs : List (ActorVal × ActorVal), onlyRegionsMap P kvs → onlyRegionsMap Q kvs
    | [], _                  => trivial
    | (k, v) :: kvs, ⟨hk, hv, hrest⟩ =>
        ⟨onlyRegions_mono hPQ k hk, onlyRegions_mono hPQ v hv, onlyRegionsMap_mono hPQ kvs hrest⟩
end

-- Well-formedness of zero-copy shared binaries (`hdr | 128` invariant in `rt_mev_sbin_new`).
mutual
  /-- Every `sharedBin p _` carries a pointer allocated in `Region.sharedImmutable`. -/
  def sharedBinsImmutable : ActorVal → Prop
    | .nil            => True
    | .fix61 _        => True
    | .big _ _ _      => True
    | .str _ _        => True
    | .sym _          => True
    | .pid _ _        => True
    | .pair _ a b     => sharedBinsImmutable a ∧ sharedBinsImmutable b
    | .vec _ xs       => sharedBinsImmutableList xs
    | .map _ kvs      => sharedBinsImmutableMap kvs
    | .sharedBin p _  => p.region = .sharedImmutable

  def sharedBinsImmutableList : List ActorVal → Prop
    | []      => True
    | x :: xs => sharedBinsImmutable x ∧ sharedBinsImmutableList xs

  def sharedBinsImmutableMap : List (ActorVal × ActorVal) → Prop
    | []            => True
    | (k, v) :: kvs => sharedBinsImmutable k ∧ sharedBinsImmutable v ∧ sharedBinsImmutableMap kvs
end

-- Observational value equivalence ignoring heap pointer addresses.
mutual
  /-- Observational value equivalence between `ActorVal`s (structural equality ignoring heap
      pointer addresses, and identifying a `sharedBin` with its equivalent copied string bytes). -/
  def ValEquiv : ActorVal → ActorVal → Prop
    | .nil, .nil                       => True
    | .fix61 n1, .fix61 n2             => n1 = n2
    | .big _ s1 l1, .big _ s2 l2       => s1 = s2 ∧ l1 = l2
    | .str _ s1, .str _ s2             => s1 = s2
    | .str _ s, .sharedBin _ len       => s = mkSharedBytes len
    | .sharedBin _ len, .str _ s       => s = mkSharedBytes len
    | .sharedBin _ l1, .sharedBin _ l2 => l1 = l2
    | .sym s1, .sym s2                 => s1 = s2
    | .pid n1 l1, .pid n2 l2           => n1 = n2 ∧ l1 = l2
    | .pair _ a1 b1, .pair _ a2 b2     => ValEquiv a1 a2 ∧ ValEquiv b1 b2
    | .vec _ xs1, .vec _ xs2           => ValListEquiv xs1 xs2
    | .map _ kvs1, .map _ kvs2         => ValMapEquiv kvs1 kvs2
    | _, _                             => False

  def ValListEquiv : List ActorVal → List ActorVal → Prop
    | [], []           => True
    | x :: xs, y :: ys => ValEquiv x y ∧ ValListEquiv xs ys
    | _, _             => False

  def ValMapEquiv : List (ActorVal × ActorVal) → List (ActorVal × ActorVal) → Prop
    | [], []                         => True
    | (k1, v1) :: r1, (k2, v2) :: r2 => ValEquiv k1 k2 ∧ ValEquiv v1 v2 ∧ ValMapEquiv r1 r2
    | _, _                           => False
end

mutual
  theorem valEquiv_refl : ∀ v : ActorVal, ValEquiv v v
    | .nil            => trivial
    | .fix61 _        => rfl
    | .big _ _ _      => ⟨rfl, rfl⟩
    | .str _ _        => rfl
    | .sym _          => rfl
    | .pid _ _        => ⟨rfl, rfl⟩
    | .pair _ a b     => ⟨valEquiv_refl a, valEquiv_refl b⟩
    | .vec _ xs       => valListEquiv_refl xs
    | .map _ kvs      => valMapEquiv_refl kvs
    | .sharedBin _ _  => rfl

  theorem valListEquiv_refl : ∀ xs : List ActorVal, ValListEquiv xs xs
    | []      => trivial
    | x :: xs => ⟨valEquiv_refl x, valListEquiv_refl xs⟩

  theorem valMapEquiv_refl : ∀ kvs : List (ActorVal × ActorVal), ValMapEquiv kvs kvs
    | []            => trivial
    | (k, v) :: kvs => ⟨valEquiv_refl k, valEquiv_refl v, valMapEquiv_refl kvs⟩
end

mutual
  theorem valEquiv_symm : ∀ v1 v2 : ActorVal, ValEquiv v1 v2 → ValEquiv v2 v1
    | v1, v2, h => by
      cases v1 <;> cases v2 <;> simp only [ValEquiv] at h ⊢
      all_goals first
        | exact False.elim h
        | trivial
        | exact h.symm
        | exact h
        | exact ⟨h.1.symm, h.2.symm⟩
        | exact ⟨valEquiv_symm _ _ h.1, valEquiv_symm _ _ h.2⟩
        | exact valListEquiv_symm _ _ h
        | exact valMapEquiv_symm _ _ h

  theorem valListEquiv_symm : ∀ xs1 xs2 : List ActorVal, ValListEquiv xs1 xs2 → ValListEquiv xs2 xs1
    | [], [], _ => trivial
    | x :: xs, y :: ys, ⟨hxy, hrest⟩ => ⟨valEquiv_symm x y hxy, valListEquiv_symm xs ys hrest⟩
    | [], _ :: _, h | _ :: _, [], h => False.elim h

  theorem valMapEquiv_symm : ∀ kvs1 kvs2 : List (ActorVal × ActorVal),
      ValMapEquiv kvs1 kvs2 → ValMapEquiv kvs2 kvs1
    | [], [], _ => trivial
    | (k1, v1) :: r1, (k2, v2) :: r2, ⟨hk, hv, hr⟩ =>
        ⟨valEquiv_symm k1 k2 hk, valEquiv_symm v1 v2 hv, valMapEquiv_symm r1 r2 hr⟩
    | [], _ :: _, h | _ :: _, [], h => False.elim h
end

mutual
  theorem valEquiv_trans : ∀ v1 v2 v3 : ActorVal,
      ValEquiv v1 v2 → ValEquiv v2 v3 → ValEquiv v1 v3
    | v1, v2, v3, h12, h23 => by
      cases v1 <;> cases v2 <;> cases v3 <;> simp only [ValEquiv] at h12 h23 ⊢
      all_goals first
        | exact False.elim h12
        | exact False.elim h23
        | trivial
        | exact h12.trans h23
        | exact h12.trans h23.symm
        | exact h23.symm.trans h12
        | exact h23 ▸ h12
        | exact h12 ▸ h23
        | exact mkSharedBytes_injective (h12.symm.trans h23)
        | exact ⟨h12.1.trans h23.1, h12.2.trans h23.2⟩
        | exact ⟨valEquiv_trans _ _ _ h12.1 h23.1, valEquiv_trans _ _ _ h12.2 h23.2⟩
        | exact valListEquiv_trans _ _ _ h12 h23
        | exact valMapEquiv_trans _ _ _ h12 h23

  theorem valListEquiv_trans : ∀ xs1 xs2 xs3 : List ActorVal,
      ValListEquiv xs1 xs2 → ValListEquiv xs2 xs3 → ValListEquiv xs1 xs3
    | [], [], [], _, _ => trivial
    | x :: xs, y :: ys, z :: zs, ⟨hxy, h1⟩, ⟨hyz, h2⟩ =>
        ⟨valEquiv_trans x y z hxy hyz, valListEquiv_trans xs ys zs h1 h2⟩
    | [], [], _ :: _, _, h23 | [], _ :: _, [], h12, _ | [], _ :: _, _ :: _, h12, _
    | _ :: _, [], [], h12, _ | _ :: _, [], _ :: _, h12, _ | _ :: _, _ :: _, [], _, h23 =>
        by first | exact False.elim h12 | exact False.elim h23

  theorem valMapEquiv_trans : ∀ m1 m2 m3 : List (ActorVal × ActorVal),
      ValMapEquiv m1 m2 → ValMapEquiv m2 m3 → ValMapEquiv m1 m3
    | [], [], [], _, _ => trivial
    | (k1, v1) :: r1, (k2, v2) :: r2, (k3, v3) :: r3, ⟨hk12, hv12, hr12⟩, ⟨hk23, hv23, hr23⟩ =>
        ⟨valEquiv_trans k1 k2 k3 hk12 hk23,
         valEquiv_trans v1 v2 v3 hv12 hv23,
         valMapEquiv_trans r1 r2 r3 hr12 hr23⟩
    | [], [], _ :: _, _, h23 | [], _ :: _, [], h12, _ | [], _ :: _, _ :: _, h12, _
    | _ :: _, [], [], h12, _ | _ :: _, [], _ :: _, h12, _ | _ :: _, _ :: _, [], _, h23 =>
        by first | exact False.elim h12 | exact False.elim h23
end

/-- Main Theorem A1: `ValEquiv` is a genuine equivalence relation (reflexive, symmetric, transitive). -/
theorem valEquiv_equivalence :
    (∀ v, ValEquiv v v) ∧
    (∀ v1 v2, ValEquiv v1 v2 → ValEquiv v2 v1) ∧
    (∀ v1 v2 v3, ValEquiv v1 v2 → ValEquiv v2 v3 → ValEquiv v1 v3) :=
  ⟨valEquiv_refl, valEquiv_symm, valEquiv_trans⟩

/-- Binary wire format matching Alien's exact opcodes in `src/xa_air_rt_w2_par.aln`:
    `0=nil, 1=fix, 2=big, 3=str, 4=sym, 5=pair, 6=vec, 7=map, 8=pid, 10=sharedBinRawPtr`.
    `wInvalid` models any reserved/unknown opcode byte (`9`, `11..255`). -/
inductive WireMsg where
  | wNil
  | wFix (n : Int)
  | wBig (sign : Int) (limbs : List UInt32)
  | wStr (s : String)
  | wSym (s : String)
  | wPair (a b : WireMsg)
  | wVec (xs : List WireMsg)
  | wMap (kvs : List (WireMsg × WireMsg))
  | wPid (nodeId localId : Nat)
  | wSharedBinRawPtr (p : HeapPtr) (len : Nat)
  | wInvalid (op : UInt8)

/-- Exact wire opcode byte for each `WireMsg` constructor (`src/xa_air_rt_w2_par.aln`). -/
@[simp] def wireOpcode : WireMsg → UInt8
  | .wNil                 => 0
  | .wFix _               => 1
  | .wBig _ _             => 2
  | .wStr _               => 3
  | .wSym _               => 4
  | .wPair _ _            => 5
  | .wVec _               => 6
  | .wMap _               => 7
  | .wPid _ _             => 8
  | .wSharedBinRawPtr _ _ => 10
  | .wInvalid op          => op

-- True iff opcode `10` (`wSharedBinRawPtr`) occurs anywhere inside a wire message.
mutual
  /-- True iff opcode `10` (`wSharedBinRawPtr`) occurs anywhere inside a wire message. -/
  def containsOpcode10 : WireMsg → Bool
    | .wNil                 => false
    | .wFix _               => false
    | .wBig _ _             => false
    | .wStr _               => false
    | .wSym _               => false
    | .wPair a b            => containsOpcode10 a || containsOpcode10 b
    | .wVec xs              => containsOpcode10List xs
    | .wMap kvs             => containsOpcode10Map kvs
    | .wPid _ _             => false
    | .wSharedBinRawPtr _ _ => true
    | .wInvalid op          => op == 10

  def containsOpcode10List : List WireMsg → Bool
    | []      => false
    | x :: xs => containsOpcode10 x || containsOpcode10List xs

  def containsOpcode10Map : List (WireMsg × WireMsg) → Bool
    | []            => false
    | (k, v) :: kvs => containsOpcode10 k || containsOpcode10 v || containsOpcode10Map kvs
end

/-- Frame header stored in `[msg+16]` (`src/xa_air_rt_w2_par.aln`):
    bit 62 is `isRemote`, bits `61..0` hold `frameLen`. -/
structure FrameHeader where
  isRemote : Bool
  frameLen : Nat
  deriving DecidableEq, Repr

abbrev REMOTE_FLAG_BIT : UInt64 := (1 : UInt64) <<< 62
abbrev FRAME_LEN_MASK  : UInt64 := REMOTE_FLAG_BIT - 1

/-- Exact 64-bit `[msg+16]` header packing. -/
@[simp] def packFrameHeader (h : FrameHeader) : UInt64 :=
  let lenWord : UInt64 := UInt64.ofNat h.frameLen
  if h.isRemote then REMOTE_FLAG_BIT ||| lenWord else lenWord

/-- Exact 64-bit `[msg+16]` header unpacking. -/
@[simp] def unpackFrameHeader (w : UInt64) : FrameHeader :=
  { isRemote := ((w >>> 62) &&& 1) != 0
    frameLen := (w &&& FRAME_LEN_MASK).toNat }

private theorem remoteFlagBit_getLsbD (i : Nat) :
    REMOTE_FLAG_BIT.toBitVec.getLsbD i = decide (i = 62) := by
  have heq : REMOTE_FLAG_BIT.toBitVec = BitVec.ofNat 64 (2 ^ 62) := by decide
  rw [heq, BitVec.getLsbD_ofNat, Nat.testBit_two_pow]; by_cases hi : i = 62; . subst hi; decide
  . simp [hi, Ne.symm hi]

private theorem frameLenMask_getLsbD (i : Nat) :
    FRAME_LEN_MASK.toBitVec.getLsbD i = decide (i < 62) := by
  have heq : FRAME_LEN_MASK.toBitVec = BitVec.ofNat 64 (2 ^ 62 - 1) := by decide
  rw [heq, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]; by_cases hi : i < 62
  · have h64 : i < 64 := by omega
    simp [hi, h64]
  . simp [hi]

private theorem one64_getLsbD (i : Nat) :
    (1 : UInt64).toBitVec.getLsbD i = decide (i = 0) := by
  have heq : (1 : UInt64).toBitVec = BitVec.ofNat 64 (2 ^ 0) := by decide
  rw [heq, BitVec.getLsbD_ofNat, Nat.testBit_two_pow]; by_cases hi : i = 0; . subst hi; decide
  . simp [hi, Ne.symm hi]

private theorem uint64_ofNat_getLsbD_ge62 (n i : Nat) (h62 : n < 2 ^ 62) (hi : 62 ≤ i) :
    (UInt64.ofNat n).toBitVec.getLsbD i = false := by
  change (BitVec.ofNat 64 n).getLsbD i = false; rw [BitVec.getLsbD_ofNat]
  have hpow : 2 ^ 62 <= 2 ^ i := Nat.pow_le_pow_right (by decide) hi
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h62 hpow), Bool.and_false]

/-- Main Theorem A2: Bit-62 remote-flag packing/unpacking in `[msg+16]` is lossless for every
    valid frame length `≤ MAX_TCP_FRAME` (16 MiB). -/
theorem frameHeader_bit62_roundtrip (h : FrameHeader) (hlen : h.frameLen ≤ MAX_TCP_FRAME) :
    unpackFrameHeader (packFrameHeader h) = h := by
  cases h with
  | mk isRem flen =>
    dsimp only [MAX_TCP_FRAME] at hlen; have h62 : flen < 2 ^ 62 := by omega
    have h64 : flen < 2 ^ 64 := by omega
    cases isRem with
    | false =>
      simp only [packFrameHeader, unpackFrameHeader, Bool.false_eq_true, reduceIte]
      have hrem : (UInt64.ofNat flen >>> 62) &&& 1 = 0 := by
        apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i _
        change (((UInt64.ofNat flen).toBitVec >>> 62) &&& (1 : UInt64).toBitVec).getLsbD i =
               (0 : UInt64).toBitVec.getLsbD i
        rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, one64_getLsbD]
        have hzero : (0 : UInt64).toBitVec.getLsbD i = false := by change (0#64).getLsbD i = false; simp
        rw [hzero]; by_cases hi0 : i = 0
        (. subst hi0; rw [uint64_ofNat_getLsbD_ge62 flen 62 h62 (Nat.le_refl 62)]; rfl); . simp [hi0]
      have hmaskEq : (UInt64.ofNat flen &&& FRAME_LEN_MASK) = UInt64.ofNat flen := by
        apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i _
        change ((UInt64.ofNat flen).toBitVec &&& FRAME_LEN_MASK.toBitVec).getLsbD i =
               (UInt64.ofNat flen).toBitVec.getLsbD i
        rw [BitVec.getLsbD_and, frameLenMask_getLsbD]; by_cases hi : i < 62; . simp [hi]
        . have hge : 62 <= i := Nat.le_of_not_lt hi; simp [hi, uint64_ofNat_getLsbD_ge62 flen i h62 hge]
      have hmask : (UInt64.ofNat flen &&& FRAME_LEN_MASK).toNat = flen := by
        rw [hmaskEq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt h64]
      simp [hrem, hmask]
    | true =>
      simp only [packFrameHeader, unpackFrameHeader, reduceIte]
      have hrem : ((REMOTE_FLAG_BIT ||| UInt64.ofNat flen) >>> 62) &&& 1 = 1 := by
        apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i _
        change ((((REMOTE_FLAG_BIT.toBitVec ||| (UInt64.ofNat flen).toBitVec) >>> 62) &&&
                 (1 : UInt64).toBitVec).getLsbD i) = (1 : UInt64).toBitVec.getLsbD i
        rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, remoteFlagBit_getLsbD, one64_getLsbD]
        by_cases hi0 : i = 0; (. subst hi0; simp); . simp [hi0]
      have hmaskEq :
          ((REMOTE_FLAG_BIT ||| UInt64.ofNat flen) &&& FRAME_LEN_MASK) = UInt64.ofNat flen := by
        apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i _
        change (((REMOTE_FLAG_BIT.toBitVec ||| (UInt64.ofNat flen).toBitVec) &&&
                 FRAME_LEN_MASK.toBitVec).getLsbD i) = (UInt64.ofNat flen).toBitVec.getLsbD i
        rw [BitVec.getLsbD_and, BitVec.getLsbD_or, remoteFlagBit_getLsbD, frameLenMask_getLsbD]; by_cases hi : i < 62
        · have hne : i ≠ 62 := by omega
          simp [hi, hne]
        . have hge : 62 <= i := Nat.le_of_not_lt hi; simp [hi, uint64_ofNat_getLsbD_ge62 flen i h62 hge]
      have hmask : ((REMOTE_FLAG_BIT ||| UInt64.ofNat flen) &&& FRAME_LEN_MASK).toNat = flen := by
        rw [hmaskEq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt h64]
      simp [hrem, hmask]

/-- Result of TCP frame ingress (`rt_tcl_loop` in `src/xa_air_rt_w2_par.aln`).
    Enforces `rawLen ≤ MAX_TCP_FRAME` BEFORE calling `rt_msg_alloc`, and marks bit 62 (`isRemote = true`).
    Modeling note: this is post-authentication ingress. Every connection first passes the
    `ALIEN_NODE_COOKIE` mutual HMAC-SHA256 challenge-response (`rt_nsec_server_hs`: nonce, constant-time MAC compare, 5 s
    `SO_RCVTIMEO`, no allocation before it succeeds), and listeners bind 127.0.0.1 unless `ALIEN_NODE_BIND`
    opts in; that gate is not modeled here and does not change the frame-level statements below. -/
@[simp] def receiveTcpFrame (rawLen : Nat) (payload : WireMsg) : Option (FrameHeader × WireMsg) :=
  if rawLen ≤ MAX_TCP_FRAME then
    some ({ isRemote := true, frameLen := rawLen }, payload)
  else
    none

/-- Main Theorem A3: Any remote TCP frame with `len > 16777216` (16 MiB) is rejected before
    message-buffer allocation. -/
theorem remote_tcp_rejects_frame_over_16MiB (rawLen : Nat) (payload : WireMsg)
    (hOver : rawLen > MAX_TCP_FRAME) :
    receiveTcpFrame rawLen payload = none := by
  have hnot : Not (rawLen <= MAX_TCP_FRAME) := by omega
  simp [receiveTcpFrame, hnot]

/-- Exact BigInt canonicality predicate enforced by `rt_mdec_big` (`src/xa_air_rt_w2_par.aln`). -/
@[simp] def isCanonicalBigProp (sign : Int) (limbs : List UInt32) : Prop :=
  (sign = 1 ∨ sign = -1) ∧
  1 ≤ limbs.length ∧
  limbs.length ≤ MAX_BIG_LIMBS ∧
  limbs.getLast? ≠ some 0

/-- Executable BigInt canonicality check matching `rt_mdec_big`. -/
def checkCanonicalBig (sign : Int) (limbs : List UInt32) : Bool :=
  (decide (sign = 1) || decide (sign = -1)) &&
  decide (1 ≤ limbs.length) &&
  decide (limbs.length ≤ MAX_BIG_LIMBS) &&
  (match limbs.getLast? with
   | some top => top != 0
   | none     => false)

private theorem checkCanonicalBig_eq_true_iff (sign : Int) (limbs : List UInt32) :
    checkCanonicalBig sign limbs = true ↔ isCanonicalBigProp sign limbs := by
  constructor
  · intro h
    simp only [checkCanonicalBig, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨hs, h1⟩, h2⟩, hlast⟩
    refine .intro hs (.intro h1 (.intro h2 ?_)); cases hgl : limbs.getLast? with
    | none => simp [hgl] at hlast
    | some top => simp only [hgl, bne_iff_ne] at hlast; intro heq; exact hlast (Option.some.inj heq)
  · rintro ⟨hs, h1, h2, hne⟩
    simp only [checkCanonicalBig, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    refine .intro (.intro (.intro hs h1) h2) ?_; cases hgl : limbs.getLast? with
    | none => have hemp : limbs = [] := List.getLast?_eq_none_iff.mp hgl; subst hemp; simp at h1
    | some top => simp only [bne_iff_ne]; intro h0; subst h0; exact hne hgl

-- Every `ActorVal.big` appearing anywhere inside an `ActorVal` satisfies `isCanonicalBigProp`.
mutual
  /-- Every `ActorVal.big` appearing anywhere inside an `ActorVal` satisfies `isCanonicalBigProp`. -/
  def allBigCanonical : ActorVal → Prop
    | .nil            => True
    | .fix61 _        => True
    | .big _ s limbs  => isCanonicalBigProp s limbs
    | .str _ _        => True
    | .sym _          => True
    | .pid _ _        => True
    | .pair _ a b     => allBigCanonical a ∧ allBigCanonical b
    | .vec _ xs       => allBigCanonicalList xs
    | .map _ kvs      => allBigCanonicalMap kvs
    | .sharedBin _ _  => True

  def allBigCanonicalList : List ActorVal → Prop
    | []      => True
    | x :: xs => allBigCanonical x ∧ allBigCanonicalList xs

  def allBigCanonicalMap : List (ActorVal × ActorVal) → Prop
    | []            => True
    | (k, v) :: kvs => allBigCanonical k ∧ allBigCanonical v ∧ allBigCanonicalMap kvs
end

-- Container nesting depth of an `ActorVal` (matching `gs:[456]` increments on `pair`/`vec`/`map`).
mutual
  /-- Container nesting depth of an `ActorVal` (matching `gs:[456]` increments on `pair`/`vec`/`map`). -/
  def valDepth : ActorVal → Nat
    | .nil            => 0
    | .fix61 _        => 0
    | .big _ _ _      => 0
    | .str _ _        => 0
    | .sym _          => 0
    | .pid _ _        => 0
    | .sharedBin _ _  => 0
    | .pair _ a b     => 1 + max (valDepth a) (valDepth b)
    | .vec _ xs       => 1 + valDepthList xs
    | .map _ kvs      => 1 + valDepthMap kvs

  def valDepthList : List ActorVal → Nat
    | []      => 0
    | x :: xs => max (valDepth x) (valDepthList xs)

  def valDepthMap : List (ActorVal × ActorVal) → Nat
    | []            => 0
    | (k, v) :: kvs => max (max (valDepth k) (valDepth v)) (valDepthMap kvs)
end

-- Binary serializer `rt_msg_encode` (`src/xa_air_rt_w2_par.aln`).
mutual
  /-- Binary serializer `rt_msg_encode` (`src/xa_air_rt_w2_par.aln`).
      When `isRemote = true`, `sharedBin` is serialized by copying string bytes as opcode `3`
      (`wStr`), NEVER emitting opcode `10` (`wSharedBinRawPtr`).
      When `isRemote = false`, `sharedBin` emits zero-copy opcode `10`. -/
  def encodeActorVal (isRemote : Bool) : ActorVal → WireMsg
    | .nil             => .wNil
    | .fix61 n         => .wFix n
    | .big _ s limbs   => .wBig s limbs
    | .str _ s         => .wStr s
    | .sym s           => .wSym s
    | .pid nid lid     => .wPid nid lid
    | .pair _ a b      => .wPair (encodeActorVal isRemote a) (encodeActorVal isRemote b)
    | .vec _ xs        => .wVec (encodeActorValList isRemote xs)
    | .map _ kvs       => .wMap (encodeActorValMap isRemote kvs)
    | .sharedBin p len =>
        if isRemote then .wStr (mkSharedBytes len) else .wSharedBinRawPtr p len

  def encodeActorValList (isRemote : Bool) : List ActorVal → List WireMsg
    | []      => []
    | x :: xs => encodeActorVal isRemote x :: encodeActorValList isRemote xs

  def encodeActorValMap (isRemote : Bool) : List (ActorVal × ActorVal) → List (WireMsg × WireMsg)
    | []            => []
    | (k, v) :: kvs =>
        (encodeActorVal isRemote k, encodeActorVal isRemote v) :: encodeActorValMap isRemote kvs
end

/-- Fresh actor-local heap pointer allocated during `decodeWire` in `targetActor`'s heap. -/
@[simp] def actorAllocPtr (targetActor : Nat) (tagAddr : Nat) : HeapPtr :=
  { region := .actorHeap targetActor, addr := tagAddr }

-- Binary deserializer `rt_msg_decode` (`src/xa_air_rt_w2_par.aln`).
mutual
  /-- Binary deserializer `rt_msg_decode` (`src/xa_air_rt_w2_par.aln`):
      * enforces `depth ≤ MAX_DEC_DEPTH` (and `depth + 1 ≤ MAX_DEC_DEPTH` on container entry),
      * rejects opcode `10` (`wSharedBinRawPtr`) unconditionally whenever `isRemote = true`,
      * enforces canonical BigInt encoding (`checkCanonicalBig`),
      * allocates every freshly decoded heap object strictly inside `Region.actorHeap targetActor`. -/
  def decodeWire (isRemote : Bool) (targetActor : Nat) (depth : Nat) (w : WireMsg) : Option ActorVal :=
    if depth > MAX_DEC_DEPTH then none
    else match w with
      | .wNil          => some .nil
      | .wFix n        => some (.fix61 n)
      | .wBig s limbs  =>
          if checkCanonicalBig s limbs then
            some (.big (actorAllocPtr targetActor depth) s limbs)
          else none
      | .wStr s        => some (.str (actorAllocPtr targetActor depth) s)
      | .wSym s        => some (.sym s)
      | .wPid nid lid  => some (.pid nid lid)
      | .wPair a b     =>
          if depth + 1 > MAX_DEC_DEPTH then none
          else match decodeWire isRemote targetActor (depth + 1) a with
            | none    => none
            | some va =>
              match decodeWire isRemote targetActor (depth + 1) b with
              | none    => none
              | some vb => some (.pair (actorAllocPtr targetActor depth) va vb)
      | .wVec xs       =>
          if depth + 1 > MAX_DEC_DEPTH then none
          else match decodeWireList isRemote targetActor (depth + 1) xs with
            | none     => none
            | some vxs => some (.vec (actorAllocPtr targetActor depth) vxs)
      | .wMap kvs      =>
          if depth + 1 > MAX_DEC_DEPTH then none
          else match decodeWireMap isRemote targetActor (depth + 1) kvs with
            | none      => none
            | some vkvs => some (.map (actorAllocPtr targetActor depth) vkvs)
      | .wSharedBinRawPtr p len =>
          if isRemote then none
          else some (.sharedBin p len)
      | .wInvalid _    => none

  def decodeWireList (isRemote : Bool) (targetActor : Nat) (depth : Nat) :
      List WireMsg → Option (List ActorVal)
    | []      => some []
    | x :: xs =>
      match decodeWire isRemote targetActor depth x with
      | none    => none
      | some vx =>
        match decodeWireList isRemote targetActor depth xs with
        | none     => none
        | some vxs => some (vx :: vxs)

  def decodeWireMap (isRemote : Bool) (targetActor : Nat) (depth : Nat) :
      List (WireMsg × WireMsg) → Option (List (ActorVal × ActorVal))
    | []            => some []
    | (k, v) :: kvs =>
      match decodeWire isRemote targetActor depth k with
      | none    => none
      | some vk =>
        match decodeWire isRemote targetActor depth v with
        | none    => none
        | some vv =>
          match decodeWireMap isRemote targetActor depth kvs with
          | none      => none
          | some vkvs => some ((vk, vv) :: vkvs)
end

/-- Main Theorem A4: Any decode attempt exceeding `MAX_DEC_DEPTH` (256) returns `none`. -/
theorem decode_rejects_depth_over_256 (isRemote : Bool) (targetActor depth : Nat) (w : WireMsg)
    (hDeep : depth > MAX_DEC_DEPTH) :
    decodeWire isRemote targetActor depth w = none := by unfold decodeWire; simp [hDeep]

-- Main Theorem A5: Remote opcode-10 rejection anywhere in the wire message.
mutual
  /-- Main Theorem A5: For `isRemote = true`, if opcode `10` (`wSharedBinRawPtr`) appears ANYWHERE
      in the wire message (top-level or nested inside pairs/vecs/maps), `decodeWire` returns `none`
      (zero remote raw-pointer forgery!). -/
  theorem remote_decode_forbids_opcode10 (targetActor depth : Nat) :
      ∀ w : WireMsg, containsOpcode10 w = true → decodeWire true targetActor depth w = none
    | .wNil, h                 => by simp [containsOpcode10] at h
    | .wFix _, h               => by simp [containsOpcode10] at h
    | .wBig _ _, h             => by simp [containsOpcode10] at h
    | .wStr _, h               => by simp [containsOpcode10] at h
    | .wSym _, h               => by simp [containsOpcode10] at h
    | .wPid _ _, h             => by simp [containsOpcode10] at h
    | .wSharedBinRawPtr _ _, _ => by unfold decodeWire; split <;> rfl
    | .wInvalid _, _           => by unfold decodeWire; split <;> rfl
    | .wPair a b, h            => by
        simp only [containsOpcode10, Bool.or_eq_true] at h
        unfold decodeWire
        by_cases hd : depth > MAX_DEC_DEPTH
        · simp [hd]
        · by_cases hd1 : depth + 1 > MAX_DEC_DEPTH
          · simp [hd, hd1]
          · simp only [hd, hd1, ↓reduceIte]
            rcases h with ha | hb
            · rw [remote_decode_forbids_opcode10 targetActor (depth + 1) a ha]
            · cases hda : decodeWire true targetActor (depth + 1) a with
              | none => rfl
              | some _ => rw [remote_decode_forbids_opcode10 targetActor (depth + 1) b hb]
    | .wVec xs, h              => by
        simp only [containsOpcode10] at h
        unfold decodeWire
        by_cases hd : depth > MAX_DEC_DEPTH
        · simp [hd]
        · by_cases hd1 : depth + 1 > MAX_DEC_DEPTH
          · simp [hd, hd1]
          · simp only [hd, hd1, ↓reduceIte]
            rw [remote_decode_forbids_opcode10_list targetActor (depth + 1) xs h]
    | .wMap kvs, h             => by
        simp only [containsOpcode10] at h
        unfold decodeWire
        by_cases hd : depth > MAX_DEC_DEPTH
        · simp [hd]
        · by_cases hd1 : depth + 1 > MAX_DEC_DEPTH
          · simp [hd, hd1]
          · simp only [hd, hd1, ↓reduceIte]
            rw [remote_decode_forbids_opcode10_map targetActor (depth + 1) kvs h]

  theorem remote_decode_forbids_opcode10_list (targetActor depth : Nat) :
      ∀ xs : List WireMsg, containsOpcode10List xs = true →
        decodeWireList true targetActor depth xs = none
    | [], h => by simp [containsOpcode10List] at h
    | x :: xs, h => by
        simp only [containsOpcode10List, Bool.or_eq_true] at h
        unfold decodeWireList
        rcases h with hx | hxs
        · rw [remote_decode_forbids_opcode10 targetActor depth x hx]
        · cases decodeWire true targetActor depth x with
          | none => rfl
          | some _ => rw [remote_decode_forbids_opcode10_list targetActor depth xs hxs]

  theorem remote_decode_forbids_opcode10_map (targetActor depth : Nat) :
      ∀ kvs : List (WireMsg × WireMsg), containsOpcode10Map kvs = true →
        decodeWireMap true targetActor depth kvs = none
    | [], h => by simp [containsOpcode10Map] at h
    | (k, v) :: kvs, h => by
        simp only [containsOpcode10Map, Bool.or_eq_true] at h
        unfold decodeWireMap
        rcases h with (hk | hv) | hkvs
        · rw [remote_decode_forbids_opcode10 targetActor depth k hk]
        · cases decodeWire true targetActor depth k with
          | none => rfl
          | some _ => rw [remote_decode_forbids_opcode10 targetActor depth v hv]
        · cases decodeWire true targetActor depth k with
          | none => rfl
          | some _ =>
            cases decodeWire true targetActor depth v with
            | none => rfl
            | some _ => rw [remote_decode_forbids_opcode10_map targetActor depth kvs hkvs]
end

-- Helper: every `ActorVal.big` produced anywhere by `decodeWire` is canonical.
mutual
  theorem decodeWire_allBigCanonical (isRemote : Bool) (targetActor depth : Nat) :
      ∀ (w : WireMsg) (v : ActorVal),
        decodeWire isRemote targetActor depth w = some v → allBigCanonical v
    | w, v, h => by
      unfold decodeWire at h
      by_cases hd : depth > MAX_DEC_DEPTH
      · simp [hd] at h
      · simp only [hd, ↓reduceIte] at h
        cases w with
        | wNil => cases h; trivial
        | wFix _ => cases h; trivial
        | wBig s limbs =>
          by_cases hcb : checkCanonicalBig s limbs = true
          · simp only [hcb, ↓reduceIte, Option.some.injEq] at h
            subst h
            exact (checkCanonicalBig_eq_true_iff s limbs).mp hcb
          · simp [hcb] at h
        | wStr _ => cases h; trivial
        | wSym _ => cases h; trivial
        | wPid _ _ => cases h; trivial
        | wSharedBinRawPtr _ _ =>
          by_cases hr : isRemote = true <;> simp [hr] at h
          subst h; trivial
        | wInvalid _ => cases h
        | wPair a b =>
          by_cases hd1 : depth + 1 > MAX_DEC_DEPTH
          · simp [hd1] at h
          · simp only [hd1, ↓reduceIte] at h
            cases hda : decodeWire isRemote targetActor (depth + 1) a with
            | none => simp [hda] at h
            | some va =>
              simp only [hda] at h
              cases hdb : decodeWire isRemote targetActor (depth + 1) b with
              | none => simp [hdb] at h
              | some vb =>
                simp only [hdb, Option.some.injEq] at h
                subst h
                exact ⟨decodeWire_allBigCanonical isRemote targetActor (depth + 1) a va hda,
                       decodeWire_allBigCanonical isRemote targetActor (depth + 1) b vb hdb⟩
        | wVec xs =>
          by_cases hd1 : depth + 1 > MAX_DEC_DEPTH
          · simp [hd1] at h
          · simp only [hd1, ↓reduceIte] at h
            cases hdx : decodeWireList isRemote targetActor (depth + 1) xs with
            | none => simp [hdx] at h
            | some vxs =>
              simp only [hdx, Option.some.injEq] at h
              subst h
              exact decodeWireList_allBigCanonical isRemote targetActor (depth + 1) xs vxs hdx
        | wMap kvs =>
          by_cases hd1 : depth + 1 > MAX_DEC_DEPTH
          · simp [hd1] at h
          · simp only [hd1, ↓reduceIte] at h
            cases hdm : decodeWireMap isRemote targetActor (depth + 1) kvs with
            | none => simp [hdm] at h
            | some vkvs =>
              simp only [hdm, Option.some.injEq] at h
              subst h
              exact decodeWireMap_allBigCanonical isRemote targetActor (depth + 1) kvs vkvs hdm

  theorem decodeWireList_allBigCanonical (isRemote : Bool) (targetActor depth : Nat) :
      ∀ (xs : List WireMsg) (vxs : List ActorVal),
        decodeWireList isRemote targetActor depth xs = some vxs → allBigCanonicalList vxs
    | [], vxs, h => by unfold decodeWireList at h; cases h; trivial
    | x :: xs, vxs, h => by
      unfold decodeWireList at h
      cases hdx : decodeWire isRemote targetActor depth x with
      | none => simp [hdx] at h
      | some vx =>
        simp only [hdx] at h
        cases hdr : decodeWireList isRemote targetActor depth xs with
        | none => simp [hdr] at h
        | some vr =>
          simp only [hdr, Option.some.injEq] at h
          subst h
          exact ⟨decodeWire_allBigCanonical isRemote targetActor depth x vx hdx,
                 decodeWireList_allBigCanonical isRemote targetActor depth xs vr hdr⟩

  theorem decodeWireMap_allBigCanonical (isRemote : Bool) (targetActor depth : Nat) :
      ∀ (kvs : List (WireMsg × WireMsg)) (vkvs : List (ActorVal × ActorVal)),
        decodeWireMap isRemote targetActor depth kvs = some vkvs → allBigCanonicalMap vkvs
    | [], vkvs, h => by unfold decodeWireMap at h; cases h; trivial
    | (k, v) :: kvs, vkvs, h => by
      unfold decodeWireMap at h
      cases hdk : decodeWire isRemote targetActor depth k with
      | none => simp [hdk] at h
      | some vk =>
        simp only [hdk] at h
        cases hdv : decodeWire isRemote targetActor depth v with
        | none => simp [hdv] at h
        | some vv =>
          simp only [hdv] at h
          cases hdr : decodeWireMap isRemote targetActor depth kvs with
          | none => simp [hdr] at h
          | some vr =>
            simp only [hdr, Option.some.injEq] at h
            subst h
            exact ⟨decodeWire_allBigCanonical isRemote targetActor depth k vk hdk,
                   decodeWire_allBigCanonical isRemote targetActor depth v vv hdv,
                   decodeWireMap_allBigCanonical isRemote targetActor depth kvs vr hdr⟩
end

/-- Main Theorem A6: Every `ActorVal.big` produced by `decodeWire` (both top-level and deeply
    nested) satisfies `(sign = 1 ∨ sign = -1) ∧ 1 ≤ limbs.length ∧ limbs.length ≤ 65536 ∧
    limbs.getLast? ≠ some 0`. -/
theorem decoded_bigint_canonical (isRemote : Bool) (targetActor depth : Nat)
    (w : WireMsg) (p : HeapPtr) (sign : Int) (limbs : List UInt32)
    (h : decodeWire isRemote targetActor depth w = some (.big p sign limbs)) :
    (sign = 1 ∨ sign = -1) ∧
    1 ≤ limbs.length ∧
    limbs.length ≤ MAX_BIG_LIMBS ∧
    limbs.getLast? ≠ some 0 :=
  decodeWire_allBigCanonical isRemote targetActor depth w (.big p sign limbs) h

-- Main Theorem A7: Remote decoding allocates strictly inside `Region.actorHeap targetActor`.
mutual
  /-- Main Theorem A7: For `isRemote = true`, every heap pointer anywhere in a decoded value
      belongs strictly to `Region.actorHeap targetActor` (ZERO pointers to any other actor heap,
      shared binary, or JIT region!). -/
  theorem decode_remote_strict_actor_isolation (targetActor depth : Nat) :
      ∀ (w : WireMsg) (v : ActorVal),
        decodeWire true targetActor depth w = some v →
        onlyRegions (fun r => r = Region.actorHeap targetActor) v
    | w, v, h => by
      unfold decodeWire at h
      by_cases hd : depth > MAX_DEC_DEPTH
      · simp [hd] at h
      · simp only [hd, ↓reduceIte] at h
        cases w with
        | wNil => cases h; trivial
        | wFix _ => cases h; trivial
        | wBig s limbs =>
          by_cases hcb : checkCanonicalBig s limbs = true
          · simp only [hcb, ↓reduceIte, Option.some.injEq] at h
            subst h; rfl
          · simp [hcb] at h
        | wStr _ => cases h; rfl
        | wSym _ => cases h; trivial
        | wPid _ _ => cases h; trivial
        | wSharedBinRawPtr _ _ => simp at h
        | wInvalid _ => cases h
        | wPair a b =>
          by_cases hd1 : depth + 1 > MAX_DEC_DEPTH
          · simp [hd1] at h
          · simp only [hd1, ↓reduceIte] at h
            cases hda : decodeWire true targetActor (depth + 1) a with
            | none => simp [hda] at h
            | some va =>
              simp only [hda] at h
              cases hdb : decodeWire true targetActor (depth + 1) b with
              | none => simp [hdb] at h
              | some vb =>
                simp only [hdb, Option.some.injEq] at h
                subst h
                exact ⟨rfl,
                       decode_remote_strict_actor_isolation targetActor (depth + 1) a va hda,
                       decode_remote_strict_actor_isolation targetActor (depth + 1) b vb hdb⟩
        | wVec xs =>
          by_cases hd1 : depth + 1 > MAX_DEC_DEPTH
          · simp [hd1] at h
          · simp only [hd1, ↓reduceIte] at h
            cases hdx : decodeWireList true targetActor (depth + 1) xs with
            | none => simp [hdx] at h
            | some vxs =>
              simp only [hdx, Option.some.injEq] at h
              subst h
              exact ⟨rfl, decode_remote_strict_actor_isolation_list targetActor (depth + 1) xs vxs hdx⟩
        | wMap kvs =>
          by_cases hd1 : depth + 1 > MAX_DEC_DEPTH
          · simp [hd1] at h
          · simp only [hd1, ↓reduceIte] at h
            cases hdm : decodeWireMap true targetActor (depth + 1) kvs with
            | none => simp [hdm] at h
            | some vkvs =>
              simp only [hdm, Option.some.injEq] at h
              subst h
              exact ⟨rfl, decode_remote_strict_actor_isolation_map targetActor (depth + 1) kvs vkvs hdm⟩

  theorem decode_remote_strict_actor_isolation_list (targetActor depth : Nat) :
      ∀ (xs : List WireMsg) (vxs : List ActorVal),
        decodeWireList true targetActor depth xs = some vxs →
        onlyRegionsList (fun r => r = Region.actorHeap targetActor) vxs
    | [], vxs, h => by unfold decodeWireList at h; cases h; trivial
    | x :: xs, vxs, h => by
      unfold decodeWireList at h
      cases hdx : decodeWire true targetActor depth x with
      | none => simp [hdx] at h
      | some vx =>
        simp only [hdx] at h
        cases hdr : decodeWireList true targetActor depth xs with
        | none => simp [hdr] at h
        | some vr =>
          simp only [hdr, Option.some.injEq] at h
          subst h
          exact ⟨decode_remote_strict_actor_isolation targetActor depth x vx hdx,
                 decode_remote_strict_actor_isolation_list targetActor depth xs vr hdr⟩

  theorem decode_remote_strict_actor_isolation_map (targetActor depth : Nat) :
      ∀ (kvs : List (WireMsg × WireMsg)) (vkvs : List (ActorVal × ActorVal)),
        decodeWireMap true targetActor depth kvs = some vkvs →
        onlyRegionsMap (fun r => r = Region.actorHeap targetActor) vkvs
    | [], vkvs, h => by unfold decodeWireMap at h; cases h; trivial
    | (k, v) :: kvs, vkvs, h => by
      unfold decodeWireMap at h
      cases hdk : decodeWire true targetActor depth k with
      | none => simp [hdk] at h
      | some vk =>
        simp only [hdk] at h
        cases hdv : decodeWire true targetActor depth v with
        | none => simp [hdv] at h
        | some vv =>
          simp only [hdv] at h
          cases hdr : decodeWireMap true targetActor depth kvs with
          | none => simp [hdr] at h
          | some vr =>
            simp only [hdr, Option.some.injEq] at h
            subst h
            exact ⟨decode_remote_strict_actor_isolation targetActor depth k vk hdk,
                   decode_remote_strict_actor_isolation targetActor depth v vv hdv,
                   decode_remote_strict_actor_isolation_map targetActor depth kvs vr hdr⟩
end

-- Wire-level invariant: every opcode-10 pointer in a locally encoded wire message is sharedImmutable.
mutual
  def wireSharedBinsImmutable : WireMsg → Prop
    | .wNil                 => True
    | .wFix _               => True
    | .wBig _ _             => True
    | .wStr _               => True
    | .wSym _               => True
    | .wPid _ _             => True
    | .wPair a b            => wireSharedBinsImmutable a ∧ wireSharedBinsImmutable b
    | .wVec xs              => wireSharedBinsImmutableList xs
    | .wMap kvs             => wireSharedBinsImmutableMap kvs
    | .wSharedBinRawPtr p _ => p.region = .sharedImmutable
    | .wInvalid _           => True

  def wireSharedBinsImmutableList : List WireMsg → Prop
    | []      => True
    | x :: xs => wireSharedBinsImmutable x ∧ wireSharedBinsImmutableList xs

  def wireSharedBinsImmutableMap : List (WireMsg × WireMsg) → Prop
    | []            => True
    | (k, v) :: kvs => wireSharedBinsImmutable k ∧ wireSharedBinsImmutable v ∧ wireSharedBinsImmutableMap kvs
end

mutual
  private theorem encode_preserves_sharedBinsImmutable (isRemote : Bool) :
      ∀ v : ActorVal, sharedBinsImmutable v → wireSharedBinsImmutable (encodeActorVal isRemote v)
    | .nil, _            => trivial
    | .fix61 _, _        => trivial
    | .big _ _ _, _      => trivial
    | .str _ _, _        => trivial
    | .sym _, _          => trivial
    | .pid _ _, _        => trivial
    | .pair _ a b, ⟨ha, hb⟩ =>
        ⟨encode_preserves_sharedBinsImmutable isRemote a ha,
         encode_preserves_sharedBinsImmutable isRemote b hb⟩
    | .vec _ xs, hxs => encode_preserves_sharedBinsImmutable_list isRemote xs hxs
    | .map _ kvs, hkvs => encode_preserves_sharedBinsImmutable_map isRemote kvs hkvs
    | .sharedBin _ _, hp => by
        unfold encodeActorVal
        cases isRemote with
        | true  => trivial
        | false => exact hp

  private theorem encode_preserves_sharedBinsImmutable_list (isRemote : Bool) :
      ∀ xs : List ActorVal, sharedBinsImmutableList xs →
        wireSharedBinsImmutableList (encodeActorValList isRemote xs)
    | [], _ => trivial
    | x :: xs, ⟨hx, hr⟩ =>
        ⟨encode_preserves_sharedBinsImmutable isRemote x hx,
         encode_preserves_sharedBinsImmutable_list isRemote xs hr⟩

  private theorem encode_preserves_sharedBinsImmutable_map (isRemote : Bool) :
      ∀ kvs : List (ActorVal × ActorVal), sharedBinsImmutableMap kvs →
        wireSharedBinsImmutableMap (encodeActorValMap isRemote kvs)
    | [], _ => trivial
    | (k, v) :: kvs, ⟨hk, hv, hr⟩ =>
        ⟨encode_preserves_sharedBinsImmutable isRemote k hk,
         encode_preserves_sharedBinsImmutable isRemote v hv,
         encode_preserves_sharedBinsImmutable_map isRemote kvs hr⟩
end

mutual
  private theorem decode_local_regions (targetActor depth : Nat) :
      ∀ (w : WireMsg) (v : ActorVal),
        wireSharedBinsImmutable w →
        decodeWire false targetActor depth w = some v →
        onlyRegions (fun r => r = Region.actorHeap targetActor ∨ r = Region.sharedImmutable) v
    | w, v, hsb, h => by
      unfold decodeWire at h
      by_cases hd : depth > MAX_DEC_DEPTH
      · simp [hd] at h
      · simp only [hd, ↓reduceIte] at h
        cases w with
        | wNil => cases h; trivial
        | wFix _ => cases h; trivial
        | wBig s limbs =>
          by_cases hcb : checkCanonicalBig s limbs = true
          · simp only [hcb, ↓reduceIte, Option.some.injEq] at h
            subst h; exact Or.inl rfl
          · simp [hcb] at h
        | wStr _ => cases h; exact Or.inl rfl
        | wSym _ => cases h; trivial
        | wPid _ _ => cases h; trivial
        | wSharedBinRawPtr p len =>
          simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
          subst h
          exact Or.inr hsb
        | wInvalid _ => cases h
        | wPair a b =>
          by_cases hd1 : depth + 1 > MAX_DEC_DEPTH
          · simp [hd1] at h
          · simp only [hd1, ↓reduceIte] at h
            cases hda : decodeWire false targetActor (depth + 1) a with
            | none => simp [hda] at h
            | some va =>
              simp only [hda] at h
              cases hdb : decodeWire false targetActor (depth + 1) b with
              | none => simp [hdb] at h
              | some vb =>
                simp only [hdb, Option.some.injEq] at h
                subst h
                exact ⟨Or.inl rfl,
                       decode_local_regions targetActor (depth + 1) a va hsb.1 hda,
                       decode_local_regions targetActor (depth + 1) b vb hsb.2 hdb⟩
        | wVec xs =>
          by_cases hd1 : depth + 1 > MAX_DEC_DEPTH
          · simp [hd1] at h
          · simp only [hd1, ↓reduceIte] at h
            cases hdx : decodeWireList false targetActor (depth + 1) xs with
            | none => simp [hdx] at h
            | some vxs =>
              simp only [hdx, Option.some.injEq] at h
              subst h
              exact ⟨Or.inl rfl, decode_local_regions_list targetActor (depth + 1) xs vxs hsb hdx⟩
        | wMap kvs =>
          by_cases hd1 : depth + 1 > MAX_DEC_DEPTH
          · simp [hd1] at h
          · simp only [hd1, ↓reduceIte] at h
            cases hdm : decodeWireMap false targetActor (depth + 1) kvs with
            | none => simp [hdm] at h
            | some vkvs =>
              simp only [hdm, Option.some.injEq] at h
              subst h
              exact ⟨Or.inl rfl, decode_local_regions_map targetActor (depth + 1) kvs vkvs hsb hdm⟩

  private theorem decode_local_regions_list (targetActor depth : Nat) :
      ∀ (xs : List WireMsg) (vxs : List ActorVal),
        wireSharedBinsImmutableList xs →
        decodeWireList false targetActor depth xs = some vxs →
        onlyRegionsList (fun r => r = Region.actorHeap targetActor ∨ r = Region.sharedImmutable) vxs
    | [], vxs, _, h => by unfold decodeWireList at h; cases h; trivial
    | x :: xs, vxs, ⟨hx, hr⟩, h => by
      unfold decodeWireList at h
      cases hdx : decodeWire false targetActor depth x with
      | none => simp [hdx] at h
      | some vx =>
        simp only [hdx] at h
        cases hdr : decodeWireList false targetActor depth xs with
        | none => simp [hdr] at h
        | some vr =>
          simp only [hdr, Option.some.injEq] at h
          subst h
          exact ⟨decode_local_regions targetActor depth x vx hx hdx,
                 decode_local_regions_list targetActor depth xs vr hr hdr⟩

  private theorem decode_local_regions_map (targetActor depth : Nat) :
      ∀ (kvs : List (WireMsg × WireMsg)) (vkvs : List (ActorVal × ActorVal)),
        wireSharedBinsImmutableMap kvs →
        decodeWireMap false targetActor depth kvs = some vkvs →
        onlyRegionsMap (fun r => r = Region.actorHeap targetActor ∨ r = Region.sharedImmutable) vkvs
    | [], vkvs, _, h => by unfold decodeWireMap at h; cases h; trivial
    | (k, v) :: kvs, vkvs, ⟨hk, hv, hr⟩, h => by
      unfold decodeWireMap at h
      cases hdk : decodeWire false targetActor depth k with
      | none => simp [hdk] at h
      | some vk =>
        simp only [hdk] at h
        cases hdv : decodeWire false targetActor depth v with
        | none => simp [hdv] at h
        | some vv =>
          simp only [hdv] at h
          cases hdr : decodeWireMap false targetActor depth kvs with
          | none => simp [hdr] at h
          | some vr =>
            simp only [hdr, Option.some.injEq] at h
            subst h
            exact ⟨decode_local_regions targetActor depth k vk hk hdk,
                   decode_local_regions targetActor depth v vv hv hdv,
                   decode_local_regions_map targetActor depth kvs vr hr hdr⟩
end

/-- Main Theorem A8: Cross-Actor Local Send Heap Isolation.
    Sending any well-formed value `v` from actor `A` to actor `B` (`A ≠ B`) via local
    `encodeActorVal false` + `decodeWire false B 0` produces a value `v'` whose EVERY pointer
    lies strictly in `Region.actorHeap B` OR `Region.sharedImmutable` — NEVER in `Region.actorHeap A`. -/
theorem actor_local_send_heap_isolation (A B : Nat) (hNe : A ≠ B)
    (v v' : ActorVal)
    (hsb : sharedBinsImmutable v)
    (hdec : decodeWire false B 0 (encodeActorVal false v) = some v') :
    onlyRegions (fun r => r = Region.actorHeap B ∨ r = Region.sharedImmutable) v' ∧
    onlyRegions (fun r => r ≠ Region.actorHeap A) v' := by
  have hw := encode_preserves_sharedBinsImmutable false v hsb
  have hreg := decode_local_regions B 0 (encodeActorVal false v) v' hw hdec
  refine .intro hreg (onlyRegions_mono ?_ v' hreg); intro r hr hEqA; subst hEqA; rcases hr with hAB | hImm
  (. exact hNe (Region.actorHeap.inj hAB)); . cases hImm

-- Roundtrip helper at arbitrary starting depth `depth`.
mutual
  private theorem encode_decode_preserves_value_aux (isRemote : Bool) (B : Nat) :
      ∀ (v : ActorVal) (depth : Nat),
        allBigCanonical v →
        depth + valDepth v ≤ MAX_DEC_DEPTH →
        ∃ v', decodeWire isRemote B depth (encodeActorVal isRemote v) = some v' ∧ ValEquiv v v'
    | .nil, depth, _, hdep => by
        have hd : ¬ (depth > MAX_DEC_DEPTH) := by simp [valDepth] at hdep; omega
        exact ⟨.nil, by unfold encodeActorVal decodeWire; simp [hd], trivial⟩
    | .fix61 n, depth, _, hdep => by
        have hd : ¬ (depth > MAX_DEC_DEPTH) := by simp [valDepth] at hdep; omega
        exact ⟨.fix61 n, by unfold encodeActorVal decodeWire; simp [hd], rfl⟩
    | .big _ s limbs, depth, hcan, hdep => by
        have hd : ¬ (depth > MAX_DEC_DEPTH) := by simp [valDepth] at hdep; omega
        have hcb : checkCanonicalBig s limbs = true :=
          (checkCanonicalBig_eq_true_iff s limbs).mpr hcan
        refine ⟨.big (actorAllocPtr B depth) s limbs, ?_, ⟨rfl, rfl⟩⟩
        unfold encodeActorVal decodeWire
        simp [hd, hcb]
    | .str _ s, depth, _, hdep => by
        have hd : ¬ (depth > MAX_DEC_DEPTH) := by simp [valDepth] at hdep; omega
        exact ⟨.str (actorAllocPtr B depth) s,
               by unfold encodeActorVal decodeWire; simp [hd], rfl⟩
    | .sym s, depth, _, hdep => by
        have hd : ¬ (depth > MAX_DEC_DEPTH) := by simp [valDepth] at hdep; omega
        exact ⟨.sym s, by unfold encodeActorVal decodeWire; simp [hd], rfl⟩
    | .pid nid lid, depth, _, hdep => by
        have hd : ¬ (depth > MAX_DEC_DEPTH) := by simp [valDepth] at hdep; omega
        exact ⟨.pid nid lid, by unfold encodeActorVal decodeWire; simp [hd], ⟨rfl, rfl⟩⟩
    | .sharedBin p len, depth, _, hdep => by
        have hd : ¬ (depth > MAX_DEC_DEPTH) := by simp [valDepth] at hdep; omega
        cases isRemote with
        | true =>
          refine ⟨.str (actorAllocPtr B depth) (mkSharedBytes len), ?_, rfl⟩
          unfold encodeActorVal decodeWire
          simp [hd]
        | false =>
          refine ⟨.sharedBin p len, ?_, rfl⟩
          unfold encodeActorVal decodeWire
          simp [hd]
    | .pair _ a b, depth, ⟨hca, hcb⟩, hdep => by
        simp only [valDepth] at hdep
        have hd : ¬ (depth > MAX_DEC_DEPTH) := by omega
        have hd1 : ¬ (depth + 1 > MAX_DEC_DEPTH) := by omega
        have hda : (depth + 1) + valDepth a ≤ MAX_DEC_DEPTH := by omega
        have hdb : (depth + 1) + valDepth b ≤ MAX_DEC_DEPTH := by omega
        obtain ⟨va, hea, heqa⟩ := encode_decode_preserves_value_aux isRemote B a (depth + 1) hca hda
        obtain ⟨vb, heb, heqb⟩ := encode_decode_preserves_value_aux isRemote B b (depth + 1) hcb hdb
        refine ⟨.pair (actorAllocPtr B depth) va vb, ?_, ⟨heqa, heqb⟩⟩
        unfold encodeActorVal decodeWire
        simp [hd, hd1, hea, heb]
    | .vec _ xs, depth, hcx, hdep => by
        simp only [valDepth] at hdep
        have hd : ¬ (depth > MAX_DEC_DEPTH) := by omega
        have hd1 : ¬ (depth + 1 > MAX_DEC_DEPTH) := by omega
        have hdx : (depth + 1) + valDepthList xs ≤ MAX_DEC_DEPTH := by omega
        obtain ⟨vxs, hex, heqx⟩ := encode_decode_preserves_value_list isRemote B xs (depth + 1) hcx hdx
        refine ⟨.vec (actorAllocPtr B depth) vxs, ?_, heqx⟩
        unfold encodeActorVal decodeWire
        simp [hd, hd1, hex]
    | .map _ kvs, depth, hcm, hdep => by
        simp only [valDepth] at hdep
        have hd : ¬ (depth > MAX_DEC_DEPTH) := by omega
        have hd1 : ¬ (depth + 1 > MAX_DEC_DEPTH) := by omega
        have hdm : (depth + 1) + valDepthMap kvs ≤ MAX_DEC_DEPTH := by omega
        obtain ⟨vkvs, hem, heqm⟩ := encode_decode_preserves_value_map isRemote B kvs (depth + 1) hcm hdm
        refine ⟨.map (actorAllocPtr B depth) vkvs, ?_, heqm⟩
        unfold encodeActorVal decodeWire
        simp [hd, hd1, hem]

  private theorem encode_decode_preserves_value_list (isRemote : Bool) (B : Nat) :
      ∀ (xs : List ActorVal) (depth : Nat),
        allBigCanonicalList xs →
        depth + valDepthList xs ≤ MAX_DEC_DEPTH →
        ∃ vxs, decodeWireList isRemote B depth (encodeActorValList isRemote xs) = some vxs ∧
               ValListEquiv xs vxs
    | [], _, _, _ => ⟨[], rfl, trivial⟩
    | x :: xs, depth, ⟨hcx, hcr⟩, hdep => by
        simp only [valDepthList] at hdep
        have hdx : depth + valDepth x ≤ MAX_DEC_DEPTH := by omega
        have hdr : depth + valDepthList xs ≤ MAX_DEC_DEPTH := by omega
        obtain ⟨vx, hex, heqx⟩ := encode_decode_preserves_value_aux isRemote B x depth hcx hdx
        obtain ⟨vr, her, heqr⟩ := encode_decode_preserves_value_list isRemote B xs depth hcr hdr
        refine ⟨vx :: vr, ?_, ⟨heqx, heqr⟩⟩
        unfold encodeActorValList decodeWireList
        simp [hex, her]

  private theorem encode_decode_preserves_value_map (isRemote : Bool) (B : Nat) :
      ∀ (kvs : List (ActorVal × ActorVal)) (depth : Nat),
        allBigCanonicalMap kvs →
        depth + valDepthMap kvs ≤ MAX_DEC_DEPTH →
        ∃ vkvs, decodeWireMap isRemote B depth (encodeActorValMap isRemote kvs) = some vkvs ∧
                ValMapEquiv kvs vkvs
    | [], _, _, _ => ⟨[], rfl, trivial⟩
    | (k, v) :: kvs, depth, ⟨hck, hcv, hcr⟩, hdep => by
        simp only [valDepthMap] at hdep
        have hdk : depth + valDepth k ≤ MAX_DEC_DEPTH := by omega
        have hdv : depth + valDepth v ≤ MAX_DEC_DEPTH := by omega
        have hdr : depth + valDepthMap kvs ≤ MAX_DEC_DEPTH := by omega
        obtain ⟨vk, hek, heqk⟩ := encode_decode_preserves_value_aux isRemote B k depth hck hdk
        obtain ⟨vv, hev, heqv⟩ := encode_decode_preserves_value_aux isRemote B v depth hcv hdv
        obtain ⟨vr, her, heqr⟩ := encode_decode_preserves_value_map isRemote B kvs depth hcr hdr
        refine ⟨(vk, vv) :: vr, ?_, ⟨heqk, heqv, heqr⟩⟩
        unfold encodeActorValMap decodeWireMap
        simp [hek, hev, her]
end

/-- Main Theorem A9: Codec Roundtrip Soundness.
    For every valid canonical `ActorVal` within nesting depth `≤ 256`, encoding and decoding
    (whether local or remote) succeeds and preserves the exact observational value (`ValEquiv`). -/
theorem encode_decode_preserves_value (isRemote : Bool) (B : Nat) (v : ActorVal)
    (hCan : allBigCanonical v) (hDepth : valDepth v ≤ MAX_DEC_DEPTH) :
    ∃ v', decodeWire isRemote B 0 (encodeActorVal isRemote v) = some v' ∧ ValEquiv v v' :=
  encode_decode_preserves_value_aux isRemote B v 0 hCan (by omega)


/-! ============================================================================
    PART B: W^X JIT Sandbox Evacuation, Unmap Safety, `gs:[320]` Trap-Unwind
            & AF_UNIX FD Table Isolation (`src/xa_air_rt*.aln`)
    ============================================================================ -/

/-- Exact sandbox & AF_UNIX runtime constants from `src/xa_air_rt*.aln`. -/
abbrev JIT_REGION_SIZE : Nat := 33554432  -- 32 MiB W^X JIT span (`src/xa_air_rt*.aln`)
abbrev MAX_EVAC_DEPTH  : Nat := 256       -- `gs:[448]` cap (`rt_jev_depth_inc`)
abbrev MAX_UNIX_FD     : Nat := 4096      -- `rt_unix_fd_tab` size (`src/xa_air_rt*.aln`)

/-- Virtual address span of the 32 MiB W^X JIT sandbox mapping. -/
structure JitSpan where
  base : Nat
  size : Nat := JIT_REGION_SIZE
  deriving DecidableEq, Repr

/-- `addr` lies within the mapped JIT span `[j.base, j.base + j.size)`. -/
@[simp] def inJit (j : JitSpan) (addr : Nat) : Prop :=
  j.base ≤ addr ∧ addr < j.base + j.size

instance (j : JitSpan) (addr : Nat) : Decidable (inJit j addr) :=
  inferInstanceAs (Decidable (j.base ≤ addr ∧ addr < j.base + j.size))

/-- All runtime value kinds that can be returned across the W^X JIT sandbox boundary
    (`rt_jit_evacuate_val`, `src/xa_air_rt*.aln`). -/
inductive SVal where
  | fix (n : Int)
  | nil
  | sym (s : String)
  | str (addr : Nat) (s : String)
  | big (addr : Nat) (sign : Int) (limbs : List UInt32)
  | clo (codeAddr : Nat)
  | slice (addr : Nat) (baseAddr : Nat) (off len : Nat)
  | rawF64Struct (addr : Nat) (fields : List UInt64)
  | rawI64Struct (addr : Nat) (fields : List Int)
  | rawBox (addr : Nat) (subtag : Nat) (payload : List UInt64)
  | pair (addr : Nat) (a b : SVal)
  | vec (addr : Nat) (xs : List SVal)
  | map (addr : Nat) (kvs : List (SVal × SVal))

-- True iff a closure (`SVal.clo`) occurs anywhere inside an `SVal`.
mutual
  /-- True iff a closure (`SVal.clo`) occurs anywhere inside an `SVal`. -/
  def hasClosure : SVal → Bool
    | .fix _               => false
    | .nil                 => false
    | .sym _               => false
    | .str _ _             => false
    | .big _ _ _           => false
    | .clo _               => true
    | .slice _ _ _ _       => false
    | .rawF64Struct _ _    => false
    | .rawI64Struct _ _    => false
    | .rawBox _ _ _        => false
    | .pair _ a b          => hasClosure a || hasClosure b
    | .vec _ xs            => hasClosureList xs
    | .map _ kvs           => hasClosureMap kvs

  def hasClosureList : List SVal → Bool
    | []      => false
    | x :: xs => hasClosure x || hasClosureList xs

  def hasClosureMap : List (SVal × SVal) → Bool
    | []            => false
    | (k, v) :: kvs => hasClosure k || hasClosure v || hasClosureMap kvs
end

-- True iff NO pointer (`addr`, `baseAddr`, or `codeAddr`) anywhere in an `SVal` lies inside `j`.
mutual
  /-- True iff NO pointer (`addr`, `baseAddr`, or `codeAddr`) anywhere in an `SVal` lies inside `j`. -/
  def noJitPtrs (j : JitSpan) : SVal → Prop
    | .fix _                   => True
    | .nil                     => True
    | .sym _                   => True
    | .str addr _              => ¬ inJit j addr
    | .big addr _ _            => ¬ inJit j addr
    | .clo codeAddr            => ¬ inJit j codeAddr
    | .slice addr baseAddr _ _ => ¬ inJit j addr ∧ ¬ inJit j baseAddr
    | .rawF64Struct addr _     => ¬ inJit j addr
    | .rawI64Struct addr _     => ¬ inJit j addr
    | .rawBox addr _ _         => ¬ inJit j addr
    | .pair addr a b           => ¬ inJit j addr ∧ noJitPtrs j a ∧ noJitPtrs j b
    | .vec addr xs             => ¬ inJit j addr ∧ noJitPtrsList j xs
    | .map addr kvs            => ¬ inJit j addr ∧ noJitPtrsMap j kvs

  def noJitPtrsList (j : JitSpan) : List SVal → Prop
    | []      => True
    | x :: xs => noJitPtrs j x ∧ noJitPtrsList j xs

  def noJitPtrsMap (j : JitSpan) : List (SVal × SVal) → Prop
    | []            => True
    | (k, v) :: kvs => noJitPtrs j k ∧ noJitPtrs j v ∧ noJitPtrsMap j kvs
end

-- Container nesting depth of an `SVal` (matching `gs:[448]` increments in `rt_jit_evacuate_val`).
mutual
  /-- Container nesting depth of an `SVal` (matching `gs:[448]` increments in `rt_jit_evacuate_val`). -/
  def svalDepth : SVal → Nat
    | .fix _               => 0
    | .nil                 => 0
    | .sym _               => 0
    | .str _ _             => 0
    | .big _ _ _           => 0
    | .clo _               => 0
    | .slice _ _ _ _       => 1
    | .rawF64Struct _ _    => 1
    | .rawI64Struct _ _    => 1
    | .rawBox _ _ _        => 0
    | .pair _ a b          => 1 + max (svalDepth a) (svalDepth b)
    | .vec _ xs            => 1 + svalDepthList xs
    | .map _ kvs           => 1 + svalDepthMap kvs

  def svalDepthList : List SVal → Nat
    | []      => 0
    | x :: xs => max (svalDepth x) (svalDepthList xs)

  def svalDepthMap : List (SVal × SVal) → Nat
    | []            => 0
    | (k, v) :: kvs => max (max (svalDepth k) (svalDepth v)) (svalDepthMap kvs)
end

-- Logical equivalence of `SVal`s ignoring physical memory addresses (`addr` / `baseAddr`).
mutual
  /-- Logical equivalence of `SVal`s ignoring physical memory addresses (`addr` / `baseAddr`). -/
  def SValEquiv : SVal → SVal → Prop
    | .fix n1, .fix n2                               => n1 = n2
    | .nil, .nil                                     => True
    | .sym s1, .sym s2                               => s1 = s2
    | .str _ s1, .str _ s2                           => s1 = s2
    | .big _ sg1 l1, .big _ sg2 l2                   => sg1 = sg2 ∧ l1 = l2
    | .clo c1, .clo c2                               => c1 = c2
    | .slice _ _ o1 l1, .slice _ _ o2 l2             => o1 = o2 ∧ l1 = l2
    | .rawF64Struct _ f1, .rawF64Struct _ f2         => f1 = f2
    | .rawI64Struct _ f1, .rawI64Struct _ f2         => f1 = f2
    | .rawBox _ st1 p1, .rawBox _ st2 p2             => st1 = st2 ∧ p1 = p2
    | .pair _ a1 b1, .pair _ a2 b2                   => SValEquiv a1 a2 ∧ SValEquiv b1 b2
    | .vec _ xs1, .vec _ xs2                         => SValListEquiv xs1 xs2
    | .map _ kvs1, .map _ kvs2                       => SValMapEquiv kvs1 kvs2
    | _, _                                           => False

  def SValListEquiv : List SVal → List SVal → Prop
    | [], []           => True
    | x :: xs, y :: ys => SValEquiv x y ∧ SValListEquiv xs ys
    | _, _             => False

  def SValMapEquiv : List (SVal × SVal) → List (SVal × SVal) → Prop
    | [], []                         => True
    | (k1, v1) :: r1, (k2, v2) :: r2 => SValEquiv k1 k2 ∧ SValEquiv v1 v2 ∧ SValMapEquiv r1 r2
    | _, _                           => False
end

/-- Helper: copy an address to `hostNext` (advancing `hostNext`) iff it lies inside `j`. -/
@[simp] def evacAddr (j : JitSpan) (addr hostNext : Nat) : Nat × Nat :=
  if inJit j addr then (hostNext, hostNext + 1) else (addr, hostNext)

private theorem evacAddr_noJit (j : JitSpan) (addr hostNext : Nat)
    (hHost : j.base + j.size ≤ hostNext) :
    ¬ inJit j (evacAddr j addr hostNext).1 ∧ hostNext ≤ (evacAddr j addr hostNext).2 := by
  unfold evacAddr; split
  · refine ⟨?_, by omega⟩
    intro hbad; unfold inJit at hbad
    omega
  · next hnot =>
    exact ⟨hnot, Nat.le_refl _⟩

-- Exact model of `rt_jit_evacuate_val` (`src/xa_air_rt*.aln`).
mutual
  /-- Exact model of `rt_jit_evacuate_val` (`src/xa_air_rt*.aln`):
      * rejects any `SVal.clo` anywhere (returns `none`),
      * rejects nesting deeper than `MAX_EVAC_DEPTH = 256` (`gs:[448]`),
      * copies any value (including `slice`'s underlying `baseAddr`) lying in `inJit j` to `hostNext`,
      * threads the bump-allocation cursor `hostNext` monotonically through recursive containers. -/
  def evacuateVal (depth : Nat) (j : JitSpan) (v : SVal) (hostNext : Nat) : Option (SVal × Nat) :=
    if depth > MAX_EVAC_DEPTH then none
    else match v with
      | .fix n => some (.fix n, hostNext)
      | .nil   => some (.nil, hostNext)
      | .sym s => some (.sym s, hostNext)
      | .clo _ => none
      | .str addr s =>
          let (addr', next') := evacAddr j addr hostNext
          some (.str addr' s, next')
      | .big addr sign limbs =>
          let (addr', next') := evacAddr j addr hostNext
          some (.big addr' sign limbs, next')
      | .slice addr baseAddr off len =>
          if depth + 1 > MAX_EVAC_DEPTH then none
          else
            let (base', n1) := evacAddr j baseAddr hostNext
            let (addr', n2) := evacAddr j addr n1
            some (.slice addr' base' off len, n2)
      | .rawF64Struct addr fields =>
          if depth + 1 > MAX_EVAC_DEPTH then none
          else
            let (addr', next') := evacAddr j addr hostNext
            some (.rawF64Struct addr' fields, next')
      | .rawI64Struct addr fields =>
          if depth + 1 > MAX_EVAC_DEPTH then none
          else
            let (addr', next') := evacAddr j addr hostNext
            some (.rawI64Struct addr' fields, next')
      | .rawBox addr subtag payload =>
          let (addr', next') := evacAddr j addr hostNext
          some (.rawBox addr' subtag payload, next')
      | .pair addr a b =>
          if depth + 1 > MAX_EVAC_DEPTH then none
          else match evacuateVal (depth + 1) j a hostNext with
            | none => none
            | some (a', n1) =>
              match evacuateVal (depth + 1) j b n1 with
              | none => none
              | some (b', n2) =>
                let (addr', n3) := evacAddr j addr n2
                some (.pair addr' a' b', n3)
      | .vec addr xs =>
          if depth + 1 > MAX_EVAC_DEPTH then none
          else match evacuateList (depth + 1) j xs hostNext with
            | none => none
            | some (xs', n1) =>
              let (addr', n2) := evacAddr j addr n1
              some (.vec addr' xs', n2)
      | .map addr kvs =>
          if depth + 1 > MAX_EVAC_DEPTH then none
          else match evacuateMap (depth + 1) j kvs hostNext with
            | none => none
            | some (kvs', n1) =>
              let (addr', n2) := evacAddr j addr n1
              some (.map addr' kvs', n2)

  def evacuateList (depth : Nat) (j : JitSpan) : List SVal → Nat → Option (List SVal × Nat)
    | [], hostNext => some ([], hostNext)
    | x :: xs, hostNext =>
      match evacuateVal depth j x hostNext with
      | none => none
      | some (x', n1) =>
        match evacuateList depth j xs n1 with
        | none => none
        | some (xs', n2) => some (x' :: xs', n2)

  def evacuateMap (depth : Nat) (j : JitSpan) :
      List (SVal × SVal) → Nat → Option (List (SVal × SVal) × Nat)
    | [], hostNext => some ([], hostNext)
    | (k, v) :: kvs, hostNext =>
      match evacuateVal depth j k hostNext with
      | none => none
      | some (k', n1) =>
        match evacuateVal depth j v n1 with
        | none => none
        | some (v', n2) =>
          match evacuateMap depth j kvs n2 with
          | none => none
          | some (kvs', n3) => some ((k', v') :: kvs', n3)
end

/-- Main Theorem B1: Evacuation rejects nesting deeper than `MAX_EVAC_DEPTH` (256). -/
theorem evac_rejects_depth_over_256 (depth : Nat) (j : JitSpan) (v : SVal) (hostNext : Nat)
    (hDeep : depth > MAX_EVAC_DEPTH) :
    evacuateVal depth j v hostNext = none := by unfold evacuateVal; simp [hDeep]

-- Main Theorem B2: Closure escape rejection anywhere in the evacuated value.
mutual
  /-- Main Theorem B2: NO JIT closure can ever escape evacuation, even deeply nested inside
      pairs, vectors, or maps (holds unconditionally for every `depth`, `j`, `hostNext`). -/
  theorem evac_rejects_closure_anywhere (depth : Nat) (j : JitSpan) :
      ∀ (v : SVal) (hostNext : Nat),
        hasClosure v = true → evacuateVal depth j v hostNext = none
    | .fix _, _, h             => by simp [hasClosure] at h
    | .nil, _, h               => by simp [hasClosure] at h
    | .sym _, _, h             => by simp [hasClosure] at h
    | .str _ _, _, h           => by simp [hasClosure] at h
    | .big _ _ _, _, h         => by simp [hasClosure] at h
    | .slice _ _ _ _, _, h     => by simp [hasClosure] at h
    | .rawF64Struct _ _, _, h  => by simp [hasClosure] at h
    | .rawI64Struct _ _, _, h  => by simp [hasClosure] at h
    | .rawBox _ _ _, _, h      => by simp [hasClosure] at h
    | .clo _, _, _             => by unfold evacuateVal; split <;> rfl
    | .pair _ a b, hostNext, h => by
        simp only [hasClosure, Bool.or_eq_true] at h
        unfold evacuateVal
        by_cases hd : depth > MAX_EVAC_DEPTH
        · simp [hd]
        · by_cases hd1 : depth + 1 > MAX_EVAC_DEPTH
          · simp [hd, hd1]
          · simp only [hd, hd1, ↓reduceIte]
            rcases h with ha | hb
            · rw [evac_rejects_closure_anywhere (depth + 1) j a hostNext ha]
            · cases hea : evacuateVal (depth + 1) j a hostNext with
              | none => rfl
              | some p =>
                rcases p with ⟨a', n1⟩
                dsimp only
                rw [evac_rejects_closure_anywhere (depth + 1) j b n1 hb]
    | .vec _ xs, hostNext, h => by
        simp only [hasClosure] at h
        unfold evacuateVal
        by_cases hd : depth > MAX_EVAC_DEPTH
        · simp [hd]
        · by_cases hd1 : depth + 1 > MAX_EVAC_DEPTH
          · simp [hd, hd1]
          · simp only [hd, hd1, ↓reduceIte]
            rw [evac_rejects_closure_anywhere_list (depth + 1) j xs hostNext h]
    | .map _ kvs, hostNext, h => by
        simp only [hasClosure] at h
        unfold evacuateVal
        by_cases hd : depth > MAX_EVAC_DEPTH
        · simp [hd]
        · by_cases hd1 : depth + 1 > MAX_EVAC_DEPTH
          · simp [hd, hd1]
          · simp only [hd, hd1, ↓reduceIte]
            rw [evac_rejects_closure_anywhere_map (depth + 1) j kvs hostNext h]

  theorem evac_rejects_closure_anywhere_list (depth : Nat) (j : JitSpan) :
      ∀ (xs : List SVal) (hostNext : Nat),
        hasClosureList xs = true → evacuateList depth j xs hostNext = none
    | [], _, h => by simp [hasClosureList] at h
    | x :: xs, hostNext, h => by
        simp only [hasClosureList, Bool.or_eq_true] at h
        unfold evacuateList
        rcases h with hx | hxs
        · rw [evac_rejects_closure_anywhere depth j x hostNext hx]
        · cases evacuateVal depth j x hostNext with
          | none => rfl
          | some p =>
            rcases p with ⟨x', n1⟩
            dsimp only
            rw [evac_rejects_closure_anywhere_list depth j xs n1 hxs]

  theorem evac_rejects_closure_anywhere_map (depth : Nat) (j : JitSpan) :
      ∀ (kvs : List (SVal × SVal)) (hostNext : Nat),
        hasClosureMap kvs = true → evacuateMap depth j kvs hostNext = none
    | [], _, h => by simp [hasClosureMap] at h
    | (k, v) :: kvs, hostNext, h => by
        simp only [hasClosureMap, Bool.or_eq_true] at h
        unfold evacuateMap
        rcases h with (hk | hv) | hkvs
        · rw [evac_rejects_closure_anywhere depth j k hostNext hk]
        · cases evacuateVal depth j k hostNext with
          | none => rfl
          | some pk =>
            rcases pk with ⟨k', n1⟩
            dsimp only
            rw [evac_rejects_closure_anywhere depth j v n1 hv]
        · cases evacuateVal depth j k hostNext with
          | none => rfl
          | some pk =>
            rcases pk with ⟨k', n1⟩
            dsimp only
            cases evacuateVal depth j v n1 with
            | none => rfl
            | some pv =>
              rcases pv with ⟨v', n2⟩
              dsimp only
              rw [evac_rejects_closure_anywhere_map depth j kvs n2 hkvs]
end

-- Main Theorem B3: Zero JIT Pointers Post-Evacuation.
mutual
  /-- Main Theorem B3: Zero JIT Pointers Post-Evacuation.
      Assuming `j.base + j.size ≤ hostNext`, whenever `evacuateVal` succeeds with `(v', hostNext')`,
      `v'` contains ZERO pointers into the JIT span `j` (`noJitPtrs j v'`) AND the bump cursor
      advances monotonically (`hostNext ≤ hostNext'`). -/
  theorem evac_zero_jit_pointers (depth : Nat) (j : JitSpan) :
      ∀ (v : SVal) (hostNext : Nat) (v' : SVal) (hostNext' : Nat),
        j.base + j.size ≤ hostNext →
        evacuateVal depth j v hostNext = some (v', hostNext') →
        noJitPtrs j v' ∧ hostNext ≤ hostNext'
    | v, hostNext, v', hostNext', hHost, hEvac => by
      unfold evacuateVal at hEvac
      by_cases hd : depth > MAX_EVAC_DEPTH
      · simp [hd] at hEvac
      · simp only [hd, ↓reduceIte] at hEvac
        cases v with
        | fix _ =>
          cases hEvac; exact ⟨trivial, Nat.le_refl _⟩
        | nil =>
          cases hEvac; exact ⟨trivial, Nat.le_refl _⟩
        | sym _ =>
          cases hEvac; exact ⟨trivial, Nat.le_refl _⟩
        | clo _ =>
          cases hEvac
        | str addr _ =>
          have ⟨hno, hle⟩ := evacAddr_noJit j addr hostNext hHost
          cases hEvac; exact ⟨hno, hle⟩
        | big addr _ _ =>
          have ⟨hno, hle⟩ := evacAddr_noJit j addr hostNext hHost
          cases hEvac; exact ⟨hno, hle⟩
        | slice addr baseAddr _ _ =>
          by_cases hd1 : depth + 1 > MAX_EVAC_DEPTH
          · simp [hd1] at hEvac
          · simp only [hd1, ↓reduceIte] at hEvac
            have ⟨hnoB, hle1⟩ := evacAddr_noJit j baseAddr hostNext hHost
            have hHost1 : j.base + j.size ≤ (evacAddr j baseAddr hostNext).2 :=
              Nat.le_trans hHost hle1
            have ⟨hnoA, hle2⟩ := evacAddr_noJit j addr (evacAddr j baseAddr hostNext).2 hHost1
            cases hEvac
            exact ⟨⟨hnoA, hnoB⟩, Nat.le_trans hle1 hle2⟩
        | rawF64Struct addr _ =>
          by_cases hd1 : depth + 1 > MAX_EVAC_DEPTH
          · simp [hd1] at hEvac
          · simp only [hd1, ↓reduceIte] at hEvac
            have ⟨hno, hle⟩ := evacAddr_noJit j addr hostNext hHost
            cases hEvac; exact ⟨hno, hle⟩
        | rawI64Struct addr _ =>
          by_cases hd1 : depth + 1 > MAX_EVAC_DEPTH
          · simp [hd1] at hEvac
          · simp only [hd1, ↓reduceIte] at hEvac
            have ⟨hno, hle⟩ := evacAddr_noJit j addr hostNext hHost
            cases hEvac; exact ⟨hno, hle⟩
        | rawBox addr _ _ =>
          have ⟨hno, hle⟩ := evacAddr_noJit j addr hostNext hHost
          cases hEvac; exact ⟨hno, hle⟩
        | pair addr a b =>
          by_cases hd1 : depth + 1 > MAX_EVAC_DEPTH
          · simp [hd1] at hEvac
          · simp only [hd1, ↓reduceIte] at hEvac
            cases hea : evacuateVal (depth + 1) j a hostNext with
            | none => simp [hea] at hEvac
            | some pa =>
              simp only [hea] at hEvac
              have ⟨hnoA, hle1⟩ := evac_zero_jit_pointers (depth + 1) j a hostNext pa.1 pa.2 hHost hea
              have hHost1 : j.base + j.size ≤ pa.2 := Nat.le_trans hHost hle1
              cases heb : evacuateVal (depth + 1) j b pa.2 with
              | none => simp [heb] at hEvac
              | some pb =>
                simp only [heb] at hEvac
                have ⟨hnoB, hle2⟩ := evac_zero_jit_pointers (depth + 1) j b pa.2 pb.1 pb.2 hHost1 heb
                have hHost2 : j.base + j.size ≤ pb.2 := Nat.le_trans hHost1 hle2
                have ⟨hnoP, hle3⟩ := evacAddr_noJit j addr pb.2 hHost2
                cases hEvac
                exact ⟨⟨hnoP, hnoA, hnoB⟩, Nat.le_trans hle1 (Nat.le_trans hle2 hle3)⟩
        | vec addr xs =>
          by_cases hd1 : depth + 1 > MAX_EVAC_DEPTH
          · simp [hd1] at hEvac
          · simp only [hd1, ↓reduceIte] at hEvac
            cases hex : evacuateList (depth + 1) j xs hostNext with
            | none => simp [hex] at hEvac
            | some px =>
              simp only [hex] at hEvac
              have ⟨hnoX, hle1⟩ :=
                evac_zero_jit_pointers_list (depth + 1) j xs hostNext px.1 px.2 hHost hex
              have hHost1 : j.base + j.size ≤ px.2 := Nat.le_trans hHost hle1
              have ⟨hnoV, hle2⟩ := evacAddr_noJit j addr px.2 hHost1
              cases hEvac
              exact ⟨⟨hnoV, hnoX⟩, Nat.le_trans hle1 hle2⟩
        | map addr kvs =>
          by_cases hd1 : depth + 1 > MAX_EVAC_DEPTH
          · simp [hd1] at hEvac
          · simp only [hd1, ↓reduceIte] at hEvac
            cases hem : evacuateMap (depth + 1) j kvs hostNext with
            | none => simp [hem] at hEvac
            | some pm =>
              simp only [hem] at hEvac
              have ⟨hnoM, hle1⟩ :=
                evac_zero_jit_pointers_map (depth + 1) j kvs hostNext pm.1 pm.2 hHost hem
              have hHost1 : j.base + j.size ≤ pm.2 := Nat.le_trans hHost hle1
              have ⟨hnoA, hle2⟩ := evacAddr_noJit j addr pm.2 hHost1
              cases hEvac
              exact ⟨⟨hnoA, hnoM⟩, Nat.le_trans hle1 hle2⟩

  theorem evac_zero_jit_pointers_list (depth : Nat) (j : JitSpan) :
      ∀ (xs : List SVal) (hostNext : Nat) (xs' : List SVal) (hostNext' : Nat),
        j.base + j.size ≤ hostNext →
        evacuateList depth j xs hostNext = some (xs', hostNext') →
        noJitPtrsList j xs' ∧ hostNext ≤ hostNext'
    | [], hostNext, xs', hostNext', _, hEvac => by
        unfold evacuateList at hEvac
        cases hEvac
        exact ⟨trivial, Nat.le_refl _⟩
    | x :: xs, hostNext, xs', hostNext', hHost, hEvac => by
        unfold evacuateList at hEvac
        cases hex : evacuateVal depth j x hostNext with
        | none => simp [hex] at hEvac
        | some px =>
          simp only [hex] at hEvac
          have ⟨hnoX, hle1⟩ := evac_zero_jit_pointers depth j x hostNext px.1 px.2 hHost hex
          have hHost1 : j.base + j.size ≤ px.2 := Nat.le_trans hHost hle1
          cases her : evacuateList depth j xs px.2 with
          | none => simp [her] at hEvac
          | some pr =>
            simp only [her] at hEvac
            have ⟨hnoR, hle2⟩ :=
              evac_zero_jit_pointers_list depth j xs px.2 pr.1 pr.2 hHost1 her
            cases hEvac
            exact ⟨⟨hnoX, hnoR⟩, Nat.le_trans hle1 hle2⟩

  theorem evac_zero_jit_pointers_map (depth : Nat) (j : JitSpan) :
      ∀ (kvs : List (SVal × SVal)) (hostNext : Nat) (kvs' : List (SVal × SVal)) (hostNext' : Nat),
        j.base + j.size ≤ hostNext →
        evacuateMap depth j kvs hostNext = some (kvs', hostNext') →
        noJitPtrsMap j kvs' ∧ hostNext ≤ hostNext'
    | [], hostNext, kvs', hostNext', _, hEvac => by
        unfold evacuateMap at hEvac
        cases hEvac
        exact ⟨trivial, Nat.le_refl _⟩
    | (k, v) :: kvs, hostNext, kvs', hostNext', hHost, hEvac => by
        unfold evacuateMap at hEvac
        cases hek : evacuateVal depth j k hostNext with
        | none => simp [hek] at hEvac
        | some pk =>
          simp only [hek] at hEvac
          have ⟨hnoK, hle1⟩ := evac_zero_jit_pointers depth j k hostNext pk.1 pk.2 hHost hek
          have hHost1 : j.base + j.size ≤ pk.2 := Nat.le_trans hHost hle1
          cases hev : evacuateVal depth j v pk.2 with
          | none => simp [hev] at hEvac
          | some pv =>
            simp only [hev] at hEvac
            have ⟨hnoV, hle2⟩ := evac_zero_jit_pointers depth j v pk.2 pv.1 pv.2 hHost1 hev
            have hHost2 : j.base + j.size ≤ pv.2 := Nat.le_trans hHost1 hle2
            cases her : evacuateMap depth j kvs pv.2 with
            | none => simp [her] at hEvac
            | some pr =>
              simp only [her] at hEvac
              have ⟨hnoR, hle3⟩ :=
                evac_zero_jit_pointers_map depth j kvs pv.2 pr.1 pr.2 hHost2 her
              cases hEvac
              exact ⟨⟨hnoK, hnoV, hnoR⟩, Nat.le_trans hle1 (Nat.le_trans hle2 hle3)⟩
end

/-- Memory validity predicate after `munmap(j.base, j.size)`: every address outside `j` remains
    mapped if it was mapped before `munmap`, while every address inside `j` is unmapped. -/
@[simp] def mappedAfterMunmap (preMapped : Nat → Prop) (j : JitSpan) (addr : Nat) : Prop :=
  preMapped addr ∧ ¬ inJit j addr

-- Every address referenced anywhere in an `SVal` satisfies `validAddr`.
mutual
  /-- Every address referenced anywhere in an `SVal` satisfies `validAddr`. -/
  def allAddrsValid (validAddr : Nat → Prop) : SVal → Prop
    | .fix _                   => True
    | .nil                     => True
    | .sym _                   => True
    | .str addr _              => validAddr addr
    | .big addr _ _            => validAddr addr
    | .clo codeAddr            => validAddr codeAddr
    | .slice addr baseAddr _ _ => validAddr addr ∧ validAddr baseAddr
    | .rawF64Struct addr _     => validAddr addr
    | .rawI64Struct addr _     => validAddr addr
    | .rawBox addr _ _         => validAddr addr
    | .pair addr a b           => validAddr addr ∧ allAddrsValid validAddr a ∧ allAddrsValid validAddr b
    | .vec addr xs             => validAddr addr ∧ allAddrsValidList validAddr xs
    | .map addr kvs            => validAddr addr ∧ allAddrsValidMap validAddr kvs

  def allAddrsValidList (validAddr : Nat → Prop) : List SVal → Prop
    | []      => True
    | x :: xs => allAddrsValid validAddr x ∧ allAddrsValidList validAddr xs

  def allAddrsValidMap (validAddr : Nat → Prop) : List (SVal × SVal) → Prop
    | []            => True
    | (k, v) :: kvs => allAddrsValid validAddr k ∧ allAddrsValid validAddr v ∧ allAddrsValidMap validAddr kvs
end

mutual
  private theorem noJitPtrs_implies_postMunmap_valid (preMapped : Nat → Prop) (j : JitSpan) :
      ∀ v : SVal, allAddrsValid preMapped v → noJitPtrs j v →
        allAddrsValid (mappedAfterMunmap preMapped j) v
    | .fix _, _, _                   => trivial
    | .nil, _, _                     => trivial
    | .sym _, _, _                   => trivial
    | .str _ _, hp, hnj              => ⟨hp, hnj⟩
    | .big _ _ _, hp, hnj            => ⟨hp, hnj⟩
    | .clo _, hp, hnj                => ⟨hp, hnj⟩
    | .slice _ _ _ _, ⟨hp1, hp2⟩, ⟨hn1, hn2⟩ => ⟨⟨hp1, hn1⟩, ⟨hp2, hn2⟩⟩
    | .rawF64Struct _ _, hp, hnj     => ⟨hp, hnj⟩
    | .rawI64Struct _ _, hp, hnj     => ⟨hp, hnj⟩
    | .rawBox _ _ _, hp, hnj         => ⟨hp, hnj⟩
    | .pair _ a b, ⟨hp, hpa, hpb⟩, ⟨hn, hna, hnb⟩ =>
        ⟨⟨hp, hn⟩,
         noJitPtrs_implies_postMunmap_valid preMapped j a hpa hna,
         noJitPtrs_implies_postMunmap_valid preMapped j b hpb hnb⟩
    | .vec _ xs, ⟨hp, hpx⟩, ⟨hn, hnx⟩ =>
        ⟨⟨hp, hn⟩, noJitPtrs_implies_postMunmap_valid_list preMapped j xs hpx hnx⟩
    | .map _ kvs, ⟨hp, hpm⟩, ⟨hn, hnm⟩ =>
        ⟨⟨hp, hn⟩, noJitPtrs_implies_postMunmap_valid_map preMapped j kvs hpm hnm⟩

  private theorem noJitPtrs_implies_postMunmap_valid_list (preMapped : Nat → Prop) (j : JitSpan) :
      ∀ xs : List SVal, allAddrsValidList preMapped xs → noJitPtrsList j xs →
        allAddrsValidList (mappedAfterMunmap preMapped j) xs
    | [], _, _ => trivial
    | x :: xs, ⟨hpx, hpr⟩, ⟨hnx, hnr⟩ =>
        ⟨noJitPtrs_implies_postMunmap_valid preMapped j x hpx hnx,
         noJitPtrs_implies_postMunmap_valid_list preMapped j xs hpr hnr⟩

  private theorem noJitPtrs_implies_postMunmap_valid_map (preMapped : Nat → Prop) (j : JitSpan) :
      ∀ kvs : List (SVal × SVal), allAddrsValidMap preMapped kvs → noJitPtrsMap j kvs →
        allAddrsValidMap (mappedAfterMunmap preMapped j) kvs
    | [], _, _ => trivial
    | (k, v) :: kvs, ⟨hpk, hpv, hpr⟩, ⟨hnk, hnv, hnr⟩ =>
        ⟨noJitPtrs_implies_postMunmap_valid preMapped j k hpk hnk,
         noJitPtrs_implies_postMunmap_valid preMapped j v hpv hnv,
         noJitPtrs_implies_postMunmap_valid_map preMapped j kvs hpr hnr⟩
end

/-- Main Theorem B4: `munmap` Use-After-Unmap Freedom.
    Whenever `evacuateVal` succeeds with `j.base + j.size ≤ hostNext` and every address of `v'`
    was mapped prior to `munmap(j)`, unmapping the 32 MiB JIT span leaves EVERY pointer in `v'`
    100% live and dereferenceable (zero dangling pointers!). -/
theorem evac_unmap_safe (preMapped : Nat → Prop) (depth : Nat) (j : JitSpan)
    (v v' : SVal) (hostNext hostNext' : Nat)
    (hHost : j.base + j.size ≤ hostNext)
    (hEvac : evacuateVal depth j v hostNext = some (v', hostNext'))
    (hPre  : allAddrsValid preMapped v') :
    allAddrsValid (mappedAfterMunmap preMapped j) v' :=
  noJitPtrs_implies_postMunmap_valid preMapped j v' hPre
    (evac_zero_jit_pointers depth j v hostNext v' hostNext' hHost hEvac).1

-- Main Theorem B5: Logical Value Preservation Across Evacuation.
mutual
  /-- Main Theorem B5: Logical Value Preservation Across Evacuation.
      For every closure-free `SVal` within depth bound (`depth + svalDepth v ≤ 256`), `evacuateVal`
      succeeds AND preserves exact logical equivalence (`SValEquiv v v'`) across `str`, `big`,
      `slice`, `rawF64Struct`, `rawI64Struct`, `rawBox`, `pair`, `vec`, `map`, `fix`, `nil`, `sym`. -/
  theorem evac_preserves_logical_value (j : JitSpan) :
      ∀ (v : SVal) (depth hostNext : Nat),
        hasClosure v = false →
        depth + svalDepth v ≤ MAX_EVAC_DEPTH →
        ∃ v' hostNext', evacuateVal depth j v hostNext = some (v', hostNext') ∧ SValEquiv v v'
    | .fix n, depth, hostNext, _, hdep => by
        have hd : ¬ (depth > MAX_EVAC_DEPTH) := by simp [svalDepth] at hdep; omega
        exact ⟨.fix n, hostNext, by unfold evacuateVal; simp [hd], rfl⟩
    | .nil, depth, hostNext, _, hdep => by
        have hd : ¬ (depth > MAX_EVAC_DEPTH) := by simp [svalDepth] at hdep; omega
        exact ⟨.nil, hostNext, by unfold evacuateVal; simp [hd], trivial⟩
    | .sym s, depth, hostNext, _, hdep => by
        have hd : ¬ (depth > MAX_EVAC_DEPTH) := by simp [svalDepth] at hdep; omega
        exact ⟨.sym s, hostNext, by unfold evacuateVal; simp [hd], rfl⟩
    | .clo _, _, _, hno, _ => by simp [hasClosure] at hno
    | .str addr s, depth, hostNext, _, hdep => by
        have hd : ¬ (depth > MAX_EVAC_DEPTH) := by simp [svalDepth] at hdep; omega
        exact ⟨.str (evacAddr j addr hostNext).1 s, (evacAddr j addr hostNext).2,
               by unfold evacuateVal; simp [hd], rfl⟩
    | .big addr sg limbs, depth, hostNext, _, hdep => by
        have hd : ¬ (depth > MAX_EVAC_DEPTH) := by simp [svalDepth] at hdep; omega
        exact ⟨.big (evacAddr j addr hostNext).1 sg limbs, (evacAddr j addr hostNext).2,
               by unfold evacuateVal; simp [hd], ⟨rfl, rfl⟩⟩
    | .slice addr baseAddr off len, depth, hostNext, _, hdep => by
        simp only [svalDepth] at hdep
        have hd : ¬ (depth > MAX_EVAC_DEPTH) := by omega
        have hd1 : ¬ (depth + 1 > MAX_EVAC_DEPTH) := by omega
        let p1 := evacAddr j baseAddr hostNext
        let p2 := evacAddr j addr p1.2
        refine ⟨.slice p2.1 p1.1 off len, p2.2, ?_, ⟨rfl, rfl⟩⟩
        unfold evacuateVal
        simp only [hd, hd1, ↓reduceIte, p1, p2]
    | .rawF64Struct addr fields, depth, hostNext, _, hdep => by
        simp only [svalDepth] at hdep
        have hd : ¬ (depth > MAX_EVAC_DEPTH) := by omega
        have hd1 : ¬ (depth + 1 > MAX_EVAC_DEPTH) := by omega
        exact ⟨.rawF64Struct (evacAddr j addr hostNext).1 fields, (evacAddr j addr hostNext).2,
               by unfold evacuateVal; simp [hd, hd1], rfl⟩
    | .rawI64Struct addr fields, depth, hostNext, _, hdep => by
        simp only [svalDepth] at hdep
        have hd : ¬ (depth > MAX_EVAC_DEPTH) := by omega
        have hd1 : ¬ (depth + 1 > MAX_EVAC_DEPTH) := by omega
        exact ⟨.rawI64Struct (evacAddr j addr hostNext).1 fields, (evacAddr j addr hostNext).2,
               by unfold evacuateVal; simp [hd, hd1], rfl⟩
    | .rawBox addr st payload, depth, hostNext, _, hdep => by
        have hd : ¬ (depth > MAX_EVAC_DEPTH) := by simp [svalDepth] at hdep; omega
        exact ⟨.rawBox (evacAddr j addr hostNext).1 st payload, (evacAddr j addr hostNext).2,
               by unfold evacuateVal; simp [hd], ⟨rfl, rfl⟩⟩
    | .pair addr a b, depth, hostNext, hno, hdep => by
        simp only [hasClosure, Bool.or_eq_false_iff] at hno
        simp only [svalDepth] at hdep
        have hd : ¬ (depth > MAX_EVAC_DEPTH) := by omega
        have hd1 : ¬ (depth + 1 > MAX_EVAC_DEPTH) := by omega
        have hda : (depth + 1) + svalDepth a ≤ MAX_EVAC_DEPTH := by omega
        have hdb : (depth + 1) + svalDepth b ≤ MAX_EVAC_DEPTH := by omega
        obtain ⟨a', n1, hea, heqa⟩ := evac_preserves_logical_value j a (depth + 1) hostNext hno.1 hda
        obtain ⟨b', n2, heb, heqb⟩ := evac_preserves_logical_value j b (depth + 1) n1 hno.2 hdb
        let p3 := evacAddr j addr n2
        refine ⟨.pair p3.1 a' b', p3.2, ?_, ⟨heqa, heqb⟩⟩
        unfold evacuateVal
        simp only [hd, hd1, ↓reduceIte, hea, heb, p3]
    | .vec addr xs, depth, hostNext, hno, hdep => by
        simp only [hasClosure] at hno
        simp only [svalDepth] at hdep
        have hd : ¬ (depth > MAX_EVAC_DEPTH) := by omega
        have hd1 : ¬ (depth + 1 > MAX_EVAC_DEPTH) := by omega
        have hdx : (depth + 1) + svalDepthList xs ≤ MAX_EVAC_DEPTH := by omega
        obtain ⟨xs', n1, hex, heqx⟩ :=
          evac_preserves_logical_value_list j xs (depth + 1) hostNext hno hdx
        let p2 := evacAddr j addr n1
        refine ⟨.vec p2.1 xs', p2.2, ?_, heqx⟩
        unfold evacuateVal
        simp only [hd, hd1, ↓reduceIte, hex, p2]
    | .map addr kvs, depth, hostNext, hno, hdep => by
        simp only [hasClosure] at hno
        simp only [svalDepth] at hdep
        have hd : ¬ (depth > MAX_EVAC_DEPTH) := by omega
        have hd1 : ¬ (depth + 1 > MAX_EVAC_DEPTH) := by omega
        have hdm : (depth + 1) + svalDepthMap kvs ≤ MAX_EVAC_DEPTH := by omega
        obtain ⟨kvs', n1, hem, heqm⟩ :=
          evac_preserves_logical_value_map j kvs (depth + 1) hostNext hno hdm
        let p2 := evacAddr j addr n1
        refine ⟨.map p2.1 kvs', p2.2, ?_, heqm⟩
        unfold evacuateVal
        simp only [hd, hd1, ↓reduceIte, hem, p2]

  theorem evac_preserves_logical_value_list (j : JitSpan) :
      ∀ (xs : List SVal) (depth hostNext : Nat),
        hasClosureList xs = false →
        depth + svalDepthList xs ≤ MAX_EVAC_DEPTH →
        ∃ xs' hostNext', evacuateList depth j xs hostNext = some (xs', hostNext') ∧ SValListEquiv xs xs'
    | [], _, hostNext, _, _ => ⟨[], hostNext, rfl, trivial⟩
    | x :: xs, depth, hostNext, hno, hdep => by
        simp only [hasClosureList, Bool.or_eq_false_iff] at hno
        simp only [svalDepthList] at hdep
        have hdx : depth + svalDepth x ≤ MAX_EVAC_DEPTH := by omega
        have hdr : depth + svalDepthList xs ≤ MAX_EVAC_DEPTH := by omega
        obtain ⟨x', n1, hex, heqx⟩ := evac_preserves_logical_value j x depth hostNext hno.1 hdx
        obtain ⟨xs', n2, her, heqr⟩ := evac_preserves_logical_value_list j xs depth n1 hno.2 hdr
        refine ⟨x' :: xs', n2, ?_, ⟨heqx, heqr⟩⟩
        unfold evacuateList
        simp [hex, her]

  theorem evac_preserves_logical_value_map (j : JitSpan) :
      ∀ (kvs : List (SVal × SVal)) (depth hostNext : Nat),
        hasClosureMap kvs = false →
        depth + svalDepthMap kvs ≤ MAX_EVAC_DEPTH →
        ∃ kvs' hostNext', evacuateMap depth j kvs hostNext = some (kvs', hostNext') ∧ SValMapEquiv kvs kvs'
    | [], _, hostNext, _, _ => ⟨[], hostNext, rfl, trivial⟩
    | (k, v) :: kvs, depth, hostNext, hno, hdep => by
        simp only [hasClosureMap, Bool.or_eq_false_iff] at hno
        simp only [svalDepthMap] at hdep
        have hdk : depth + svalDepth k ≤ MAX_EVAC_DEPTH := by omega
        have hdv : depth + svalDepth v ≤ MAX_EVAC_DEPTH := by omega
        have hdr : depth + svalDepthMap kvs ≤ MAX_EVAC_DEPTH := by omega
        obtain ⟨k', n1, hek, heqk⟩ := evac_preserves_logical_value j k depth hostNext hno.1.1 hdk
        obtain ⟨v', n2, hev, heqv⟩ := evac_preserves_logical_value j v depth n1 hno.1.2 hdv
        obtain ⟨r', n3, her, heqr⟩ := evac_preserves_logical_value_map j kvs depth n2 hno.2 hdr
        refine ⟨(k', v') :: r', n3, ?_, ⟨heqk, heqv, heqr⟩⟩
        unfold evacuateMap
        simp [hek, hev, her]
end


/-! ============================================================================
    PART B.4: Sandbox TLS `gs:[320]` Trap-Unwind Safety (`rt_b_xa_jit_sandbox`)
    ============================================================================ -/

/-- Exact TLS `gs:[320]` mode encoding in `src/xa_air_rt*.aln`:
    `0 = none`, `1 = compile/evac`, `2 = exec`, `3 = xa-try`. -/
inductive SbMode where
  | none        -- gs:[320] = 0
  | compileEvac -- gs:[320] = 1
  | exec        -- gs:[320] = 2
  | tryCatch    -- gs:[320] = 3
  deriving DecidableEq, Repr

@[simp] def sbModeCode : SbMode → Nat
  | .none        => 0
  | .compileEvac => 1
  | .exec        => 2
  | .tryCatch    => 3

/-- Observable outcome of a sandboxed JIT invocation. -/
inductive SbOutcome where
  | running
  | returnedOk (val : SVal)
  | returnedErr (msg : String)
  | hostCrashed (exitCode : Nat)

/-- Machine-level TLS & JIT-mapping state of `rt_b_xa_jit_sandbox` (`src/xa_air_rt*.aln`). -/
structure SandboxState where
  gs320     : SbMode     -- TLS gs:[320] trap-handler mode
  jitMapped : Bool       -- TLS gs:[400] != 0 (32 MiB W^X JIT region currently mapped)
  memCapOn  : Bool       -- r13 capped to sandbox memory budget (active in mode 2)
  locksMask : Nat        -- TLS gs:[432] held spinlock bitmask (rt_perm_lock=1, rt_sym_lock=2)
  evacDepth : Nat        -- TLS gs:[448] evacuation recursion depth counter
  outcome   : SbOutcome

/-- Exact transition of `rt_fatal` → `rt_sb_unwind_cstr` → `rt_sb_catch` (`src/xa_air_rt*.aln`). -/
@[simp] def sandboxTrap (st : SandboxState) (msg : String) : SandboxState :=
  match st.gs320 with
  | .none =>
      -- `gs:[320] == 0`: prints LispError + backtrace and executes `sys_exit_group(1)`
      { st with outcome := .hostCrashed 1 }
  | .compileEvac =>
      -- `gs:[320] == 1`: unwinds to `rt_sb_catch`, clears `gs:[320] := 0`, unlocks `gs:[432..464]`,
      -- unmaps 32 MiB JIT region (`gs:[400] := 0`), and returns `#(err msg)`
      { gs320     := .none
        jitMapped := false
        memCapOn  := st.memCapOn
        locksMask := 0
        evacDepth := 0
        outcome   := .returnedErr msg }
  | .exec =>
      -- `gs:[320] == 2`: restores `r13` (`memCapOn := false`), clears `gs:[320] := 0`, unlocks
      -- `gs:[432..464]`, unmaps 32 MiB JIT region, and returns `#(err msg)`
      { gs320     := .none
        jitMapped := false
        memCapOn  := false
        locksMask := 0
        evacDepth := 0
        outcome   := .returnedErr msg }
  | .tryCatch =>
      -- `gs:[320] == 3`: unwinds to `rt_try_catch`, clears `gs:[320] := 0`, unlocks `gs:[432..464]`
      { gs320     := .none
        jitMapped := st.jitMapped
        memCapOn  := st.memCapOn
        locksMask := 0
        evacDepth := 0
        outcome   := .returnedErr msg }

/-- Combined post-execution evacuation & unmap step in `rt_b_xa_jit_sandbox`
    (`src/xa_air_rt*.aln`). -/
@[simp] def sandboxEvacuateAndUnmap (st : SandboxState) (j : JitSpan)
    (v : SVal) (hostNext : Nat) : SandboxState :=
  match evacuateVal 0 j v hostNext with
  | some (v', _) =>
      { gs320     := .none
        jitMapped := false
        memCapOn  := false
        locksMask := 0
        evacDepth := 0
        outcome   := .returnedOk v' }
  | none =>
      let msg := if hasClosure v then "Cannot return closure from JIT/sandbox"
                 else "Maximum recursion depth exceeded"
      sandboxTrap st msg

/-- Main Theorem B6: When `gs:[320] = 1` (`SbMode.compileEvac`) during evacuation, ANY trap
    (such as closure rejection during `rt_jit_evacuate_val`) transitions cleanly to `rt_sb_catch`,
    unmaps the 32 MiB JIT region (`jitMapped' = false`), restores `gs:[320] = 0`, releases held
    locks/depth counters, and returns `#(err ...)` without crashing the host! -/
theorem evac_trap_with_gs320_mode1_unmaps_jit (st : SandboxState) (j : JitSpan)
    (v : SVal) (hostNext : Nat)
    (hMode : st.gs320 = .compileEvac)
    (hClo  : hasClosure v = true) :
    let st' := sandboxEvacuateAndUnmap st j v hostNext
    st'.jitMapped = false ∧
    sbModeCode st'.gs320 = 0 ∧
    st'.locksMask = 0 ∧
    st'.evacDepth = 0 ∧
    st'.outcome = .returnedErr "Cannot return closure from JIT/sandbox" ∧
    (∀ code, st'.outcome ≠ .hostCrashed code) := by
  have hevac : evacuateVal 0 j v hostNext = none := evac_rejects_closure_anywhere 0 j v hostNext hClo
  simp only [sandboxEvacuateAndUnmap, hevac, hClo, reduceIte, sandboxTrap, hMode, sbModeCode]
  refine .intro trivial (.intro trivial (.intro trivial (.intro trivial (.intro trivial ?_)))); intro code h; cases h

/-- Main Theorem B7 (Counterexample): If `gs:[320]` were prematurely cleared to `0` (`SbMode.none`)
    before evacuation, a closure trap during evacuation terminates the host process (`hostCrashed 1`)
    and leaks the mapped 32 MiB JIT region (`jitMapped' = true`)! -/
theorem evac_trap_with_gs320_mode0_crashes_host (j : JitSpan) (hostNext : Nat) :
    let st0 : SandboxState :=
      { gs320     := .none
        jitMapped := true
        memCapOn  := false
        locksMask := 0
        evacDepth := 0
        outcome   := .running }
    let v : SVal := .clo (j.base + 64)
    let st' := sandboxEvacuateAndUnmap st0 j v hostNext
    sbModeCode st0.gs320 = 0 ∧
    st'.outcome = .hostCrashed 1 ∧
    st'.jitMapped = true := by
  have hevac : evacuateVal 0 j (.clo (j.base + 64)) hostNext = none := by unfold evacuateVal; rfl
  simp [sandboxEvacuateAndUnmap, hevac, sandboxTrap, sbModeCode]

/-- Main Theorem B8: When `gs:[320] = 2` (`SbMode.exec`), any fuel/memory/runtime trap cleanly
    restores `r13` (`memCapOn' = false`), unmaps the 32 MiB JIT region (`jitMapped' = false`),
    resets `gs:[320] = 0`, unlocks spinlocks, and returns `#(err msg)`. -/
theorem exec_trap_with_gs320_mode2_unmaps_jit_and_restores_memcap
    (st : SandboxState) (msg : String)
    (hMode : st.gs320 = .exec) :
    let st' := sandboxTrap st msg
    st'.jitMapped = false ∧
    st'.memCapOn = false ∧
    sbModeCode st'.gs320 = 0 ∧
    st'.locksMask = 0 ∧
    st'.evacDepth = 0 ∧
    st'.outcome = .returnedErr msg := by simp [sandboxTrap, hMode, sbModeCode]


/-! ============================================================================
    PART B.5: AF_UNIX FD Table Isolation (`rt_unix_fd_tab`)
    ============================================================================ -/

/-- `rt_unix_fd_tab` (`src/xa_air_rt*.aln, 7513-7826`) together with the set of
    host-owned file descriptors (`stdin=0`, `stdout=1`, `stderr=2`, open host files). -/
structure UnixFdTab where
  tab     : Nat → Bool
  hostFds : Nat → Prop

/-- Core AF_UNIX FD table isolation invariant: no host FD is ever marked active in `rt_unix_fd_tab`. -/
@[simp] def UnixFdTabInv (u : UnixFdTab) : Prop :=
  ∀ fd : Nat, u.hostFds fd → u.tab fd = false

/-- Exact `rt_ux_fd_chk` bounds & membership check (`src/xa_air_rt*.aln`) on signed
    61-bit fixnum `fd : Int` (rejecting negative FDs and FDs ≥ 4096). -/
@[simp] def unixFdCheck (tab : Nat → Bool) (fd : Int) : Bool :=
  if 0 ≤ fd ∧ fd < (MAX_UNIX_FD : Int) then tab fd.toNat else false

/-- Kernel syscall emitted by an AF_UNIX socket operation (only if `rt_ux_fd_chk` passes). -/
inductive UnixSyscall where
  | close (fd : Nat)
  | sendto (fd : Nat) (data : String)
  | readLine (fd : Nat)
  | accept4 (fd : Nat)
  deriving DecidableEq, Repr

/-- Target FD touched by a `UnixSyscall`. -/
@[simp] def UnixSyscall.targetFd : UnixSyscall → Nat
  | .close fd      => fd
  | .sendto fd _   => fd
  | .readLine fd   => fd
  | .accept4 fd    => fd

/-- Result of an AF_UNIX builtin: updated `rt_unix_fd_tab` and optional kernel syscall executed. -/
structure UnixOpResult where
  tab'    : Nat → Bool
  syscall : Option UnixSyscall

/-- Set a slot in `rt_unix_fd_tab` (`rt_ux_fd_set`: no-op unless `0 ≤ fd < 4096`). -/
@[simp] def unixFdSet (tab : Nat → Bool) (fd : Int) : Nat → Bool :=
  if 0 ≤ fd ∧ fd < (MAX_UNIX_FD : Int) then
    fun k => if k == fd.toNat then true else tab k
  else tab

/-- Clear a slot in `rt_unix_fd_tab` (`rt_ux_fd_clr`: no-op unless `0 ≤ fd < 4096`). -/
@[simp] def unixFdClr (tab : Nat → Bool) (fd : Int) : Nat → Bool :=
  if 0 ≤ fd ∧ fd < (MAX_UNIX_FD : Int) then
    fun k => if k == fd.toNat then false else tab k
  else tab

/-- `rt_b_unix_close` (`src/xa_air_rt*.aln`). -/
@[simp] def unixClose (tab : Nat → Bool) (fd : Int) : UnixOpResult :=
  if unixFdCheck tab fd then
    { tab' := unixFdClr tab fd, syscall := some (.close fd.toNat) }
  else
    { tab' := tab, syscall := none }

/-- `rt_b_unix_write` (`src/xa_air_rt*.aln`). -/
@[simp] def unixWrite (tab : Nat → Bool) (fd : Int) (data : String) : UnixOpResult :=
  if unixFdCheck tab fd then
    { tab' := tab, syscall := some (.sendto fd.toNat data) }
  else
    { tab' := tab, syscall := none }

/-- `rt_b_unix_read_line` (`src/xa_air_rt*.aln`). -/
@[simp] def unixReadLine (tab : Nat → Bool) (fd : Int) : UnixOpResult :=
  if unixFdCheck tab fd then
    { tab' := tab, syscall := some (.readLine fd.toNat) }
  else
    { tab' := tab, syscall := none }

/-- `rt_b_unix_accept` (`src/xa_air_rt*.aln`). -/
@[simp] def unixAccept (tab : Nat → Bool) (fd : Int) (acceptedFd : Option Int) : UnixOpResult :=
  if unixFdCheck tab fd then
    let nextTab := match acceptedFd with
      | some nfd => unixFdSet tab nfd
      | none     => tab
    { tab' := nextTab, syscall := some (.accept4 fd.toNat) }
  else
    { tab' := tab, syscall := none }

private theorem unixFdCheck_true_iff (tab : Nat → Bool) (fd : Int) :
    unixFdCheck tab fd = true ↔ (0 ≤ fd ∧ fd < MAX_UNIX_FD ∧ tab fd.toNat = true) := by
  unfold unixFdCheck; split
  · next h =>
    exact ⟨fun ht => ⟨h.1, h.2, ht⟩, fun ⟨_, _, ht⟩ => ht⟩
  · next h =>
    constructor; . intro hf; cases hf
    · rintro ⟨h1, h2, _⟩; exact False.elim (h ⟨h1, h2⟩)

/-- Main Theorem B9: AF_UNIX FD Table Isolation.
    Under `UnixFdTabInv u`, `unixClose`, `unixWrite`, `unixReadLine`, and `unixAccept` ONLY
    execute kernel syscalls when `0 ≤ fd < 4096 ∧ u.tab fd.toNat = true`, and NEVER execute
    any syscall on a host FD, negative FD, or out-of-range FD `≥ 4096`! -/
theorem unix_fd_ops_never_touch_host_fds (u : UnixFdTab) (hInv : UnixFdTabInv u)
    (fd : Int) (data : String) (acceptedFd : Option Int) :
    (∀ sys, (unixClose u.tab fd).syscall = some sys →
        0 ≤ fd ∧ fd < MAX_UNIX_FD ∧ u.tab sys.targetFd = true ∧ ¬ u.hostFds sys.targetFd) ∧
    (∀ sys, (unixWrite u.tab fd data).syscall = some sys →
        0 ≤ fd ∧ fd < MAX_UNIX_FD ∧ u.tab sys.targetFd = true ∧ ¬ u.hostFds sys.targetFd) ∧
    (∀ sys, (unixReadLine u.tab fd).syscall = some sys →
        0 ≤ fd ∧ fd < MAX_UNIX_FD ∧ u.tab sys.targetFd = true ∧ ¬ u.hostFds sys.targetFd) ∧
    (∀ sys, (unixAccept u.tab fd acceptedFd).syscall = some sys →
        0 ≤ fd ∧ fd < MAX_UNIX_FD ∧ u.tab sys.targetFd = true ∧ ¬ u.hostFds sys.targetFd) := by
  have hAux : unixFdCheck u.tab fd = true →
      0 ≤ fd ∧ fd < MAX_UNIX_FD ∧ u.tab fd.toNat = true ∧ ¬ u.hostFds fd.toNat := by
    intro hchk
    obtain ⟨h0, hlt, htab⟩ := (unixFdCheck_true_iff u.tab fd).mp hchk
    refine .intro h0 (.intro hlt (.intro htab ?_)); intro hHost; have hFalse := hInv fd.toNat hHost; rw [hFalse] at htab
    cases htab
  refine .intro ?_ (.intro ?_ (.intro ?_ ?_))
  · intro sys hsys
    unfold unixClose at hsys; split at hsys
    · next hchk =>
      cases hsys; exact hAux hchk
    . cases hsys
  · intro sys hsys
    unfold unixWrite at hsys; split at hsys
    · next hchk =>
      cases hsys; exact hAux hchk
    . cases hsys
  · intro sys hsys
    unfold unixReadLine at hsys; split at hsys
    · next hchk =>
      cases hsys; exact hAux hchk
    . cases hsys
  · intro sys hsys
    unfold unixAccept at hsys; split at hsys
    · next hchk =>
      cases hsys; exact hAux hchk
    . cases hsys

/-- Main Theorem B10: Concrete Stdio (`0`/`1`/`2`) & Negative FD Protection.
    When `stdin (0)`, `stdout (1)`, `stderr (2)` belong to `hostFds`, NO AF_UNIX operation
    can ever close, write, read, or accept on `0`, `1`, `2`, or ANY negative FD `fd < 0`! -/
theorem unix_fd_ops_never_touch_stdio_or_negative (u : UnixFdTab) (hInv : UnixFdTabInv u)
    (hStdio : u.hostFds 0 ∧ u.hostFds 1 ∧ u.hostFds 2)
    (fd : Int) (data : String) (acceptedFd : Option Int)
    (hBad : fd < 0 ∨ fd = 0 ∨ fd = 1 ∨ fd = 2) :
    (unixClose u.tab fd).syscall = none ∧
    (unixWrite u.tab fd data).syscall = none ∧
    (unixReadLine u.tab fd).syscall = none ∧
    (unixAccept u.tab fd acceptedFd).syscall = none := by
  have hFalse : unixFdCheck u.tab fd = false := by
    cases hchk : unixFdCheck u.tab fd with
    | false => rfl
    | true =>
      obtain ⟨h0, _, htab⟩ := (unixFdCheck_true_iff u.tab fd).mp hchk
      rcases hBad with hneg | rfl | rfl | rfl; (. omega); . have := hInv 0 hStdio.1; simp [this] at htab
      (. have := hInv 1 hStdio.2.1; simp [this] at htab); . have := hInv 2 hStdio.2.2; simp [this] at htab
  simp only [unixClose, unixWrite, unixReadLine, unixAccept, hFalse, Bool.false_eq_true, reduceIte, and_self]

/-- Main Theorem B11: Preservation of `UnixFdTabInv` across `unixClose` and registering a fresh
    kernel socket FD (`¬ u.hostFds newFd.toNat`). -/
theorem unix_fd_tab_invariant_preserved (u : UnixFdTab) (hInv : UnixFdTabInv u)
    (fd newFd : Int) (hFresh : 0 ≤ newFd → ¬ u.hostFds newFd.toNat) :
    UnixFdTabInv { u with tab := (unixClose u.tab fd).tab' } ∧
    UnixFdTabInv { u with tab := unixFdSet u.tab newFd } := by
  constructor
  · intro k hk
    unfold unixClose; split
    · unfold unixFdClr
      split
      · simp only
        split; (. rfl); . exact hInv k hk
      . exact hInv k hk
    . exact hInv k hk
  · intro k hk
    unfold unixFdSet; split
    · next hrange =>
      simp only; by_cases heq : k = newFd.toNat; . subst heq; exact False.elim (hFresh hrange.1 hk)
      . simp [heq, hInv k hk]
    . exact hInv k hk

end AlienActorSandboxProofs

/-! ============================================================================
    AXIOM AUDIT (must depend ONLY on standard Lean 4 kernel axioms:
    `propext`, `Quot.sound`, `Classical.choice`, or none — ZERO `sorryAx`, ZERO custom axioms)
    ============================================================================ -/

#print axioms AlienActorSandboxProofs.onlyRegions_mono
#print axioms AlienActorSandboxProofs.onlyRegionsList_mono
#print axioms AlienActorSandboxProofs.onlyRegionsMap_mono
#print axioms AlienActorSandboxProofs.valEquiv_refl
#print axioms AlienActorSandboxProofs.valListEquiv_refl
#print axioms AlienActorSandboxProofs.valMapEquiv_refl
#print axioms AlienActorSandboxProofs.valEquiv_symm
#print axioms AlienActorSandboxProofs.valListEquiv_symm
#print axioms AlienActorSandboxProofs.valMapEquiv_symm
#print axioms AlienActorSandboxProofs.valEquiv_trans
#print axioms AlienActorSandboxProofs.valListEquiv_trans
#print axioms AlienActorSandboxProofs.valMapEquiv_trans
#print axioms AlienActorSandboxProofs.valEquiv_equivalence
#print axioms AlienActorSandboxProofs.frameHeader_bit62_roundtrip
#print axioms AlienActorSandboxProofs.remote_tcp_rejects_frame_over_16MiB
#print axioms AlienActorSandboxProofs.decode_rejects_depth_over_256
#print axioms AlienActorSandboxProofs.remote_decode_forbids_opcode10
#print axioms AlienActorSandboxProofs.remote_decode_forbids_opcode10_list
#print axioms AlienActorSandboxProofs.remote_decode_forbids_opcode10_map
#print axioms AlienActorSandboxProofs.decodeWire_allBigCanonical
#print axioms AlienActorSandboxProofs.decodeWireList_allBigCanonical
#print axioms AlienActorSandboxProofs.decodeWireMap_allBigCanonical
#print axioms AlienActorSandboxProofs.decoded_bigint_canonical
#print axioms AlienActorSandboxProofs.decode_remote_strict_actor_isolation
#print axioms AlienActorSandboxProofs.decode_remote_strict_actor_isolation_list
#print axioms AlienActorSandboxProofs.decode_remote_strict_actor_isolation_map
#print axioms AlienActorSandboxProofs.actor_local_send_heap_isolation
#print axioms AlienActorSandboxProofs.encode_decode_preserves_value
#print axioms AlienActorSandboxProofs.evac_rejects_depth_over_256
#print axioms AlienActorSandboxProofs.evac_rejects_closure_anywhere
#print axioms AlienActorSandboxProofs.evac_rejects_closure_anywhere_list
#print axioms AlienActorSandboxProofs.evac_rejects_closure_anywhere_map
#print axioms AlienActorSandboxProofs.evac_zero_jit_pointers
#print axioms AlienActorSandboxProofs.evac_zero_jit_pointers_list
#print axioms AlienActorSandboxProofs.evac_zero_jit_pointers_map
#print axioms AlienActorSandboxProofs.evac_unmap_safe
#print axioms AlienActorSandboxProofs.evac_preserves_logical_value
#print axioms AlienActorSandboxProofs.evac_preserves_logical_value_list
#print axioms AlienActorSandboxProofs.evac_preserves_logical_value_map
#print axioms AlienActorSandboxProofs.evac_trap_with_gs320_mode1_unmaps_jit
#print axioms AlienActorSandboxProofs.evac_trap_with_gs320_mode0_crashes_host
#print axioms AlienActorSandboxProofs.exec_trap_with_gs320_mode2_unmaps_jit_and_restores_memcap
#print axioms AlienActorSandboxProofs.unix_fd_ops_never_touch_host_fds
#print axioms AlienActorSandboxProofs.unix_fd_ops_never_touch_stdio_or_negative
#print axioms AlienActorSandboxProofs.unix_fd_tab_invariant_preserved
