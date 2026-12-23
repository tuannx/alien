/- AlienWeb + AlienMVC Wave 6 safety models for docs/ALIEN-WEB-WAVE6-DESIGN.md §6.2 (W6-M1 .. W6-M7).
   Init only (no Mathlib), 0 sorry, 0 admit, 0 custom axioms. These are abstract executable
   specifications of the pure decision cores, not extracted Alien code. Cryptographic primitives
   (HMAC-SHA256, SHA-256), the OS TCP stack, the filesystem and actor mailbox serialization are
   boundary assumptions stated next to each model; the proofs concern the composition of their
   pure results. -/
namespace AlienWebWave6Safety
/-! ## W6-M1. SSRF IP classifier soundness (`lib/web/webhook_core.aln`, `lib/cidr.aln`)

Addresses are naturals (IPv4 < 2^32, IPv6 < 2^128). The classifier is a first-match table of
non-global CIDR blocks; anything unmatched is `global`. IPv4-mapped IPv6 (`::ffff:0:0/96`) is
unwrapped before classification and `extraBlockedCidrs` is checked against BOTH the raw and the
unwrapped address. Boundary assumption: the OS TCP stack connects to the IP literal it is given. -/
namespace SsrfIpClassifierSoundness
inductive Ip where
  | v4 (a : Nat)
  | v6 (a : Nat)
  deriving DecidableEq
structure Cidr where
  isV6 : Bool
  base : Nat
  len : Nat
  deriving DecidableEq
def Cidr.contains (c : Cidr) : Ip → Bool
  | .v4 a => !c.isV6 && decide (c.len ≤ 32) && a / 2 ^ (32 - c.len) == c.base / 2 ^ (32 - c.len)
  | .v6 a => c.isV6 && decide (c.len ≤ 128) && a / 2 ^ (128 - c.len) == c.base / 2 ^ (128 - c.len)
def ip4 (a b c d : Nat) : Nat := ((a * 256 + b) * 256 + c) * 256 + d
def net4 (a b c d len : Nat) : Cidr := ⟨false, ip4 a b c d, len⟩
-- `net6 h len` is the block whose leading 16-bit group is `h` (rest zero).
def net6 (h len : Nat) : Cidr := ⟨true, h * 2 ^ 112, len⟩
inductive IpClass where
  | global | loopback | privateNet | uniqueLocal | linkLocal | shared | unspecified | thisNetwork
  | multicast | broadcast | reserved | documentation | benchmarking | protocol | nat64 | teredo
  | sixToFour | siteLocal
  deriving DecidableEq
-- IPv4 blocks.
def thisNet4 := net4 0 0 0 0 8
def loop4 := net4 127 0 0 0 8
def rfc1918a := net4 10 0 0 0 8
def rfc1918b := net4 172 16 0 0 12
def rfc1918c := net4 192 168 0 0 16
def cgnat := net4 100 64 0 0 10
def linkLocal4 := net4 169 254 0 0 16
def protocol4 := net4 192 0 0 0 24
def doc4a := net4 192 0 2 0 24
def doc4b := net4 198 51 100 0 24
def doc4c := net4 203 0 113 0 24
def bench4 := net4 198 18 0 0 15
def multicast4 := net4 224 0 0 0 4
def broadcast4 := net4 255 255 255 255 32
def reserved4 := net4 240 0 0 0 4
-- IPv6 blocks.
def unspec6 : Cidr := ⟨true, 0, 128⟩
def loop6 : Cidr := ⟨true, 1, 128⟩
def mapped6 : Cidr := ⟨true, 0xffff * 2 ^ 32, 96⟩
def nat64 : Cidr := ⟨true, 0x64ff9b * 2 ^ 96, 96⟩
def teredo : Cidr := ⟨true, 0x20010000 * 2 ^ 96, 32⟩
def doc6 : Cidr := ⟨true, 0x20010db8 * 2 ^ 96, 32⟩
def sixToFour := net6 0x2002 16
def ula := net6 0xfc00 7
def linkLocal6 := net6 0xfe80 10
def siteLocal6 := net6 0xfec0 10
def multicast6 := net6 0xff00 8
-- Loopback blocks come first; every class in the table is non-global.
def table : List (Cidr × IpClass) :=
  [(loop4, .loopback), (loop6, .loopback),
   (thisNet4, .thisNetwork), (rfc1918a, .privateNet), (rfc1918b, .privateNet),
   (rfc1918c, .privateNet), (cgnat, .shared), (linkLocal4, .linkLocal), (protocol4, .protocol),
   (doc4a, .documentation), (doc4b, .documentation), (doc4c, .documentation),
   (bench4, .benchmarking), (multicast4, .multicast), (broadcast4, .broadcast),
   (reserved4, .reserved),
   (unspec6, .unspecified), (nat64, .nat64), (teredo, .teredo), (doc6, .documentation),
   (sixToFour, .sixToFour), (ula, .uniqueLocal), (linkLocal6, .linkLocal),
   (siteLocal6, .siteLocal), (multicast6, .multicast)]
def classifyIn : List (Cidr × IpClass) → Ip → IpClass
  | [], _ => .global
  | (c, k) :: r, ip => if c.contains ip then k else classifyIn r ip
def classify (ip : Ip) : IpClass := classifyIn table ip
-- `cidr/ip-unwrap-mapped`: `::ffff:a.b.c.d` becomes `a.b.c.d`.
def unwrap : Ip → Ip
  | .v4 a => .v4 a
  | .v6 a => if mapped6.contains (.v6 a) then .v4 (a % 2 ^ 32) else .v6 a
def mapped (x : Nat) : Ip := .v6 (0xffff * 2 ^ 32 + x)
structure Policy where
  allowHttpForTest : Bool := false
  allowLoopbackForTest : Bool := false
  envLoopbackGate : Bool := false
  extraBlocked : List Cidr := []
-- The test-only gate needs all three switches and then unlocks only `loopback`.
def loopbackUnlocked (p : Policy) : Bool :=
  p.allowLoopbackForTest && p.allowHttpForTest && p.envLoopbackGate
def classAllowed (p : Policy) (k : IpClass) : Bool :=
  k == .global || (k == .loopback && loopbackUnlocked p)
def extraHit (p : Policy) (ip : Ip) : Bool :=
  p.extraBlocked.any fun c => c.contains ip || c.contains (unwrap ip)
-- `webhook-ssrf-ip-allowed-p`.
def ipAllowed (p : Policy) (ip : Ip) : Bool :=
  classAllowed p (classify (unwrap ip)) && !extraHit p ip
theorem classifyIn_sound {tbl : List (Cidr × IpClass)} {ip : Ip} {k : IpClass}
    (h : classifyIn tbl ip = k) (hk : k ≠ .global) : ∃ e ∈ tbl, e.2 = k ∧ e.1.contains ip = true := by
  induction tbl with
  | nil => exact absurd h.symm hk
  | cons e r ih =>
    obtain ⟨c, k'⟩ := e
    simp only [classifyIn] at h; by_cases hc : c.contains ip = true
    . rw [ite_eq_left hc] at h; exact (.intro ((c, k')) (.intro (List.mem_cons_self ..) (.intro h hc)))
    · rw [ite_eq_right hc] at h
      obtain ⟨e, he, h1, h2⟩ := ih h
      exact ⟨e, List.mem_cons_of_mem _ he, h1, h2⟩
theorem classifyIn_nonglobal {tbl : List (Cidr × IpClass)} {ip : Ip}
    (hall : ∀ e ∈ tbl, e.2 ≠ .global) {e : Cidr × IpClass} (he : e ∈ tbl)
    (hc : e.1.contains ip = true) : classifyIn tbl ip ≠ .global := by
  induction tbl with
  | nil => cases he
  | cons x r ih =>
    obtain ⟨c, k⟩ := x
    simp only [classifyIn]; by_cases hx : c.contains ip = true
    · rw [ite_eq_left hx]; exact hall (c, k) (List.mem_cons_self ..)
    · rw [ite_eq_right hx]
      cases List.mem_cons.mp he with
      | inl heq => subst heq; exact absurd hc hx
      | inr hr => exact ih (fun e' h' => hall e' (List.mem_cons_of_mem _ h')) hr
theorem table_nonglobal : ∀ e ∈ table, e.2 ≠ .global := by decide
theorem table_loopback_entries : table.filter (fun e => e.2 == .loopback) = [(loop4, .loopback), (loop6, .loopback)] := by
  decide +kernel
theorem classify_loopback {ip : Ip} (h : classify ip = .loopback) :
    loop4.contains ip = true ∨ loop6.contains ip = true := by
  obtain ⟨e, he, hk, hc⟩ := classifyIn_sound h (by decide)
  have hf : e ∈ table.filter (fun e => e.2 == .loopback) := List.mem_filter.mpr ⟨he, by simp [hk]⟩
  rw [table_loopback_entries] at hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl; (. exact Or.inl hc); (. exact Or.inr hc)
-- Core blocking lemma for every non-loopback table entry, under EVERY policy (including test policies).
theorem blocked_of_entry {p : Policy} {ip : Ip} {e : Cidr × IpClass} (he : e ∈ table)
    (hc : e.1.contains ip = true) (hun : unwrap ip = ip)
    (hl4 : loop4.contains ip = false) (hl6 : loop6.contains ip = false) : ipAllowed p ip = false := by
  have hng : classify ip ≠ .global := classifyIn_nonglobal table_nonglobal he hc
  have hnl : classify ip ≠ .loopback := fun h => by
    rcases classify_loopback h with h' | h'; (. rw [hl4] at h'; cases h'); (. rw [hl6] at h'; cases h')
  simp only [ipAllowed, classAllowed, hun, Bool.and_eq_false_iff]; left
  have h1 : (classify ip == IpClass.global) = false := by simpa using hng
  (have h2 : (classify ip == IpClass.loopback) = false := by simpa using hnl); simp [h1, h2]
theorem loopback_blocked {p : Policy} {ip : Ip} (hpol : loopbackUnlocked p = false)
    (hc : loop4.contains ip = true ∨ loop6.contains ip = true) (hun : unwrap ip = ip) :
    ipAllowed p ip = false := by
  have hng : classify ip ≠ .global := by
    rcases hc with h | h; (. exact classifyIn_nonglobal table_nonglobal (e := (loop4, .loopback)) (by decide +kernel) h)
    · exact classifyIn_nonglobal table_nonglobal (e := (loop6, .loopback)) (by decide) h
  have h1 : (classify ip == IpClass.global) = false := by simpa using hng
  simp [ipAllowed, classAllowed, hun, h1, hpol]
theorem unwrap_v4 (a : Nat) : unwrap (.v4 a) = .v4 a := rfl
theorem unwrap_v6_of_not_mapped {a : Nat} (h : a / 2 ^ 32 ≠ 0xffff) : unwrap (.v6 a) = .v6 a := by
  simp only [unwrap, mapped6, Cidr.contains]
  have : (a / 2 ^ (128 - 96) == 0xffff * 2 ^ 32 / 2 ^ (128 - 96)) = false := by
    simp only [beq_eq_false_iff_ne]; simpa using h
  simp [this]
theorem unwrap_mapped {x : Nat} (hx : x < 2 ^ 32) : unwrap (mapped x) = .v4 x := by
  simp only [mapped, unwrap, mapped6, Cidr.contains]; have h1 : (0xffff * 2 ^ 32 + x) / 2 ^ 32 = 0xffff := by omega
  (have h2 : (0xffff * 2 ^ 32 + x) % 2 ^ 32 = x := by omega); simp [h1, h2]
/-! ### Headline blocks (every policy unless noted) -/
theorem blocks_loopback_v4 (p : Policy) (a : Nat) (hpol : loopbackUnlocked p = false)
    (h : loop4.contains (.v4 a) = true) : ipAllowed p (.v4 a) = false :=
  loopback_blocked hpol (Or.inl h) rfl
theorem blocks_loopback_v6 (p : Policy) (hpol : loopbackUnlocked p = false) :
    ipAllowed p (.v6 1) = false :=
  loopback_blocked hpol (Or.inr (by decide +kernel)) (unwrap_v6_of_not_mapped (by decide +kernel))
-- Even the fully unlocked test policy never unlocks anything but loopback.
theorem test_gate_unlocks_only_loopback (p : Policy) (ip : Ip) (h : ipAllowed p ip = true) :
    classify (unwrap ip) = .global ∨ (classify (unwrap ip) = .loopback ∧ p.allowLoopbackForTest = true ∧
      p.allowHttpForTest = true ∧ p.envLoopbackGate = true) := by
  simp only [ipAllowed, classAllowed, loopbackUnlocked, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  rcases h.1 with h1 | ⟨h1, ⟨⟨h2, h3⟩, h4⟩⟩
  (. exact Or.inl h1); (. exact Or.inr (.intro h1 (.intro h2 (.intro h3 h4))))
-- Shared shape of the IPv4 non-loopback range theorems.
theorem blocks_v4_entry {p : Policy} {a : Nat} {c : Cidr} {k : IpClass} (he : (c, k) ∈ table)
    (hc : c.contains (.v4 a) = true) (hl : loop4.contains (.v4 a) = false) : ipAllowed p (.v4 a) = false :=
  blocked_of_entry (e := (c, k)) he hc rfl hl (by simp [loop6, Cidr.contains])
theorem blocks_this_network (p : Policy) (a : Nat) (h : thisNet4.contains (.v4 a) = true) :
    ipAllowed p (.v4 a) = false :=
  blocks_v4_entry (k := .thisNetwork) (by decide +kernel) h (by
    simp [thisNet4, net4, ip4, loop4, Cidr.contains] at h ⊢; omega)
theorem blocks_rfc1918_10 (p : Policy) (a : Nat) (h : rfc1918a.contains (.v4 a) = true) :
    ipAllowed p (.v4 a) = false :=
  blocks_v4_entry (k := .privateNet) (by decide +kernel) h (by
    simp [rfc1918a, net4, ip4, loop4, Cidr.contains] at h ⊢; omega)
theorem blocks_rfc1918_172 (p : Policy) (a : Nat) (h : rfc1918b.contains (.v4 a) = true) :
    ipAllowed p (.v4 a) = false :=
  blocks_v4_entry (k := .privateNet) (by decide +kernel) h (by
    simp [rfc1918b, net4, ip4, loop4, Cidr.contains] at h ⊢; omega)
theorem blocks_rfc1918_192 (p : Policy) (a : Nat) (h : rfc1918c.contains (.v4 a) = true) :
    ipAllowed p (.v4 a) = false :=
  blocks_v4_entry (k := .privateNet) (by decide +kernel) h (by
    simp [rfc1918c, net4, ip4, loop4, Cidr.contains] at h ⊢; omega)
theorem blocks_cgnat (p : Policy) (a : Nat) (h : cgnat.contains (.v4 a) = true) :
    ipAllowed p (.v4 a) = false :=
  blocks_v4_entry (k := .shared) (by decide +kernel) h (by
    simp [cgnat, net4, ip4, loop4, Cidr.contains] at h ⊢; omega)
theorem blocks_link_local_v4 (p : Policy) (a : Nat) (h : linkLocal4.contains (.v4 a) = true) :
    ipAllowed p (.v4 a) = false :=
  blocks_v4_entry (k := .linkLocal) (by decide +kernel) h (by
    simp [linkLocal4, net4, ip4, loop4, Cidr.contains] at h ⊢; omega)
theorem blocks_cloud_metadata (p : Policy) : ipAllowed p (.v4 (ip4 169 254 169 254)) = false :=
  blocks_link_local_v4 p _ (by decide +kernel)
theorem blocks_multicast_v4 (p : Policy) (a : Nat) (h : multicast4.contains (.v4 a) = true) :
    ipAllowed p (.v4 a) = false :=
  blocks_v4_entry (k := .multicast) (by decide +kernel) h (by
    simp [multicast4, net4, ip4, loop4, Cidr.contains] at h ⊢; omega)
theorem blocks_broadcast (p : Policy) : ipAllowed p (.v4 (ip4 255 255 255 255)) = false :=
  blocks_v4_entry (c := broadcast4) (k := .broadcast) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem blocks_reserved_v4 (p : Policy) (a : Nat) (h : reserved4.contains (.v4 a) = true) :
    ipAllowed p (.v4 a) = false :=
  blocks_v4_entry (k := .reserved) (by decide +kernel) h (by
    simp [reserved4, net4, ip4, loop4, Cidr.contains] at h ⊢; omega)
theorem blocks_documentation_v4 (p : Policy) (a : Nat)
    (h : doc4a.contains (.v4 a) = true ∨ doc4b.contains (.v4 a) = true ∨ doc4c.contains (.v4 a) = true) :
    ipAllowed p (.v4 a) = false := by
  rcases h with h | h | h
  · exact blocks_v4_entry (k := .documentation) (by decide) h (by
      simp [doc4a, net4, ip4, loop4, Cidr.contains] at h ⊢; omega)
  · exact blocks_v4_entry (k := .documentation) (by decide) h (by
      simp [doc4b, net4, ip4, loop4, Cidr.contains] at h ⊢; omega)
  · exact blocks_v4_entry (k := .documentation) (by decide) h (by
      simp [doc4c, net4, ip4, loop4, Cidr.contains] at h ⊢; omega)
-- Shared shape of the IPv6 non-loopback range theorems.
theorem blocks_v6_entry {p : Policy} {a : Nat} {c : Cidr} {k : IpClass} (he : (c, k) ∈ table)
    (hc : c.contains (.v6 a) = true) (hm : a / 2 ^ 32 ≠ 0xffff) (hl : a ≠ 1) :
    ipAllowed p (.v6 a) = false :=
  blocked_of_entry (e := (c, k)) he hc (unwrap_v6_of_not_mapped hm) (by simp [loop4, net4, Cidr.contains])
    (by simp [loop6, Cidr.contains]; omega)
theorem blocks_unspecified_v6 (p : Policy) : ipAllowed p (.v6 0) = false :=
  blocks_v6_entry (c := unspec6) (k := .unspecified) (by decide) (by decide) (by decide) (by decide)
theorem blocks_nat64 (p : Policy) (a : Nat) (h : nat64.contains (.v6 a) = true) :
    ipAllowed p (.v6 a) = false := by
  simp [nat64, Cidr.contains] at h
  exact blocks_v6_entry (c := nat64) (k := .nat64) (by decide +kernel) (by simp [nat64, Cidr.contains]; omega)
    (by omega) (by omega)
theorem blocks_teredo (p : Policy) (a : Nat) (h : teredo.contains (.v6 a) = true) :
    ipAllowed p (.v6 a) = false := by
  simp [teredo, Cidr.contains] at h
  exact blocks_v6_entry (c := teredo) (k := .teredo) (by decide +kernel) (by simp [teredo, Cidr.contains]; omega)
    (by omega) (by omega)
theorem blocks_documentation_v6 (p : Policy) (a : Nat) (h : doc6.contains (.v6 a) = true) :
    ipAllowed p (.v6 a) = false := by
  simp [doc6, Cidr.contains] at h
  exact blocks_v6_entry (c := doc6) (k := .documentation) (by decide +kernel) (by simp [doc6, Cidr.contains]; omega)
    (by omega) (by omega)
theorem blocks_6to4 (p : Policy) (a : Nat) (h : sixToFour.contains (.v6 a) = true) :
    ipAllowed p (.v6 a) = false := by
  simp [sixToFour, net6, Cidr.contains] at h
  exact blocks_v6_entry (c := sixToFour) (k := .sixToFour) (by decide +kernel)
    (by simp [sixToFour, net6, Cidr.contains]; omega) (by omega) (by omega)
theorem blocks_ula (p : Policy) (a : Nat) (h : ula.contains (.v6 a) = true) :
    ipAllowed p (.v6 a) = false := by
  simp [ula, net6, Cidr.contains] at h
  exact blocks_v6_entry (c := ula) (k := .uniqueLocal) (by decide +kernel)
    (by simp [ula, net6, Cidr.contains]; omega) (by omega) (by omega)
theorem blocks_link_local_v6 (p : Policy) (a : Nat) (h : linkLocal6.contains (.v6 a) = true) :
    ipAllowed p (.v6 a) = false := by
  simp [linkLocal6, net6, Cidr.contains] at h
  exact blocks_v6_entry (c := linkLocal6) (k := .linkLocal) (by decide +kernel)
    (by simp [linkLocal6, net6, Cidr.contains]; omega) (by omega) (by omega)
theorem blocks_site_local (p : Policy) (a : Nat) (h : siteLocal6.contains (.v6 a) = true) :
    ipAllowed p (.v6 a) = false := by
  simp [siteLocal6, net6, Cidr.contains] at h
  exact blocks_v6_entry (c := siteLocal6) (k := .siteLocal) (by decide +kernel)
    (by simp [siteLocal6, net6, Cidr.contains]; omega) (by omega) (by omega)
theorem blocks_multicast_v6 (p : Policy) (a : Nat) (h : multicast6.contains (.v6 a) = true) :
    ipAllowed p (.v6 a) = false := by
  simp [multicast6, net6, Cidr.contains] at h
  exact blocks_v6_entry (c := multicast6) (k := .multicast) (by decide +kernel)
    (by simp [multicast6, net6, Cidr.contains]; omega) (by omega) (by omega)
/-! ### Mapped IPv4 equivalence and the dual raw + unwrapped denylist -/
-- `::ffff:a.b.c.d` is classified exactly as `a.b.c.d`.
theorem ssrf_ipv4_mapped_equiv (p : Policy) {x : Nat} (hx : x < 2 ^ 32) :
    classify (unwrap (mapped x)) = classify (unwrap (.v4 x)) ∧
      classAllowed p (classify (unwrap (mapped x))) = classAllowed p (classify (unwrap (.v4 x))) := by
  rw [unwrap_mapped hx]; exact ⟨rfl, rfl⟩
-- A mapped address is never more permissive than the IPv4 address it wraps.
theorem mapped_never_more_permissive (p : Policy) {x : Nat} (hx : x < 2 ^ 32)
    (h : ipAllowed p (mapped x) = true) : ipAllowed p (.v4 x) = true := by
  simp only [ipAllowed, extraHit, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
    Bool.or_eq_true, not_or] at h ⊢
  rw [unwrap_mapped hx] at h
  refine ⟨h.1, fun c hc => ?_⟩
  have := (h.2 c hc).2; simp only [unwrap_v4]; exact (.intro this this)
-- An operator IPv4 denylist entry blocks the mapped form, and an IPv6 entry blocks the raw form.
theorem extra_blocked_cidrs_mapped_equiv (p : Policy) {x : Nat} (hx : x < 2 ^ 32) {c : Cidr}
    (hc : c ∈ p.extraBlocked) (hhit : c.contains (.v4 x) = true ∨ c.contains (mapped x) = true) :
    ipAllowed p (mapped x) = false ∧ (c.contains (.v4 x) = true → ipAllowed p (.v4 x) = false) := by
  have hm : extraHit p (mapped x) = true := by
    simp only [extraHit, List.any_eq_true, Bool.or_eq_true]; refine (.intro c (.intro hc ?_)); rcases hhit with h | h
    (. exact Or.inr (by rw [unwrap_mapped hx]; exact h)); (. exact Or.inl h)
  refine ⟨by simp [ipAllowed, hm], fun h4 => ?_⟩
  have : extraHit p (.v4 x) = true := by
    simp only [extraHit, List.any_eq_true, Bool.or_eq_true]; exact ⟨c, hc, Or.inl h4⟩
  simp [ipAllowed, this]
/-! ### All-or-fail over bounded DNS answers and DNS-to-dial refinement -/
-- Stage 2 + 3: `1..16` answers, every one allowed, else the whole delivery fails.
def resolveCheck (p : Policy) (answers : List Ip) : Option (List Ip) :=
  if answers.length = 0 ∨ answers.length > 16 then none
  else if answers.all (ipAllowed p) then some answers else none
theorem ssrf_all_or_fail_sound {p : Policy} {xs ys : List Ip} (h : resolveCheck p xs = some ys) :
    ys = xs ∧ 1 ≤ xs.length ∧ xs.length ≤ 16 ∧ ∀ ip ∈ xs, ipAllowed p ip = true := by
  unfold resolveCheck at h; by_cases hb : xs.length = 0 \/ xs.length > 16; (. rw [ite_eq_left hb] at h; cases h)
  · rw [ite_eq_right hb] at h
    by_cases ha : xs.all (ipAllowed p) = true
    · rw [ite_eq_left ha] at h
      cases h; exact (.intro rfl (.intro (by omega) (.intro (by omega) (List.all_eq_true.mp ha))))
    · rw [ite_eq_right ha] at h; cases h
theorem ssrf_rejects_empty (p : Policy) : resolveCheck p [] = none := by simp [resolveCheck]
theorem ssrf_rejects_over_16 (p : Policy) {xs : List Ip} (h : xs.length > 16) : resolveCheck p xs = none := by
  simp [resolveCheck, h]
theorem ssrf_any_blocked_fails (p : Policy) {xs : List Ip} {ip : Ip} (hm : ip ∈ xs)
    (hb : ipAllowed p ip = false) : resolveCheck p xs = none := by
  cases h : resolveCheck p xs with
  | none => rfl | some ys => have := (ssrf_all_or_fail_sound h).2.2.2 ip hm; rw [hb] at this; cases this
inductive DialState where
  | idle
  | validated (set : List Ip)
  | pinned (set : List Ip) (dial : Ip)
  | dialed (set : List Ip) (dial : Ip)
  | failed
inductive DialEv where
  | dns (answers : List Ip)
  | pick (ip : Ip)
  | connect
-- Exactly one DNS lookup; the dial IP must come from the validated set; any other event fails closed.
def dialStep (p : Policy) : DialState → DialEv → DialState
  | .idle, .dns xs => match resolveCheck p xs with
    | some ys => .validated ys
    | none => .failed
  | .validated s, .pick ip => if ip ∈ s then .pinned s ip else .failed
  | .pinned s ip, .connect => .dialed s ip
  | _, _ => .failed
def dialRun (p : Policy) (s : DialState) (evs : List DialEv) : DialState := evs.foldl (dialStep p) s
def DialInv (p : Policy) : DialState → Prop
  | .idle => True
  | .validated s => ∀ ip ∈ s, ipAllowed p ip = true
  | .pinned s ip => ip ∈ s ∧ ∀ x ∈ s, ipAllowed p x = true
  | .dialed s ip => ip ∈ s ∧ ∀ x ∈ s, ipAllowed p x = true
  | .failed => True
theorem dial_step_inv {p : Policy} {s : DialState} (h : DialInv p s) (e : DialEv) :
    DialInv p (dialStep p s e) := by
  cases s <;> cases e <;> simp only [dialStep, DialInv] at h ⊢
  case idle.dns xs =>
    cases hr : resolveCheck p xs with
    | none => trivial
    | some ys =>
      obtain ⟨rfl, -, -, hall⟩ := ssrf_all_or_fail_sound hr
      exact hall
  case validated.pick s ip =>
    by_cases hm : ip ∈ s
    (. rw [ite_eq_left hm]; exact (.intro hm h)); (. rw [ite_eq_right hm]; trivial)
  case pinned.connect s ip => exact h
theorem dial_run_inv {p : Policy} {s : DialState} (h : DialInv p s) (evs : List DialEv) :
    DialInv p (dialRun p s evs) := by
  induction evs generalizing s with
  | nil => exact h | cons e r ih => exact ih (dial_step_inv h e)
-- Provenance: every carried set is the validated answer of a DNS event already seen in `past`.
def DialProv (p : Policy) (past : List DialEv) : DialState → Prop
  | .validated s => DialEv.dns s ∈ past ∧ resolveCheck p s = some s
  | .pinned s _ => DialEv.dns s ∈ past ∧ resolveCheck p s = some s
  | .dialed s _ => DialEv.dns s ∈ past ∧ resolveCheck p s = some s
  | _ => True
theorem dial_step_prov {p : Policy} {past : List DialEv} {s : DialState} (h : DialProv p past s)
    (e : DialEv) : DialProv p (past ++ [e]) (dialStep p s e) := by
  cases s <;> cases e <;> simp only [dialStep, DialProv] at h ⊢
  case idle.dns xs =>
    cases hr : resolveCheck p xs with
    | none => trivial
    | some ys =>
      obtain ⟨rfl, -⟩ := ssrf_all_or_fail_sound hr
      exact ⟨List.mem_append_right _ (List.mem_singleton_self _), hr⟩
  case validated.pick s ip =>
    by_cases hm : ip ∈ s
    (. rw [ite_eq_left hm]; exact (.intro (List.mem_append_left _ h.1) h.2)); (. rw [ite_eq_right hm]; trivial)
  case pinned.connect s ip => exact ⟨List.mem_append_left _ h.1, h.2⟩
theorem dial_run_prov {p : Policy} (evs : List DialEv) :
    ∀ (past : List DialEv) (s : DialState), DialProv p past s → DialProv p (past ++ evs) (dialRun p s evs) := by
  induction evs with
  | nil => intro past s h; simpa [dialRun] using h
  | cons e r ih => intro past s h; have := ih (past ++ [e]) _ (dial_step_prov h e); simpa [dialRun] using this
-- Refinement: the dialed IP is allowed and is a member of the set `s` validated by the ONE DNS answer
-- event `.dns s` of the run (all-or-fail returns the answer set unchanged).
theorem dial_refines_validated {p : Policy} {evs : List DialEv} {s : List Ip} {ip : Ip}
    (h : dialRun p .idle evs = .dialed s ip) :
    ipAllowed p ip = true ∧ ip ∈ s ∧ DialEv.dns s ∈ evs ∧ resolveCheck p s = some s := by
  have hi := dial_run_inv (p := p) (s := .idle) trivial evs; have hp := dial_run_prov (p := p) evs [] .idle trivial
  rw [h] at hi hp; exact (.intro (hi.2 ip hi.1) (.intro hi.1 (.intro (by simpa using hp.1) hp.2)))
-- Zero second DNS lookup: a DNS answer arriving after validation fails closed.
theorem no_second_dns (p : Policy) (s : DialState) (xs : List Ip) (h : s ≠ .idle) :
    dialStep p s (.dns xs) = .failed := by cases s <;> simp_all [dialStep]
/-! ### Non-vacuity: the classifier is not a blanket deny -/
theorem allows_public_addresses :
    ipAllowed {} (.v4 (ip4 8 8 8 8)) = true ∧ ipAllowed {} (.v6 (0x26064700 * 2 ^ 96 + 0x1111)) = true ∧
      ipAllowed {} (mapped (ip4 8 8 8 8)) = true ∧
      ipAllowed { allowHttpForTest := true, allowLoopbackForTest := true, envLoopbackGate := true }
        (.v4 (ip4 127 0 0 1)) = true ∧
      ipAllowed { extraBlocked := [net4 8 8 8 0 24] } (mapped (ip4 8 8 8 8)) = false := by
  decide +kernel
theorem dial_witness :
    dialRun {} .idle [.dns [.v4 (ip4 8 8 8 8)], .pick (.v4 (ip4 8 8 8 8)), .connect] =
      .dialed [.v4 (ip4 8 8 8 8)] (.v4 (ip4 8 8 8 8)) :=
  rfl
end SsrfIpClassifierSoundness
/-! ## W6-M2. Webhook dual-key replay soundness (`lib/web/webhook_core.aln`)

The signed message is `id "." decimal(t) "." payload`. HMAC-SHA256 and `crypto/ct-eq` are
boundary assumptions: `mac` is an arbitrary function and `ctEq` is byte equality. The theorems
prove freshness and MAC authenticity of an accepted request; replay prevention across the
freshness window and the retry/DLQ horizon is the receiver-side durable deduplication on
`(subscription-scope, X-Alien-Webhook-Id)`, modeled by `receive`. -/
namespace WebhookDualKeyReplaySoundness
abbrev Bytes := List Nat
def dot : Nat := 46
-- Canonical decimal rendering of the timestamp (no sign, no leading zeros).
def decimal (t : Nat) : Bytes :=
  if t < 10 then [48 + t] else decimal (t / 10) ++ [48 + t % 10]
termination_by t
decreasing_by omega
def fromDecimal (l : Bytes) : Nat := l.foldl (fun acc d => acc * 10 + (d - 48)) 0
theorem decimal_digits (t : Nat) : ∀ b ∈ decimal t, 48 ≤ b ∧ b ≤ 57 := by
  induction t using Nat.strongRecOn with
  | _ t ih =>
    unfold decimal; split; (. intro b hb; simp at hb; omega)
    · intro b hb
      simp only [List.mem_append, List.mem_singleton] at hb; rcases hb with hb | hb; (. exact ih _ (by omega) b hb)
      · omega
theorem decimal_roundtrip (t : Nat) : fromDecimal (decimal t) = t := by
  induction t using Nat.strongRecOn with
  | _ t ih =>
    unfold decimal; split; (. simp [fromDecimal])
    · have h := ih (t / 10) (by omega)
      simp only [fromDecimal, List.foldl_append, List.foldl_cons, List.foldl_nil] at h |-; rw [h]; omega
theorem decimal_injective {a b : Nat} (h : decimal a = decimal b) : a = b := by
  have := congrArg fromDecimal h; rwa [decimal_roundtrip, decimal_roundtrip] at this
def idChar (b : Nat) : Bool :=
  (48 ≤ b && b ≤ 57) || (65 ≤ b && b ≤ 90) || (97 ≤ b && b ≤ 122) || b == 95 || b == 45
-- `X-Alien-Webhook-Id`: `1..128` bytes of `[A-Za-z0-9_-]` (so never a `.`).
def validId (wid : Bytes) : Bool := 1 ≤ wid.length && wid.length ≤ 128 && wid.all idChar
def frame (wid : Bytes) (t : Nat) (payload : Bytes) : Bytes := wid ++ dot :: (decimal t ++ dot :: payload)
theorem split_first_dot {a b c d : Bytes} (ha : dot ∉ a) (hc : dot ∉ c)
    (h : a ++ dot :: b = c ++ dot :: d) : a = c ∧ b = d := by
  induction a generalizing c with
  | nil =>
    cases c with
    | nil => simp at h; exact ⟨rfl, h⟩
    | cons x c' =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd (h.1 ▸ List.mem_cons_self ..) hc
  | cons x a' ih =>
    cases c with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd (h.1 ▸ List.mem_cons_self ..) ha
    | cons y c' =>
      simp only [List.cons_append, List.cons.injEq] at h
      have := ih (fun hm => ha (List.mem_cons_of_mem _ hm)) (fun hm => hc (List.mem_cons_of_mem _ hm)) h.2
      exact ⟨by rw [h.1, this.1], this.2⟩
theorem validId_no_dot {wid : Bytes} (h : validId wid = true) : dot ∉ wid := by
  intro hm; simp only [validId, Bool.and_eq_true, List.all_eq_true] at h; have := h.2 dot hm; simp [idChar, dot] at this
theorem decimal_no_dot (t : Nat) : dot ∉ decimal t := fun hm => by
  have := decimal_digits t dot hm; simp [dot] at this
-- The `id.t.payload` framing is unambiguous: one signed message determines all three fields.
theorem frame_injective {id₁ id₂ p₁ p₂ : Bytes} {t₁ t₂ : Nat} (h₁ : validId id₁ = true)
    (h₂ : validId id₂ = true) (h : frame id₁ t₁ p₁ = frame id₂ t₂ p₂) :
    id₁ = id₂ ∧ t₁ = t₂ ∧ p₁ = p₂ := by
  obtain ⟨hid, hrest⟩ := split_first_dot (validId_no_dot h₁) (validId_no_dot h₂) h
  obtain ⟨ht, hp⟩ := split_first_dot (decimal_no_dot t₁) (decimal_no_dot t₂) hrest
  exact ⟨hid, decimal_injective ht, hp⟩
structure KeySet where
  active : Bytes
  previous : Option Bytes
  previousExpires : Nat
structure Cfg where
  replayWindow : Nat
  futureSkew : Nat
structure Req where
  wid : Bytes
  t : Nat
  payload : Bytes
  tags : List Bytes
  sigHeaders : Nat
  idHeaders : Nat
def cfgOK (c : Cfg) : Bool := 1 ≤ c.replayWindow && c.replayWindow ≤ 3600 && c.futureSkew ≤ 300
-- Both keys `>= 32` bytes; `previous-expires-unix` is `0` iff there is no previous key.
def keySetOK (ks : KeySet) : Bool :=
  32 ≤ ks.active.length && match ks.previous with
    | none => ks.previousExpires == 0
    | some p => 32 ≤ p.length && 0 < ks.previousExpires
def tsInWindow (c : Cfg) (now t : Nat) : Bool := now - t ≤ c.replayWindow && t - now ≤ c.futureSkew
-- `previous` is tried only while `now <= previous-expires-unix` (automatic retirement).
def liveKeys (ks : KeySet) (now : Nat) : List Bytes :=
  ks.active :: match ks.previous with
    | some p => if now ≤ ks.previousExpires then [p] else []
    | none => []
-- Boundary: `crypto/ct-eq` decides byte equality in constant time.
def ctEq (a b : Bytes) : Bool := a == b
-- Eager `fxor`-style accumulation over every (tag, key) pair: no short-circuit on the first hit.
def eagerOr (xs : List Bool) : Bool := xs.foldl (fun acc b => acc || b) false
theorem foldl_or (xs : List Bool) (acc : Bool) :
    xs.foldl (fun a b => a || b) acc = (acc || xs.any id) := by
  induction xs generalizing acc with
  | nil => simp | cons x r ih => simp [List.foldl_cons, ih, Bool.or_assoc]
theorem eagerOr_iff (xs : List Bool) : eagerOr xs = true ↔ true ∈ xs := by
  simp [eagerOr, foldl_or]
def macHit (mac : Bytes → Bytes → Bytes) (ks : KeySet) (now : Nat) (r : Req) : Bool :=
  eagerOr (r.tags.flatMap fun tag => (liveKeys ks now).map fun k => ctEq tag (mac k (frame r.wid r.t r.payload)))
-- Every non-MAC check of `webhook-verify-request` (policy, keys, clock, duplicate headers, id, tags, window).
def preOK (c : Cfg) (ks : KeySet) (now : Nat) (r : Req) : Bool :=
  cfgOK c && keySetOK ks && 0 < now && r.sigHeaders == 1 && r.idHeaders == 1 && validId r.wid &&
    1 ≤ r.tags.length && r.tags.length ≤ 4 && tsInWindow c now r.t
def verify (mac : Bytes → Bytes → Bytes) (c : Cfg) (ks : KeySet) (now : Nat) (r : Req) : Bool :=
  preOK c ks now r && macHit mac ks now r
theorem macHit_iff {mac : Bytes → Bytes → Bytes} {ks : KeySet} {now : Nat} {r : Req} :
    macHit mac ks now r = true ↔
      ∃ tag ∈ r.tags, ∃ k ∈ liveKeys ks now, tag = mac k (frame r.wid r.t r.payload) := by
  simp only [macHit, eagerOr_iff, List.mem_flatMap, List.mem_map, ctEq]; constructor
  · rintro ⟨tag, ht, k, hk, he⟩; exact ⟨tag, ht, k, hk, by simpa using he.symm⟩
  · rintro ⟨tag, ht, k, hk, he⟩; exact ⟨tag, ht, k, hk, by simp [he]⟩
theorem mem_liveKeys {ks : KeySet} {now : Nat} {k : Bytes} :
    k ∈ liveKeys ks now ↔ k = ks.active ∨ (ks.previous = some k ∧ now ≤ ks.previousExpires) := by
  unfold liveKeys; cases hp : ks.previous with
  | none => simp | some p => by_cases hn : now <= ks.previousExpires; (. simp [hn, eq_comm]); (. simp [hn])
theorem verify_implies_fresh_id_and_mac {mac : Bytes → Bytes → Bytes} {c : Cfg} {ks : KeySet}
    {now : Nat} {r : Req} (h : verify mac c ks now r = true) :
    0 < now ∧ validId r.wid = true ∧ now - r.t ≤ c.replayWindow ∧ r.t - now ≤ c.futureSkew ∧
      r.sigHeaders = 1 ∧ r.idHeaders = 1 ∧
      ∃ tag ∈ r.tags, ∃ k, (k = ks.active ∨ (ks.previous = some k ∧ now ≤ ks.previousExpires)) ∧
        tag = mac k (frame r.wid r.t r.payload) := by
  simp only [verify, preOK, tsInWindow, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, hnow⟩, hs⟩, hi⟩, hid⟩, -⟩, -⟩, hw, hf⟩, hm⟩ := h
  obtain ⟨tag, ht, k, hk, he⟩ := macHit_iff.mp hm
  exact ⟨hnow, hid, hw, hf, hs, hi, tag, ht, k, mem_liveKeys.mp hk, he⟩
theorem expired_always_rejected (mac : Bytes → Bytes → Bytes) (c : Cfg) (ks : KeySet) (now : Nat)
    (r : Req) (h : now - r.t > c.replayWindow) : verify mac c ks now r = false := by
  cases hv : verify mac c ks now r with
  | false => rfl | true => have := (verify_implies_fresh_id_and_mac hv).2.2.1; omega
theorem future_skew_always_rejected (mac : Bytes → Bytes → Bytes) (c : Cfg) (ks : KeySet) (now : Nat)
    (r : Req) (h : r.t - now > c.futureSkew) : verify mac c ks now r = false := by
  cases hv : verify mac c ks now r with
  | false => rfl | true => have := (verify_implies_fresh_id_and_mac hv).2.2.2.1; omega
theorem no_clock_rejected (mac : Bytes → Bytes → Bytes) (c : Cfg) (ks : KeySet) (r : Req) :
    verify mac c ks 0 r = false := by
  cases hv : verify mac c ks 0 r with
  | false => rfl | true => have := (verify_implies_fresh_id_and_mac hv).1; omega
theorem duplicate_signature_header_rejected (mac : Bytes → Bytes → Bytes) (c : Cfg) (ks : KeySet)
    (now : Nat) (r : Req) (h : r.sigHeaders ≠ 1 ∨ r.idHeaders ≠ 1) : verify mac c ks now r = false := by
  cases hv : verify mac c ks now r with
  | false => rfl
  | true =>
    have := verify_implies_fresh_id_and_mac hv; rcases h with h | h; (. exact absurd this.2.2.2.2.1 h)
    · exact absurd this.2.2.2.2.2.1 h
def rotate (ks : KeySet) (newKey : Bytes) (expires : Nat) : KeySet :=
  ⟨newKey, some ks.active, expires⟩
-- During overlap, a delivery signed by EITHER the retiring or the new key is accepted.
theorem rotation_continuity (mac : Bytes → Bytes → Bytes) (c : Cfg) (ks : KeySet) (newKey : Bytes)
    (e now : Nat) (r : Req) (hpre : preOK c (rotate ks newKey e) now r = true) (hn : now ≤ e)
    (hsig : mac ks.active (frame r.wid r.t r.payload) ∈ r.tags ∨ mac newKey (frame r.wid r.t r.payload) ∈ r.tags) :
    verify mac c (rotate ks newKey e) now r = true := by
  simp only [verify, hpre, Bool.true_and]; apply macHit_iff.mpr; rcases hsig with h | h
  · exact ⟨_, h, ks.active, mem_liveKeys.mpr (Or.inr ⟨rfl, hn⟩), rfl⟩
  · exact ⟨_, h, newKey, mem_liveKeys.mpr (Or.inl rfl), rfl⟩
-- After `previous-expires-unix`, only the active key can authenticate a delivery.
theorem retirement_after_expiry_soundness {mac : Bytes → Bytes → Bytes} {c : Cfg} {ks : KeySet}
    {now : Nat} {r : Req} (hexp : ks.previousExpires < now) (h : verify mac c ks now r = true) :
    mac ks.active (frame r.wid r.t r.payload) ∈ r.tags := by
  obtain ⟨-, -, -, -, -, -, tag, ht, k, hk, he⟩ := verify_implies_fresh_id_and_mac h
  rcases hk with rfl | ⟨-, hle⟩
  · exact he ▸ ht
  · omega
-- Receiver-side durable deduplication on `(subscription-scope, X-Alien-Webhook-Id)`.
def receive (seen : List (Bytes × Bytes)) (scope wid : Bytes) (verified : Bool) :
    Option (List (Bytes × Bytes)) :=
  if verified = true ∧ (scope, wid) ∉ seen then some ((scope, wid) :: seen) else none
-- A retry or DLQ replay reuses the stable id, so it is rejected after the first accept, even
-- with a fresh timestamp that passes `verify` again.
theorem replay_rejected_after_accept {seen seen' : List (Bytes × Bytes)} {scope wid : Bytes} {v : Bool}
    (h : receive seen scope wid v = some seen') (v' : Bool) : receive seen' scope wid v' = none := by
  unfold receive at h ⊢
  by_cases hc : v = true ∧ (scope, wid) ∉ seen
  . rw [ite_eq_left hc] at h; cases h; exact ite_eq_right (fun hh => hh.2 (List.mem_cons_self ..))
  · rw [ite_eq_right hc] at h; cases h
theorem receive_requires_verify {seen seen' : List (Bytes × Bytes)} {scope wid : Bytes}
    (h : receive seen scope wid false = some seen') : False := by simp [receive] at h
-- Non-vacuity: a well-formed delivery signed with the active key verifies (for any `mac`).
theorem verify_witness (mac : Bytes → Bytes → Bytes) :
    verify mac ⟨300, 30⟩ ⟨List.replicate 32 7, none, 0⟩ 1000
      ⟨[97, 98], 990, [123, 125], [mac (List.replicate 32 7) (frame [97, 98] 990 [123, 125])], 1, 1⟩ = true := by
  simp only [verify, Bool.and_eq_true]
  refine ⟨by simp [preOK, cfgOK, keySetOK, tsInWindow, validId, idChar], macHit_iff.mpr ⟨_, List.mem_singleton_self _, _, List.mem_cons_self .., rfl⟩⟩
end WebhookDualKeyReplaySoundness
/-! ## W6-M3. Telemetry cardinality bound (`lib/mvc/telemetry_core.aln`, `lib/web/otel.aln`)

Method and status are normalized BEFORE `otel-record-req`; the route label is the matched
`RouteDoc.pattern` or `"__unmatched__"` and never the raw path. The `otel` HTTP table holds at most
`2048` series and then folds new keys into one overflow series per normalized (method, status).
Boundary assumption: this bounds series count; RAM and mailbox safety additionally rely on the
producer ring caps, credit-bounded `TelemetryIngest` and the `O(1)` `TelemetryCtl` lane. -/
namespace TelemetryCardinalityBound
inductive Method where
  | GET | HEAD | POST | PUT | DELETE | PATCH | OPTIONS | CONNECT | TRACE | other
  deriving DecidableEq
def allMethods : List Method :=
  [.GET, .HEAD, .POST, .PUT, .DELETE, .PATCH, .OPTIONS, .CONNECT, .TRACE, .other]
def methodLabel : Method → String
  | .GET => "GET" | .HEAD => "HEAD" | .POST => "POST" | .PUT => "PUT" | .DELETE => "DELETE"
  | .PATCH => "PATCH" | .OPTIONS => "OPTIONS" | .CONNECT => "CONNECT" | .TRACE => "TRACE"
  | .other => "__other__"
def methodDomain : List String :=
  ["GET", "HEAD", "POST", "PUT", "DELETE", "PATCH", "OPTIONS", "CONNECT", "TRACE", "__other__"]
def knownMethods : List (String × Method) :=
  [("GET", .GET), ("HEAD", .HEAD), ("POST", .POST), ("PUT", .PUT), ("DELETE", .DELETE),
   ("PATCH", .PATCH), ("OPTIONS", .OPTIONS), ("CONNECT", .CONNECT), ("TRACE", .TRACE)]
def normMethod (raw : String) : Method := ((knownMethods.find? (·.1 == raw)).map (·.2)).getD .other
inductive StatusClass where
  | s1xx | s2xx | s3xx | s4xx | s5xx | other
  deriving DecidableEq
def allStatus : List StatusClass := [.s1xx, .s2xx, .s3xx, .s4xx, .s5xx, .other]
def statusLabel : StatusClass → String
  | .s1xx => "1xx" | .s2xx => "2xx" | .s3xx => "3xx" | .s4xx => "4xx" | .s5xx => "5xx"
  | .other => "__other__"
def statusDomain : List String := ["1xx", "2xx", "3xx", "4xx", "5xx", "__other__"]
def normStatus (code : Nat) : StatusClass :=
  if code < 100 then .other else if code < 200 then .s1xx else if code < 300 then .s2xx
  else if code < 400 then .s3xx else if code < 500 then .s4xx else if code < 600 then .s5xx
  else .other
def unmatched : String := "__unmatched__"
def routeLabel (docs : List String) : Option Nat → String
  | some i => docs[i]?.getD unmatched
  | none => unmatched
structure RawReq where
  method : String
  path : String
  status : Nat
  routeId : Option Nat
structure HttpKey where
  m : Method
  route : String
  s : StatusClass
  deriving DecidableEq
def httpKey (docs : List String) (r : RawReq) : HttpKey :=
  ⟨normMethod r.method, routeLabel docs r.routeId, normStatus r.status⟩
theorem method_domain_size : allMethods.length = 10 ∧ methodDomain.length = 10 := by decide
theorem status_domain_size : allStatus.length = 6 ∧ statusDomain.length = 6 := by decide
theorem mem_allMethods (m : Method) : m ∈ allMethods := by cases m <;> decide
theorem mem_allStatus (s : StatusClass) : s ∈ allStatus := by cases s <;> decide
theorem raw_method_excluded (docs : List String) (r : RawReq) :
    methodLabel (httpKey docs r).m ∈ methodDomain ∧
      (r.method ∉ ["GET", "HEAD", "POST", "PUT", "DELETE", "PATCH", "OPTIONS", "CONNECT", "TRACE"] →
        (httpKey docs r).m = .other) := by
  refine ⟨by cases (httpKey docs r).m <;> decide, fun hn => ?_⟩
  simp only [httpKey, normMethod]
  have : knownMethods.find? (·.1 == r.method) = none := by
    simp only [List.find?_eq_none, beq_iff_eq]; intro x hx heq; apply hn
    simp only [knownMethods, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all
  simp [this]
theorem raw_status_excluded (docs : List String) (r : RawReq) :
    statusLabel (httpKey docs r).s ∈ statusDomain := by
  cases (httpKey docs r).s <;> decide +kernel
-- The route label is a compiled pattern or `"__unmatched__"`, and does not depend on the raw path.
theorem raw_path_excluded (docs : List String) (r : RawReq) (p : String) :
    (httpKey docs r).route ∈ unmatched :: docs ∧ httpKey docs { r with path := p } = httpKey docs r := by
  refine ⟨?_, rfl⟩
  show routeLabel docs r.routeId ∈ unmatched :: docs
  cases r.routeId with
  | none => exact List.mem_cons_self ..
  | some i =>
    show docs[i]?.getD unmatched ∈ unmatched :: docs
    cases hd : docs[i]? with
    | none => exact List.mem_cons_self .. | some d => exact List.mem_cons_of_mem _ (List.mem_of_getElem? hd)
def allPairs : List (Method × StatusClass) := allMethods.flatMap fun m => allStatus.map (m, ·)
theorem allPairs_length : allPairs.length = 60 := by decide +kernel
theorem mem_allPairs (m : Method) (s : StatusClass) : (m, s) ∈ allPairs :=
  List.mem_flatMap.mpr ⟨m, mem_allMethods m, List.mem_map.mpr ⟨s, mem_allStatus s, rfl⟩⟩
def mainCap : Nat := 2048
structure HttpTable where
  main : List HttpKey := []
  overflow : List (Method × StatusClass) := []
def recordHttp (t : HttpTable) (k : HttpKey) : HttpTable :=
  if k ∈ t.main then t
  else if t.main.length < mainCap then { t with main := k :: t.main }
  else if (k.m, k.s) ∈ t.overflow then t
  else { t with overflow := (k.m, k.s) :: t.overflow }
def HttpInv (t : HttpTable) : Prop := t.main.length ≤ mainCap ∧ t.overflow.Nodup
def httpSeries (t : HttpTable) : Nat := t.main.length + t.overflow.length
theorem recordHttp_inv {t : HttpTable} (h : HttpInv t) (k : HttpKey) : HttpInv (recordHttp t k) := by
  unfold recordHttp
  by_cases h1 : k ∈ t.main
  · rw [ite_eq_left h1]; exact h
  · rw [ite_eq_right h1]
    by_cases h2 : t.main.length < mainCap; (. rw [ite_eq_left h2]; exact (.intro (by simp; omega) h.2))
    · rw [ite_eq_right h2]
      by_cases h3 : (k.m, k.s) ∈ t.overflow
      · rw [ite_eq_left h3]; exact h
      · rw [ite_eq_right h3]; exact ⟨h.1, List.nodup_cons.mpr ⟨h3, h.2⟩⟩
theorem http_series_bounded {t : HttpTable} (h : HttpInv t) : httpSeries t ≤ 2108 := by
  have : t.overflow.length ≤ allPairs.length :=
    List.Nodup.length_le_of_subset h.2 (fun ⟨m, s⟩ _ => mem_allPairs m s)
  have h1 := h.1; unfold httpSeries; unfold mainCap at h1; rw [allPairs_length] at this; omega
-- Over an arbitrary interleaved stream of raw requests.
theorem http_stream_bounded (docs : List String) (rs : List RawReq) :
    httpSeries (rs.foldl (fun t r => recordHttp t (httpKey docs r)) {}) ≤ 2108 := by
  suffices ∀ t, HttpInv t → HttpInv (rs.foldl (fun t r => recordHttp t (httpKey docs r)) t) from
    http_series_bounded (this {} ⟨by decide, List.nodup_nil⟩)
  induction rs with
  | nil => intro t h; exact h | cons r rest ih => intro t h; exact ih _ (recordHttp_inv h _)
/-! ### All 15 families -/
inductive Reason where
  | csrf | origin | bearer | rateLimit | bodyTooLarge | devLock
  deriving DecidableEq
inductive RepoKind where
  | read | write | writeConflict | writeFenced | timeout
  deriving DecidableEq
inductive RevokeOutcome where
  | ok | degraded
  deriving DecidableEq
inductive JobOutcome where
  | ok | retry | dlq
  deriving DecidableEq
inductive StreamKind where
  | publish | resync | revoke
  deriving DecidableEq
def allReasons : List Reason := [.csrf, .origin, .bearer, .rateLimit, .bodyTooLarge, .devLock]
def allRepoKinds : List RepoKind := [.read, .write, .writeConflict, .writeFenced, .timeout]
def allRevoke : List RevokeOutcome := [.ok, .degraded]
def allJobOutcomes : List JobOutcome := [.ok, .retry, .dlq]
def allStreamKinds : List StreamKind := [.publish, .resync, .revoke]
-- Queue label: index among `<= 32` registered queues, else the `"__other__"` slot `32`.
def normQueue (registered : List String) (q : String) : Nat :=
  if registered.idxOf q < 32 ∧ registered.idxOf q < registered.length then registered.idxOf q else 32
def queueDomain : List Nat := List.range 33
def runDomain : List (Nat × JobOutcome) := queueDomain.flatMap fun q => allJobOutcomes.map (q, ·)
theorem normQueue_mem (reg : List String) (q : String) : normQueue reg q ∈ queueDomain := by
  simp only [normQueue, queueDomain, List.mem_range]; split <;> omega
theorem domain_sizes : allReasons.length = 6 ∧ allRepoKinds.length = 5 ∧ allRevoke.length = 2 ∧
    queueDomain.length = 33 ∧ runDomain.length = 99 ∧ allStreamKinds.length = 3 := by decide
structure Cfg where
  docs : List String
  queues : List String
inductive Ev where
  | http (r : RawReq)
  | duration
  | conn
  | reject (r : Reason)
  | repo (k : RepoKind)
  | readerStats
  | revoke (o : RevokeOutcome)
  | jobDepth (q : String)
  | jobRun (q : String) (o : JobOutcome)
  | jobDlq (q : String)
  | streamSubs
  | streamEvent (k : StreamKind)
structure St where
  http : HttpTable := {}
  duration : Bool := false
  conn : Bool := false
  rejections : List Reason := []
  repoOps : List RepoKind := []
  readerStats : Bool := false
  revokes : List RevokeOutcome := []
  depth : List Nat := []
  runs : List (Nat × JobOutcome) := []
  dlq : List Nat := []
  streamSubs : Bool := false
  streamEvents : List StreamKind := []
def ins {α : Type} [DecidableEq α] (s : List α) (k : α) : List α := if k ∈ s then s else k :: s
theorem ins_nodup {α : Type} [DecidableEq α] {s : List α} (h : s.Nodup) (k : α) : (ins s k).Nodup := by
  unfold ins; by_cases hk : k ∈ s
  (. rw [ite_eq_left hk]; exact h); (. rw [ite_eq_right hk]; exact List.nodup_cons.mpr (.intro hk h))
theorem ins_subset {α : Type} [DecidableEq α] {s d : List α} {k : α} (h : s ⊆ d) (hk : k ∈ d) :
    ins s k ⊆ d := by
  unfold ins; split; (. exact h)
  · intro x hx
    cases List.mem_cons.mp hx with
    | inl e => exact e ▸ hk
    | inr e => exact h e
def step (c : Cfg) (s : St) : Ev → St
  | .http r => { s with http := recordHttp s.http (httpKey c.docs r) }
  | .duration => { s with duration := true }
  | .conn => { s with conn := true }
  | .reject r => { s with rejections := ins s.rejections r }
  | .repo k => { s with repoOps := ins s.repoOps k }
  | .readerStats => { s with readerStats := true }
  | .revoke o => { s with revokes := ins s.revokes o }
  | .jobDepth q => { s with depth := ins s.depth (normQueue c.queues q) }
  | .jobRun q o => { s with runs := ins s.runs (normQueue c.queues q, o) }
  | .jobDlq q => { s with dlq := ins s.dlq (normQueue c.queues q) }
  | .streamSubs => { s with streamSubs := true }
  | .streamEvent k => { s with streamEvents := ins s.streamEvents k }
-- Histogram: 14 buckets + `_sum` + `_count`; the 4 reader-lease counters are refreshed together.
def b2n (b : Bool) (n : Nat) : Nat := if b then n else 0
def totalSeries (s : St) : Nat :=
  httpSeries s.http + b2n s.duration 16 + b2n s.conn 1 + s.rejections.length + s.repoOps.length +
    b2n s.readerStats 4 + s.revokes.length + s.depth.length + s.runs.length + s.dlq.length +
    b2n s.streamSubs 1 + s.streamEvents.length
def Inv (s : St) : Prop :=
  HttpInv s.http ∧ s.rejections.Nodup ∧ s.repoOps.Nodup ∧ s.revokes.Nodup ∧
    s.depth.Nodup ∧ s.depth ⊆ queueDomain ∧ s.runs.Nodup ∧ s.runs ⊆ runDomain ∧
    s.dlq.Nodup ∧ s.dlq ⊆ queueDomain ∧ s.streamEvents.Nodup
theorem step_inv (c : Cfg) {s : St} (h : Inv s) (e : Ev) : Inv (step c s e) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  cases e with
  | http r => exact ⟨recordHttp_inv h1 _, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  | duration => exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  | conn => exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  | reject r => exact ⟨h1, ins_nodup h2 r, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  | repo k => exact ⟨h1, h2, ins_nodup h3 k, h4, h5, h6, h7, h8, h9, h10, h11⟩
  | readerStats => exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  | revoke o => exact ⟨h1, h2, h3, ins_nodup h4 o, h5, h6, h7, h8, h9, h10, h11⟩
  | jobDepth q =>
    exact ⟨h1, h2, h3, h4, ins_nodup h5 _, ins_subset h6 (normQueue_mem _ _), h7, h8, h9, h10, h11⟩
  | jobRun q o =>
    refine ⟨h1, h2, h3, h4, h5, h6, ins_nodup h7 _, ins_subset h8 ?_, h9, h10, h11⟩
    exact List.mem_flatMap.mpr ⟨_, normQueue_mem c.queues q, List.mem_map.mpr ⟨o, by cases o <;> decide, rfl⟩⟩
  | jobDlq q =>
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, ins_nodup h9 _, ins_subset h10 (normQueue_mem _ _), h11⟩
  | streamSubs => exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  | streamEvent k => exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, ins_nodup h11 k⟩
theorem inv_series_bounded {s : St} (h : Inv s) : totalSeries s ≤ 2311 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  have e1 := http_series_bounded h1
  have e2 : s.rejections.length ≤ allReasons.length :=
    List.Nodup.length_le_of_subset h2 (fun x _ => by cases x <;> decide +kernel)
  have e3 : s.repoOps.length ≤ allRepoKinds.length :=
    List.Nodup.length_le_of_subset h3 (fun x _ => by cases x <;> decide +kernel)
  have e4 : s.revokes.length <= allRevoke.length := List.Nodup.length_le_of_subset h4 (fun x _ => by cases x <;> decide)
  have e5 := List.Nodup.length_le_of_subset h5 h6; have e6 := List.Nodup.length_le_of_subset h7 h8
  have e7 := List.Nodup.length_le_of_subset h9 h10
  have e8 : s.streamEvents.length ≤ allStreamKinds.length :=
    List.Nodup.length_le_of_subset h11 (fun x _ => by cases x <;> decide +kernel)
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := domain_sizes
  unfold totalSeries b2n; split <;> split <;> split <;> split <;> omega
def run (c : Cfg) (s : St) (evs : List Ev) : St := evs.foldl (step c) s
-- `<= 2311` series across all 15 families over ANY interleaved event stream.
theorem global_series_bounded (c : Cfg) (evs : List Ev) : totalSeries (run c {} evs) ≤ 2311 := by
  suffices ∀ s, Inv s → Inv (run c s evs) from
    inv_series_bounded (this {} ⟨⟨by decide, List.nodup_nil⟩, List.nodup_nil, List.nodup_nil,
      List.nodup_nil, List.nodup_nil, List.nil_subset _, List.nodup_nil, List.nil_subset _,
      List.nodup_nil, List.nil_subset _, List.nodup_nil⟩)
  induction evs with
  | nil => intro s h; exact h | cons e rest ih => intro s h; exact ih _ (step_inv c h e)
theorem catalog_sum : 2108 + 16 + 1 + 6 + 5 + 4 + 2 + 33 + 99 + 33 + 1 + 3 = 2311 := by decide +kernel
-- Non-vacuity: a concrete stream records series. Two raw paths on one route share ONE HTTP series,
-- a repeated rejection reason is one series, and an unregistered queue folds into `"__other__"`.
theorem series_witness :
    totalSeries (run ⟨["/users/:id"], ["mail"]⟩ {}
      [.http ⟨"GET", "/users/1", 200, some 0⟩, .http ⟨"GET", "/users/2", 200, some 0⟩, .duration,
       .reject .csrf, .reject .csrf, .jobRun "mail" .ok, .jobRun "adhoc" .ok]) = 20 ∧
      0 < totalSeries (run ⟨["/users/:id"], ["mail"]⟩ {} [.http ⟨"GET", "/users/1", 200, some 0⟩]) := by
  decide +kernel
end TelemetryCardinalityBound
/-! ## W6-M4. Mail header CRLF safety (`lib/mvc/mail_core.aln`)

Bytes are naturals. RFC 2047 encoding of a non-ASCII `Subject` is a boundary: `mail-render` receives
already-folded segments, and the final universal check re-verifies EVERY rendered header line
(printable 7-bit ASCII, `<= 998` bytes), so an encoder bug fails closed instead of injecting. -/
namespace MailHeaderCrlfSafety
abbrev Bytes := List Nat
def bs (s : String) : Bytes := s.toList.map Char.toNat
def printable (b : Nat) : Bool := 32 ≤ b && b ≤ 126
def crlfFree (l : Bytes) : Prop := 13 ∉ l ∧ 10 ∉ l ∧ 0 ∉ l
def maxLine : Nat := 998
theorem printable_crlf_free {l : Bytes} (h : l.all printable = true) : crlfFree l := by
  simp only [List.all_eq_true] at h
  refine ⟨fun hm => ?_, fun hm => ?_, fun hm => ?_⟩ <;>
    · have := h _ hm; simp [printable] at this
-- RFC 9110 `tchar`: never `:`, SP, CTL, CR or LF.
def tchar (b : Nat) : Bool :=
  (48 ≤ b && b ≤ 57) || (65 ≤ b && b ≤ 90) || (97 ≤ b && b ≤ 122) ||
    [33, 35, 36, 37, 38, 39, 42, 43, 45, 46, 94, 95, 96, 124, 126].contains b
def foldByte (b : Nat) : Nat := if 65 ≤ b ∧ b ≤ 90 then b + 32 else b
def lower (s : Bytes) : Bytes := s.map foldByte
def reservedNames : List Bytes :=
  ["from", "to", "cc", "bcc", "reply-to", "subject", "date", "message-id", "mime-version",
   "content-type", "content-transfer-encoding", "received", "return-path"].map bs
-- Custom header field names: `tchar{1,64}`, case-folded, never a reserved name.
def nameOK (n : Bytes) : Bool :=
  1 ≤ n.length && n.length ≤ 64 && n.all tchar && !(reservedNames.contains (lower n))
def valueOK (v : Bytes) : Bool := v.all printable
-- Validated `date-rfc2822` (the RFC 5322 date-time grammar is a stricter subset of this shape).
def dateOK (d : Bytes) : Bool := 1 ≤ d.length && d.all printable
def visible (b : Nat) : Bool := 33 ≤ b && b ≤ 126
-- `<local@domain>`: no whitespace, CTL, CR, LF or NUL.
def msgIdOK (m : Bytes) : Bool :=
  3 ≤ m.length && m.head? == some 60 && m.getLast? == some 62 && m.all visible
-- RFC 5321 domain or address literal: no CTL or SP.
def ehloOK (d : Bytes) : Bool := 1 ≤ d.length && d.length ≤ 255 && d.all visible
-- SASL PLAIN / LOGIN credentials before `\0user\0pass` framing: no NUL, CR, LF or control byte.
def saslOK (s : Bytes) : Bool := s.all fun b => 32 ≤ b && b != 127
def framingNames : List Bytes := ["host", "content-length", "transfer-encoding", "connection"].map bs
-- `HttpApiTransport` authorization and custom HTTP headers.
def httpHeaderOK (name value : Bytes) : Bool :=
  1 ≤ name.length && name.all tchar && !(framingNames.contains (lower name)) &&
    1 ≤ value.length && value.all fun b => 32 ≤ b && b != 127
theorem visible_crlf_free {l : Bytes} (h : l.all visible = true) : crlfFree l ∧ 32 ∉ l := by
  simp only [List.all_eq_true] at h
  refine ⟨⟨fun hm => ?_, fun hm => ?_, fun hm => ?_⟩, fun hm => ?_⟩ <;>
    · have := h _ hm; simp [visible] at this
theorem date_crlf_free {d : Bytes} (h : dateOK d = true) : crlfFree d := by
  simp only [dateOK, Bool.and_eq_true] at h; exact printable_crlf_free h.2
theorem msg_id_crlf_free {m : Bytes} (h : msgIdOK m = true) : crlfFree m ∧ 32 ∉ m := by
  simp only [msgIdOK, Bool.and_eq_true] at h; exact visible_crlf_free h.2
theorem ehlo_domain_crlf_free {d : Bytes} (h : ehloOK d = true) : crlfFree d ∧ 32 ∉ d := by
  simp only [ehloOK, Bool.and_eq_true] at h; exact visible_crlf_free h.2
theorem sasl_crlf_nul_free {s : Bytes} (h : saslOK s = true) : crlfFree s := by
  simp only [saslOK, List.all_eq_true] at h
  refine ⟨fun hm => ?_, fun hm => ?_, fun hm => ?_⟩ <;>
    · have := h _ hm; simp at this
theorem http_auth_header_safe {n v : Bytes} (h : httpHeaderOK n v = true) :
    crlfFree v ∧ v ≠ [] ∧ 58 ∉ n ∧ crlfFree n ∧ lower n ∉ framingNames := by
  simp only [httpHeaderOK, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    List.contains_eq_mem, decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨-, hn⟩, hf⟩, hl⟩, hv⟩ := h
  refine ⟨⟨fun hm => ?_, fun hm => ?_, fun hm => ?_⟩, fun he => ?_, fun hm => ?_,
    ⟨fun hm => ?_, fun hm => ?_, fun hm => ?_⟩, hf⟩
  all_goals first
    | (have := hv _ hm; simp at this)
    | (have := hn _ hm; simp [tchar] at this)
    | (subst he; simp at hl)
theorem name_grammar {n : Bytes} (h : nameOK n = true) :
    58 ∉ n ∧ 32 ∉ n ∧ crlfFree n ∧ lower n ∉ reservedNames := by
  simp only [nameOK, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    List.contains_eq_mem, decide_eq_false_iff_not] at h
  obtain ⟨⟨-, hn⟩, hr⟩ := h
  refine ⟨fun hm => ?_, fun hm => ?_, ⟨fun hm => ?_, fun hm => ?_, fun hm => ?_⟩, hr⟩ <;>
    · have := hn _ hm; simp [tchar] at this
-- Case folding: `BCC`, `Bcc` and `bcc` are all rejected as custom names.
theorem reserved_case_folded : nameOK (bs "BCC") = false ∧ nameOK (bs "Bcc") = false ∧
    nameOK (bs "bcc") = false ∧ nameOK (bs "Content-Type") = false ∧ nameOK (bs "X-Tag") = true := by
  decide +kernel
structure Header where
  name : Bytes
  segs : List Bytes
-- The first segment follows `Name: `; folded continuation segments start with one SP (FWS).
def headerLines (h : Header) : List Bytes :=
  match h.segs with
  | [] => [h.name ++ 58 :: 32 :: []]
  | s :: ss => (h.name ++ 58 :: 32 :: s) :: ss.map (32 :: ·)
structure Email where
  fromAddr : Bytes
  to : List Bytes
  cc : List Bytes
  bcc : List Bytes
  replyTo : Option Bytes
  subject : List Bytes
  custom : List (Bytes × Bytes)
  body : Bytes
def joinComma : List Bytes → Bytes
  | [] => []
  | [a] => a
  | a :: r => a ++ 44 :: 32 :: joinComma r
def fixedHeaders (e : Email) (date msgId : Bytes) : List Header :=
  [⟨bs "From", [e.fromAddr]⟩, ⟨bs "To", [joinComma e.to]⟩] ++
    (if e.cc = [] then [] else [⟨bs "Cc", [joinComma e.cc]⟩]) ++
    (match e.replyTo with | some r => [⟨bs "Reply-To", [r]⟩] | none => []) ++
    [⟨bs "Subject", e.subject⟩, ⟨bs "Date", [date]⟩, ⟨bs "Message-ID", [msgId]⟩,
     ⟨bs "MIME-Version", [bs "1.0"]⟩, ⟨bs "Content-Type", [bs "text/plain; charset=utf-8"]⟩]
-- `Bcc` never becomes a DATA header: it only feeds the envelope (`RCPT TO:` / the API `bcc` field).
def dataHeaders (e : Email) (date msgId : Bytes) : List Header :=
  fixedHeaders e date msgId ++ e.custom.map fun nv => ⟨nv.1, [nv.2]⟩
def envelope (e : Email) : List Bytes := e.to ++ e.cc ++ e.bcc
def lineOK (l : Bytes) : Bool := l.all printable && l.length ≤ maxLine
-- `mail-render-rfc5322`: validated date / msg-id / custom headers + the universal per-line check.
def renderLines (e : Email) (date msgId : Bytes) : List Bytes := (dataHeaders e date msgId).flatMap headerLines
def render (e : Email) (date msgId : Bytes) : Option (List Bytes) :=
  if dateOK date = true ∧ msgIdOK msgId = true ∧ (e.custom.all fun nv => nameOK nv.1 && valueOK nv.2) = true ∧
      (renderLines e date msgId).all lineOK = true then some (renderLines e date msgId) else none
theorem validated_email_crlf_free {e : Email} {date msgId : Bytes} {ls : List Bytes}
    (h : render e date msgId = some ls) :
    (∀ l ∈ ls, crlfFree l ∧ l.length ≤ maxLine ∧ l.all printable = true) ∧ crlfFree date ∧
      crlfFree msgId ∧ ∀ nv ∈ e.custom, 58 ∉ nv.1 ∧ crlfFree nv.1 ∧ lower nv.1 ∉ reservedNames ∧
        crlfFree nv.2 := by
  unfold render at h; split at h
  · rename_i hc
    cases h
    obtain ⟨hd, hm, hcu, hl⟩ := hc
    refine ⟨fun l hlm => ?_, date_crlf_free hd, (msg_id_crlf_free hm).1, fun nv hnv => ?_⟩
    · have := (List.all_eq_true.mp hl) l hlm
      simp only [lineOK, Bool.and_eq_true, decide_eq_true_eq] at this
      exact ⟨printable_crlf_free this.1, this.2, this.1⟩
    · have := (List.all_eq_true.mp hcu) nv hnv
      simp only [Bool.and_eq_true] at this
      obtain ⟨h1, -, h2, h3⟩ := name_grammar this.1
      exact ⟨h1, h2, h3, printable_crlf_free this.2⟩
  · cases h
-- The wire form: each rendered line followed by CRLF.
def wire (ls : List Bytes) : Bytes := ls.flatMap (· ++ [13, 10])
-- No header injection: the wire carries exactly one LF per rendered line.
theorem wire_lf_count {ls : List Bytes} (h : ∀ l ∈ ls, 10 ∉ l) :
    ((wire ls).filter (· == 10)).length = ls.length := by
  induction ls with
  | nil => rfl
  | cons l r ih =>
    have hl : l.filter (· == 10) = [] := List.filter_eq_nil_iff.mpr (fun x hx => by
      have := h l (List.mem_cons_self ..); simp only [beq_iff_eq]; intro he; exact this (he ▸ hx))
    simp only [wire, List.flatMap_cons, List.filter_append, List.length_append] at ih ⊢
    rw [hl, ih (fun l' hl' => h l' (List.mem_cons_of_mem _ hl'))]; simp; omega
theorem render_one_lf_per_line {e : Email} {date msgId : Bytes} {ls : List Bytes}
    (h : render e date msgId = some ls) : ((wire ls).filter (· == 10)).length = ls.length :=
  wire_lf_count fun l hl => ((validated_email_crlf_free h).1 l hl).1.2.1
def bccName : Bytes := bs "bcc"
def startsBcc (l : Bytes) : Prop := (lower l).take 4 = bccName ++ [58]
theorem foldByte_colon {b : Nat} (h : foldByte b = 58) : b = 58 := by unfold foldByte at h; split at h <;> omega
theorem no_bcc_prefix {name s : Bytes} (hc : 58 ∉ name) (hb : lower name ≠ bccName) :
    ¬ startsBcc (name ++ 58 :: 32 :: s) := by
  intro h; unfold startsBcc bccName lower at h; match name, hc, hb, h with
  | [], _, _, h => simp [bs, foldByte] at h | [a], _, _, h => simp [bs, foldByte] at h
  | [a, b], _, _, h => simp [bs, foldByte] at h
  | [a, b, c], _, hb, h => simp [bs] at h; exact hb (by simp [lower, bccName, bs, h.1, h.2.1, h.2.2.1])
  | a :: b :: c :: d :: rest, hc, _, h => simp [bs] at h; exact hc (by rw [foldByte_colon h.2.2.2]; simp)
def hdrSafe (h : Header) : Prop := 58 ∉ h.name ∧ lower h.name ≠ bccName
theorem fixed_headers_safe (e : Email) (date msgId : Bytes) : ∀ h ∈ fixedHeaders e date msgId, hdrSafe h := by
  intro h hm; simp only [fixedHeaders, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
  have key : ∀ n : String, n ∈ ["From", "To", "Cc", "Reply-To", "Subject", "Date", "Message-ID",
      "MIME-Version", "Content-Type"] → 58 ∉ bs n ∧ lower (bs n) ≠ bccName := by decide
  rcases hm with ((hm | hm) | hm) | hm
  · rcases hm with rfl | rfl
    · exact key "From" (by decide)
    · exact key "To" (by decide)
  · split at hm
    · cases hm
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; subst hm; exact key "Cc" (by decide)
  · split at hm
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; subst hm; exact key "Reply-To" (by decide)
    · cases hm
  · rcases hm with rfl | rfl | rfl | rfl | rfl
    · exact key "Subject" (by decide)
    · exact key "Date" (by decide)
    · exact key "Message-ID" (by decide)
    · exact key "MIME-Version" (by decide)
    · exact key "Content-Type" (by decide)
theorem lines_not_bcc {h : Header} (hs : hdrSafe h) : ∀ l ∈ headerLines h, ¬ startsBcc l := by
  intro l hl; unfold headerLines at hl; split at hl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl; subst hl; exact no_bcc_prefix hs.1 hs.2
  · simp only [List.mem_cons, List.mem_map] at hl
    rcases hl with rfl | ⟨t, -, rfl⟩
    (. exact no_bcc_prefix hs.1 hs.2); (. intro hb; simp [startsBcc, lower, bccName, bs, foldByte] at hb)
-- No rendered DATA header line starts with `Bcc:` in any letter case.
theorem bcc_never_in_data_headers {e : Email} {date msgId : Bytes} {ls : List Bytes}
    (h : render e date msgId = some ls) : ∀ l ∈ ls, ¬ startsBcc l := by
  have hcu := (validated_email_crlf_free h).2.2.2; unfold render at h; split at h
  · cases h
    intro l hl
    obtain ⟨hd, hhd, hlh⟩ := List.mem_flatMap.mp (by simpa [renderLines] using hl)
    refine lines_not_bcc ?_ l hlh; simp only [dataHeaders, List.mem_append, List.mem_map] at hhd
    rcases hhd with hf | ⟨nv, hnv, rfl⟩
    · exact fixed_headers_safe e date msgId hd hf
    · obtain ⟨h1, -, h3, -⟩ := hcu nv hnv
      exact ⟨h1, fun he => h3 (he ▸ by decide)⟩
  · cases h
theorem bcc_in_envelope (e : Email) : ∀ a ∈ e.bcc, a ∈ envelope e := fun a ha => by
  simp [envelope, ha]
/-! ### RFC 5321 dot-stuffing -/
-- Bare CR, bare LF and CRLF all end a line (normalization to CRLF on the wire).
def splitLines (cur : Bytes) : Bytes → List Bytes
  | [] => [cur.reverse]
  | 13 :: 10 :: r => cur.reverse :: splitLines [] r
  | 13 :: r => cur.reverse :: splitLines [] r
  | 10 :: r => cur.reverse :: splitLines [] r
  | b :: r => splitLines (b :: cur) r
def normLines (body : Bytes) : List Bytes := splitLines [] body
def dotStuffLine (l : Bytes) : Bytes := if l.head? = some 46 then 46 :: l else l
def unstuffLine (l : Bytes) : Bytes := if l.head? = some 46 then l.tail else l
-- `mail-smtp-dot-stuff`: EVERY line starting with `.` is stuffed, including line 0.
def dotStuff (body : Bytes) : List Bytes := (normLines body).map dotStuffLine
def smtpData (body : Bytes) : Bytes := wire (dotStuff body) ++ [46, 13, 10]
theorem splitLines_crlf_free : ∀ (cur body : Bytes), 13 ∉ cur → 10 ∉ cur →
    ∀ l ∈ splitLines cur body, 13 ∉ l ∧ 10 ∉ l := by
  intro cur body; induction cur, body using splitLines.induct with
  | case1 cur =>
    intro h1 h2 l hl; simp only [splitLines, List.mem_cons, List.not_mem_nil, or_false] at hl
    subst hl; exact ⟨by simpa using h1, by simpa using h2⟩
  | case2 cur r ih | case3 cur r _ ih | case4 cur r ih =>
    intro h1 h2 l hl; simp only [splitLines, List.mem_cons] at hl; rcases hl with rfl | hl
    (. exact (.intro (by simpa using h1) (by simpa using h2))); (. exact ih (by simp) (by simp) l hl)
  | case5 cur b r _ hb13 hb10 ih =>
    intro h1 h2 l hl; rw [splitLines] at hl
    · refine ih ?_ ?_ l hl
      . intro hm; cases List.mem_cons.mp hm with | inl e => exact hb13 e.symm | inr e => exact h1 e
      . intro hm; cases List.mem_cons.mp hm with | inl e => exact hb10 e.symm | inr e => exact h2 e
    all_goals simp_all
theorem dot_stuff_line_ne_dot (l : Bytes) : dotStuffLine l ≠ [46] := by
  unfold dotStuffLine; split; (. rename_i h; intro he; cases l with | nil => simp at h | cons x r => simp at he)
  · rename_i h; intro he; subst he; simp at h
-- After bare CR / LF normalization, NO line (line 0 included) of the stuffed body is `"."`, so the
-- body can never contain the `CRLF "." CRLF` terminator; every line stays CR/LF-free.
theorem dot_stuff_transparency (body : Bytes) :
    (∀ l ∈ dotStuff body, l ≠ [46] ∧ 13 ∉ l ∧ 10 ∉ l) ∧ (dotStuff body).head? ≠ some [46] ∧
      (dotStuff body).map unstuffLine = normLines body := by
  have hcr := splitLines_crlf_free [] body (by simp) (by simp)
  refine ⟨fun l hl => ?_, fun hh => ?_, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hl
    refine (.intro (dot_stuff_line_ne_dot x) ?_); have := hcr x hx; unfold dotStuffLine; split
    (. exact (.intro (by simp [this.1]) (by simp [this.2]))); (. exact this)
  · simp only [dotStuff, List.head?_map, Option.map_eq_some_iff] at hh
    obtain ⟨x, -, hx⟩ := hh
    exact dot_stuff_line_ne_dot x hx
  · simp only [dotStuff, List.map_map]
    (conv => rhs; rw [<- List.map_id (normLines body)]); apply List.map_congr_left; intro l _
    simp only [Function.comp, unstuffLine, dotStuffLine, id]; split; (. simp); (. rfl)
-- Non-vacuity: an ordinary message renders (and its `Bcc` stays envelope-only).
theorem render_witness :
    (render ⟨bs "a@b.example", [bs "c@d.example"], [], [bs "e@f.example"], none, [bs "Hello"],
      [(bs "X-Tag", bs "1")], bs "hi"⟩ (bs "Mon, 1 Jan 2024 00:00:00 +0000") (bs "<x@y.example>")).isSome = true := by
  decide +kernel
end MailHeaderCrlfSafety
/-! ## W6-M5. Upload key and symlink containment (`lib/mvc/storage_core.aln`, `storage.aln`, `model.aln`)

Keys are `(namespace, sha256-hex, gen-id)` with the path `<ns>/<sha[0..2]>/<sha[2..4]>/<sha>-<gen>`.
`gen-id` is the 16-digit lowercase hex rendering of the atomic monotonic per-tenant `next-blob-gen`
counter serialized by the `MvcRepo` Writer. Boundary assumption: directory-ancestor containment rests
on the deployment-provisioned `0700` root (`fd-fsync-dir` is outside `fd-open`); the proofs cover leaf
open flags, key grammar and key non-reuse. -/
namespace UploadKeySymlinkContainment
abbrev Bytes := List Nat
def bs (s : String) : Bytes := s.toList.map Char.toNat
def lowerAlnum (b : Nat) : Bool := (48 ≤ b && b ≤ 57) || (97 ≤ b && b ≤ 122)
def nsChar (b : Nat) : Bool := lowerAlnum b || b == 95 || b == 45
def hexChar (b : Nat) : Bool := (48 ≤ b && b ≤ 57) || (97 ≤ b && b ≤ 102)
-- `^[a-z0-9][a-z0-9_-]{0,62}$`
def nsOK : Bytes → Bool
  | [] => false
  | c :: r => lowerAlnum c && r.length ≤ 62 && r.all nsChar
def shaOK (h : Bytes) : Bool := h.length == 64 && h.all hexChar
def genOK (g : Bytes) : Bool := 16 ≤ g.length && g.length ≤ 32 && g.all hexChar
structure ObjectKey where
  ns : Bytes
  sha : Bytes
  gen : Bytes
def keyOK (k : ObjectKey) : Bool := nsOK k.ns && shaOK k.sha && genOK k.gen
def segments (k : ObjectKey) : List Bytes := [k.ns, k.sha.take 2, (k.sha.drop 2).take 2, k.sha ++ 45 :: k.gen]
def relPath (k : ObjectKey) : Bytes :=
  k.ns ++ 47 :: (k.sha.take 2 ++ 47 :: ((k.sha.drop 2).take 2 ++ 47 :: (k.sha ++ 45 :: k.gen)))
def fullPath (root : Bytes) (k : ObjectKey) : Bytes := root ++ 47 :: relPath k
theorem nsChar_safe {b : Nat} (h : nsChar b = true) : b ≠ 46 ∧ b ≠ 47 ∧ b ≠ 92 ∧ b ≠ 0 := by
  simp [nsChar, lowerAlnum] at h; omega
theorem hex_ns {b : Nat} (h : hexChar b = true) : nsChar b = true := by
  simp [hexChar, nsChar, lowerAlnum] at h ⊢; omega
def segSafe (s : Bytes) : Prop := s ≠ [] ∧ s ≠ [46] ∧ s ≠ [46, 46] ∧ 46 ∉ s ∧ 47 ∉ s ∧ 92 ∉ s ∧ 0 ∉ s
theorem segSafe_of {s : Bytes} (hne : s ≠ []) (h : ∀ b ∈ s, nsChar b = true) : segSafe s := by
  have hb : ∀ x, x ∈ s → nsChar x = false → False := fun x hx hf => by rw [h x hx] at hf; cases hf
  have h46 : 46 ∉ s := fun hm => (nsChar_safe (h 46 hm)).1 rfl
  refine ⟨hne, fun he => h46 (he ▸ List.mem_singleton_self _), fun he => h46 (he ▸ List.mem_cons_self ..),
    h46, fun hm => (nsChar_safe (h 47 hm)).2.1 rfl, fun hm => (nsChar_safe (h 92 hm)).2.2.1 rfl,
    fun hm => (nsChar_safe (h 0 hm)).2.2.2 rfl⟩
-- Strict grammar: exactly 4 non-empty segments, none `.`/`..`, zero `.`, `/`, `\` or NUL.
theorem content_key_no_traversal {k : ObjectKey} (h : keyOK k = true) :
    (segments k).length = 4 ∧ ∀ s ∈ segments k, segSafe s := by
  simp only [keyOK, Bool.and_eq_true] at h
  obtain ⟨⟨hn, hs⟩, hg⟩ := h
  simp only [shaOK, genOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hs hg
  refine ⟨rfl, fun s hm => ?_⟩
  simp only [segments, List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with rfl | rfl | rfl | rfl
  · cases hns : k.ns with
    | nil => rw [hns] at hn; cases hn
    | cons c r =>
      rw [hns] at hn; simp only [nsOK, Bool.and_eq_true, List.all_eq_true] at hn
      (refine segSafe_of (by simp) (fun b hb => ?_)); cases List.mem_cons.mp hb with
      | inl e => subst e; simp [nsChar, hn.1.1] | inr e => exact hn.2 b e
  · exact segSafe_of (by intro he; have := congrArg List.length he; simp [hs.1] at this)
      (fun b hb => hex_ns (hs.2 b (List.mem_of_mem_take hb)))
  · exact segSafe_of (by intro he; have := congrArg List.length he; simp [hs.1] at this)
      (fun b hb => hex_ns (hs.2 b (List.mem_of_mem_drop (List.mem_of_mem_take hb))))
  · refine segSafe_of (by simp) (fun b hb => ?_)
    simp only [List.mem_append, List.mem_cons] at hb; rcases hb with hb | rfl | hb; (. exact hex_ns (hs.2 b hb))
    (. decide); (. exact hex_ns (hg.2 b hb))
theorem split_sep {sep : Nat} {a b c d : Bytes} (ha : sep ∉ a) (hc : sep ∉ c)
    (h : a ++ sep :: b = c ++ sep :: d) : a = c ∧ b = d := by
  induction a generalizing c with
  | nil =>
    cases c with
    | nil => simp at h; exact ⟨rfl, h⟩
    | cons x c' =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd (h.1 ▸ List.mem_cons_self ..) hc
  | cons x a' ih =>
    cases c with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd (h.1 ▸ List.mem_cons_self ..) ha
    | cons y c' =>
      simp only [List.cons_append, List.cons.injEq] at h
      have := ih (fun hm => ha (List.mem_cons_of_mem _ hm)) (fun hm => hc (List.mem_cons_of_mem _ hm)) h.2
      exact ⟨by rw [h.1, this.1], this.2⟩
/-! ### Monotonic `next-blob-gen` and 16-hex `gen-id` -/
def hexDigit (v : Nat) : Nat := if v < 10 then 48 + v else 87 + v
def toHexN : Nat → Nat → Bytes
  | 0, _ => []
  | k + 1, g => toHexN k (g / 16) ++ [hexDigit (g % 16)]
def genLimit : Nat := 16 ^ 16
def genId (g : Nat) : Bytes := toHexN 16 g
theorem toHexN_length (k g : Nat) : (toHexN k g).length = k := by
  induction k generalizing g with
  | zero => rfl | succ k ih => simp [toHexN, ih]
theorem toHexN_hex (k g : Nat) : ∀ b ∈ toHexN k g, hexChar b = true := by
  induction k generalizing g with
  | zero => intro b hb; cases hb
  | succ k ih =>
    intro b hb; simp only [toHexN, List.mem_append, List.mem_singleton] at hb; rcases hb with hb | rfl
    · exact ih _ b hb
    . (have : g % 16 < 16 := Nat.mod_lt _ (by decide +kernel)); simp only [hexDigit, hexChar]; split <;> simp <;> omega
theorem hexDigit_inj {a b : Nat} (ha : a < 16) (hb : b < 16) (h : hexDigit a = hexDigit b) : a = b := by
  unfold hexDigit at h; split at h <;> split at h <;> omega
theorem toHexN_injective (k : Nat) : ∀ a b, a < 16 ^ k → b < 16 ^ k → toHexN k a = toHexN k b → a = b := by
  induction k with
  | zero => intro a b ha hb _; simp at ha hb; omega
  | succ k ih =>
    intro a b ha hb h; simp only [toHexN] at h
    obtain ⟨h1, h2⟩ := List.append_inj h (by simp [toHexN_length])
    have hd := hexDigit_inj (Nat.mod_lt _ (by decide +kernel)) (Nat.mod_lt _ (by decide +kernel)) (List.cons.inj h2).1
    rw [Nat.pow_succ] at ha hb
    have hq := ih (a / 16) (b / 16) (by rw [Nat.div_lt_iff_lt_mul (by decide +kernel)]; exact ha)
      (by rw [Nat.div_lt_iff_lt_mul (by decide +kernel)]; exact hb) h1
    omega
theorem genId_ok (g : Nat) : genOK (genId g) = true := by
  simp only [genOK, genId, toHexN_length, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  exact ⟨by decide, toHexN_hex 16 g⟩
structure Repo where
  next : Bytes → Nat
  log : List (Bytes × Nat)
-- Atomic Writer op: hand out `next ns`, then advance it; fail closed once 16 hex digits are exhausted.
def alloc (r : Repo) (ns : Bytes) : Option (Nat × Repo) :=
  if r.next ns < genLimit then
    some (r.next ns, ⟨fun t => if t = ns then r.next ns + 1 else r.next t, (ns, r.next ns) :: r.log⟩)
  else none
def RepoInv (r : Repo) : Prop := r.log.Nodup ∧ ∀ e ∈ r.log, e.2 < r.next e.1 ∧ e.2 < genLimit
theorem alloc_spec {r r' : Repo} {ns : Bytes} {g : Nat} (h : alloc r ns = some (g, r')) :
    g = r.next ns ∧ g < genLimit ∧ r'.log = (ns, g) :: r.log ∧ r'.next ns = g + 1 ∧
      ∀ t, t ≠ ns → r'.next t = r.next t := by
  unfold alloc at h; split at h
  · rename_i hl
    cases h
    exact ⟨rfl, hl, rfl, by simp, fun t ht => by simp [ht]⟩
  · cases h
-- Strict monotonicity: a new generation exceeds every earlier generation of the same tenant.
theorem alloc_fresh {r r' : Repo} {ns : Bytes} {g : Nat} (hi : RepoInv r) (h : alloc r ns = some (g, r')) :
    ∀ e ∈ r.log, e.1 = ns → e.2 < g := by
  obtain ⟨rfl, -⟩ := alloc_spec h
  intro e he hns; have := (hi.2 e he).1; rw [hns] at this; exact this
theorem alloc_inv {r r' : Repo} {ns : Bytes} {g : Nat} (hi : RepoInv r) (h : alloc r ns = some (g, r')) :
    RepoInv r' := by
  obtain ⟨hg, hlim, hlog, hnext, hother⟩ := alloc_spec h
  have hf := alloc_fresh hi h; unfold RepoInv; rw [hlog]
  refine ⟨List.nodup_cons.mpr ⟨fun hm => ?_, hi.1⟩, fun e he => ?_⟩
  · have := hf _ hm rfl; omega
  · cases List.mem_cons.mp he with
    | inl e' => subst e'; simp only [hnext]; omega
    | inr e' =>
      have := hi.2 e e'; by_cases hns : e.1 = ns; (. rw [hns, hnext]; rw [hns] at this; omega)
      · rw [hother _ hns]; exact this
theorem physical_path_injective {root : Bytes} {k₁ k₂ : ObjectKey} (h₁ : keyOK k₁ = true)
    (h₂ : keyOK k₂ = true) (h : fullPath root k₁ = fullPath root k₂) : k₁ = k₂ := by
  obtain ⟨n₁, a₁, g₁⟩ := k₁
  obtain ⟨n₂, a₂, g₂⟩ := k₂
  have s₁ := (content_key_no_traversal h₁).2
  have s₂ := (content_key_no_traversal h₂).2
  simp only [segments, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at s₁ s₂
  simp only [fullPath, relPath, List.append_cancel_left_eq, List.cons.injEq, true_and] at h
  obtain ⟨hn, r1⟩ := split_sep s₁.1.2.2.2.2.1 s₂.1.2.2.2.2.1 h
  obtain ⟨-, r2⟩ := split_sep s₁.2.1.2.2.2.2.1 s₂.2.1.2.2.2.2.1 r1
  obtain ⟨-, r3⟩ := split_sep s₁.2.2.1.2.2.2.2.1 s₂.2.2.1.2.2.2.2.1 r2
  simp only [keyOK, shaOK, Bool.and_eq_true, beq_iff_eq] at h₁ h₂
  obtain ⟨hs, hg⟩ := List.append_inj r3 (by rw [h₁.1.2.1, h₂.1.2.1])
  simp only [List.cons.injEq, true_and] at hg; rw [hn, hs, hg]
-- Distinct generations of one tenant (even for byte-identical content) never share a physical path,
-- so unlinking an old generation can never delete a concurrent re-upload.
theorem content_key_monotonic_nonreuse {r : Repo} (hi : RepoInv r) {ns sha₁ sha₂ root : Bytes} {g₁ g₂ : Nat}
    (hk₁ : keyOK ⟨ns, sha₁, genId g₁⟩ = true) (hk₂ : keyOK ⟨ns, sha₂, genId g₂⟩ = true)
    (he₁ : (ns, g₁) ∈ r.log) (he₂ : (ns, g₂) ∈ r.log) (hne : g₁ ≠ g₂) :
    fullPath root ⟨ns, sha₁, genId g₁⟩ ≠ fullPath root ⟨ns, sha₂, genId g₂⟩ := by
  intro h
  have := congrArg ObjectKey.gen (physical_path_injective hk₁ hk₂ h)
  exact hne (toHexN_injective 16 g₁ g₂ (hi.2 _ he₁).2 (hi.2 _ he₂).2 this)
/-! ### `LocalFsStore` open flags (portable `fd-open` word: 4 = CREAT, 8 = EXCL, 64 = NOFOLLOW) -/
def pCreat : Nat := 4
def pExcl : Nat := 8
def pNofollow : Nat := 64
-- `rt_w1f_flags`: portable word to Linux flags (arch 0 = x86-64, else AArch64), always with O_CLOEXEC.
def kernelFlags (arch af : Nat) : Nat :=
  let kf := af &&& 3
  let kf := if af &&& 4 != 0 then kf ||| 64 else kf
  let kf := if af &&& 8 != 0 then kf ||| 128 else kf
  let kf := if af &&& 16 != 0 then kf ||| 512 else kf
  let kf := if af &&& 32 != 0 then kf ||| 1024 else kf
  let kf := if af &&& 64 != 0 then kf ||| (if arch = 0 then 131072 else 32768) else kf
  kf ||| 524288
inductive Sys where
  | openAt (path : Bytes) (flags mode : Nat)
  | pwrite
  | fdatasync
  | close
  | fsyncDir
  | unlink (path : Bytes)
  | rename (src dst : Bytes)
-- Destination blob: `(fd-open final-path 77 384)`; reads: `(fd-open final-path 64 0)`.
def createProgram (root : Bytes) (k : ObjectKey) : List Sys :=
  [.openAt (fullPath root k) 77 384, .pwrite, .fdatasync, .close, .fsyncDir]
def readProgram (root : Bytes) (k : ObjectKey) : List Sys := [.openAt (fullPath root k) 64 0, .close]
def localFsOps (root : Bytes) (k : ObjectKey) : List Sys := createProgram root k ++ readProgram root k
def isRename : Sys → Bool
  | .rename .. => true
  | _ => false
theorem local_fs_flags_enforce_nofollow_excl (root : Bytes) (k : ObjectKey) :
    (∀ p fl m, Sys.openAt p fl m ∈ localFsOps root k → fl &&& pNofollow = pNofollow) ∧
      (∀ fl m, Sys.openAt (fullPath root k) fl m ∈ createProgram root k →
        fl &&& pCreat = pCreat ∧ fl &&& pExcl = pExcl) ∧
      (∀ op ∈ localFsOps root k, isRename op = false) ∧
      (kernelFlags 0 77 &&& (131072 ||| 128 ||| 64 ||| 524288) = 131072 ||| 128 ||| 64 ||| 524288) ∧
      (kernelFlags 1 77 &&& (32768 ||| 128 ||| 64 ||| 524288) = 32768 ||| 128 ||| 64 ||| 524288) ∧
      (kernelFlags 0 64 &&& 131072 = 131072) ∧ (kernelFlags 1 64 &&& 32768 = 32768) := by
  refine ⟨fun p fl m h => ?_, fun fl m h => ?_, fun op h => ?_, by decide, by decide, by decide, by decide⟩
  · simp only [localFsOps, createProgram, readProgram, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, reduceCtorEq, Sys.openAt.injEq] at h
    rcases h with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> decide
  · simp only [createProgram, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, Sys.openAt.injEq] at h
    obtain ⟨-, rfl, -⟩ := h; decide
  · simp only [localFsOps, createProgram, readProgram, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at h
    rcases h with (rfl | rfl | rfl | rfl | rfl) | (rfl | rfl) <;> rfl
inductive Node where
  | file (content : Bytes)
  | symlink (target : Bytes)
inductive OpenRes where
  | ok
  | eexist
  | eloop
  | enoent
-- Leaf semantics of `open(2)`: `O_NOFOLLOW` on a symlink leaf is `ELOOP`; `O_CREAT|O_EXCL` on an
-- existing leaf is `EEXIST`; only a create of an absent leaf writes a new entry.
def openLeaf (fs : List (Bytes × Node)) (p : Bytes) (fl : Nat) : OpenRes × List (Bytes × Node) :=
  match fs.lookup p with
  | some (.symlink _) => if fl &&& pNofollow != 0 then (.eloop, fs) else (.ok, fs)
  | some (.file _) => if fl &&& pCreat != 0 && fl &&& pExcl != 0 then (.eexist, fs) else (.ok, fs)
  | none => if fl &&& pCreat != 0 then (.ok, (p, .file []) :: fs) else (.enoent, fs)
-- An existing key (file or symlink) is never opened for writing or replaced by the create.
theorem create_never_overwrites (fs : List (Bytes × Node)) (p : Bytes) (n : Node) (h : fs.lookup p = some n) :
    (openLeaf fs p 77).2 = fs ∧ (openLeaf fs p 77).1 ≠ .ok := by
  unfold openLeaf; rw [h]; cases n <;> simp [pCreat, pExcl, pNofollow]
theorem leaf_symlink_eloop (fs : List (Bytes × Node)) (p t : Bytes) (h : fs.lookup p = some (.symlink t)) :
    (openLeaf fs p 77).1 = .eloop ∧ (openLeaf fs p 64).1 = .eloop := by
  unfold openLeaf; rw [h]; simp [pNofollow]
/-! ### Orphan sweep happens-before (`storage-local-sweep-orphans!`)

Each upload registers its `gen` in `ActiveUploads` BEFORE creating `final-path` and unregisters
ONLY after the `MvcRepo` commit returned `Ok` (or after an abort that removed its own file). The
sweep freezes candidates at `T0`, reads `min-active-gen` at `T1 >= T0`, reads committed generations
from the authoritative Writer at `T2 >= T1`, and unlinks candidates below `min-active-gen` that are
absent from that snapshot. -/
structure Upload where
  gen : Nat
  tReg : Nat
  tCreate : Nat
  commit : Option Nat
  unreg : Option Nat
  aborted : Bool
def Upload.wf (u : Upload) : Prop :=
  u.tReg ≤ u.tCreate ∧
    ∀ tu, u.unreg = some tu → (u.aborted = true ∧ u.commit = none) ∨ ∃ tm, u.commit = some tm ∧ tm ≤ tu
def activeAt (t : Nat) (u : Upload) : Bool :=
  u.tReg ≤ t && match u.unreg with
    | none => true
    | some tu => t < tu
def committedBy (t : Nat) (u : Upload) : Bool :=
  match u.commit with
  | some tm => tm ≤ t
  | none => false
def minOr : List Nat → Option Nat
  | [] => none
  | x :: r => some (min x ((minOr r).getD x))
theorem minOr_le {xs : List Nat} {x : Nat} (h : x ∈ xs) : ∃ m, minOr xs = some m ∧ m ≤ x := by
  induction xs with
  | nil => cases h
  | cons y r ih =>
    simp only [minOr]; cases List.mem_cons.mp h with
    | inl e => subst e; exact (.intro _ (.intro rfl (Nat.min_le_left _ _)))
    | inr e =>
      obtain ⟨m, hm, hle⟩ := ih e
      rw [hm]; exact ⟨_, rfl, by simp only [Option.getD_some]; omega⟩
def belowMin (mo : Option Nat) (g : Nat) : Bool :=
  match mo with
  | none => true
  | some m => g < m
def sweep (us : List Upload) (T0 T1 T2 : Nat) : List Upload :=
  let minActive := minOr ((us.filter (activeAt T1)).map (·.gen))
  let committed := (us.filter (committedBy T2)).map (·.gen)
  (us.filter (·.tCreate ≤ T0)).filter fun u => belowMin minActive u.gen && !(committed.contains u.gen)
-- No blob that is ever committed (before OR after the sweep) and no blob whose upload is still live
-- at or after `T1` is ever unlinked.
theorem orphan_sweep_happens_before_sound {us : List Upload} {T0 T1 T2 : Nat} (h01 : T0 ≤ T1)
    (h12 : T1 ≤ T2) (hwf : ∀ u ∈ us, u.wf) {u : Upload} (hu : u ∈ sweep us T0 T1 T2) :
    u.commit = none ∧ ∀ t, T1 ≤ t → activeAt t u = false := by
  simp only [sweep, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    List.contains_eq_mem, decide_eq_false_iff_not] at hu
  obtain ⟨⟨hmem, hc0⟩, hbelow, hnc⟩ := hu
  obtain ⟨hrc, hun⟩ := hwf u hmem
  -- Any upload active at T1 has its generation at or above `min-active-gen`.
  have notActive : activeAt T1 u = false := by
    cases ha : activeAt T1 u with
    | false => rfl
    | true =>
      obtain ⟨m, hm, hle⟩ := minOr_le (List.mem_map.mpr ⟨u, List.mem_filter.mpr ⟨hmem, ha⟩, rfl⟩)
      rw [hm] at hbelow; simp [belowMin] at hbelow; omega
  have hreg : u.tReg ≤ T1 := by omega
  refine ⟨?_, fun t ht => ?_⟩
  · cases hcm : u.commit with
    | none => rfl
    | some tm =>
      exfalso; by_cases hle : tm <= T2
      · exact hnc (List.mem_map.mpr ⟨u, List.mem_filter.mpr ⟨hmem, by simp [committedBy, hcm, hle]⟩, rfl⟩)
      · -- Committed after T2 >= T1: it cannot have unregistered by T1, so it was active at T1.
        have : activeAt T1 u = true := by
          simp only [activeAt, Bool.and_eq_true, decide_eq_true_eq]; refine (.intro hreg ?_); cases hur : u.unreg with
          | none => rfl
          | some tu =>
            rcases hun tu hur with ⟨-, hn⟩ | ⟨tm', hm', hle'⟩
            (. rw [hcm] at hn; cases hn); (. rw [hcm] at hm'; cases hm'; simp; omega)
        rw [notActive] at this; cases this
  · cases hat : activeAt t u with
    | false => rfl
    | true =>
      exfalso
      have : activeAt T1 u = true := by
        simp only [activeAt, Bool.and_eq_true, decide_eq_true_eq] at hat |-; refine (.intro hreg ?_)
        cases hur : u.unreg with
        | none => rfl | some tu => rw [hur] at hat; simp at hat |-; omega
      rw [notActive] at this; cases this
-- Liveness side: an unregistered, uncommitted candidate below every active generation is reclaimed.
theorem sweep_reclaims_orphan {us : List Upload} {T0 T1 T2 : Nat} {u : Upload} (hm : u ∈ us)
    (hc : u.tCreate ≤ T0) (hnc : ∀ v ∈ us, committedBy T2 v = true → v.gen ≠ u.gen)
    (hlt : ∀ v ∈ us, activeAt T1 v = true → u.gen < v.gen) : u ∈ sweep us T0 T1 T2 := by
  simp only [sweep, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  refine ⟨⟨hm, hc⟩, ?_, ?_⟩
  · cases hmo : minOr ((us.filter (activeAt T1)).map (·.gen)) with
    | none => rfl
    | some m =>
      simp only [belowMin, decide_eq_true_eq]
      have : ∀ xs : List Nat, (∀ x ∈ xs, u.gen < x) → ∀ m, minOr xs = some m → u.gen < m := by
        intro xs hx; induction xs with
        | nil => intro m h; cases h
        | cons y r ih =>
          intro m h; simp only [minOr, Option.some.injEq] at h; have hy := hx y (List.mem_cons_self ..)
          cases hr : minOr r with
          | none => rw [hr] at h; simp only [Option.getD_none] at h; omega
          | some m' =>
            rw [hr] at h; simp only [Option.getD_some] at h
            have := ih (fun x hx' => hx x (List.mem_cons_of_mem _ hx')) m' hr; omega
      exact this _ (fun x hx => by
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
        exact hlt v (List.mem_filter.mp hv).1 (List.mem_filter.mp hv).2) m hmo
  · simp only [List.contains_eq_mem, decide_eq_false_iff_not, List.mem_map, List.mem_filter, not_exists,
      not_and]
    intro v hv he; exact hnc v hv.1 hv.2 he
-- Non-vacuity: a tenant key with a 64-hex digest and a counter-issued `gen-id` is well formed.
theorem key_witness : keyOK ⟨bs "t-42", List.replicate 64 97, genId 5⟩ = true := by decide
end UploadKeySymlinkContainment
/-! ## W6-M6. Drain state machine termination (`lib/mvc/app_unified.aln`, `transport_core.aln`, ...)

Discrete millisecond clock. The lifecycle machine `Running -> Draining -> Teardown` answers new requests
with HTTP `503` in Phase A (`Draining`) and only lets `inflight` fall, up to `drain-grace-ms`; `tls_split`
handoffs are events of the same machine and are rejected once `Teardown` begins. Phase B runs the 7
teardown steps in order under ONE shared monotonic `shutdown-dl = phase-b-start + 28000`, clipping every
step to `min(step-cap, remaining)`. The listener step acks only on the conjunction of explicit
transport-owner close acks, and `listenersActive` is derived from whether that step is confirmed in the
log; the concurrent cooperative waits / kills inside every other multi-actor step are summarized by that
step's `need` and `ack`. Boundary assumption: OS close / exit syscalls respect the runtime timeouts. -/
namespace DrainStateMachineTermination
-- Lifecycle phase: `Running`, then `Draining` (Phase A), then `Teardown` (Phase B); never backwards.
inductive Phase where
  | running
  | draining
  | teardown
  deriving DecidableEq
-- `inflight` counts admitted requests; `conns` counts connections `tls_split` handed to `'h1`/`'h2`.
structure AState where
  phase : Phase
  inflight : Nat
  conns : Nat
  deriving DecidableEq
inductive AEv where
  | beginDrain
  | beginTeardown
  | arrive
  | finish
  | handoff
  deriving DecidableEq
inductive Resp where
  | admitted
  | unavailable503
  | refused
  | handoffAccepted
  | handoffRejected
  | silent
  deriving DecidableEq
-- `handoff` is a synchronous `TlsAccH1Active` / `TlsAccH2Active` request answered by `tls_split`.
def stepA (s : AState) : AEv → AState × Resp
  | .beginDrain => match s.phase with
    | .running => ({ s with phase := .draining }, .silent)
    | _ => (s, .silent)
  | .beginTeardown => match s.phase with
    | .running => (s, .silent)
    | _ => ({ s with phase := .teardown }, .silent)
  | .arrive => match s.phase with
    | .running => ({ s with inflight := s.inflight + 1 }, .admitted)
    | .draining => (s, .unavailable503)
    | .teardown => (s, .refused)
  | .finish => ({ s with inflight := s.inflight - 1 }, .silent)
  | .handoff => match s.phase with
    | .teardown => (s, .handoffRejected)
    | _ => ({ s with conns := s.conns + 1 }, .handoffAccepted)
def runA : AState → List AEv → AState
  | s, [] => s
  | s, e :: r => runA (stepA s e).1 r
def respsA : AState → List AEv → List Resp
  | _, [] => []
  | s, e :: r => (stepA s e).2 :: respsA (stepA s e).1 r
theorem draining_rejects_503 (s : AState) (h : s.phase = .draining) : stepA s .arrive = (s, .unavailable503) := by
  simp [stepA, h]
theorem stepA_after_running (s : AState) (h : s.phase ≠ .running) (e : AEv) :
    (stepA s e).1.phase ≠ .running ∧ (stepA s e).1.inflight ≤ s.inflight ∧ (stepA s e).2 ≠ .admitted ∧
      (s.phase = .teardown →
        (stepA s e).1.phase = .teardown ∧ (stepA s e).1.conns ≤ s.conns ∧ (stepA s e).2 ≠ .handoffAccepted) := by
  obtain ⟨ph, i, c⟩ := s
  cases ph <;> cases e <;> simp_all [stepA] <;> omega
-- Once draining, `inflight` is monotonically non-increasing and no request is admitted over ANY event
-- sequence (including `handoff` and `beginTeardown`).
theorem inflight_monotone_draining (evs : List AEv) :
    ∀ s : AState, s.phase ≠ .running →
      (runA s evs).phase ≠ .running ∧ (runA s evs).inflight ≤ s.inflight ∧ .admitted ∉ respsA s evs := by
  induction evs with
  | nil => intro s h; exact ⟨h, Nat.le_refl _, List.not_mem_nil⟩
  | cons e r ih =>
    intro s h
    obtain ⟨p1, p2, p3, -⟩ := stepA_after_running s h e
    obtain ⟨i1, i2, i3⟩ := ih _ p1
    refine (.intro i1 (.intro (Nat.le_trans i2 p2) ?_)); simp only [respsA, List.mem_cons, not_or]
    exact ⟨fun hc => p3 hc.symm, i3⟩
-- `tls_split` rejects EVERY late `TlsAccH1Active` / `TlsAccH2Active` handoff once teardown has begun:
-- over any later event sequence the machine stays in `Teardown`, never accepts a handoff, and neither
-- `conns` nor `inflight` grows.
theorem late_handoff_rejected (evs : List AEv) :
    ∀ s : AState, s.phase = .teardown →
      (runA s evs).phase = .teardown ∧ .handoffAccepted ∉ respsA s evs ∧ (runA s evs).conns ≤ s.conns ∧
        (runA s evs).inflight ≤ s.inflight := by
  induction evs with
  | nil => intro s h; exact ⟨h, List.not_mem_nil, Nat.le_refl _, Nat.le_refl _⟩
  | cons e r ih =>
    intro s h
    obtain ⟨-, p2, -, p4⟩ := stepA_after_running s (by rw [h]; decide) e
    obtain ⟨q1, q2, q3⟩ := p4 h
    obtain ⟨i1, i2, i3, i4⟩ := ih _ q1
    refine ⟨i1, ?_, Nat.le_trans i3 q2, Nat.le_trans i4 p2⟩
    simp only [respsA, List.mem_cons, not_or]
    exact ⟨fun hc => q3 hc.symm, i2⟩
theorem handoff_step_rejected (s : AState) (h : s.phase = .teardown) :
    stepA s .handoff = (s, .handoffRejected) := by simp [stepA, h]
-- Non-vacuity: handoffs are accepted while running and draining, and rejected only in teardown.
theorem lifecycle_witness :
    respsA ⟨.running, 0, 0⟩ [.arrive, .handoff, .beginDrain, .arrive, .handoff, .finish, .beginTeardown,
      .handoff, .arrive] =
      [.admitted, .handoffAccepted, .silent, .unavailable503, .handoffAccepted, .silent, .silent,
        .handoffRejected, .refused] ∧
    runA ⟨.running, 0, 0⟩ [.arrive, .handoff, .beginDrain, .arrive, .handoff, .finish, .beginTeardown,
      .handoff, .arrive] = ⟨.teardown, 0, 2⟩ := by
  decide +kernel
structure PhaseA where
  drained : Bool
  tEnd : Nat
-- `drain-begin-and-wait` is called exactly once and returns at the drain point or at `drain-dl`.
def phaseA (t0 grace drainAt : Nat) : PhaseA :=
  if drainAt ≤ grace then ⟨true, t0 + drainAt⟩ else ⟨false, t0 + grace⟩
inductive Step where
  | listeners | triggerMaint | telemetry | jobs | repo | brokerRevokeGate | drainCoord
  deriving DecidableEq
def cap : Step → Nat
  | .listeners => 6500 | .triggerMaint => 2000 | .telemetry => 2000 | .jobs => 6000
  | .repo => 7000 | .brokerRevokeGate => 2500 | .drainCoord => 2000
-- `MvcRepo` (step 5) stops BEFORE the `StreamBroker` + `revoke` bridge + `GateCmd` step.
def phase1 : List Step := [.listeners, .triggerMaint, .telemetry, .jobs, .repo]
def phase2 : List Step := [.brokerRevokeGate, .drainCoord]
def order : List Step := phase1 ++ phase2
def teardownBudget : Nat := 28000
theorem caps_sum : (order.map cap).foldr (· + ·) 0 = teardownBudget := by decide
structure StepEnv where
  need : Nat
  ack : Bool
structure Entry where
  step : Step
  start : Nat
  stop : Nat
  confirmed : Bool
-- A step is confirmed only if it completes (and acks) inside `min(step-cap, remaining(shutdown-dl))`.
def runStep (dl now : Nat) (st : Step) (env : StepEnv) : Entry :=
  if env.need ≤ min (cap st) (dl - now) then ⟨st, now, now + env.need, env.ack⟩
  else ⟨st, now, now + min (cap st) (dl - now), false⟩
def runSteps (dl : Nat) (env : Step → StepEnv) : Nat → List Step → List Entry
  | _, [] => []
  | now, st :: rest => runStep dl now st (env st) :: runSteps dl env (runStep dl now st (env st)).stop rest
def finish (dl : Nat) (env : Step → StepEnv) : Nat → List Step → Nat
  | now, [] => now
  | now, st :: rest => finish dl env (runStep dl now st (env st)).stop rest
theorem runStep_bounds (dl now : Nat) (st : Step) (env : StepEnv) :
    (runStep dl now st env).start = now ∧ (runStep dl now st env).step = st ∧
      now ≤ (runStep dl now st env).stop ∧ (runStep dl now st env).stop ≤ now + cap st ∧
      (now ≤ dl → (runStep dl now st env).stop ≤ dl) ∧
      ((runStep dl now st env).confirmed = true → env.ack = true ∧ env.need ≤ cap st) := by
  unfold runStep; split
  · refine ⟨rfl, rfl, by simp, by simp; omega, fun _ => by simp; omega, fun h => ⟨h, by omega⟩⟩
  · refine ⟨rfl, rfl, by simp, by simp; omega, fun _ => by simp; omega, fun h => by cases h⟩
theorem runSteps_append (dl : Nat) (env : Step → StepEnv) (xs ys : List Step) :
    ∀ now, runSteps dl env now (xs ++ ys) = runSteps dl env now xs ++ runSteps dl env (finish dl env now xs) ys := by
  induction xs with
  | nil => intro now; rfl | cons x r ih => intro now; simp only [List.cons_append, runSteps, finish, ih]
theorem runSteps_steps (dl : Nat) (env : Step → StepEnv) (xs : List Step) :
    ∀ now, (runSteps dl env now xs).map (·.step) = xs := by
  induction xs with
  | nil => intro now; rfl | cons x r ih => intro now; simp only [runSteps, List.map_cons, ih, (runStep_bounds ..).2.1]
theorem runSteps_bounds (dl : Nat) (env : Step → StepEnv) (xs : List Step) :
    ∀ now, now ≤ finish dl env now xs ∧ finish dl env now xs ≤ now + (xs.map cap).foldr (· + ·) 0 ∧
      (now ≤ dl → finish dl env now xs ≤ dl) ∧
      ∀ e ∈ runSteps dl env now xs, now ≤ e.start ∧ e.start ≤ e.stop ∧ e.stop ≤ finish dl env now xs ∧
        (now ≤ dl → e.stop ≤ dl) := by
  induction xs with
  | nil => intro now; simp [finish, runSteps]
  | cons x r ih =>
    intro now
    obtain ⟨b1, -, b3, b4, b5, -⟩ := runStep_bounds dl now x (env x)
    obtain ⟨i1, i2, i3, i4⟩ := ih (runStep dl now x (env x)).stop
    simp only [finish, runSteps, List.map_cons, List.foldr_cons, List.mem_cons]
    refine ⟨by omega, by omega, fun h => i3 (b5 h), fun e he => ?_⟩
    rcases he with rfl | he; (. exact (.intro (by omega) (.intro (by omega) (.intro i1 b5))))
    · obtain ⟨j1, j2, j3, j4⟩ := i4 e he
      exact ⟨by omega, j2, j3, fun h => j4 (b5 h)⟩
-- Transport-owner close acks summarized by the listener step.
structure ListenerAcks where
  h1Closed : Bool
  hsClosed : Bool
  h2GoawayFlushed : Bool
  h2TrClosed : Bool
  h3QuicAcked : Bool
-- `tls_split` `'h1`/`'hs`, `H2WCloseResult(flush-ok && H2TrCloseRes)`, H3 `quic-listener-close` owner ack.
def ListenerAcks.allClosed (a : ListenerAcks) : Bool :=
  a.h1Closed && a.hsClosed && (a.h2GoawayFlushed && a.h2TrClosed) && a.h3QuicAcked
theorem allClosed_iff (a : ListenerAcks) :
    a.allClosed = true ↔ a.h1Closed = true ∧ a.hsClosed = true ∧ a.h2GoawayFlushed = true ∧
      a.h2TrClosed = true ∧ a.h3QuicAcked = true := by
  simp [ListenerAcks.allClosed, and_assoc]
structure Env where
  t0 : Nat
  grace : Nat
  drainAt : Nat
  listenerNeed : Nat
  acks : ListenerAcks
  other : Step → StepEnv
  residualListener : Bool
-- The listener step acks iff every transport owner acked its close; other steps use `other`.
def Env.steps (e : Env) : Step → StepEnv
  | .listeners => ⟨e.listenerNeed, e.acks.allClosed⟩
  | st => e.other st
def listenersConfirmed (log : List Entry) : Bool := log.any fun x => x.step == .listeners && x.confirmed
inductive Outcome where
  | graceful
  | deadlineExpired
  deriving DecidableEq
structure Final where
  outcome : Outcome
  callerReturned : Bool
  listenersActive : Bool
  returnTime : Nat
  shutdownDl : Nat
  log : List Entry
def shutdown (e : Env) : Final :=
  let a := phaseA e.t0 e.grace e.drainAt
  let dl := a.tEnd + teardownBudget
  let log := runSteps dl e.steps a.tEnd order
  let ok := a.drained && log.all (·.confirmed)
  { outcome := if ok then .graceful else .deadlineExpired
    callerReturned := true
    listenersActive := !listenersConfirmed log && e.residualListener
    returnTime := finish dl e.steps a.tEnd order
    shutdownDl := dl
    log := log }
theorem phaseA_end (e : Env) : (phaseA e.t0 e.grace e.drainAt).tEnd ≤ e.t0 + e.grace := by
  unfold phaseA; split <;> simp <;> omega
-- Bounded caller return within `drain-grace-ms + 28000` on EVERY path.
theorem caller_returns_bounded (e : Env) :
    (shutdown e).callerReturned = true ∧ (shutdown e).returnTime ≤ e.t0 + e.grace + teardownBudget := by
  refine ⟨rfl, ?_⟩
  have h := (runSteps_bounds ((phaseA e.t0 e.grace e.drainAt).tEnd + teardownBudget) e.steps order
    (phaseA e.t0 e.grace e.drainAt).tEnd).2.1
  rw [caps_sum] at h; have := phaseA_end e; simp only [shutdown]; omega
-- Every teardown step starts at or after the previous one and ends by the ONE shared `shutdown-dl`.
theorem teardown_within_shutdown_dl (e : Env) :
    ∀ x ∈ (shutdown e).log, x.stop ≤ (shutdown e).shutdownDl ∧ x.stop - x.start ≤ cap x.step := by
  intro x hx; simp only [shutdown] at hx |-
  refine ⟨((runSteps_bounds _ e.steps order _).2.2.2 x hx).2.2.2 (by omega), ?_⟩
  -- Every entry is some `runStep` output, whose duration is clipped by its step cap.
  have : ∀ (xs : List Step) now, ∀ y ∈ runSteps ((phaseA e.t0 e.grace e.drainAt).tEnd + teardownBudget)
      e.steps now xs, y.stop - y.start ≤ cap y.step := by
    intro xs
    induction xs with
    | nil => intro now y hy; cases hy
    | cons s r ih =>
      intro now y hy
      simp only [runSteps, List.mem_cons] at hy
      rcases hy with rfl | hy
      · obtain ⟨b1, b2, -, b4, -, -⟩ := runStep_bounds ((phaseA e.t0 e.grace e.drainAt).tEnd + teardownBudget)
          now s (e.steps s)
        rw [b1, b2]; omega
      · exact ih _ y hy
  exact this order _ x hx
-- `MvcRepo` is stopped (its step ended) before the `revoke` bridge step starts.
theorem repo_before_revoke (e : Env) :
    ∀ x ∈ (shutdown e).log, ∀ y ∈ (shutdown e).log, x.step = .repo → y.step = .brokerRevokeGate →
      x.stop ≤ y.start := by
  intro x hx y hy hxs hys; simp only [shutdown, order] at hx hy; rw [runSteps_append] at hx hy
  generalize hdl : (phaseA e.t0 e.grace e.drainAt).tEnd + teardownBudget = dl at hx hy
  generalize ht : (phaseA e.t0 e.grace e.drainAt).tEnd = t at hx hy
  have notIn2 : ∀ z ∈ runSteps dl e.steps (finish dl e.steps t phase1) phase2, z.step ≠ .repo := by
    intro z hz hzs
    have := List.mem_map_of_mem (f := (·.step)) hz
    rw [runSteps_steps, hzs] at this; exact absurd this (by decide +kernel)
  have notIn1 : ∀ z ∈ runSteps dl e.steps t phase1, z.step ≠ .brokerRevokeGate := by
    intro z hz hzs
    have := List.mem_map_of_mem (f := (·.step)) hz
    rw [runSteps_steps, hzs] at this; exact absurd this (by decide +kernel)
  rcases List.mem_append.mp hx with hx1 | hx2
  · rcases List.mem_append.mp hy with hy1 | hy2
    · exact absurd hys (notIn1 y hy1)
    · have a := ((runSteps_bounds dl e.steps phase1 t).2.2.2 x hx1).2.2.1
      have b := ((runSteps_bounds dl e.steps phase2 _).2.2.2 y hy2).1; omega
  · exact absurd hxs (notIn2 x hx2)
theorem graceful_iff (e : Env) :
    (shutdown e).outcome = .graceful ↔ e.drainAt ≤ e.grace ∧ ∀ x ∈ (shutdown e).log, x.confirmed = true := by
  simp only [shutdown, phaseA]; split; (. simp_all)
  . rename_i hn; constructor; (. intro h; simp at h); (. intro h; exact absurd h.1 hn)
theorem phaseA_expiry_forces_deadline (e : Env) (h : e.grace < e.drainAt) :
    (shutdown e).outcome = .deadlineExpired := by
  cases ho : (shutdown e).outcome with
  | deadlineExpired => rfl | graceful => have := ((graceful_iff e).mp ho).1; omega
theorem step_entry_exists (e : Env) (s : Step) (hs : s ∈ order) : ∃ x ∈ (shutdown e).log, x.step = s := by
  simp only [shutdown]
  have := runSteps_steps ((phaseA e.t0 e.grace e.drainAt).tEnd + teardownBudget) e.steps order
    (phaseA e.t0 e.grace e.drainAt).tEnd
  rw [← this] at hs
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hs
  exact ⟨x, hx, rfl⟩
theorem entry_confirmed_ack (e : Env) : ∀ x ∈ (shutdown e).log, x.confirmed = true →
    (e.steps x.step).ack = true ∧ (e.steps x.step).need ≤ cap x.step := by
  simp only [shutdown]
  have : ∀ (xs : List Step) now, ∀ y ∈ runSteps ((phaseA e.t0 e.grace e.drainAt).tEnd + teardownBudget)
      e.steps now xs, y.confirmed = true → (e.steps y.step).ack = true ∧ (e.steps y.step).need ≤ cap y.step := by
    intro xs
    induction xs with
    | nil => intro now y hy; cases hy
    | cons s r ih =>
      intro now y hy
      simp only [runSteps, List.mem_cons] at hy
      rcases hy with rfl | hy
      · intro hc
        obtain ⟨-, b2, -, -, -, b6⟩ := runStep_bounds ((phaseA e.t0 e.grace e.drainAt).tEnd + teardownBudget)
          now s (e.steps s)
        rw [b2]; exact b6 hc
      · exact ih _ y hy
  exact this order _
-- Any unconfirmed transport close (H2 `H2WCloseResult = nil`, unacked QUIC close, ...) or any step
-- exceeding its sub-cap yields `ShutdownDeadlineExpired`, never `ShutdownGraceful`.
theorem unconfirmed_step_forces_deadline (e : Env) (s : Step) (hs : s ∈ order)
    (h : (e.steps s).ack = false ∨ (e.steps s).need > cap s) : (shutdown e).outcome = .deadlineExpired := by
  cases ho : (shutdown e).outcome with
  | deadlineExpired => rfl
  | graceful =>
    obtain ⟨x, hx, rfl⟩ := step_entry_exists e s hs
    have := entry_confirmed_ack e x hx (((graceful_iff e).mp ho).2 x hx); rcases h with h | h
    (. rw [h] at this; cases this.1); (. omega)
-- A confirmed `.listeners` entry in the log means every transport owner acked its close in time.
theorem listeners_confirmed_owners_closed (e : Env) (h : listenersConfirmed (shutdown e).log = true) :
    e.acks.h1Closed = true ∧ e.acks.hsClosed = true ∧ e.acks.h2GoawayFlushed = true ∧
      e.acks.h2TrClosed = true ∧ e.acks.h3QuicAcked = true := by
  obtain ⟨x, hx, hc⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq] at hc; have := (entry_confirmed_ack e x hx hc.2).1; rw [hc.1] at this
  exact (allClosed_iff e.acks).mp this
-- `listenersActive` is derived from the log: a confirmed listener close is never reported active, on
-- either outcome.
theorem confirmed_listeners_inactive (e : Env) (h : listenersConfirmed (shutdown e).log = true) :
    (shutdown e).listenersActive = false := by
  show (!listenersConfirmed (shutdown e).log && e.residualListener) = false; rw [h]; rfl
theorem listeners_active_only_if_unconfirmed (e : Env) (h : (shutdown e).listenersActive = true) :
    listenersConfirmed (shutdown e).log = false ∧ e.residualListener = true := by
  change (!listenersConfirmed (shutdown e).log && e.residualListener) = true at h; simpa using h
-- `ShutdownGraceful` confirms every log entry, hence the `.listeners` entry that `order` guarantees.
theorem graceful_confirms_listeners (e : Env) (h : (shutdown e).outcome = .graceful) :
    listenersConfirmed (shutdown e).log = true := by
  obtain ⟨x, hx, hs⟩ := step_entry_exists e .listeners (by decide)
  have hc := ((graceful_iff e).mp h).2 x hx; exact List.any_eq_true.mpr (.intro x (.intro hx (by simp [hs, hc])))
-- `ShutdownGraceful` implies every transport owner closed, `listenersActive = false`, and a returned caller.
theorem graceful_closes_listeners (e : Env) (h : (shutdown e).outcome = .graceful) :
    (shutdown e).listenersActive = false ∧ (shutdown e).callerReturned = true ∧
      e.acks.h1Closed = true ∧ e.acks.hsClosed = true ∧ e.acks.h2GoawayFlushed = true ∧
      e.acks.h2TrClosed = true ∧ e.acks.h3QuicAcked = true := by
  have hl := graceful_confirms_listeners e h
  exact ⟨confirmed_listeners_inactive e hl, rfl, listeners_confirmed_owners_closed e hl⟩
-- Any single unacked transport owner (H1/HS close, H2 GOAWAY flush, H2 transport close, QUIC owner ack)
-- leaves the listener step unconfirmed and yields `ShutdownDeadlineExpired`.
theorem unconfirmed_listener_close_forces_deadline (e : Env)
    (h : e.acks.h1Closed = false ∨ e.acks.hsClosed = false ∨ e.acks.h2GoawayFlushed = false ∨
      e.acks.h2TrClosed = false ∨ e.acks.h3QuicAcked = false) :
    (shutdown e).outcome = .deadlineExpired := by
  have ha : (e.steps .listeners).ack = false := by
    show e.acks.allClosed = false; rcases h with h | h | h | h | h <;> simp [ListenerAcks.allClosed, h]
  exact unconfirmed_step_forces_deadline e .listeners (by decide +kernel) (Or.inl ha)
def allAcked : ListenerAcks := ⟨true, true, true, true, true⟩
-- Honesty: on the deadline path with an unconfirmed listener close, `listenersActive` may be `true`
-- (an unowned QUIC listener may still be unwinding), while the caller still returns in time.
theorem deadline_listeners_may_remain_active :
    ∃ e : Env, (shutdown e).outcome = .deadlineExpired ∧ (shutdown e).listenersActive = true ∧
      (shutdown e).callerReturned = true := by
  refine ⟨⟨0, 0, 0, 0, { allAcked with h3QuicAcked := false }, fun _ => ⟨0, true⟩, true⟩, by decide, by decide, rfl⟩
-- A confirmed listener close stays reported closed even when a LATER step times out.
theorem later_timeout_keeps_listeners_closed :
    ∃ e : Env, (shutdown e).outcome = .deadlineExpired ∧ (shutdown e).listenersActive = false ∧
      e.residualListener = true := by
  refine ⟨⟨0, 10, 0, 0, allAcked, fun st => ⟨0, st != .drainCoord⟩, true⟩, by decide, by decide, rfl⟩
-- Non-vacuity: a drained Phase A with every transport owner and step acked in time reaches
-- `ShutdownGraceful` with listeners closed, even with a residual listener flag set.
theorem graceful_witness :
    (shutdown ⟨0, 10, 0, 6500, allAcked, fun _ => ⟨0, true⟩, true⟩).outcome = .graceful ∧
      (shutdown ⟨0, 10, 0, 6500, allAcked, fun _ => ⟨0, true⟩, true⟩).listenersActive = false := by
  decide +kernel
end DrainStateMachineTermination
/-! ## W6-M7. Unified nonce allocator disjointness (`lib/mvc/app.aln`, `transport_core.aln`)

`GateCmd` hands disjoint `(UnifiedNonceGrant slot=65534 base count=4096 epoch-tag)` blocks to `K = 4`
unexported `UnifiedNonceIssuer` shards; each shard dispenses `seq = next-seq` and advances it BEFORE
replying. Actor mailbox serialization of each shard and of `GateCmd` is the boundary assumption
(every event below is one atomic actor step). -/
namespace UnifiedNonceAllocatorDisjointness
def h1MaxSlot : Nat := 15999
def unifiedSlot : Nat := 65534
def directSlot : Nat := 65535
def seqLimit : Nat := 2 ^ 40
def blockSize : Nat := 4096
-- `(rt-tag, BootKey.epoch)`.
structure Tag where
  rt : Nat
  epoch : Nat
  deriving DecidableEq
structure Grant where
  slot : Nat
  base : Nat
  count : Nat
  tag : Tag
-- `UnifiedNonceBlock`: remaining range `[next, stop)`.
structure Block where
  slot : Nat
  next : Nat
  stop : Nat
  tag : Tag
structure Gate where
  tag : Tag
  next : Nat
structure Nonce where
  tag : Tag
  slot : Nat
  seq : Nat
  deriving DecidableEq
structure Issued where
  shard : Fin 4
  nonce : Nonce
structure Sys where
  expected : Tag
  gate : Gate
  shards : Fin 4 → Block
  used : List Tag
  log : List Issued
def grantOf (g : Gate) : Grant := ⟨unifiedSlot, g.next, blockSize, g.tag⟩
def upd (f : Fin 4 → Block) (i : Fin 4) (b : Block) : Fin 4 → Block := fun j => if j = i then b else f j
inductive Ev where
  | serve (i : Fin 4)
  | refill (i : Fin 4)
  | stop (i : Fin 4)
  | restart (t : Tag)
def serveOK (s : Sys) (b : Block) : Prop :=
  b.tag = s.expected ∧ b.slot = unifiedSlot ∧ b.next < b.stop ∧ b.next < seqLimit
instance (s : Sys) (b : Block) : Decidable (serveOK s b) := by unfold serveOK; infer_instance
def step (s : Sys) : Ev → Sys
  | .serve i =>
    if serveOK s (s.shards i) then
      { s with shards := upd s.shards i { s.shards i with next := (s.shards i).next + 1 },
               log := ⟨i, ⟨s.expected, unifiedSlot, (s.shards i).next⟩⟩ :: s.log }
    else s
  | .refill i =>
    if (grantOf s.gate).tag = s.expected ∧ (grantOf s.gate).slot = unifiedSlot then
      { s with gate := { s.gate with next := s.gate.next + blockSize },
               shards := upd s.shards i ⟨unifiedSlot, s.gate.next, s.gate.next + blockSize, s.gate.tag⟩ }
    else { s with gate := { s.gate with next := s.gate.next + blockSize } }
  | .stop i => { s with shards := upd s.shards i { s.shards i with next := (s.shards i).stop } }
  | .restart t => if t ∈ s.used then s else { s with gate := ⟨t, 0⟩, used := t :: s.used }
def init (t : Tag) : Sys := ⟨t, ⟨t, 0⟩, fun _ => ⟨unifiedSlot, 0, 0, t⟩, [t], []⟩
inductive Reachable : Sys → Prop where
  | init (t : Tag) : Reachable (init t)
  | step {s : Sys} (e : Ev) : Reachable s → Reachable (step s e)
structure Inv (s : Sys) : Prop where
  used : s.expected ∈ s.used
  blocks : ∀ i, (s.shards i).tag = s.expected ∧ (s.shards i).slot = unifiedSlot ∧
    (s.shards i).next ≤ (s.shards i).stop
  shape : ∀ x ∈ s.log, x.nonce.tag = s.expected ∧ x.nonce.slot = unifiedSlot ∧ x.nonce.seq < seqLimit
  nodup : (s.log.map (·.nonce)).Nodup
  mono : ∀ x ∈ s.log, x.nonce.seq < (s.shards x.shard).next
  fresh : ∀ i, ∀ x ∈ s.log, x.shard ≠ i → ¬((s.shards i).next ≤ x.nonce.seq ∧ x.nonce.seq < (s.shards i).stop)
  disj : ∀ i j, i ≠ j → (s.shards i).stop ≤ (s.shards j).next ∨ (s.shards j).stop ≤ (s.shards i).next ∨
    (s.shards i).stop ≤ (s.shards i).next ∨ (s.shards j).stop ≤ (s.shards j).next
  gateUsed : s.gate.tag ∈ s.used
  gate : s.gate.tag = s.expected → (∀ x ∈ s.log, x.nonce.seq < s.gate.next) ∧ ∀ i, (s.shards i).stop ≤ s.gate.next
theorem upd_self (f : Fin 4 → Block) (i : Fin 4) (b : Block) : upd f i b i = b := by simp [upd]
theorem upd_other (f : Fin 4 → Block) {i j : Fin 4} (b : Block) (h : j ≠ i) : upd f i b j = f j := by
  simp [upd, h]
theorem init_inv (t : Tag) : Inv (init t) where
  used := List.mem_singleton_self _
  blocks := fun _ => ⟨rfl, rfl, Nat.le_refl _⟩
  shape := fun _ h => by cases h
  nodup := List.nodup_nil
  mono := fun _ h => by cases h
  fresh := fun _ _ h => by cases h
  disj := fun _ _ _ => Or.inl (Nat.le_refl _)
  gateUsed := List.mem_singleton_self _
  gate := fun _ => ⟨fun _ h => (by cases h), fun _ => Nat.le_refl _⟩
theorem serve_inv {s : Sys} (h : Inv s) (i : Fin 4) : Inv (step s (.serve i)) := by
  simp only [step]; split
  · rename_i hc
    obtain ⟨-, -, hlt, hlim⟩ := hc
    have bi := h.blocks i; constructor; (all_goals dsimp only); (. exact h.used)
    · intro j
      by_cases hj : j = i; (. subst hj; rw [upd_self]; exact (.intro bi.1 (.intro bi.2.1 (by simp; omega))))
      · rw [upd_other _ _ hj]; exact h.blocks j
    · intro x hx
      cases List.mem_cons.mp hx with
      | inl e => subst e; exact (.intro rfl (.intro rfl hlim)) | inr e => exact h.shape x e
    · simp only [List.map_cons]
      refine List.nodup_cons.mpr ⟨fun hm => ?_, h.nodup⟩
      obtain ⟨x, hx, hxe⟩ := List.mem_map.mp hm
      (have hs : x.nonce.seq = (s.shards i).next := by rw [hxe]); by_cases hsh : x.shard = i
      (. have := h.mono x hx; rw [hsh] at this; omega); (. exact h.fresh i x hx hsh (.intro (by omega) (by omega)))
    · intro x hx
      cases List.mem_cons.mp hx with
      | inl e => subst e; simp [upd_self]
      | inr e =>
        have := h.mono x e; by_cases hsh : x.shard = i; (. rw [hsh] at this |-; rw [upd_self]; simp; omega)
        · rw [upd_other _ _ hsh]; exact this
    · intro j x hx hne
      cases List.mem_cons.mp hx with
      | inl e =>
        subst e
        have hji : j ≠ i := fun he => hne he.symm
        rw [upd_other _ _ hji]; have hd := h.disj i j (fun he => hji he.symm)
        intro ⟨a1, a2⟩; simp only at a1 a2; omega
      | inr e =>
        by_cases hj : j = i
        · subst hj; rw [upd_self]; intro ⟨a1, a2⟩
          exact h.fresh j x e hne ⟨by simp at a1; omega, a2⟩
        · rw [upd_other _ _ hj]; exact h.fresh j x e hne
    · intro j k hjk
      have hd := h.disj j k hjk; by_cases hj : j = i
      · subst hj; rw [upd_self, upd_other _ _ (fun he => hjk he.symm)]; simp; omega
      · by_cases hk : k = i
        · subst hk; rw [upd_self, upd_other _ _ hj]; simp; omega
        · rw [upd_other _ _ hj, upd_other _ _ hk]; exact hd
    · exact h.gateUsed
    · intro hg
      obtain ⟨g1, g2⟩ := h.gate hg
      refine ⟨fun x hx => ?_, fun j => ?_⟩
      . cases List.mem_cons.mp hx with | inl e => subst e; have := g2 i; simp; omega | inr e => exact g1 x e
      . by_cases hj : j = i; (. subst hj; rw [upd_self]; exact g2 j); (. rw [upd_other _ _ hj]; exact g2 j)
  · exact h
theorem refill_inv {s : Sys} (h : Inv s) (i : Fin 4) : Inv (step s (.refill i)) := by
  simp only [step]; split
  · rename_i hc
    have htag : s.gate.tag = s.expected := hc.1
    obtain ⟨g1, g2⟩ := h.gate htag
    constructor; (all_goals dsimp only); (. exact h.used)
    · intro j
      by_cases hj : j = i; (. subst hj; rw [upd_self]; exact (.intro htag (.intro rfl (by simp))))
      · rw [upd_other _ _ hj]; exact h.blocks j
    (. exact h.shape); (. exact h.nodup)
    · intro x hx
      by_cases hsh : x.shard = i; (. rw [hsh, upd_self]; exact g1 x hx); (. rw [upd_other _ _ hsh]; exact h.mono x hx)
    · intro j x hx hne
      by_cases hj : j = i; (. subst hj; rw [upd_self]; intro ha; have a1 := ha.1; have := g1 x hx; simp at a1; omega)
      · rw [upd_other _ _ hj]; exact h.fresh j x hx hne
    · intro j k hjk
      by_cases hj : j = i; (. subst hj; rw [upd_self, upd_other _ _ (fun he => hjk he.symm)]; have := g2 k; simp; omega)
      · by_cases hk : k = i
        · subst hk; rw [upd_self, upd_other _ _ hj]; have := g2 j; simp; omega
        · rw [upd_other _ _ hj, upd_other _ _ hk]; exact h.disj j k hjk
    · exact h.gateUsed
    · intro _
      refine ⟨fun x hx => by have := g1 x hx; simp; omega, fun j => ?_⟩
      by_cases hj : j = i; (. subst hj; rw [upd_self]; exact Nat.le_refl _)
      · rw [upd_other _ _ hj]; have := g2 j; simp; omega
  · constructor
    (all_goals dsimp only); (. exact h.used); (. exact h.blocks); (. exact h.shape); (. exact h.nodup); (. exact h.mono)
    (. exact h.fresh); (. exact h.disj); (. exact h.gateUsed)
    · intro hg
      obtain ⟨g1, g2⟩ := h.gate hg
      exact ⟨fun x hx => by have := g1 x hx; simp; omega, fun j => by have := g2 j; simp; omega⟩
theorem stop_inv {s : Sys} (h : Inv s) (i : Fin 4) : Inv (step s (.stop i)) := by
  simp only [step]; have bi := h.blocks i; constructor; (all_goals dsimp only); (. exact h.used)
  · intro j
    by_cases hj : j = i; (. subst hj; rw [upd_self]; exact (.intro bi.1 (.intro bi.2.1 (Nat.le_refl _))))
    · rw [upd_other _ _ hj]; exact h.blocks j
  (. exact h.shape); (. exact h.nodup)
  · intro x hx
    by_cases hsh : x.shard = i; (. rw [hsh, upd_self]; have := h.mono x hx; rw [hsh] at this; simp; omega)
    · rw [upd_other _ _ hsh]; exact h.mono x hx
  · intro j x hx hne
    by_cases hj : j = i
    · subst hj; rw [upd_self]; intro ⟨a1, a2⟩; simp at a1 a2; omega
    · rw [upd_other _ _ hj]; exact h.fresh j x hx hne
  · intro j k hjk
    by_cases hj : j = i; (. subst hj; rw [upd_self, upd_other _ _ (fun he => hjk he.symm)]; simp)
    · by_cases hk : k = i
      · subst hk; rw [upd_self, upd_other _ _ hj]; simp
      · rw [upd_other _ _ hj, upd_other _ _ hk]; exact h.disj j k hjk
  · exact h.gateUsed
  · intro hg
    obtain ⟨g1, g2⟩ := h.gate hg
    refine ⟨g1, fun j => ?_⟩
    by_cases hj : j = i; (. subst hj; rw [upd_self]; exact g2 j); (. rw [upd_other _ _ hj]; exact g2 j)
theorem restart_inv {s : Sys} (h : Inv s) (t : Tag) : Inv (step s (.restart t)) := by
  simp only [step]; split; (. exact h)
  · rename_i ht
    exact { used := List.mem_cons_of_mem _ h.used, blocks := h.blocks, shape := h.shape, nodup := h.nodup,
            mono := h.mono, fresh := h.fresh, disj := h.disj,
            gateUsed := List.mem_cons_self ..,
            gate := fun hg => by
              have e : t = s.expected := hg
              exact absurd (by rw [e]; exact h.used) ht }
theorem step_inv {s : Sys} (h : Inv s) (e : Ev) : Inv (step s e) := by
  cases e with
  | serve i => exact serve_inv h i | refill i => exact refill_inv h i | stop i => exact stop_inv h i
  | restart t => exact restart_inv h t
theorem reachable_inv {s : Sys} (h : Reachable s) : Inv s := by
  induction h with
  | init t => exact init_inv t | step e _ ih => exact step_inv ih e
-- Zero nonce reuse across requests, shards and (via the shared issuer) H1 / H2 / H3.
theorem nonce_unique {s : Sys} (h : Reachable s) : (s.log.map (·.nonce)).Nodup := (reachable_inv h).nodup
-- Strict per-shard monotonicity: a newly issued seq exceeds every seq that shard issued before.
theorem per_shard_monotonic {s : Sys} (h : Reachable s) (i : Fin 4) (hc : serveOK s (s.shards i)) :
    (step s (.serve i)).log = ⟨i, ⟨s.expected, unifiedSlot, (s.shards i).next⟩⟩ :: s.log ∧
      ∀ x ∈ s.log, x.shard = i → x.nonce.seq < (s.shards i).next := by
  refine ⟨by simp [step, hc], fun x hx hsh => ?_⟩
  have := (reachable_inv h).mono x hx; rw [hsh] at this; exact this
-- Pairwise disjointness of the shards' remaining ranges.
theorem shards_pairwise_disjoint {s : Sys} (h : Reachable s) (i j : Fin 4) (hij : i ≠ j) (n : Nat)
    (hi : (s.shards i).next ≤ n ∧ n < (s.shards i).stop) : ¬((s.shards j).next ≤ n ∧ n < (s.shards j).stop) := by
  have := (reachable_inv h).disj i j hij; omega
theorem exhaustion_fail_closed (s : Sys) (i : Fin 4) (h : seqLimit ≤ (s.shards i).next) :
    step s (.serve i) = s := by
  have : ¬ serveOK s (s.shards i) := fun hc => by have := hc.2.2.2; omega
  simp [step, this]
theorem issued_below_limit {s : Sys} (h : Reachable s) : ∀ x ∈ s.log, x.nonce.seq < seqLimit :=
  fun x hx => ((reachable_inv h).shape x hx).2.2
-- A block whose `epoch-tag` is not `(rt-tag, BootKey.epoch)` never dispenses, and a grant carrying
-- the wrong tag is never installed (the grant range is burned).
theorem wrong_epoch_tag_rejected (s : Sys) (i : Fin 4) :
    ((s.shards i).tag ≠ s.expected → step s (.serve i) = s) ∧
      (s.gate.tag ≠ s.expected → (step s (.refill i)).shards = s.shards ∧ (step s (.refill i)).log = s.log) := by
  refine ⟨fun hb => ?_, fun hg => ?_⟩
  · have : ¬ serveOK s (s.shards i) := fun hc => hb hc.1
    simp [step, this]
  · have : ¬((grantOf s.gate).tag = s.expected ∧ (grantOf s.gate).slot = unifiedSlot) := fun hc =>
      hg (by simpa [grantOf] using hc.1)
    simp [step, this]
-- Abandoned tails are burned: after `stop` the shard dispenses nothing until a fresh grant, and the
-- `GateCmd` cursor never moves backwards, so a burned range is never handed out again.
theorem abandoned_tail_burned (s : Sys) (i : Fin 4) :
    step (step s (.stop i)) (.serve i) = step s (.stop i) := by
  have : ¬ serveOK (step s (.stop i)) ((step s (.stop i)).shards i) := by
    simp [serveOK, step, upd_self]
  simp [step.eq_1, this]
theorem gate_cursor_monotone {s : Sys} (hr : Reachable s) (e : Ev) (ht : (step s e).gate.tag = s.gate.tag) :
    s.gate.next ≤ (step s e).gate.next := by
  cases e with
  | serve i => simp only [step]; split <;> simp | refill i => simp only [step]; split <;> simp | stop i => simp [step]
  | restart t =>
    simp only [step] at ht |-; split; (. exact Nat.le_refl _)
    . rename_i hn; simp only [ite_eq_right hn] at ht; exact absurd (by rw [ht]; exact (reachable_inv hr).gateUsed) hn
-- `GateCmd` is never restarted under an already-used `BootKey.epoch` tag.
theorem no_restart_same_epoch (s : Sys) (t : Tag) (h : t ∈ s.used) : step s (.restart t) = s := by
  simp [step, h]
theorem restart_never_reissues_expected {s : Sys} (h : Reachable s) (t : Tag) :
    (step s (.restart t)).gate.tag = s.expected → step s (.restart t) = s := by
  intro hg; simp only [step] at hg |-; split; (. rfl)
  · rename_i hn; simp only [ite_eq_right hn] at hg; exact absurd (hg ▸ (reachable_inv h).used) hn
/-! ### Slot disjointness and the 96-bit nonce (`mvc-nonce-encode`, as in AlienMvcSafety M5) -/
-- H1 acceptor slots `acceptor + 16 * k` with `acceptor <= 15`, `k <= 999`.
theorem h1_slot_bound (acc k : Nat) (ha : acc ≤ 15) (hk : k ≤ 999) : acc + 16 * k ≤ h1MaxSlot := by
  unfold h1MaxSlot; omega
theorem slots_pairwise_disjoint (s : Nat) (h : s ≤ h1MaxSlot) :
    s ≠ unifiedSlot ∧ s ≠ directSlot ∧ unifiedSlot ≠ directSlot := by
  unfold h1MaxSlot unifiedSlot directSlot at *; omega
structure NonceInput where
  bootEpoch : Nat
  workerSlot : Nat
  sealSeq : Nat
  deriving DecidableEq
def fits (n : NonceInput) : Prop := n.bootEpoch < 2 ^ 31 ∧ n.workerSlot < 2 ^ 16 ∧ n.sealSeq < 2 ^ 40
-- Big-endian 32 || 16 || 48 bits.
def encode (n : NonceInput) : Nat := n.bootEpoch * 2 ^ 64 + n.workerSlot * 2 ^ 48 + n.sealSeq
theorem encode_lt_2_96 {n : NonceInput} (h : fits n) : encode n < 2 ^ 96 := by
  obtain ⟨_, _, _⟩ := h; unfold encode; omega
theorem encode_injective {a b : NonceInput} (ha : fits a) (hb : fits b) (h : encode a = encode b) : a = b := by
  obtain ⟨a1, a2, a3⟩ := ha; obtain ⟨b1, b2, b3⟩ := hb
  unfold encode at h; have e1 : a.bootEpoch = b.bootEpoch := by omega
  (have e2 : a.workerSlot = b.workerSlot := by omega); have e3 : a.sealSeq = b.sealSeq := by omega
  cases a; cases b; simp_all
def toInput (n : Nonce) : NonceInput := ⟨n.tag.epoch, n.slot, n.seq⟩
theorem nonce_ext {a b : Nonce} (h1 : a.tag = b.tag) (h2 : a.slot = b.slot) (h3 : a.seq = b.seq) : a = b := by
  cases a; cases b; simp_all
theorem nodup_map_of_inj {α β : Type} {f : α → β} :
    ∀ {l : List α}, l.Nodup → (∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: r, hn, hi => by
    obtain ⟨ha, hr⟩ := List.nodup_cons.mp hn
    refine List.nodup_cons.mpr ⟨fun hm => ?_, nodup_map_of_inj hr fun x hx y hy =>
      hi x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)⟩
    obtain ⟨b, hb, he⟩ := List.mem_map.mp hm
    exact ha (hi a (List.mem_cons_self ..) b (List.mem_cons_of_mem _ hb) he.symm ▸ hb)
-- Composition: the unified issuer's 96-bit AEAD nonces are pairwise distinct under one BootKey.
theorem unified_nonces_96_unique {s : Sys} (h : Reachable s) (he : s.expected.epoch < 2 ^ 31) :
    (s.log.map fun x => encode (toInput x.nonce)).Nodup := by
  have hi := reachable_inv h
  have hfit : ∀ x ∈ s.log, fits (toInput x.nonce) := fun x hx => by
    obtain ⟨h1, h2, h3⟩ := hi.shape x hx
    refine ⟨by simp [toInput, h1, he], by simp [toInput, h2, unifiedSlot], by simpa [toInput, seqLimit] using h3⟩
  have := hi.nodup
  rw [show (s.log.map fun x => encode (toInput x.nonce)) = (s.log.map (·.nonce)).map (encode ∘ toInput) by
    simp [List.map_map]]
  apply nodup_map_of_inj this; intro a ha b hb hab
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
  obtain ⟨x1, x2, -⟩ := hi.shape x hx
  obtain ⟨y1, y2, -⟩ := hi.shape y hy
  have := encode_injective (hfit x hx) (hfit y hy) hab; simp only [toInput, NonceInput.mk.injEq] at this
  exact nonce_ext (x1.trans y1.symm) this.2.1 this.2.2
-- Cross-protocol: H1 (`slot <= 15999`), unified H1/H2/H3 (`65534`) and direct dispatch (`65535`)
-- nonces under one epoch never collide on the wire.
theorem cross_protocol_disjoint (ep h1 q1 q2 q3 : Nat) (he : ep < 2 ^ 31) (hs : h1 ≤ h1MaxSlot)
    (h1q : q1 < 2 ^ 40) (h2q : q2 < 2 ^ 40) (h3q : q3 < 2 ^ 40) :
    encode ⟨ep, h1, q1⟩ ≠ encode ⟨ep, unifiedSlot, q2⟩ ∧ encode ⟨ep, h1, q1⟩ ≠ encode ⟨ep, directSlot, q3⟩ ∧
      encode ⟨ep, unifiedSlot, q2⟩ ≠ encode ⟨ep, directSlot, q3⟩ := by
  unfold h1MaxSlot at hs
  have f1 : fits ⟨ep, h1, q1⟩ := ⟨he, by simp; omega, h1q⟩
  have f2 : fits ⟨ep, unifiedSlot, q2⟩ := ⟨he, by simp [unifiedSlot], h2q⟩
  have f3 : fits ⟨ep, directSlot, q3⟩ := ⟨he, by simp [directSlot], h3q⟩
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := congrArg NonceInput.workerSlot (encode_injective f1 f2 h); simp [unifiedSlot] at this; omega
  · have := congrArg NonceInput.workerSlot (encode_injective f1 f3 h); simp [directSlot] at this; omega
  · have := congrArg NonceInput.workerSlot (encode_injective f2 f3 h); simp [unifiedSlot, directSlot] at this
-- Non-vacuity: after one `GateCmd` grant the shard dispenses `(65534, 0)` and then `(65534, 1)`.
theorem issue_witness :
    ((step (step (step (init ⟨1, 1⟩) (.refill 0)) (.serve 0)) (.serve 0)).log.map (·.nonce.seq)) = [1, 0] := by
  decide +kernel
end UnifiedNonceAllocatorDisjointness
end AlienWebWave6Safety
/-! ## Axiom audit: every public theorem (W6-M1 .. W6-M7) must report only the standard kernel axioms
(`propext`, `Classical.choice`, `Quot.sound`) or none; `run_verify.aln --verify-acr-file` checks each report. -/
-- W6-M1 SsrfIpClassifierSoundness (48 theorems)
#print axioms AlienWebWave6Safety.SsrfIpClassifierSoundness.classifyIn_sound
#print axioms AlienWebWave6Safety.SsrfIpClassifierSoundness.classifyIn_nonglobal
#print axioms AlienWebWave6Safety.SsrfIpClassifierSoundness.table_nonglobal
#print axioms AlienWebWave6Safety.SsrfIpClassifierSoundness.table_loopback_entries
#print axioms AlienWebWave6Safety.SsrfIpClassifierSoundness.classify_loopback
#print axioms AlienWebWave6Safety.SsrfIpClassifierSoundness.blocked_of_entry
#print axioms AlienWebWave6Safety.SsrfIpClassifierSoundness.loopback_blocked
#print axioms AlienWebWave6Safety.SsrfIpClassifierSoundness.unwrap_v4
#print axioms AlienWebWave6Safety.SsrfIpClassifierSoundness.unwrap_v6_of_not_mapped
#print axioms AlienWebWave6Safety.SsrfIpClassifierSoundness.unwrap_mapped
#print axioms AlienWebWave6Safety.SsrfIpClassifierSoundness.blocks_loopback_v4
#print axioms AlienWebWave6Safety.SsrfIpClassifierSoundness.blocks_loopback_v6
#print axioms AlienWebWave6Safety.SsrfIpClassifierSoundness.test_gate_unlocks_only_loopback
#print axioms AlienWebWave6Safety.SsrfIpClassifierSoundness.blocks_v4_entry
#print axioms AlienWebWave6Safety.SsrfIpClassifierSoundness.blocks_this_network
#print axioms AlienWebWave6Safety.SsrfIpClassifierSoundness.blocks_rfc1918_10
#print axioms AlienWebWave6Safety.SsrfIpClassifierSoundness.blocks_rfc1918_172
#print axioms AlienWebWave6Safety.SsrfIpClassifierSoundness.blocks_rfc1918_192
#print axioms AlienWebWave6Safety.SsrfIpClassifierSoundness.blocks_cgnat
#print axioms AlienWebWave6Safety.SsrfIpClassifierSoundness.blocks_link_local_v4
#print axioms AlienWebWave6Safety.SsrfIpClassifierSoundness.blocks_cloud_metadata
#print axioms AlienWebWave6Safety.SsrfIpClassifierSoundness.blocks_multicast_v4
#print axioms AlienWebWave6Safety.SsrfIpClassifierSoundness.blocks_broadcast
#print axioms AlienWebWave6Safety.SsrfIpClassifierSoundness.blocks_reserved_v4
#print axioms AlienWebWave6Safety.SsrfIpClassifierSoundness.blocks_documentation_v4
#print axioms AlienWebWave6Safety.SsrfIpClassifierSoundness.blocks_v6_entry
#print axioms AlienWebWave6Safety.SsrfIpClassifierSoundness.blocks_unspecified_v6
#print axioms AlienWebWave6Safety.SsrfIpClassifierSoundness.blocks_nat64
#print axioms AlienWebWave6Safety.SsrfIpClassifierSoundness.blocks_teredo
#print axioms AlienWebWave6Safety.SsrfIpClassifierSoundness.blocks_documentation_v6
#print axioms AlienWebWave6Safety.SsrfIpClassifierSoundness.blocks_6to4
#print axioms AlienWebWave6Safety.SsrfIpClassifierSoundness.blocks_ula
#print axioms AlienWebWave6Safety.SsrfIpClassifierSoundness.blocks_link_local_v6
#print axioms AlienWebWave6Safety.SsrfIpClassifierSoundness.blocks_site_local
#print axioms AlienWebWave6Safety.SsrfIpClassifierSoundness.blocks_multicast_v6
#print axioms AlienWebWave6Safety.SsrfIpClassifierSoundness.ssrf_ipv4_mapped_equiv
#print axioms AlienWebWave6Safety.SsrfIpClassifierSoundness.mapped_never_more_permissive
#print axioms AlienWebWave6Safety.SsrfIpClassifierSoundness.extra_blocked_cidrs_mapped_equiv
#print axioms AlienWebWave6Safety.SsrfIpClassifierSoundness.ssrf_all_or_fail_sound
#print axioms AlienWebWave6Safety.SsrfIpClassifierSoundness.ssrf_rejects_empty
#print axioms AlienWebWave6Safety.SsrfIpClassifierSoundness.ssrf_rejects_over_16
#print axioms AlienWebWave6Safety.SsrfIpClassifierSoundness.ssrf_any_blocked_fails
#print axioms AlienWebWave6Safety.SsrfIpClassifierSoundness.dial_step_inv
#print axioms AlienWebWave6Safety.SsrfIpClassifierSoundness.dial_run_inv
#print axioms AlienWebWave6Safety.SsrfIpClassifierSoundness.dial_step_prov
#print axioms AlienWebWave6Safety.SsrfIpClassifierSoundness.dial_run_prov
#print axioms AlienWebWave6Safety.SsrfIpClassifierSoundness.dial_refines_validated
#print axioms AlienWebWave6Safety.SsrfIpClassifierSoundness.no_second_dns
#print axioms AlienWebWave6Safety.SsrfIpClassifierSoundness.allows_public_addresses
#print axioms AlienWebWave6Safety.SsrfIpClassifierSoundness.dial_witness
-- W6-M2 WebhookDualKeyReplaySoundness (21 theorems)
#print axioms AlienWebWave6Safety.WebhookDualKeyReplaySoundness.decimal_digits
#print axioms AlienWebWave6Safety.WebhookDualKeyReplaySoundness.decimal_roundtrip
#print axioms AlienWebWave6Safety.WebhookDualKeyReplaySoundness.decimal_injective
#print axioms AlienWebWave6Safety.WebhookDualKeyReplaySoundness.split_first_dot
#print axioms AlienWebWave6Safety.WebhookDualKeyReplaySoundness.validId_no_dot
#print axioms AlienWebWave6Safety.WebhookDualKeyReplaySoundness.decimal_no_dot
#print axioms AlienWebWave6Safety.WebhookDualKeyReplaySoundness.frame_injective
#print axioms AlienWebWave6Safety.WebhookDualKeyReplaySoundness.foldl_or
#print axioms AlienWebWave6Safety.WebhookDualKeyReplaySoundness.eagerOr_iff
#print axioms AlienWebWave6Safety.WebhookDualKeyReplaySoundness.macHit_iff
#print axioms AlienWebWave6Safety.WebhookDualKeyReplaySoundness.mem_liveKeys
#print axioms AlienWebWave6Safety.WebhookDualKeyReplaySoundness.verify_implies_fresh_id_and_mac
#print axioms AlienWebWave6Safety.WebhookDualKeyReplaySoundness.expired_always_rejected
#print axioms AlienWebWave6Safety.WebhookDualKeyReplaySoundness.future_skew_always_rejected
#print axioms AlienWebWave6Safety.WebhookDualKeyReplaySoundness.no_clock_rejected
#print axioms AlienWebWave6Safety.WebhookDualKeyReplaySoundness.duplicate_signature_header_rejected
#print axioms AlienWebWave6Safety.WebhookDualKeyReplaySoundness.rotation_continuity
#print axioms AlienWebWave6Safety.WebhookDualKeyReplaySoundness.retirement_after_expiry_soundness
#print axioms AlienWebWave6Safety.WebhookDualKeyReplaySoundness.replay_rejected_after_accept
#print axioms AlienWebWave6Safety.WebhookDualKeyReplaySoundness.receive_requires_verify
#print axioms AlienWebWave6Safety.WebhookDualKeyReplaySoundness.verify_witness
-- W6-M3 TelemetryCardinalityBound (20 theorems)
#print axioms AlienWebWave6Safety.TelemetryCardinalityBound.method_domain_size
#print axioms AlienWebWave6Safety.TelemetryCardinalityBound.status_domain_size
#print axioms AlienWebWave6Safety.TelemetryCardinalityBound.mem_allMethods
#print axioms AlienWebWave6Safety.TelemetryCardinalityBound.mem_allStatus
#print axioms AlienWebWave6Safety.TelemetryCardinalityBound.raw_method_excluded
#print axioms AlienWebWave6Safety.TelemetryCardinalityBound.raw_status_excluded
#print axioms AlienWebWave6Safety.TelemetryCardinalityBound.raw_path_excluded
#print axioms AlienWebWave6Safety.TelemetryCardinalityBound.allPairs_length
#print axioms AlienWebWave6Safety.TelemetryCardinalityBound.mem_allPairs
#print axioms AlienWebWave6Safety.TelemetryCardinalityBound.recordHttp_inv
#print axioms AlienWebWave6Safety.TelemetryCardinalityBound.http_series_bounded
#print axioms AlienWebWave6Safety.TelemetryCardinalityBound.http_stream_bounded
#print axioms AlienWebWave6Safety.TelemetryCardinalityBound.normQueue_mem
#print axioms AlienWebWave6Safety.TelemetryCardinalityBound.domain_sizes
#print axioms AlienWebWave6Safety.TelemetryCardinalityBound.ins_nodup
#print axioms AlienWebWave6Safety.TelemetryCardinalityBound.ins_subset
#print axioms AlienWebWave6Safety.TelemetryCardinalityBound.step_inv
#print axioms AlienWebWave6Safety.TelemetryCardinalityBound.inv_series_bounded
#print axioms AlienWebWave6Safety.TelemetryCardinalityBound.global_series_bounded
#print axioms AlienWebWave6Safety.TelemetryCardinalityBound.catalog_sum
#print axioms AlienWebWave6Safety.TelemetryCardinalityBound.series_witness
-- W6-M4 MailHeaderCrlfSafety (22 theorems)
#print axioms AlienWebWave6Safety.MailHeaderCrlfSafety.printable_crlf_free
#print axioms AlienWebWave6Safety.MailHeaderCrlfSafety.visible_crlf_free
#print axioms AlienWebWave6Safety.MailHeaderCrlfSafety.date_crlf_free
#print axioms AlienWebWave6Safety.MailHeaderCrlfSafety.msg_id_crlf_free
#print axioms AlienWebWave6Safety.MailHeaderCrlfSafety.ehlo_domain_crlf_free
#print axioms AlienWebWave6Safety.MailHeaderCrlfSafety.sasl_crlf_nul_free
#print axioms AlienWebWave6Safety.MailHeaderCrlfSafety.http_auth_header_safe
#print axioms AlienWebWave6Safety.MailHeaderCrlfSafety.name_grammar
#print axioms AlienWebWave6Safety.MailHeaderCrlfSafety.reserved_case_folded
#print axioms AlienWebWave6Safety.MailHeaderCrlfSafety.validated_email_crlf_free
#print axioms AlienWebWave6Safety.MailHeaderCrlfSafety.wire_lf_count
#print axioms AlienWebWave6Safety.MailHeaderCrlfSafety.render_one_lf_per_line
#print axioms AlienWebWave6Safety.MailHeaderCrlfSafety.foldByte_colon
#print axioms AlienWebWave6Safety.MailHeaderCrlfSafety.no_bcc_prefix
#print axioms AlienWebWave6Safety.MailHeaderCrlfSafety.fixed_headers_safe
#print axioms AlienWebWave6Safety.MailHeaderCrlfSafety.lines_not_bcc
#print axioms AlienWebWave6Safety.MailHeaderCrlfSafety.bcc_never_in_data_headers
#print axioms AlienWebWave6Safety.MailHeaderCrlfSafety.bcc_in_envelope
#print axioms AlienWebWave6Safety.MailHeaderCrlfSafety.splitLines_crlf_free
#print axioms AlienWebWave6Safety.MailHeaderCrlfSafety.dot_stuff_line_ne_dot
#print axioms AlienWebWave6Safety.MailHeaderCrlfSafety.dot_stuff_transparency
#print axioms AlienWebWave6Safety.MailHeaderCrlfSafety.render_witness
-- W6-M5 UploadKeySymlinkContainment (22 theorems)
#print axioms AlienWebWave6Safety.UploadKeySymlinkContainment.nsChar_safe
#print axioms AlienWebWave6Safety.UploadKeySymlinkContainment.hex_ns
#print axioms AlienWebWave6Safety.UploadKeySymlinkContainment.segSafe_of
#print axioms AlienWebWave6Safety.UploadKeySymlinkContainment.content_key_no_traversal
#print axioms AlienWebWave6Safety.UploadKeySymlinkContainment.split_sep
#print axioms AlienWebWave6Safety.UploadKeySymlinkContainment.toHexN_length
#print axioms AlienWebWave6Safety.UploadKeySymlinkContainment.toHexN_hex
#print axioms AlienWebWave6Safety.UploadKeySymlinkContainment.hexDigit_inj
#print axioms AlienWebWave6Safety.UploadKeySymlinkContainment.toHexN_injective
#print axioms AlienWebWave6Safety.UploadKeySymlinkContainment.genId_ok
#print axioms AlienWebWave6Safety.UploadKeySymlinkContainment.alloc_spec
#print axioms AlienWebWave6Safety.UploadKeySymlinkContainment.alloc_fresh
#print axioms AlienWebWave6Safety.UploadKeySymlinkContainment.alloc_inv
#print axioms AlienWebWave6Safety.UploadKeySymlinkContainment.physical_path_injective
#print axioms AlienWebWave6Safety.UploadKeySymlinkContainment.content_key_monotonic_nonreuse
#print axioms AlienWebWave6Safety.UploadKeySymlinkContainment.local_fs_flags_enforce_nofollow_excl
#print axioms AlienWebWave6Safety.UploadKeySymlinkContainment.create_never_overwrites
#print axioms AlienWebWave6Safety.UploadKeySymlinkContainment.leaf_symlink_eloop
#print axioms AlienWebWave6Safety.UploadKeySymlinkContainment.minOr_le
#print axioms AlienWebWave6Safety.UploadKeySymlinkContainment.orphan_sweep_happens_before_sound
#print axioms AlienWebWave6Safety.UploadKeySymlinkContainment.sweep_reclaims_orphan
#print axioms AlienWebWave6Safety.UploadKeySymlinkContainment.key_witness
-- W6-M6 DrainStateMachineTermination (21 theorems)
#print axioms AlienWebWave6Safety.DrainStateMachineTermination.draining_rejects_503
#print axioms AlienWebWave6Safety.DrainStateMachineTermination.stepA_after_running
#print axioms AlienWebWave6Safety.DrainStateMachineTermination.inflight_monotone_draining
#print axioms AlienWebWave6Safety.DrainStateMachineTermination.late_handoff_rejected
#print axioms AlienWebWave6Safety.DrainStateMachineTermination.handoff_step_rejected
#print axioms AlienWebWave6Safety.DrainStateMachineTermination.lifecycle_witness
#print axioms AlienWebWave6Safety.DrainStateMachineTermination.caps_sum
#print axioms AlienWebWave6Safety.DrainStateMachineTermination.runStep_bounds
#print axioms AlienWebWave6Safety.DrainStateMachineTermination.runSteps_append
#print axioms AlienWebWave6Safety.DrainStateMachineTermination.runSteps_steps
#print axioms AlienWebWave6Safety.DrainStateMachineTermination.runSteps_bounds
#print axioms AlienWebWave6Safety.DrainStateMachineTermination.allClosed_iff
#print axioms AlienWebWave6Safety.DrainStateMachineTermination.phaseA_end
#print axioms AlienWebWave6Safety.DrainStateMachineTermination.caller_returns_bounded
#print axioms AlienWebWave6Safety.DrainStateMachineTermination.teardown_within_shutdown_dl
#print axioms AlienWebWave6Safety.DrainStateMachineTermination.repo_before_revoke
#print axioms AlienWebWave6Safety.DrainStateMachineTermination.graceful_iff
#print axioms AlienWebWave6Safety.DrainStateMachineTermination.phaseA_expiry_forces_deadline
#print axioms AlienWebWave6Safety.DrainStateMachineTermination.step_entry_exists
#print axioms AlienWebWave6Safety.DrainStateMachineTermination.entry_confirmed_ack
#print axioms AlienWebWave6Safety.DrainStateMachineTermination.unconfirmed_step_forces_deadline
#print axioms AlienWebWave6Safety.DrainStateMachineTermination.listeners_confirmed_owners_closed
#print axioms AlienWebWave6Safety.DrainStateMachineTermination.confirmed_listeners_inactive
#print axioms AlienWebWave6Safety.DrainStateMachineTermination.listeners_active_only_if_unconfirmed
#print axioms AlienWebWave6Safety.DrainStateMachineTermination.graceful_confirms_listeners
#print axioms AlienWebWave6Safety.DrainStateMachineTermination.graceful_closes_listeners
#print axioms AlienWebWave6Safety.DrainStateMachineTermination.unconfirmed_listener_close_forces_deadline
#print axioms AlienWebWave6Safety.DrainStateMachineTermination.deadline_listeners_may_remain_active
#print axioms AlienWebWave6Safety.DrainStateMachineTermination.later_timeout_keeps_listeners_closed
#print axioms AlienWebWave6Safety.DrainStateMachineTermination.graceful_witness
-- W6-M7 UnifiedNonceAllocatorDisjointness (28 theorems)
#print axioms AlienWebWave6Safety.UnifiedNonceAllocatorDisjointness.upd_self
#print axioms AlienWebWave6Safety.UnifiedNonceAllocatorDisjointness.upd_other
#print axioms AlienWebWave6Safety.UnifiedNonceAllocatorDisjointness.init_inv
#print axioms AlienWebWave6Safety.UnifiedNonceAllocatorDisjointness.serve_inv
#print axioms AlienWebWave6Safety.UnifiedNonceAllocatorDisjointness.refill_inv
#print axioms AlienWebWave6Safety.UnifiedNonceAllocatorDisjointness.stop_inv
#print axioms AlienWebWave6Safety.UnifiedNonceAllocatorDisjointness.restart_inv
#print axioms AlienWebWave6Safety.UnifiedNonceAllocatorDisjointness.step_inv
#print axioms AlienWebWave6Safety.UnifiedNonceAllocatorDisjointness.reachable_inv
#print axioms AlienWebWave6Safety.UnifiedNonceAllocatorDisjointness.nonce_unique
#print axioms AlienWebWave6Safety.UnifiedNonceAllocatorDisjointness.per_shard_monotonic
#print axioms AlienWebWave6Safety.UnifiedNonceAllocatorDisjointness.shards_pairwise_disjoint
#print axioms AlienWebWave6Safety.UnifiedNonceAllocatorDisjointness.exhaustion_fail_closed
#print axioms AlienWebWave6Safety.UnifiedNonceAllocatorDisjointness.issued_below_limit
#print axioms AlienWebWave6Safety.UnifiedNonceAllocatorDisjointness.wrong_epoch_tag_rejected
#print axioms AlienWebWave6Safety.UnifiedNonceAllocatorDisjointness.abandoned_tail_burned
#print axioms AlienWebWave6Safety.UnifiedNonceAllocatorDisjointness.gate_cursor_monotone
#print axioms AlienWebWave6Safety.UnifiedNonceAllocatorDisjointness.no_restart_same_epoch
#print axioms AlienWebWave6Safety.UnifiedNonceAllocatorDisjointness.restart_never_reissues_expected
#print axioms AlienWebWave6Safety.UnifiedNonceAllocatorDisjointness.h1_slot_bound
#print axioms AlienWebWave6Safety.UnifiedNonceAllocatorDisjointness.slots_pairwise_disjoint
#print axioms AlienWebWave6Safety.UnifiedNonceAllocatorDisjointness.encode_lt_2_96
#print axioms AlienWebWave6Safety.UnifiedNonceAllocatorDisjointness.encode_injective
#print axioms AlienWebWave6Safety.UnifiedNonceAllocatorDisjointness.nonce_ext
#print axioms AlienWebWave6Safety.UnifiedNonceAllocatorDisjointness.nodup_map_of_inj
#print axioms AlienWebWave6Safety.UnifiedNonceAllocatorDisjointness.unified_nonces_96_unique
#print axioms AlienWebWave6Safety.UnifiedNonceAllocatorDisjointness.cross_protocol_disjoint
#print axioms AlienWebWave6Safety.UnifiedNonceAllocatorDisjointness.issue_witness
