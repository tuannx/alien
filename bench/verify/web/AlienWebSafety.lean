/- AlienWeb Formal Safety Models (`bench/verify/web/AlienWebSafety.lean`)
   Dependency-free Lean 4 (Init core only, no Lake, no Mathlib, 0 sorry, 0 admit, 0 custom axioms).

   Proves six core abstract safety models corresponding to `docs/ALIEN-WEB-DESIGN.md` Section 9 (Models 1-6)
   plus seven formal verification extensions (Models 7-13):
   1. `HtmlEscapeSafety`: Byte-level HTML text escaping (`escapeText`), JSON-script escaping (`escapeJsonScript`),
      real byte-prefix URL scheme allowlist (`safeUrlBytes` checking `http://`, `https://`, `mailto:`, single-slash
      `/`, `./`, `../`, `#`, `?` while rejecting C0/DEL controls, backslash `\`, and `//`), and `u-` user ID prefixing.
   2. `AlpnTlsSafety`: Single-writer monotonic write-sequence uniqueness (`sentNonces.Nodup`), FIFO KeyUpdate
      queueing, and `ConnSupervisor` close-once + single `SocketBudget` release strictly after both halves exit.
   3. `AlnrStreamSafety`: Monotonic odd stream IDs (`NoDup`), single-stream directional phase machine
      (`idle -> open -> halfClosedRemote | drainingEarly -> closed`), `GOAWAY` last-stream freeze, and
      directional credit bounds (`used <= granted`, `avail <= maxWin`).
   4. `WebSessionProto`: Finite-state binary protocol graph duality involution (`dualGraph (dualGraph g) = g`)
      for unary, server-stream, and live-view session descriptors.
   5. `LiveCdcFreshness`: Single-shard monotonic `lastApplied` watermark, `shardCommit`/`applyContiguous`/
      `watermarkSweep`/`resyncSnap` invariants, and conditional convergence reaching `shardHead` once a sweep
      and fresh snapshot (`snapTx >= max lastApplied targetTx`) complete.
   6. `ReaderFenceLease`: Multi-reader count fencing ensuring `pinReleased = true -> revoked = true /\ activeReaders = 0`.
   7. `Http1FramingSafety` (post-v2.4 extension): HTTP/1.1 request framing state machine matching `lib/web/server.aln`
      (case-insensitive CL/TE classification, strict decimal `parseDec` binding `bodyLen`, CL+TE / duplicate TE /
      non-chunked TE / HTTP/1.0 TE / duplicate CL / obs-fold / invalid header-value byte -> 400, HTTP/1.1 chunked TE
      without CL -> 411 before dispatch, HTAB and obs-text >= 128 allowed per `slice-hval-loop`) and path canonicalization
      matching `lib/web/router.aln` (rejecting empty, missing `/`, trailing `/` when len > 1, `//`, `.`, `..` as 404).
   8. `SafeHtmlStreamingSoundness` (post-v2.4 extension): Streaming `!strbuf` escaper soundness matching
      `lib/web/html.aln` (`strbuf-push-html-text!`, `strbuf-push-html-attr!`, `strbuf-push-safe-url!` with
      `#blocked-url`, C0/DEL stripping in attributes, validated tag/attr names, buffer-level `noRawSpecials`, and
      byte-for-byte equivalence to `HtmlEscapeSafety.escapeText`).
   9. `WsRfc6455FramingSafety`: RFC 6455 canonical payload-length uniqueness (7/16/64-bit, MSB clear), header
      acceptance matching `lib/web/ws.aln` (RSV, reserved opcodes, control FIN and <= 125 bytes, 1-byte close,
      masking policy in both directions), fragmentation state machine, IANA close-status predicate and status-less
      encoding of reserved codes, XOR mask involution, and the fail-closed single-Origin allowlist gate.
   10. `StaticBundleCspSafety`: `lib/web/static_bundle.aln` path safety and exact-key manifest resolution (no
      traversal, NUL, backslash, or decoding), `nosniff` on every branch, `no-cache` service-worker files, Profile A
      CSP script sources (no `'unsafe-inline'` / `'unsafe-eval'`, `'strict-dynamic'` only with a valid nonce), and
      distinct raw vs gzip (weakened) ETags.
   11. `DevReloadProtocolSafety`: `lib/web/dev_reload.aln` loopback Host/Origin allowlists, fail-closed
      `alien-dev-v1` negotiation, hub revision monotonicity, atomic subscribe + snapshot (no missed revision),
      8-client cap, 1 KiB inbound cap (1009), data-frame rejection (1008), and Close 1000 shutdown.
   12. `ByteRangeAndRateLimitSafety`: RFC 9110 single byte-range resolution bounds and token-bucket admission
      (capacity bound, capped refill, exact deduction, conservative deny with positive `retry_after`).
   13. `JwtAuthAndMultipartSafety`: HS256 JWT acceptance (pinned `alg`, 32-byte secret floor, trusted clock, required
      unexpired `exp`, `nbf`, tamper rejection under an injective MAC), RFC 7636 PKCE soundness, constant-time
      equality (reflexive, symmetric, sound), multipart framing (no close delimiter fails closed, byte and part caps),
      sanitized filenames (no separator, control byte or `..`), distinct identity/br/gzip ETags, q=0 and malformed-weight
      exclusion, W3C traceparent version gating and all-zero IDs, and fixnum-safe rate-limiter arithmetic.

   Model assumptions (honest scope): these are abstract transition-system and byte-automaton models of the pure
   Alien modules under `lib/web/`, paired with differential conformance and live integration tests in
   `tests/web/`. They are not mechanically extracted from compiled machine code. -/
namespace AlienWebSafety
-- ============================================================================
-- 1. HtmlEscapeSafety
-- ============================================================================
namespace HtmlEscapeSafety
def escapeByte (b : UInt8) : List UInt8 :=
  if b == 38 then [38, 97, 109, 112, 59]
  else if b == 60 then [38, 108, 116, 59]
  else if b == 62 then [38, 103, 116, 59]
  else if b == 34 then [38, 113, 117, 111, 116, 59]
  else if b == 39 then [38, 35, 120, 50, 55, 59]
  else [b]
def escapeText : List UInt8 -> List UInt8
  | [] => []
  | b :: rest => escapeByte b ++ escapeText rest
def noRawTagOrQuote (xs : List UInt8) : Prop :=
  ∀ c ∈ xs, c ≠ 60 ∧ c ≠ 62 ∧ c ≠ 34 ∧ c ≠ 39
theorem escapeByte_no_raw (b : UInt8) : noRawTagOrQuote (escapeByte b) := by
  unfold escapeByte noRawTagOrQuote; split
  · intro c hc; simp at hc; rcases hc with rfl | rfl | rfl | rfl | rfl <;> decide
  · split
    · intro c hc; simp at hc; rcases hc with rfl | rfl | rfl | rfl <;> decide
    · split
      · intro c hc; simp at hc; rcases hc with rfl | rfl | rfl | rfl <;> decide
      · split
        · intro c hc; simp at hc; rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        · split
          · intro c hc; simp at hc; rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          · intro c hc
            simp at hc; subst hc; rename_i h38 h60 h62 h34 h39; refine (.intro ?_ (.intro ?_ (.intro ?_ ?_)))
            (. intro h; subst h; exact h60 rfl); (. intro h; subst h; exact h62 rfl)
            (. intro h; subst h; exact h34 rfl); (. intro h; subst h; exact h39 rfl)
theorem escapeText_no_raw (xs : List UInt8) : noRawTagOrQuote (escapeText xs) := by
  induction xs with
  | nil => intro c hc; simp [escapeText] at hc
  | cons b rest ih =>
    intro c hc; simp [escapeText] at hc; rcases hc with h1 | h2; (. exact escapeByte_no_raw b c h1); (. exact ih c h2)
def escapeJsonScriptByte (b : UInt8) : List UInt8 :=
  if b == 60 then [92, 117, 48, 48, 51, 99]
  else if b == 62 then [92, 117, 48, 48, 51, 101]
  else if b == 38 then [92, 117, 48, 48, 50, 54]
  else [b]
def escapeJsonScript : List UInt8 -> List UInt8
  | [] => []
  | b :: rest => escapeJsonScriptByte b ++ escapeJsonScript rest
theorem escapeJsonScript_no_angle_or_amp (xs : List UInt8) :
    ∀ c ∈ escapeJsonScript xs, c ≠ 60 ∧ c ≠ 62 ∧ c ≠ 38 := by
  induction xs with
  | nil => intro c hc; simp [escapeJsonScript] at hc
  | cons b rest ih =>
    intro c hc; simp [escapeJsonScript] at hc; rcases hc with h1 | h2
    · unfold escapeJsonScriptByte at h1
      split at h1; (. simp at h1; rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      · split at h1
        · simp at h1; rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        · split at h1
          · simp at h1; rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          · simp at h1
            subst h1; rename_i h60 h62 h38; refine (.intro ?_ (.intro ?_ ?_)); (. intro h; subst h; exact h60 rfl)
            (. intro h; subst h; exact h62 rfl); (. intro h; subst h; exact h38 rfl)
    · exact ih c h2
def isBadUrlByte (b : UInt8) : Bool :=
  b <= 31 || b == 127 || b == 92
def hasBadUrlByte : List UInt8 -> Bool
  | [] => false
  | b :: rest => isBadUrlByte b || hasBadUrlByte rest
def isProtocolRelative : List UInt8 -> Bool
  | 47 :: 47 :: _ => true
  | _ => false
def asciiLowerByte (b : UInt8) : UInt8 :=
  if 65 ≤ b && b ≤ 90 then b + 32 else b
def startsWithCi : List UInt8 -> List UInt8 -> Bool
  | _, [] => true
  | [], _ :: _ => false
  | x :: xs, y :: ys => asciiLowerByte x == y && startsWithCi xs ys
def hasAllowedUrlPrefix (u : List UInt8) : Bool :=
  startsWithCi u [104, 116, 116, 112, 115, 58, 47, 47] || -- https://
  startsWithCi u [104, 116, 116, 112, 58, 47, 47] ||      -- http://
  startsWithCi u [109, 97, 105, 108, 116, 111, 58] ||     -- mailto:
  (match u with
   | 47 :: [] => true
   | 47 :: b :: _ => b != 47 && b != 92
   | 46 :: 47 :: _ => true
   | 46 :: 46 :: 47 :: _ => true
   | 35 :: _ => true
   | 63 :: _ => true
   | _ => false)
def safeUrlBytes (u : List UInt8) : List UInt8 :=
  if u.isEmpty || hasBadUrlByte u || isProtocolRelative u || !(hasAllowedUrlPrefix u) then
    [35, 98, 108, 111, 99, 107, 101, 100]
  else u
theorem hasBadUrlByte_false_forall (u : List UInt8) (h : hasBadUrlByte u = false) :
    ∀ b ∈ u, b > 31 ∧ b ≠ 127 ∧ b ≠ 92 := by
  induction u with
  | nil => intro b hb; simp at hb
  | cons x rest ih =>
    simp [hasBadUrlByte, isBadUrlByte] at h
    rcases h with ⟨⟨⟨h1, h2⟩, h3⟩, hrest⟩
    intro b hb; simp at hb; rcases hb with rfl | hmem; (. refine (.intro ?_ (.intro h2 h3)); omega)
    · exact ih hrest b hmem
theorem safeUrl_no_controls_or_backslash (u : List UInt8) :
    ∀ b ∈ safeUrlBytes u, b > 31 ∧ b ≠ 127 ∧ b ≠ 92 := by
  unfold safeUrlBytes; split
  . intro b hb; simp at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · rename_i hcond
    have hbad : hasBadUrlByte u = false := by cases hb : hasBadUrlByte u; (. rfl); (. exfalso; apply hcond; simp [hb])
    exact hasBadUrlByte_false_forall u hbad
theorem safeUrl_not_protocol_relative (u : List UInt8) :
    isProtocolRelative (safeUrlBytes u) = false := by
  unfold safeUrlBytes; split; (. decide)
  . rename_i hcond; cases hp : isProtocolRelative u; (. rfl); (. exfalso; apply hcond; simp [hp])
theorem safeUrl_enforces_prefix_allowlist (u : List UInt8) :
    hasAllowedUrlPrefix (safeUrlBytes u) = true := by
  unfold safeUrlBytes; split; (. decide)
  . rename_i hcond; cases hp : hasAllowedUrlPrefix u; (. exfalso; apply hcond; simp [hp]); (. rfl)
theorem safeUrl_blocks_javascript_and_tab :
    safeUrlBytes [106, 97, 118, 97, 115, 99, 114, 105, 112, 116, 58, 49] = [35, 98, 108, 111, 99, 107, 101, 100] ∧
    safeUrlBytes [106, 97, 118, 97, 9, 115, 99, 114, 105, 112, 116, 58, 49] = [35, 98, 108, 111, 99, 107, 101, 100] := by
  decide
def prefixUserId (xs : List UInt8) : List UInt8 :=
  117 :: 45 :: xs -- "u-"
theorem prefixUserId_never_starts_aw (xs : List UInt8) :
    startsWithCi (prefixUserId xs) [97, 119, 45] = false := by simp [prefixUserId, startsWithCi, asciiLowerByte]
theorem html_escape_witness :
    escapeText [60, 115, 62] = [38, 108, 116, 59, 115, 38, 103, 116, 59] ∧
    safeUrlBytes [47, 47, 101] = [35, 98, 108, 111, 99, 107, 101, 100] ∧
    safeUrlBytes [104, 116, 116, 112, 115, 58, 47, 47, 120] = [104, 116, 116, 112, 115, 58, 47, 47, 120] := by decide
end HtmlEscapeSafety
-- ============================================================================
-- 2. AlpnTlsSafety (Single-Owner Nonce Monotonicity & ConnSupervisor Close-Once)
-- ============================================================================
namespace AlpnTlsSafety
structure TlsConnState where
  readerAlive   : Bool
  writerAlive   : Bool
  writeSeq      : Nat
  sentNonces    : List Nat
  fdClosedCount : Nat
  budgetRelCnt  : Nat
  keyEpoch      : Nat
  pendingKU     : Nat
  deriving DecidableEq
def TlsConnState.init : TlsConnState :=
  { readerAlive := true, writerAlive := true, writeSeq := 0, sentNonces := [],
    fdClosedCount := 0, budgetRelCnt := 0, keyEpoch := 0, pendingKU := 0 }
inductive TlsStep : TlsConnState -> TlsConnState -> Prop where
  | writeRecord {s : TlsConnState} (hw : s.writerAlive = true) (hopen : s.fdClosedCount = 0) :
      TlsStep s { s with writeSeq := s.writeSeq + 1, sentNonces := s.writeSeq :: s.sentNonces }
  | enqueueKeyUpdate {s : TlsConnState} (hr : s.readerAlive = true) (hopen : s.fdClosedCount = 0) :
      TlsStep s { s with pendingKU := s.pendingKU + 1 }
  | applyKeyUpdate {s : TlsConnState} (hw : s.writerAlive = true) (hku : s.pendingKU > 0) (hopen : s.fdClosedCount = 0) :
      TlsStep s { s with keyEpoch := s.keyEpoch + 1, pendingKU := s.pendingKU - 1 }
  | readerExit {s : TlsConnState} (hr : s.readerAlive = true) :
      TlsStep s { s with readerAlive := false }
  | writerExit {s : TlsConnState} (hw : s.writerAlive = true) :
      TlsStep s { s with writerAlive := false }
  | supervisorClose {s : TlsConnState} (hr : s.readerAlive = false) (hw : s.writerAlive = false)
      (hopen : s.fdClosedCount = 0) :
      TlsStep s { s with fdClosedCount := 1, budgetRelCnt := 1 }
inductive Reachable : TlsConnState -> Prop where
  | base : Reachable TlsConnState.init
  | step {s s'} : Reachable s -> TlsStep s s' -> Reachable s'
def Inv (s : TlsConnState) : Prop :=
  (∀ x ∈ s.sentNonces, x < s.writeSeq) ∧
  s.sentNonces.Nodup ∧
  s.fdClosedCount ≤ 1 ∧
  s.budgetRelCnt = s.fdClosedCount ∧
  (s.fdClosedCount = 1 -> s.readerAlive = false ∧ s.writerAlive = false)
theorem init_inv : Inv TlsConnState.init := by
  refine ⟨?_, by simp [TlsConnState.init], by decide, rfl, ?_⟩
  (. intro x hx; simp [TlsConnState.init] at hx); (. intro h; simp [TlsConnState.init] at h)
theorem step_inv {s s'} (hi : Inv s) (hs : TlsStep s s') : Inv s' := by
  rcases hi with ⟨hlt, hnd, hfc, hbr, hcl⟩
  cases hs with
  | writeRecord hw hopen =>
    dsimp [Inv]; refine (.intro ?_ (.intro ?_ (.intro hfc (.intro hbr ?_))))
    . intro x hx; simp at hx; rcases hx with rfl | hm; (. omega); (. have := hlt x hm; omega)
    . refine List.nodup_cons.mpr (.intro ?_ hnd); intro hmem; have := hlt s.writeSeq hmem; omega
    · intro h1; rw [hopen] at h1; cases h1
  | enqueueKeyUpdate hr hopen => exact (.intro hlt (.intro hnd (.intro hfc (.intro hbr hcl))))
  | applyKeyUpdate hw hku hopen => exact (.intro hlt (.intro hnd (.intro hfc (.intro hbr hcl))))
  | readerExit hr =>
    dsimp [Inv]; refine (.intro hlt (.intro hnd (.intro hfc (.intro hbr ?_))))
    intro h1; exact ⟨rfl, (hcl h1).2⟩
  | writerExit hw =>
    dsimp [Inv]; refine (.intro hlt (.intro hnd (.intro hfc (.intro hbr ?_))))
    intro h1; exact ⟨(hcl h1).1, rfl⟩
  | supervisorClose hr hw hopen =>
    dsimp [Inv]; refine (.intro hlt (.intro hnd (.intro (by decide) (.intro rfl ?_))))
    intro _; exact ⟨hr, hw⟩
theorem reachable_inv {s} (hr : Reachable s) : Inv s := by
  induction hr with
  | base => exact init_inv | step _ hs ih => exact step_inv ih hs
theorem tls_nonce_unique {s} (hr : Reachable s) : s.sentNonces.Nodup :=
  (reachable_inv hr).2.1
theorem tls_close_once_and_single_budget {s} (hr : Reachable s) :
    s.fdClosedCount ≤ 1 ∧ s.budgetRelCnt = s.fdClosedCount :=
  ⟨(reachable_inv hr).2.2.1, (reachable_inv hr).2.2.2.1⟩
theorem tls_never_closes_while_half_alive {s} (hr : Reachable s) (h : s.fdClosedCount = 1) :
    s.readerAlive = false ∧ s.writerAlive = false :=
  (reachable_inv hr).2.2.2.2 h
theorem tls_crash_close_witness :
    ∃ s, Reachable s ∧ s.sentNonces = [0] ∧ s.fdClosedCount = 1 ∧ s.budgetRelCnt = 1 := by
  let s1 := { TlsConnState.init with writeSeq := 1, sentNonces := [0] }; let s2 := { s1 with writerAlive := false }
  let s3 := { s2 with readerAlive := false }; let s4 := { s3 with fdClosedCount := 1, budgetRelCnt := 1 }
  refine ⟨s4, ?_, rfl, rfl, rfl⟩
  have r1 : Reachable s1 := Reachable.step Reachable.base (TlsStep.writeRecord rfl rfl)
  have r2 : Reachable s2 := Reachable.step r1 (TlsStep.writerExit rfl)
  have r3 : Reachable s3 := Reachable.step r2 (TlsStep.readerExit rfl)
  exact Reachable.step r3 (TlsStep.supervisorClose rfl rfl rfl)
end AlpnTlsSafety
-- ============================================================================
-- 3. AlnrStreamSafety (Monotonic Odd Stream IDs, DRAINING_EARLY & Credits)
-- ============================================================================
namespace AlnrStreamSafety
inductive StreamPhase where
  | idle | open_ | halfClosedRemote | drainingEarly | closed
  deriving DecidableEq
structure AlnrState where
  phase       : StreamPhase
  lastSid     : Nat
  openedSids  : List Nat
  c2sGranted  : Nat
  c2sUsed     : Nat
  s2cGranted  : Nat
  s2cUsed     : Nat
  maxWin      : Nat
  goawaySent  : Bool
  goawaySid   : Nat
  deriving DecidableEq
def AlnrState.init (mw : Nat) : AlnrState :=
  { phase := .idle, lastSid := 0, openedSids := [], c2sGranted := 0, c2sUsed := 0,
    s2cGranted := 0, s2cUsed := 0, maxWin := mw, goawaySent := false, goawaySid := 0 }
inductive AlnrStep : AlnrState -> AlnrState -> Prop where
  | openStream {s : AlnrState} (sid c2s s2c : Nat) (hodd : sid % 2 = 1) (hgt : sid > s.lastSid)
      (hnga : s.goawaySent = false) (hc : c2s ≤ s.maxWin) (hs : s2c ≤ s.maxWin) :
      AlnrStep s { s with phase := .open_, lastSid := sid, openedSids := sid :: s.openedSids,
                          c2sGranted := c2s, c2sUsed := 0, s2cGranted := s2c, s2cUsed := 0 }
  | clientData {s : AlnrState} (bytes : Nat) (hph : s.phase = .open_ ∨ s.phase = .drainingEarly)
      (hcred : s.c2sUsed + bytes ≤ s.c2sGranted) :
      AlnrStep s { s with c2sUsed := s.c2sUsed + bytes }
  | clientFinOpen {s : AlnrState} (hph : s.phase = .open_) :
      AlnrStep s { s with phase := .halfClosedRemote }
  | clientFinEarly {s : AlnrState} (hph : s.phase = .drainingEarly) :
      AlnrStep s { s with phase := .closed }
  | serverData {s : AlnrState} (bytes : Nat) (hph : s.phase = .open_ ∨ s.phase = .halfClosedRemote)
      (hcred : s.s2cUsed + bytes ≤ s.s2cGranted) :
      AlnrStep s { s with s2cUsed := s.s2cUsed + bytes }
  | serverEarlyFin {s : AlnrState} (hph : s.phase = .open_) :
      AlnrStep s { s with phase := .drainingEarly }
  | serverFinClosed {s : AlnrState} (hph : s.phase = .halfClosedRemote) :
      AlnrStep s { s with phase := .closed }
  | grantS2C {s : AlnrState} (add : Nat) (hph : s.phase = .open_ ∨ s.phase = .halfClosedRemote)
      (hcap : (s.s2cGranted - s.s2cUsed) + add ≤ s.maxWin) :
      AlnrStep s { s with s2cGranted := s.s2cGranted + add }
  | clientCancel {s : AlnrState} (hph : s.phase ≠ .idle) :
      AlnrStep s { s with phase := .closed }
  | sendGoaway {s : AlnrState} (hnga : s.goawaySent = false) :
      AlnrStep s { s with goawaySent := true, goawaySid := s.lastSid }
inductive Reachable (mw : Nat) : AlnrState -> Prop where
  | base : Reachable mw (AlnrState.init mw)
  | step {s s'} : Reachable mw s -> AlnrStep s s' -> Reachable mw s'
def Inv (s : AlnrState) : Prop :=
  (∀ x ∈ s.openedSids, x % 2 = 1 ∧ x ≤ s.lastSid) ∧
  s.openedSids.Nodup ∧
  s.c2sUsed ≤ s.c2sGranted ∧
  s.s2cUsed ≤ s.s2cGranted ∧
  s.c2sGranted - s.c2sUsed ≤ s.maxWin ∧
  s.s2cGranted - s.s2cUsed ≤ s.maxWin ∧
  (s.goawaySent = true -> s.lastSid = s.goawaySid)
theorem init_inv (mw : Nat) : Inv (AlnrState.init mw) := by
  dsimp [Inv, AlnrState.init]
  refine ⟨?_, by simp, by omega, by omega, by omega, by omega, ?_⟩
  (. intro x hx; simp at hx); (. intro h; cases h)
theorem step_inv {s s'} (hi : Inv s) (hs : AlnrStep s s') : Inv s' := by
  rcases hi with ⟨hsids, hnd, hc, hsc, hcw, hsw, hga⟩
  cases hs with
  | openStream sid c2s s2c hodd hgt hnga hcm hsm =>
    dsimp [Inv]
    refine ⟨?_, ?_, by omega, by omega, by omega, by omega, ?_⟩
    · intro x hx; simp at hx
      rcases hx with rfl | hm; (. exact (.intro hodd (Nat.le_refl _)))
      · have := hsids x hm; exact ⟨this.1, by omega⟩
    . refine List.nodup_cons.mpr (.intro ?_ hnd); intro hm; have := (hsids sid hm).2; omega
    · intro h; rw [hnga] at h; cases h
  | clientData bytes _ hcred =>
    dsimp [Inv]; exact (.intro hsids (.intro hnd (.intro hcred (.intro hsc (.intro (by omega) (.intro hsw hga))))))
  | clientFinOpen _ => exact ⟨hsids, hnd, hc, hsc, hcw, hsw, hga⟩
  | clientFinEarly _ => exact ⟨hsids, hnd, hc, hsc, hcw, hsw, hga⟩
  | serverData bytes _ hcred =>
    dsimp [Inv]; exact (.intro hsids (.intro hnd (.intro hc (.intro hcred (.intro hcw (.intro (by omega) hga))))))
  | serverEarlyFin _ => exact ⟨hsids, hnd, hc, hsc, hcw, hsw, hga⟩
  | serverFinClosed _ => exact ⟨hsids, hnd, hc, hsc, hcw, hsw, hga⟩
  | grantS2C add _ hcap =>
    dsimp [Inv]; exact (.intro hsids (.intro hnd (.intro hc (.intro (by omega) (.intro hcw (.intro (by omega) hga))))))
  | clientCancel _ => exact ⟨hsids, hnd, hc, hsc, hcw, hsw, hga⟩
  | sendGoaway _ =>
    dsimp [Inv]
    exact ⟨hsids, hnd, hc, hsc, hcw, hsw, fun _ => rfl⟩
theorem reachable_inv {mw s} (hr : Reachable mw s) : Inv s := by
  induction hr with
  | base => exact init_inv mw | step _ hs ih => exact step_inv ih hs
theorem alnr_stream_ids_odd_unique {mw s} (hr : Reachable mw s) :
    (∀ x ∈ s.openedSids, x % 2 = 1) ∧ s.openedSids.Nodup :=
  ⟨fun x hx => ((reachable_inv hr).1 x hx).1, (reachable_inv hr).2.1⟩
theorem alnr_credit_conservation {mw s} (hr : Reachable mw s) :
    s.c2sUsed ≤ s.c2sGranted ∧ s.s2cUsed ≤ s.s2cGranted ∧
    s.c2sGranted - s.c2sUsed ≤ s.maxWin ∧ s.s2cGranted - s.s2cUsed ≤ s.maxWin :=
  ⟨(reachable_inv hr).2.2.1, (reachable_inv hr).2.2.2.1,
   (reachable_inv hr).2.2.2.2.1, (reachable_inv hr).2.2.2.2.2.1⟩
theorem alnr_goaway_freezes_last_sid {mw s} (hr : Reachable mw s) (hga : s.goawaySent = true) :
    s.lastSid = s.goawaySid :=
  (reachable_inv hr).2.2.2.2.2.2 hga
theorem alnr_draining_early_witness :
    ∃ s, Reachable 1024 s ∧ s.phase = .closed ∧ s.c2sUsed = 256 ∧ s.openedSids = [1] := by
  let s1 : AlnrState :=
    { AlnrState.init 1024 with
      phase := .open_, lastSid := 1, openedSids := [1],
      c2sGranted := 512, c2sUsed := 0, s2cGranted := 512, s2cUsed := 0 }
  let s2 : AlnrState := { s1 with phase := .drainingEarly }; let s3 : AlnrState := { s2 with c2sUsed := 256 }
  let s4 : AlnrState := { s3 with phase := .closed }; refine (.intro s4 (.intro ?_ (.intro rfl (.intro rfl rfl))))
  have r1 : Reachable 1024 s1 := Reachable.step Reachable.base
    (AlnrStep.openStream 1 512 512 rfl (by decide) rfl (by decide) (by decide))
  have r2 : Reachable 1024 s2 := Reachable.step r1 (AlnrStep.serverEarlyFin rfl)
  have r3 : Reachable 1024 s3 := Reachable.step r2 (AlnrStep.clientData 256 (Or.inr rfl) (by decide))
  exact Reachable.step r3 (AlnrStep.clientFinEarly rfl)
end AlnrStreamSafety
-- ============================================================================
-- 4. WebSessionProto (ACR Binary Session Protocol Duality)
-- ============================================================================
namespace WebSessionProto
inductive Step where
  | end_
  | send (label : Nat) (next : Nat)
  | recv (label : Nat) (next : Nat)
  | offer (l r : Nat)
  | select (l r : Nat)
  deriving DecidableEq
def dualStep : Step -> Step
  | .end_ => .end_
  | .send lbl nxt => .recv lbl nxt
  | .recv lbl nxt => .send lbl nxt
  | .offer l r => .select l r
  | .select l r => .offer l r
def dualGraph (g : List Step) : List Step := g.map dualStep
theorem dualStep_involutive (st : Step) : dualStep (dualStep st) = st := by cases st <;> rfl
theorem dualGraph_involutive (g : List Step) : dualGraph (dualGraph g) = g := by
  induction g with
  | nil => rfl | cons st rest ih => unfold dualGraph at *; simp [dualStep_involutive, ih]
def unaryProto : List Step := [.send 1 1, .recv 2 2, .end_]
def serverStreamProto : List Step := [.send 1 1, .offer 2 3, .recv 3 1, .recv 4 4, .end_]
def liveViewProto : List Step := [.send 10 1, .recv 11 2, .select 3 5, .send 12 4, .recv 13 2, .send 14 6, .end_]
theorem builtin_protocols_dual_involutive :
    dualGraph (dualGraph unaryProto) = unaryProto ∧
    dualGraph (dualGraph serverStreamProto) = serverStreamProto ∧
    dualGraph (dualGraph liveViewProto) = liveViewProto :=
  ⟨dualGraph_involutive _, dualGraph_involutive _, dualGraph_involutive _⟩
end WebSessionProto
-- ============================================================================
-- 5. LiveCdcFreshness (Per-Shard Watermark & Lost-Final-Commit Convergence)
-- ============================================================================
namespace LiveCdcFreshness
structure CdcState where
  shardHead    : Nat
  lastApplied  : Nat
  gapPending   : Bool
  targetTx     : Nat
  deriving DecidableEq
def CdcState.init : CdcState :=
  { shardHead := 0, lastApplied := 0, gapPending := false, targetTx := 0 }
inductive CdcStep : CdcState -> CdcState -> Prop where
  | shardCommit {s : CdcState} :
      CdcStep s { s with shardHead := s.shardHead + 1 }
  | applyContiguous {s : CdcState} (hgap : s.gapPending = false) (hnext : s.lastApplied + 1 ≤ s.shardHead) :
      CdcStep s { s with lastApplied := s.lastApplied + 1 }
  | watermarkSweep {s : CdcState} (hbehind : s.lastApplied < s.shardHead) :
      CdcStep s { s with gapPending := true, targetTx := max s.targetTx s.shardHead }
  | resyncSnap {s : CdcState} (snapTx : Nat)
      (hbound : snapTx ≤ s.shardHead)
      (hfresh : snapTx ≥ max s.lastApplied s.targetTx) :
      CdcStep s { s with lastApplied := snapTx, gapPending := false, targetTx := snapTx }
inductive Reachable : CdcState -> Prop where
  | base : Reachable CdcState.init
  | step {s s'} : Reachable s -> CdcStep s s' -> Reachable s'
def Inv (s : CdcState) : Prop :=
  s.lastApplied ≤ s.shardHead ∧ s.targetTx ≤ s.shardHead
theorem init_inv : Inv CdcState.init := ⟨Nat.le_refl 0, Nat.le_refl 0⟩
theorem step_inv {s s'} (hi : Inv s) (hs : CdcStep s s') : Inv s' := by
  rcases hi with ⟨hla, ht⟩
  cases hs with
  | shardCommit => dsimp [Inv]; exact ⟨by omega, by omega⟩
  | applyContiguous _ hnext => dsimp [Inv]; exact ⟨hnext, ht⟩
  | watermarkSweep _ => dsimp [Inv]; exact ⟨hla, by omega⟩
  | resyncSnap snapTx hbound _ => dsimp [Inv]; exact ⟨hbound, hbound⟩
theorem reachable_inv {s} (hr : Reachable s) : Inv s := by
  induction hr with
  | base => exact init_inv | step _ hs ih => exact step_inv ih hs
theorem cdc_monotonic_step {s s'} (hs : CdcStep s s') : s.lastApplied ≤ s'.lastApplied := by
  cases hs with
  | shardCommit => dsimp; omega | applyContiguous _ _ => dsimp; omega | watermarkSweep _ => dsimp; omega
  | resyncSnap snapTx _ hfresh => dsimp; omega
theorem cdc_resync_reaches_advertised_head {s} (hr : Reachable s) (hbehind : s.lastApplied < s.shardHead) :
    ∃ s1 s2, CdcStep s s1 ∧ CdcStep s1 s2 ∧ s2.lastApplied = s.shardHead ∧ s2.gapPending = false := by
  have hi := reachable_inv hr
  rcases hi with ⟨hla, ht⟩
  let s1 : CdcState := { s with gapPending := true, targetTx := max s.targetTx s.shardHead }
  let s2 : CdcState := { s1 with lastApplied := s.shardHead, gapPending := false, targetTx := s.shardHead }
  refine ⟨s1, s2, CdcStep.watermarkSweep hbehind, ?_, rfl, rfl⟩
  exact CdcStep.resyncSnap (s := s1) s.shardHead (Nat.le_refl _) (by dsimp [s1]; omega)
end LiveCdcFreshness
-- ============================================================================
-- 6. ReaderFenceLease (All-Path All-Reader-Fenced MVCC Pin Safety)
-- ============================================================================
namespace ReaderFenceLease
structure LeaseState where
  revoked       : Bool
  activeReaders : Nat
  pinReleased   : Bool
  deriving DecidableEq
def LeaseState.init : LeaseState :=
  { revoked := false, activeReaders := 1, pinReleased := false }
inductive LeaseStep : LeaseState -> LeaseState -> Prop where
  | addReader {s : LeaseState} (hopen : s.revoked = false) (hpin : s.pinReleased = false) :
      LeaseStep s { s with activeReaders := s.activeReaders + 1 }
  | doneReader {s : LeaseState} (hpos : s.activeReaders > 0) :
      LeaseStep s { s with activeReaders := s.activeReaders - 1 }
  | revoke {s : LeaseState} :
      LeaseStep s { s with revoked := true }
  | killReader {s : LeaseState} (hrev : s.revoked = true) (hpos : s.activeReaders > 0) :
      LeaseStep s { s with activeReaders := s.activeReaders - 1 }
  | releasePin {s : LeaseState} (hrev : s.revoked = true) (hempty : s.activeReaders = 0) :
      LeaseStep s { s with pinReleased := true }
inductive Reachable : LeaseState -> Prop where
  | base : Reachable LeaseState.init
  | step {s s'} : Reachable s -> LeaseStep s s' -> Reachable s'
def Inv (s : LeaseState) : Prop :=
  s.pinReleased = true -> s.revoked = true ∧ s.activeReaders = 0
theorem init_inv : Inv LeaseState.init := by intro h; simp [LeaseState.init] at h
theorem step_inv {s s'} (hi : Inv s) (hs : LeaseStep s s') : Inv s' := by
  cases hs with
  | addReader hopen hpin => dsimp [Inv]; intro h; rw [hpin] at h; cases h
  | doneReader hpos => dsimp [Inv]; intro h; have := hi h; omega
  | revoke => dsimp [Inv]; intro h; exact ⟨rfl, (hi h).2⟩
  | killReader hrev hpos => dsimp [Inv]; intro h; exact ⟨hrev, by have := (hi h).2; omega⟩
  | releasePin hrev hempty => dsimp [Inv]; intro _; exact ⟨hrev, hempty⟩
theorem reachable_inv {s} (hr : Reachable s) : Inv s := by
  induction hr with
  | base => exact init_inv | step _ hs ih => exact step_inv ih hs
theorem lease_no_active_reader_after_pin_release {s} (hr : Reachable s) (hrel : s.pinReleased = true) :
    s.activeReaders = 0 ∧ s.revoked = true :=
  let h := reachable_inv hr hrel; ⟨h.2, h.1⟩
theorem lease_multi_reader_fence_witness :
    ∃ s, Reachable s ∧ s.pinReleased = true ∧ s.activeReaders = 0 := by
  let s1 : LeaseState := { LeaseState.init with activeReaders := 2 }; let s2 : LeaseState := { s1 with revoked := true }
  let s3 : LeaseState := { s2 with activeReaders := 1 }; let s4 : LeaseState := { s3 with activeReaders := 0 }
  let s5 : LeaseState := { s4 with pinReleased := true }; refine (.intro s5 (.intro ?_ (.intro rfl rfl)))
  have r1 : Reachable s1 := Reachable.step Reachable.base (LeaseStep.addReader rfl rfl)
  have r2 : Reachable s2 := Reachable.step r1 LeaseStep.revoke
  have r3 : Reachable s3 := Reachable.step r2 (LeaseStep.killReader rfl (by decide))
  have r4 : Reachable s4 := Reachable.step r3 (LeaseStep.killReader rfl (by decide))
  exact Reachable.step r4 (LeaseStep.releasePin rfl rfl)
end ReaderFenceLease
-- ============================================================================
-- 7. Http1FramingSafety (HTTP/1.1 Request Framing & Router Path Canonicalization)
-- ============================================================================
namespace Http1FramingSafety
def asciiLowerByte (b : UInt8) : UInt8 :=
  if 65 ≤ b && b ≤ 90 then b + 32 else b
def eqAsciiCi : List UInt8 -> List UInt8 -> Bool
  | [], [] => true
  | x :: xs, y :: ys => asciiLowerByte x == asciiLowerByte y && eqAsciiCi xs ys
  | _, _ => false
def contentLengthName : List UInt8 :=
  [99, 111, 110, 116, 101, 110, 116, 45, 108, 101, 110, 103, 116, 104] -- "content-length"
def transferEncodingName : List UInt8 :=
  [116, 114, 97, 110, 115, 102, 101, 114, 45, 101, 110, 99, 111, 100, 105, 110, 103] -- "transfer-encoding"
def chunkedValue : List UInt8 :=
  [99, 104, 117, 110, 107, 101, 100] -- "chunked"
def isContentLengthName (k : List UInt8) : Bool :=
  eqAsciiCi k contentLengthName
def isTransferEncodingName (k : List UInt8) : Bool :=
  eqAsciiCi k transferEncodingName
def isChunkedValue (v : List UInt8) : Bool :=
  eqAsciiCi v chunkedValue
-- Matches `slice-hval-loop` in `lib/web/server.aln`: allows HTAB (9), SP..~ (32..126), and obs-text (>= 128).
def isBadHdrValByte (b : UInt8) : Bool :=
  (b < 32 && b != 9) || b == 127
def hasBadHdrValByte : List UInt8 -> Bool
  | [] => false
  | b :: rest => isBadHdrValByte b || hasBadHdrValByte rest
def isObsFoldName : List UInt8 -> Bool
  | [] => true
  | b :: _ => b == 32 || b == 9
-- Strict non-empty ASCII decimal parser matching `wt/parse-nonneg-i64-strict`.
def isAsciiDigit (b : UInt8) : Bool :=
  48 ≤ b && b ≤ 57
def parseDecLoop : List UInt8 -> Nat -> Option Nat
  | [], acc => some acc
  | b :: rest, acc =>
    if isAsciiDigit b then
      parseDecLoop rest (acc * 10 + (b.toNat - 48))
    else none
def parseDec : List UInt8 -> Option Nat
  | [] => none
  | b :: rest =>
    if isAsciiDigit b then
      parseDecLoop rest (b.toNat - 48)
    else none
-- Path canonicalization matching `canonical-req-path-p` in `lib/web/router.aln`.
def startsWithSlash : List UInt8 -> Bool
  | 47 :: _ => true
  | _ => false
def endsWithSlash : List UInt8 -> Bool
  | [] => false
  | [b] => b == 47
  | _ :: rest => endsWithSlash rest
def hasTrailingSlash (p : List UInt8) : Bool :=
  p.length > 1 && endsWithSlash p
def hasDoubleSlash : List UInt8 -> Bool
  | 47 :: 47 :: _ => true
  | _ :: rest => hasDoubleSlash rest
  | [] => false
def hasDotSegment : List UInt8 -> Bool
  | 47 :: 46 :: [] => true
  | 47 :: 46 :: 47 :: _ => true
  | 47 :: 46 :: 46 :: [] => true
  | 47 :: 46 :: 46 :: 47 :: _ => true
  | _ :: rest => hasDotSegment rest
  | [] => false
def isCanonicalPath (p : List UInt8) : Bool :=
  startsWithSlash p && !(hasTrailingSlash p) && !(hasDoubleSlash p) && !(hasDotSegment p)
inductive RouteLookupOutcome where
  | routeHit (routeId : Nat)
  | routeNotFound -- HTTP 404 (matches `router.aln` `match-method` -> `RouteNotFound`, NOT framing 400)
  deriving DecidableEq
def routeLookup (matcher : List UInt8 -> Option Nat) (path : List UInt8) : RouteLookupOutcome :=
  if isCanonicalPath path then
    match matcher path with
    | some rid => .routeHit rid
    | none => .routeNotFound
  else
    .routeNotFound
theorem routeLookup_hit_implies_canonical {matcher : List UInt8 -> Option Nat} {path : List UInt8} {rid : Nat}
    (h : routeLookup matcher path = .routeHit rid) : isCanonicalPath path = true := by
  unfold routeLookup at h; cases hc : isCanonicalPath path; (. simp [hc] at h); (. rfl)
theorem routeLookup_noncanonical_is_404 (matcher : List UInt8 -> Option Nat) (path : List UInt8)
    (hbad : isCanonicalPath path = false) : routeLookup matcher path = .routeNotFound := by simp [routeLookup, hbad]
inductive H1Version where
  | http10 | http11
  deriving DecidableEq
inductive H1Status where
  | parsing | parsed | dispatched | rejected400 | rejected411
  deriving DecidableEq
structure H1State where
  ver     : H1Version
  status  : H1Status
  hasTE   : Bool
  hasCL   : Bool
  bodyLen : Nat
  headers : List (List UInt8 × List UInt8)
  deriving DecidableEq
def H1State.init (ver : H1Version) : H1State :=
  { ver := ver, status := .parsing, hasTE := false, hasCL := false, bodyLen := 0, headers := [] }
-- Matches `parse-h1-hdrs-loop` + `conn-loop` in `lib/web/server.aln`:
-- - CL header: must be first CL and strictly parseable decimal (`parseDec val = some n`); else 400.
-- - TE header: must be HTTP/1.1, first TE, and case-insensitively `"chunked"`; else 400.
-- - Other header: must not be obs-fold, must have valid header-value bytes, and name must be neither CL nor TE.
-- - End of headers: CL + TE together -> 400; otherwise transitions `.parsing -> .parsed`.
-- - Pre-dispatch gate (`conn-loop`): chunked TE (`hasTE = true`) -> 411; otherwise `.parsed -> .dispatched`.
inductive H1Step : H1State -> H1State -> Prop where
  | acceptCL {s : H1State} (n : Nat) (val : List UInt8)
      (hp : s.status = .parsing) (hfirst : s.hasCL = false) (hdec : parseDec val = some n) :
      H1Step s { s with hasCL := true, bodyLen := n, headers := (contentLengthName, val) :: s.headers }
  | rejectBadOrDupCL {s : H1State} (val : List UInt8)
      (hp : s.status = .parsing) (hbad : s.hasCL = true ∨ parseDec val = none) :
      H1Step s { s with status := .rejected400 }
  | acceptChunkedTE {s : H1State} (val : List UInt8)
      (hp : s.status = .parsing) (hv : s.ver = .http11) (hfirst : s.hasTE = false)
      (hch : isChunkedValue val = true) :
      H1Step s { s with hasTE := true, headers := (transferEncodingName, chunkedValue) :: s.headers }
  | rejectBadTE {s : H1State} (val : List UInt8)
      (hp : s.status = .parsing)
      (hbad : s.ver = .http10 ∨ s.hasTE = true ∨ isChunkedValue val = false) :
      H1Step s { s with status := .rejected400 }
  | acceptOtherHeader {s : H1State} (k v : List UInt8)
      (hp : s.status = .parsing)
      (hnf : isObsFoldName k = false) (hclean : hasBadHdrValByte v = false)
      (hnotcl : isContentLengthName k = false) (hnotte : isTransferEncodingName k = false) :
      H1Step s { s with headers := (k, v) :: s.headers }
  | rejectBadHeader {s : H1State} (k v : List UInt8)
      (hp : s.status = .parsing) (hbad : isObsFoldName k = true ∨ hasBadHdrValByte v = true) :
      H1Step s { s with status := .rejected400 }
  | finishHeadersRejectClTe {s : H1State}
      (hp : s.status = .parsing) (hcl : s.hasCL = true) (hte : s.hasTE = true) :
      H1Step s { s with status := .rejected400 }
  | finishHeadersOk {s : H1State}
      (hp : s.status = .parsing) (hno : ¬ (s.hasCL = true ∧ s.hasTE = true)) :
      H1Step s { s with status := .parsed }
  | rejectChunkedBeforeDispatch {s : H1State}
      (hp : s.status = .parsed) (hte : s.hasTE = true) :
      H1Step s { s with status := .rejected411 }
  | dispatch {s : H1State}
      (hp : s.status = .parsed) (hnote : s.hasTE = false) :
      H1Step s { s with status := .dispatched }
inductive Reachable (ver : H1Version) : H1State -> Prop where
  | base : Reachable ver (H1State.init ver)
  | step {s s'} : Reachable ver s -> H1Step s s' -> Reachable ver s'
theorem hasBadHdrValByte_false_forall (xs : List UInt8) (h : hasBadHdrValByte xs = false) :
    ∀ b ∈ xs, (b = 9 ∨ b ≥ 32) ∧ b ≠ 127 := by
  induction xs with
  | nil => intro b hb; simp at hb
  | cons x rest ih =>
    simp [hasBadHdrValByte, isBadHdrValByte] at h
    rcases h with ⟨⟨h1, h2⟩, hrest⟩
    intro b hb; simp at hb; rcases hb with rfl | hmem
    · refine ⟨?_, h2⟩
      by_cases hb32 : b < 32; (. exact Or.inl (h1 hb32))
      · exact Or.inr (by simp [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt] at hb32 ⊢; omega)
    · exact ih hrest b hmem
theorem parseDecLoop_all_digits (xs : List UInt8) (acc n : Nat) (h : parseDecLoop xs acc = some n) :
    ∀ b ∈ xs, 48 ≤ b ∧ b ≤ 57 := by
  induction xs generalizing acc with
  | nil => intro b hb; simp at hb
  | cons x rest ih =>
    simp [parseDecLoop] at h
    rcases h with ⟨hd, hrest⟩
    simp [isAsciiDigit] at hd; intro b hb; simp at hb; rcases hb with rfl | hmem; (. exact hd)
    · exact ih _ hrest b hmem
theorem parseDec_all_digits (xs : List UInt8) (n : Nat) (h : parseDec xs = some n) :
    ∀ b ∈ xs, 48 ≤ b ∧ b ≤ 57 := by
  cases xs with
  | nil => simp [parseDec] at h
  | cons x rest =>
    simp [parseDec] at h
    rcases h with ⟨hd, hrest⟩
    simp [isAsciiDigit] at hd; intro b hb; simp at hb; rcases hb with rfl | hmem; (. exact hd)
    · exact parseDecLoop_all_digits rest (x.toNat - 48) n hrest b hmem
theorem parseDec_valid_hdr_val (xs : List UInt8) (n : Nat) (h : parseDec xs = some n) :
    ∀ b ∈ xs, (b = 9 ∨ b ≥ 32) ∧ b ≠ 127 := by
  intro b hb
  rcases parseDec_all_digits xs n h b hb with ⟨hlo, hhi⟩
  simp [UInt8.le_iff_toNat_le] at hlo hhi; refine (.intro (Or.inr (by simp [UInt8.le_iff_toNat_le]; omega)) ?_)
  intro heq; subst heq; simp at hhi
theorem chunkedValue_valid_hdr_val :
    ∀ b ∈ chunkedValue, (b = 9 ∨ b ≥ 32) ∧ b ≠ 127 := by
  intro b hb; simp [chunkedValue] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
theorem cl_name_is_cl : isContentLengthName contentLengthName = true := by decide
theorem cl_name_not_te : isTransferEncodingName contentLengthName = false := by decide
theorem te_name_is_te : isTransferEncodingName transferEncodingName = true := by decide
theorem te_name_not_cl : isContentLengthName transferEncodingName = false := by decide
def Inv (s : H1State) : Prop :=
  (s.hasCL = false ->
    (s.headers.filter (fun p => isContentLengthName p.1)).length = 0 ∧ s.bodyLen = 0) ∧
  (s.hasCL = true ->
    (s.headers.filter (fun p => isContentLengthName p.1)).length = 1) ∧
  (∀ kv ∈ s.headers, isContentLengthName kv.1 = true -> parseDec kv.2 = some s.bodyLen) ∧
  (s.hasTE = false ->
    (s.headers.filter (fun p => isTransferEncodingName p.1)).length = 0) ∧
  (∀ kv ∈ s.headers, ∀ b ∈ kv.2, (b = 9 ∨ b ≥ 32) ∧ b ≠ 127) ∧
  (s.status = .dispatched -> s.hasTE = false)
theorem init_inv (ver : H1Version) : Inv (H1State.init ver) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _; exact ⟨rfl, rfl⟩
  (. intro h; simp [H1State.init] at h); (. intro kv hkv; simp [H1State.init] at hkv); (. intro _; rfl)
  (. intro kv hkv; simp [H1State.init] at hkv); (. intro h; simp [H1State.init] at h)
theorem step_inv {s s'} (hi : Inv s) (hs : H1Step s s') : Inv s' := by
  rcases hi with ⟨hNoCl, hHasCl, hClVal, hNoTe, hHdrVal, hDisp⟩
  cases hs with
  | acceptCL n val hp hfirst hdec =>
    have h0 := hNoCl hfirst
    have hcl0 : ∀ kv ∈ s.headers, isContentLengthName kv.1 = false := by
      intro kv hkv; cases hck : isContentLengthName kv.1; (. rfl)
      · exfalso
        have hmem : kv ∈ s.headers.filter (fun p => isContentLengthName p.1) :=
          List.mem_filter.mpr ⟨hkv, hck⟩
        have hne : (s.headers.filter (fun p => isContentLengthName p.1)).length > 0 := List.length_pos_of_mem hmem
        omega
    refine (.intro ?_ (.intro ?_ (.intro ?_ (.intro ?_ (.intro ?_ ?_))))); (. intro h; cases h)
    . intro _; simp [List.filter, cl_name_is_cl, h0.1]
    · intro kv hkv hcl
      simp at hkv; rcases hkv with rfl | hmem; (. exact hdec); (. exfalso; rw [hcl0 kv hmem] at hcl; cases hcl)
    . intro hte; simp [List.filter, cl_name_not_te, hNoTe hte]
    · intro kv hkv
      simp at hkv; rcases hkv with rfl | hmem; (. exact parseDec_valid_hdr_val val n hdec); (. exact hHdrVal kv hmem)
    · intro h; simp at h; rw [hp] at h; cases h
  | rejectBadOrDupCL val hp hbad =>
    refine (.intro hNoCl (.intro hHasCl (.intro hClVal (.intro hNoTe (.intro hHdrVal ?_))))); intro h; cases h
  | acceptChunkedTE val hp hv hfirst hch =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    . intro hcl; have h0 := hNoCl hcl; exact (.intro (by simp [List.filter, te_name_not_cl, h0.1]) h0.2)
    . intro hcl; simp [List.filter, te_name_not_cl, hHasCl hcl]
    · intro kv hkv hcl
      simp at hkv; rcases hkv with rfl | hmem; (. exfalso; rw [te_name_not_cl] at hcl; cases hcl)
      · exact hClVal kv hmem hcl
    · intro h; cases h
    · intro kv hkv
      simp at hkv; rcases hkv with rfl | hmem; (. exact chunkedValue_valid_hdr_val); (. exact hHdrVal kv hmem)
    · intro h; simp at h; rw [hp] at h; cases h
  | rejectBadTE val hp hbad =>
    refine (.intro hNoCl (.intro hHasCl (.intro hClVal (.intro hNoTe (.intro hHdrVal ?_))))); intro h; cases h
  | acceptOtherHeader k v hp hnf hclean hnotcl hnotte =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    . intro hcl; have h0 := hNoCl hcl; exact (.intro (by simp [List.filter, hnotcl, h0.1]) h0.2)
    . intro hcl; simp [List.filter, hnotcl, hHasCl hcl]
    · intro kv hkv hcl
      simp at hkv; rcases hkv with rfl | hmem; (. exfalso; rw [hnotcl] at hcl; cases hcl); (. exact hClVal kv hmem hcl)
    . intro hte; simp [List.filter, hnotte, hNoTe hte]
    · intro kv hkv
      simp at hkv; rcases hkv with rfl | hmem; (. exact hasBadHdrValByte_false_forall v hclean)
      · exact hHdrVal kv hmem
    · intro h; simp at h; rw [hp] at h; cases h
  | rejectBadHeader k v hp hbad =>
    refine (.intro hNoCl (.intro hHasCl (.intro hClVal (.intro hNoTe (.intro hHdrVal ?_))))); intro h; cases h
  | finishHeadersRejectClTe hp hcl hte =>
    refine (.intro hNoCl (.intro hHasCl (.intro hClVal (.intro hNoTe (.intro hHdrVal ?_))))); intro h; cases h
  | finishHeadersOk hp hno =>
    refine (.intro hNoCl (.intro hHasCl (.intro hClVal (.intro hNoTe (.intro hHdrVal ?_))))); intro h; cases h
  | rejectChunkedBeforeDispatch hp hte =>
    refine (.intro hNoCl (.intro hHasCl (.intro hClVal (.intro hNoTe (.intro hHdrVal ?_))))); intro h; cases h
  | dispatch hp hnote =>
    refine (.intro hNoCl (.intro hHasCl (.intro hClVal (.intro hNoTe (.intro hHdrVal ?_))))); intro _; exact hnote
theorem reachable_inv {ver s} (hr : Reachable ver s) : Inv s := by
  induction hr with
  | base => exact init_inv ver | step _ hs ih => exact step_inv ih hs
theorem accepted_request_has_unique_body_length {ver s} (hr : Reachable ver s) (ha : s.status = .dispatched) :
    (s.headers.filter (fun p => isTransferEncodingName p.1)).length = 0 ∧
    (s.headers.filter (fun p => isContentLengthName p.1)).length ≤ 1 ∧
    (∀ kv ∈ s.headers, isContentLengthName kv.1 = true -> parseDec kv.2 = some s.bodyLen) ∧
    ((s.headers.filter (fun p => isContentLengthName p.1)).length = 0 -> s.bodyLen = 0) := by
  rcases reachable_inv hr with ⟨hNoCl, hHasCl, hClVal, hNoTe, _, hDisp⟩
  have hte0 : s.hasTE = false := hDisp ha; refine (.intro (hNoTe hte0) (.intro ?_ (.intro hClVal ?_)))
  . cases hcl : s.hasCL; (. rw [(hNoCl hcl).1]; omega); (. rw [hHasCl hcl]; omega)
  . intro hlen0; cases hcl : s.hasCL; (. exact (hNoCl hcl).2); (. have h1 := hHasCl hcl; omega)
theorem accepted_header_val_valid {ver s} (hr : Reachable ver s) (_ha : s.status = .dispatched) :
    ∀ kv ∈ s.headers, ∀ b ∈ kv.2, (b = 9 ∨ b ≥ 32) ∧ b ≠ 127 :=
  (reachable_inv hr).2.2.2.2.1
theorem h1_framing_witness :
    (∃ s, Reachable .http11 s ∧ s.status = .dispatched ∧ s.bodyLen = 42 ∧
          (s.headers.filter (fun p => isContentLengthName p.1)).length = 1 ∧
          (s.headers.filter (fun p => isTransferEncodingName p.1)).length = 0) ∧
    (∃ s, Reachable .http11 s ∧ s.status = .rejected411) ∧
    (∃ s, Reachable .http11 s ∧ s.status = .rejected400) ∧
    (isCanonicalPath [47] = true ∧
     isCanonicalPath [47, 117, 115, 101, 114, 115, 47] = false ∧
     routeLookup (fun _ => some 1) [47, 117, 115, 101, 114, 115, 47] = .routeNotFound) := by
  let clv : List UInt8 := [52, 50] -- "42"
  let s1 : H1State := { H1State.init .http11 with hasCL := true, bodyLen := 42, headers := [(contentLengthName, clv)] }
  let s2 : H1State := { s1 with status := .parsed }; let s3 : H1State := { s2 with status := .dispatched }
  let t1 : H1State := { H1State.init .http11 with hasTE := true, headers := [(transferEncodingName, chunkedValue)] }
  let t2 : H1State := { t1 with status := .parsed }; let t3 : H1State := { t2 with status := .rejected411 }
  let b1 : H1State := { s1 with hasTE := true, headers := (transferEncodingName, chunkedValue) :: s1.headers }
  let b2 : H1State := { b1 with status := .rejected400 }
  refine ⟨⟨s3, ?_, rfl, rfl, by decide, by decide⟩, ⟨t3, ?_, rfl⟩, ⟨b2, ?_, rfl⟩, by decide⟩
  · have r1 : Reachable .http11 s1 := Reachable.step Reachable.base (H1Step.acceptCL 42 clv rfl rfl (by decide))
    have r2 : Reachable .http11 s2 := Reachable.step r1 (H1Step.finishHeadersOk rfl (by decide))
    exact Reachable.step r2 (H1Step.dispatch rfl rfl)
  · have r1 : Reachable .http11 t1 := Reachable.step Reachable.base (H1Step.acceptChunkedTE chunkedValue rfl rfl rfl (by decide))
    have r2 : Reachable .http11 t2 := Reachable.step r1 (H1Step.finishHeadersOk rfl (by decide))
    exact Reachable.step r2 (H1Step.rejectChunkedBeforeDispatch rfl rfl)
  · have r1 : Reachable .http11 s1 := Reachable.step Reachable.base (H1Step.acceptCL 42 clv rfl rfl (by decide))
    have r2 : Reachable .http11 b1 := Reachable.step r1 (H1Step.acceptChunkedTE chunkedValue rfl rfl rfl (by decide))
    exact Reachable.step r2 (H1Step.finishHeadersRejectClTe rfl rfl rfl)
end Http1FramingSafety
-- ============================================================================
-- 8. SafeHtmlStreamingSoundness (`strbuf-push-html-{text,attr}!` & `strbuf-push-safe-url!`)
-- ============================================================================
namespace SafeHtmlStreamingSoundness
open HtmlEscapeSafety
-- Exact fallback sentinel in `lib/web/html.aln` (`html-safe-url` / `strbuf-push-safe-url!`).
def blockedUrlBytes : List UInt8 :=
  [35, 98, 108, 111, 99, 107, 101, 100, 45, 117, 114, 108] -- "#blocked-url"
def safeUrlStreamBytes (u : List UInt8) : List UInt8 :=
  if u.isEmpty || hasBadUrlByte u || isProtocolRelative u || !(hasAllowedUrlPrefix u) then
    blockedUrlBytes
  else u
-- Matches `push-escaped-loop` (`strbuf-push-html-text!`) in `lib/web/html.aln`.
def pushTextLoop : List UInt8 -> List UInt8 -> List UInt8
  | [], acc => acc
  | b :: rest, acc => pushTextLoop rest (acc ++ escapeByte b)
def pushTextBytes (xs : List UInt8) : List UInt8 :=
  pushTextLoop xs []
-- Matches `push-attr-loop` (`strbuf-push-html-attr!`) in `lib/web/html.aln`:
-- strips C0/DEL control bytes (b <= 31 || b == 127) and escapes &, <, >, ", '.
def escapeAttrByte (b : UInt8) : List UInt8 :=
  if b ≤ 31 || b == 127 then []
  else escapeByte b
def escapeAttr : List UInt8 -> List UInt8
  | [] => []
  | b :: rest => escapeAttrByte b ++ escapeAttr rest
def pushAttrLoop : List UInt8 -> List UInt8 -> List UInt8
  | [], acc => acc
  | b :: rest, acc => pushAttrLoop rest (acc ++ escapeAttrByte b)
def pushAttrBytes (xs : List UInt8) : List UInt8 :=
  pushAttrLoop xs []
def noRawAttrSpecials (xs : List UInt8) : Prop :=
  ∀ c ∈ xs, c ≠ 60 ∧ c ≠ 62 ∧ c ≠ 34 ∧ c ≠ 39 ∧ c > 31 ∧ c ≠ 127
-- Tag/attribute identifier validation predicate (`[a-z0-9-]+`, matching `html-tag-allowed-p`/`html-attr-allowed-p`).
def isHtmlIdentByte (b : UInt8) : Bool :=
  (97 ≤ b && b ≤ 122) || (48 ≤ b && b ≤ 57) || b == 45
def isValidHtmlName (xs : List UInt8) : Bool :=
  !xs.isEmpty && xs.all isHtmlIdentByte
structure StreamBufState where
  buf      : List UInt8
  urlAttrs : List (List UInt8)
  deriving DecidableEq
def StreamBufState.init : StreamBufState :=
  { buf := [], urlAttrs := [] }
def pushText (st : StreamBufState) (txt : List UInt8) : StreamBufState :=
  { st with buf := st.buf ++ pushTextBytes txt }
def pushAttr (st : StreamBufState) (val : List UInt8) : StreamBufState :=
  { st with buf := st.buf ++ pushAttrBytes val }
def pushOpenTag (st : StreamBufState) (tag : List UInt8) : StreamBufState :=
  { st with buf := st.buf ++ [60] ++ tag ++ [62] }
def pushNamedAttr (st : StreamBufState) (name val : List UInt8) : StreamBufState :=
  { st with buf := st.buf ++ [32] ++ name ++ [61, 34] ++ pushAttrBytes val ++ [34] }
def pushSafeUrlAttr (st : StreamBufState) (name url : List UInt8) : StreamBufState :=
  let su := safeUrlStreamBytes url
  { buf := st.buf ++ [32] ++ name ++ [61, 34] ++ pushAttrBytes su ++ [34],
    urlAttrs := su :: st.urlAttrs }
inductive StreamStep : StreamBufState -> StreamBufState -> Prop where
  | openTag {st : StreamBufState} (tag : List UInt8) (hvalid : isValidHtmlName tag = true) :
      StreamStep st (pushOpenTag st tag)
  | text {st : StreamBufState} (txt : List UInt8) :
      StreamStep st (pushText st txt)
  | attrVal {st : StreamBufState} (val : List UInt8) :
      StreamStep st (pushAttr st val)
  | namedAttr {st : StreamBufState} (name val : List UInt8) (hvalid : isValidHtmlName name = true) :
      StreamStep st (pushNamedAttr st name val)
  | safeUrlAttr {st : StreamBufState} (name url : List UInt8) (hvalid : isValidHtmlName name = true) :
      StreamStep st (pushSafeUrlAttr st name url)
inductive Reachable : StreamBufState -> Prop where
  | base : Reachable StreamBufState.init
  | step {st st'} : Reachable st -> StreamStep st st' -> Reachable st'
theorem pushTextLoop_eq_append (xs acc : List UInt8) :
    pushTextLoop xs acc = acc ++ escapeText xs := by
  induction xs generalizing acc with
  | nil => simp [pushTextLoop, escapeText] | cons b rest ih => simp [pushTextLoop, escapeText, ih, List.append_assoc]
theorem pushText_equiv_escapeText (st : StreamBufState) (txt : List UInt8) :
    pushTextBytes txt = escapeText txt ∧ (pushText st txt).buf = st.buf ++ escapeText txt := by
  have h : pushTextBytes txt = escapeText txt := by unfold pushTextBytes; rw [pushTextLoop_eq_append]; simp
  exact ⟨h, by simp [pushText, h]⟩
theorem pushText_no_raw_specials (txt : List UInt8) :
    noRawTagOrQuote (pushTextBytes txt) := by
  rw [(pushText_equiv_escapeText StreamBufState.init txt).1]; exact escapeText_no_raw txt
theorem pushText_buf_preserves_no_raw (st : StreamBufState) (txt : List UInt8)
    (hbuf : noRawTagOrQuote st.buf) :
    noRawTagOrQuote (pushText st txt).buf := by
  intro c hc; simp [pushText] at hc; rcases hc with h1 | h2; (. exact hbuf c h1)
  · exact pushText_no_raw_specials txt c h2
theorem pushAttrLoop_eq_append (xs acc : List UInt8) :
    pushAttrLoop xs acc = acc ++ escapeAttr xs := by
  induction xs generalizing acc with
  | nil => simp [pushAttrLoop, escapeAttr] | cons b rest ih => simp [pushAttrLoop, escapeAttr, ih, List.append_assoc]
theorem pushAttr_equiv_escapeAttr (st : StreamBufState) (val : List UInt8) :
    pushAttrBytes val = escapeAttr val ∧ (pushAttr st val).buf = st.buf ++ escapeAttr val := by
  have h : pushAttrBytes val = escapeAttr val := by unfold pushAttrBytes; rw [pushAttrLoop_eq_append]; simp
  exact ⟨h, by simp [pushAttr, h]⟩
theorem escapeAttrByte_no_raw_specials (b : UInt8) :
    noRawAttrSpecials (escapeAttrByte b) := by
  unfold escapeAttrByte noRawAttrSpecials; split; (. intro c hc; simp at hc)
  · rename_i hctl
    simp at hctl
    rcases hctl with ⟨hgt, hne127⟩
    unfold escapeByte; split; (. intro c hc; simp at hc; rcases hc with rfl | rfl | rfl | rfl | rfl <;> decide)
    · split
      · intro c hc; simp at hc; rcases hc with rfl | rfl | rfl | rfl <;> decide
      · split
        · intro c hc; simp at hc; rcases hc with rfl | rfl | rfl | rfl <;> decide
        · split
          · intro c hc; simp at hc; rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          · split
            · intro c hc; simp at hc; rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
            · intro c hc
              simp at hc; subst hc; rename_i h38 h60 h62 h34 h39
              refine ⟨?_, ?_, ?_, ?_, by omega, hne127⟩
              (. intro h; subst h; exact h60 rfl); (. intro h; subst h; exact h62 rfl)
              (. intro h; subst h; exact h34 rfl); (. intro h; subst h; exact h39 rfl)
theorem escapeAttr_no_raw_specials (xs : List UInt8) :
    noRawAttrSpecials (escapeAttr xs) := by
  induction xs with
  | nil => intro c hc; simp [escapeAttr] at hc
  | cons b rest ih =>
    intro c hc; simp [escapeAttr] at hc; rcases hc with h1 | h2; (. exact escapeAttrByte_no_raw_specials b c h1)
    · exact ih c h2
theorem pushAttr_no_raw_specials (val : List UInt8) :
    noRawAttrSpecials (pushAttrBytes val) := by
  rw [(pushAttr_equiv_escapeAttr StreamBufState.init val).1]; exact escapeAttr_no_raw_specials val
theorem pushAttr_buf_preserves_no_raw (st : StreamBufState) (val : List UInt8)
    (hbuf : noRawAttrSpecials st.buf) :
    noRawAttrSpecials (pushAttr st val).buf := by
  intro c hc; simp [pushAttr] at hc; rcases hc with h1 | h2; (. exact hbuf c h1)
  · exact pushAttr_no_raw_specials val c h2
def UrlSafeInv (u : List UInt8) : Prop :=
  hasAllowedUrlPrefix u = true ∧
  isProtocolRelative u = false ∧
  (∀ b ∈ u, b > 31 ∧ b ≠ 127 ∧ b ≠ 92)
theorem safeUrlStream_safe (u : List UInt8) : UrlSafeInv (safeUrlStreamBytes u) := by
  unfold safeUrlStreamBytes UrlSafeInv; split
  · refine ⟨by decide, by decide, ?_⟩
    intro b hb; simp [blockedUrlBytes] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · rename_i hcond
    have hbad : hasBadUrlByte u = false := by cases hb : hasBadUrlByte u; (. rfl); (. exfalso; apply hcond; simp [hb])
    have hpr : isProtocolRelative u = false := by
      cases hp : isProtocolRelative u; (. rfl); (. exfalso; apply hcond; simp [hp])
    have hpre : hasAllowedUrlPrefix u = true := by
      cases hp : hasAllowedUrlPrefix u; (. exfalso; apply hcond; simp [hp]); (. rfl)
    exact ⟨hpre, hpr, hasBadUrlByte_false_forall u hbad⟩
theorem streaming_url_attr_safe {st : StreamBufState} (hr : Reachable st) :
    ∀ u ∈ st.urlAttrs, UrlSafeInv u := by
  induction hr with
  | base => intro u hu; simp [StreamBufState.init] at hu
  | step _ hs ih =>
    cases hs with
    | openTag _ _ => exact ih | text _ => exact ih | attrVal _ => exact ih | namedAttr _ _ _ => exact ih
    | safeUrlAttr name url _ =>
      intro u hu; simp [pushSafeUrlAttr] at hu; rcases hu with rfl | hmem; (. exact safeUrlStream_safe url)
      · exact ih u hmem
theorem streaming_soundness_witness :
    ∃ st, Reachable st ∧
      st.urlAttrs = [[104, 116, 116, 112, 115, 58, 47, 47, 120], blockedUrlBytes] ∧
      pushTextBytes [60, 38, 62] = [38, 108, 116, 59, 38, 97, 109, 112, 59, 38, 103, 116, 59] ∧
      pushAttrBytes [0, 34, 127, 65] = [38, 113, 117, 111, 116, 59, 65] := by
  let st1 := pushOpenTag StreamBufState.init [97] -- "a"
  let st2 := pushSafeUrlAttr st1 [104, 114, 101, 102] [106, 97, 118, 97, 115, 99, 114, 105, 112, 116, 58, 49]
  let st3 := pushSafeUrlAttr st2 [104, 114, 101, 102] [104, 116, 116, 112, 115, 58, 47, 47, 120]
  let st4 := pushText st3 [60, 38, 62]
  refine ⟨st4, ?_, by decide, by decide, by decide⟩
  have r1 : Reachable st1 := Reachable.step Reachable.base (StreamStep.openTag _ (by decide))
  have r2 : Reachable st2 := Reachable.step r1 (StreamStep.safeUrlAttr _ _ (by decide))
  have r3 : Reachable st3 := Reachable.step r2 (StreamStep.safeUrlAttr _ _ (by decide))
  exact Reachable.step r3 (StreamStep.text _)
end SafeHtmlStreamingSoundness
-- ============================================================================
-- 9. WsRfc6455FramingSafety
-- ============================================================================
/- Mirrors `lib/web/ws.aln`: `ws-encode-frame` length selection, `decode-len64` / 16-bit minimal-length
   checks, the header check order of `ws-decode-frame-core` (RSV, opcode, continuation sequencing, control
   FIN/length, 1-byte close, masking policy), `ws-fragment-step`, the IANA close-status predicate kept local in
   `ws.aln`, `ws-encode-close-payload` (status-less payload for reserved codes), `xor-mask-loop`, and the
   fail-closed Origin gate of `ws-upgrade-validate` (empty allowlist, duplicate or missing Origin rejected). -/
namespace WsRfc6455FramingSafety
/-- Wire payload-length form: 7-bit, 16-bit extended (`126`), or 64-bit extended (`127`). -/
inductive LenEnc where
  | short (n : Nat)
  | ext16 (n : Nat)
  | ext64 (n : Nat)
deriving DecidableEq
def LenEnc.len : LenEnc → Nat
  | .short n => n
  | .ext16 n => n
  | .ext64 n => n
/-- Encoder choice in `ws-encode-frame` / `ws-encode-masked-frame`. -/
def encodeLen (n : Nat) : LenEnc :=
  if n ≤ 125 then .short n else if n ≤ 65535 then .ext16 n else .ext64 n
/-- Decoder acceptance: minimal 16-bit (`>= 126`), minimal 64-bit (`> 65535`) with MSB clear. -/
def lenCanonical : LenEnc → Prop
  | .short n => n ≤ 125
  | .ext16 n => 126 ≤ n ∧ n ≤ 65535
  | .ext64 n => 65536 ≤ n ∧ n < 9223372036854775808
def headerLenBytes : LenEnc → Nat
  | .short _ => 2
  | .ext16 _ => 4
  | .ext64 _ => 10
theorem encodeLen_canonical (n : Nat) (h : n < 9223372036854775808) : lenCanonical (encodeLen n) := by
  unfold encodeLen; split; (. simp [lenCanonical]; omega)
  . split; (. simp [lenCanonical]; omega); (. simp [lenCanonical]; omega)
theorem encodeLen_len (n : Nat) : (encodeLen n).len = n := by unfold encodeLen; split; (. rfl); (. split <;> rfl)
/-- Uniqueness: every encoding the decoder accepts is exactly the encoder's choice for its length. -/
theorem canonical_unique (e : LenEnc) (h : lenCanonical e) : encodeLen e.len = e := by
  cases e with
  | short n => simp [lenCanonical] at h; simp [LenEnc.len, encodeLen, h]
  | ext16 n =>
    simp [lenCanonical] at h
    have h1 : ¬ n ≤ 125 := by omega
    simp [LenEnc.len, encodeLen, h1, h.2]
  | ext64 n =>
    simp [lenCanonical] at h
    have h1 : ¬ n ≤ 125 := by omega
    have h2 : ¬ n ≤ 65535 := by omega
    simp [LenEnc.len, encodeLen, h1, h2]
theorem header_len_by_payload (n : Nat) :
    headerLenBytes (encodeLen n) = (if n ≤ 125 then 2 else if n ≤ 65535 then 4 else 10) := by
  unfold encodeLen; split; (. rfl); (. split <;> rfl)
theorem ext64_msb_clear (n : Nat) (h : lenCanonical (.ext64 n)) : n < 9223372036854775808 := h.2
def validOpcode (op : Nat) : Bool :=
  op == 0 || op == 1 || op == 2 || op == 8 || op == 9 || op == 10
theorem reserved_opcodes_rejected (op : Nat) (h : (3 ≤ op ∧ op ≤ 7) ∨ (11 ≤ op ∧ op ≤ 15)) :
    validOpcode op = false := by
  unfold validOpcode
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  all_goals
    have : op ≠ 0 := by omega
    have : op ≠ 1 := by omega
    have : op ≠ 2 := by omega
    have : op ≠ 8 := by omega
    have : op ≠ 9 := by omega
    have : op ≠ 10 := by omega
    simp_all
structure Hdr where
  fin : Bool
  rsv : Nat
  op : Nat
  masked : Bool
  len7 : Nat
inductive Verdict where
  | accept
  | reject (code : Nat)
deriving DecidableEq
/-- Mask policy of `ws-decode-frame-core`: `1` require, `-1` forbid (client side), `0` either. -/
def checkHdr (maskPolicy : Int) (msgOp : Int) (h : Hdr) : Verdict :=
  if h.rsv ≠ 0 then .reject 1002
  else if validOpcode h.op = false then .reject 1002
  else if msgOp = 0 ∧ h.op = 0 then .reject 1002
  else if msgOp > 0 ∧ (h.op = 1 ∨ h.op = 2) then .reject 1002
  else if h.op ≥ 8 ∧ h.fin = false then .reject 1002
  else if h.op ≥ 8 ∧ h.len7 > 125 then .reject 1002
  else if h.op = 8 ∧ h.len7 = 1 then .reject 1002
  else if maskPolicy > 0 ∧ h.masked = false then .reject 1002
  else if maskPolicy < 0 ∧ h.masked = true then .reject 1002
  else .accept
private theorem checkHdr_acc {mp mo : Int} {h : Hdr} {P : Prop} (ha : checkHdr mp mo h = .accept)
    (k : Not (Ne h.rsv 0) -> Not (validOpcode h.op = false) -> Not (mo = 0 /\ h.op = 0) ->
      Not (mo > 0 /\ (h.op = 1 \/ h.op = 2)) -> Not (h.op >= 8 /\ h.fin = false) -> Not (h.op >= 8 /\ h.len7 > 125) ->
      Not (h.op = 8 /\ h.len7 = 1) -> Not (mp > 0 /\ h.masked = false) -> Not (mp < 0 /\ h.masked = true) -> P) :
    P := by
  unfold checkHdr at ha; repeat (split at ha; (. simp at ha))
  rename_i h1 h2 h3 h4 h5 h6 h7 h8 h9; exact k h1 h2 h3 h4 h5 h6 h7 h8 h9
/-- Every accepted header has RSV clear, a defined opcode, and only legal sequencing. -/
theorem accepted_header_wellformed {mp mo : Int} {h : Hdr} (ha : checkHdr mp mo h = .accept) :
    h.rsv = 0 ∧ validOpcode h.op = true ∧ ¬ (mo = 0 ∧ h.op = 0) ∧ ¬ (mo > 0 ∧ (h.op = 1 ∨ h.op = 2)) := by
  refine checkHdr_acc ha fun h1 h2 h3 h4 _ _ _ _ _ => ?_
  refine (.intro (by simpa using h1) (.intro (by simpa using h2) (.intro h3 h4)))
/-- Control frames that pass are final and carry at most 125 payload bytes; a close is never 1 byte. -/
theorem accepted_control_bounds {mp mo : Int} {h : Hdr} (ha : checkHdr mp mo h = .accept) (hc : h.op ≥ 8) :
    h.fin = true ∧ h.len7 ≤ 125 ∧ ¬ (h.op = 8 ∧ h.len7 = 1) := by
  refine checkHdr_acc ha fun _ _ _ _ h5 h6 h7 _ _ => (.intro ?_ (.intro ?_ h7))
  (. cases hf : h.fin; (. exact absurd (.intro hc hf) h5); (. rfl)); (. have := fun hg => h6 (.intro hc hg); omega)
theorem accepted_mask_policy {mp mo : Int} {h : Hdr} (ha : checkHdr mp mo h = .accept) :
    (mp > 0 → h.masked = true) ∧ (mp < 0 → h.masked = false) := by
  refine checkHdr_acc ha fun _ _ _ _ _ _ _ h8 h9 => .intro ?_ ?_
  . intro hp; cases hm : h.masked; (. exact absurd (.intro hp hm) h8); (. rfl)
  . intro hn; cases hm : h.masked; (. rfl); (. exact absurd (.intro hn hm) h9)
/-- `ws-fragment-step`: `0` = no message open, otherwise the opening data opcode. -/
def fragStep (st : Nat) (fin : Bool) (op : Nat) : Option Nat :=
  if op ≥ 8 then some st
  else if op = 0 then (if st = 0 then none else if fin then some 0 else some st)
  else if st ≠ 0 then none
  else if fin then some st else some op
theorem control_preserves_fragment_state (st : Nat) (fin : Bool) (op : Nat) (h : op ≥ 8) :
    fragStep st fin op = some st := by simp [fragStep, h]
theorem no_nested_data_start (st : Nat) (fin : Bool) (op : Nat) (hs : st ≠ 0) (hop : op = 1 ∨ op = 2) :
    fragStep st fin op = none := by rcases hop with rfl | rfl <;> simp [fragStep, hs]
theorem orphan_continuation_rejected (fin : Bool) : fragStep 0 fin 0 = none := by simp [fragStep]
/-- Starting from no open message and feeding only defined opcodes, the state stays in `{0, 1, 2}`. -/
theorem fragment_state_closed {st st' : Nat} {fin : Bool} {op : Nat}
    (hst : st = 0 ∨ st = 1 ∨ st = 2) (hop : validOpcode op = true) (h : fragStep st fin op = some st') :
    st' = 0 ∨ st' = 1 ∨ st' = 2 := by
  unfold fragStep at h; split at h; (. cases h; exact hst)
  · split at h
    . split at h; (. cases h); (. split at h <;> (cases h; first | exact Or.inl rfl | exact hst))
    · split at h
      · cases h
      · rename_i hge hne0 hst0
        (have h0 : st = 0 := by simpa using hst0); split at h; (. cases h; exact Or.inl h0)
        . cases h; unfold validOpcode at hop; simp at hop; omega
/-- IANA/RFC 6455 on-the-wire close statuses accepted by `ws.aln`. -/
def validCloseCode (c : Nat) : Bool :=
  (1000 ≤ c && c ≤ 1003) || (1007 ≤ c && c ≤ 1014) || (3000 ≤ c && c ≤ 4999)
theorem reserved_close_codes_rejected (c : Nat)
    (h : c ≤ 999 ∨ (1004 ≤ c ∧ c ≤ 1006) ∨ c = 1015 ∨ (1016 ≤ c ∧ c ≤ 2999) ∨ 5000 ≤ c) :
    validCloseCode c = false := by
  unfold validCloseCode
  rcases h with h | ⟨h1, h2⟩ | h | ⟨h1, h2⟩ | h
  all_goals simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
/-- `ws-encode-close-payload`: status bytes only for wire-legal codes, else an empty payload. -/
def closePayloadStatus (c : Nat) : Option Nat :=
  if validCloseCode c then some c else none
theorem close_payload_never_reserved (c s : Nat) (h : closePayloadStatus c = some s) :
    validCloseCode s = true := by unfold closePayloadStatus at h; split at h; (. cases h; assumption); (. cases h)
/-- RFC 6455 section 5.3 masking applied by `xor-mask-loop` with key byte `i mod 4`. -/
def maskFrom (k0 k1 k2 k3 : UInt8) : Nat → List UInt8 → List UInt8
  | _, [] => []
  | i, b :: rest =>
    let k := if i % 4 = 0 then k0 else if i % 4 = 1 then k1 else if i % 4 = 2 then k2 else k3
    (b ^^^ k) :: maskFrom k0 k1 k2 k3 (i + 1) rest
theorem mask_involutive (k0 k1 k2 k3 : UInt8) (i : Nat) (bs : List UInt8) :
    maskFrom k0 k1 k2 k3 i (maskFrom k0 k1 k2 k3 i bs) = bs := by
  induction bs generalizing i with
  | nil => rfl | cons b rest ih => simp only [maskFrom]; rw [ih, UInt8.xor_assoc, UInt8.xor_self, UInt8.xor_zero]
theorem mask_length (k0 k1 k2 k3 : UInt8) (i : Nat) (bs : List UInt8) :
    (maskFrom k0 k1 k2 k3 i bs).length = bs.length := by
  induction bs generalizing i with
  | nil => rfl | cons b rest ih => simp [maskFrom, ih]
/-- Fail-closed Origin gate: non-empty allowlist, exactly one Origin header, exact membership. -/
def originGate (allow origins : List String) : Bool :=
  match origins with
  | [o] => !allow.isEmpty && allow.contains o
  | _ => false
theorem origin_gate_sound (allow origins : List String) (h : originGate allow origins = true) :
    ∃ o, origins = [o] ∧ o ∈ allow := by
  unfold originGate at h; split at h; (. rename_i o; simp at h; exact (.intro o (.intro rfl h.2))); (. cases h)
theorem origin_gate_empty_allowlist (origins : List String) : originGate [] origins = false := by
  unfold originGate; split <;> rfl
theorem origin_gate_rejects_duplicates (allow : List String) (a b : String) (rest : List String) :
    originGate allow (a :: b :: rest) = false := rfl
end WsRfc6455FramingSafety
-- ============================================================================
-- 10. StaticBundleCspSafety
-- ============================================================================
/- Mirrors `lib/web/static_bundle.aln` and the Profile A CSP of `lib/web/mw.aln`: `safe-url-path-p`
   (leading `/`, no C0/DEL, `\`, `?`, `#`, or `..`), registration that admits only safe keys, exact-key manifest
   lookup with no percent-decoding (so `%2e%2e` is an opaque literal key), the unconditional `nosniff` header on
   every response branch, `no-cache` for `sw.js` / `__sw_state.json`, `build-wasm-csp` script sources, and the
   gzip variant's weakened ETag (`weaken-etags`), which keeps raw and compressed validators distinct. -/
namespace StaticBundleCspSafety
def isBadPathByte (b : UInt8) : Bool :=
  b ≤ 31 || b == 127 || b == 92 || b == 63 || b == 35
def safeLoop : List UInt8 → Bool
  | [] => true
  | b :: rest =>
    if isBadPathByte b then false
    else match rest with
      | c :: _ => if b == 46 && c == 46 then false else safeLoop rest
      | [] => true
def safePath : List UInt8 → Bool
  | [] => false
  | b :: rest => b == 47 && safeLoop (b :: rest)
def hasDotDot : List UInt8 → Bool
  | a :: b :: rest => (a == 46 && b == 46) || hasDotDot (b :: rest)
  | _ => false
theorem safeLoop_no_bad_byte (p : List UInt8) (h : safeLoop p = true) : ∀ b ∈ p, isBadPathByte b = false := by
  induction p with
  | nil => intro b hb; cases hb
  | cons x rest ih =>
    intro b hb; unfold safeLoop at h; split at h; (. cases h)
    · rename_i hx
      (have hx' : isBadPathByte x = false := by simpa using hx); cases rest with
      | nil => simp at hb; subst hb; exact hx'
      | cons c tl =>
        simp only at h; split at h; (. cases h)
        . simp at hb; rcases hb with rfl | hb; (. exact hx'); (. exact ih h b (by simpa using hb))
theorem safeLoop_no_dotdot (p : List UInt8) (h : safeLoop p = true) : hasDotDot p = false := by
  induction p with
  | nil => rfl
  | cons x rest ih =>
    unfold safeLoop at h; split at h; (. cases h)
    · cases rest with
      | nil => rfl
      | cons c tl =>
        simp only at h; split at h; (. cases h)
        . rename_i hdd; simp only [hasDotDot, Bool.or_eq_false_iff]; exact (.intro (by simpa using hdd) (ih h))
/-- Every safe path is absolute and free of NUL/C0/DEL, backslash, query/fragment bytes, and `..`. -/
theorem safePath_sound (p : List UInt8) (h : safePath p = true) :
    p.head? = some 47 ∧ hasDotDot p = false ∧ ∀ b ∈ p, b ≠ 0 ∧ b ≠ 92 ∧ b ≠ 127 := by
  cases p with
  | nil => cases h
  | cons x rest =>
    simp only [safePath, Bool.and_eq_true, beq_iff_eq] at h
    (refine (.intro (by simp [h.1]) (.intro (safeLoop_no_dotdot _ h.2) ?_))); intro b hb
    have hb' := safeLoop_no_bad_byte _ h.2 b hb
    simp only [isBadPathByte, Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne] at hb'
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, _⟩, _⟩ := hb'
    refine (.intro ?_ (.intro h3 h2)); intro h0; subst h0; exact h1 (by decide)
/-- Manifest built only through `register-verified-asset`, which rejects unsafe keys. -/
inductive Manifest : List (List UInt8) → Prop where
  | empty : Manifest []
  | add {m k} : Manifest m → safePath k = true → Manifest (k :: m)
def resolve (m : List (List UInt8)) (p : List UInt8) : Option (List UInt8) :=
  if safePath p && m.contains p then some p else none
theorem manifest_keys_safe {m : List (List UInt8)} (hm : Manifest m) : ∀ k ∈ m, safePath k = true := by
  induction hm with
  | empty => intro k hk; cases hk
  | add _ hs ih => intro k hk; simp at hk; rcases hk with rfl | hk; (. exact hs); (. exact ih k hk)
/-- Resolution returns the literal request key (no decoding), and only keys inside the manifest domain. -/
theorem resolve_in_manifest {m : List (List UInt8)} {p k : List UInt8} (h : resolve m p = some k) :
    k = p ∧ k ∈ m ∧ safePath k = true := by
  unfold resolve at h; split at h
  · rename_i hc
    cases h; simp only [Bool.and_eq_true, List.contains_iff_mem] at hc; exact (.intro rfl (.intro hc.2 hc.1))
  · cases h
theorem traversal_never_resolves (m : List (List UInt8)) (p : List UInt8) (h : hasDotDot p = true) :
    resolve m p = none := by
  unfold resolve; split
  . rename_i hc; simp only [Bool.and_eq_true] at hc; have := (safePath_sound p hc.1).2.1; rw [h] at this; cases this
  · rfl
/-- Abstract response of `static-bundle-handle-req`: every branch attaches `x-content-type-options`. -/
inductive Branch where
  | badMethod | unsafePath | notFound | notModified | ok
deriving DecidableEq
def nosniff : String × String := ("x-content-type-options", "nosniff")
def branchHeaders (path cc csp : String) : Branch → List (String × String)
  | .badMethod => [("allow", "GET, HEAD"), nosniff]
  | .unsafePath => [nosniff]
  | .notFound => [nosniff]
  | .notModified => [("etag", path), ("cache-control", cc), nosniff, ("content-security-policy", csp)]
  | .ok => [("etag", path), ("cache-control", cc), nosniff, ("content-security-policy", csp)]
theorem nosniff_on_every_branch (path cc csp : String) (b : Branch) : nosniff ∈ branchHeaders path cc csp b := by
  cases b <;> simp [branchHeaders]
/-- Path classes driving `static-bundle-cache-control-for-path`. -/
structure PathClass where
  swScript : Bool
  swState : Bool
  html : Bool
  manifest : Bool
  versioned : Bool
def cacheControl (c : PathClass) : String :=
  if c.swScript || c.swState || c.html || c.manifest then "no-cache"
  else if c.versioned then "public, max-age=31536000, immutable"
  else "public, max-age=3600"
theorem sw_files_no_cache (c : PathClass) (h : c.swScript = true ∨ c.swState = true) :
    cacheControl c = "no-cache" := by rcases h with h | h <;> simp [cacheControl, h]
/-- CSP source expressions emitted by `build-wasm-csp` / `build-csp`. -/
inductive Src where
  | self_ | none_ | wasmUnsafeEval | strictDynamic | nonce (n : String) | unsafeInline | unsafeEval
deriving DecidableEq
def nonceValid (n : String) : Bool := 16 ≤ n.length && n.length ≤ 128
def wasmScriptSrc (n : String) : List Src :=
  if nonceValid n then [.nonce n, .strictDynamic, .wasmUnsafeEval] else [.self_, .wasmUnsafeEval]
def legacyScriptSrc (n : String) : List Src :=
  if nonceValid n then [.nonce n, .strictDynamic] else [.none_]
theorem profileA_empty_nonce : wasmScriptSrc "" = [.self_, .wasmUnsafeEval] := by simp [wasmScriptSrc, nonceValid]
theorem profileA_never_unsafe (n : String) :
    Src.unsafeInline ∉ wasmScriptSrc n ∧ Src.unsafeEval ∉ wasmScriptSrc n ∧
    Src.unsafeInline ∉ legacyScriptSrc n ∧ Src.unsafeEval ∉ legacyScriptSrc n := by
  unfold wasmScriptSrc legacyScriptSrc; split <;> simp
theorem strict_dynamic_requires_nonce (n : String) (h : Src.strictDynamic ∈ wasmScriptSrc n) :
    nonceValid n = true ∧ Src.nonce n ∈ wasmScriptSrc n := by
  unfold wasmScriptSrc at *; split at h; (. rename_i hv; simp [hv]); (. simp at h)
/-- ETag validator: `weak = true` is the `W/` form produced for gzip variants. -/
structure ETag where
  weak : Bool
  tag : String
deriving DecidableEq
inductive Enc where
  | identity | gzip
deriving DecidableEq
def variantEtag (t : ETag) : Enc → ETag
  | .identity => t
  | .gzip => { t with weak := true }
/-- RFC 9110 strong comparison: both strong and equal opaque tags. -/
def strongEq (a b : ETag) : Bool := !a.weak && !b.weak && a.tag == b.tag
theorem gzip_etag_distinct_from_raw (t : ETag) (h : t.weak = false) :
    variantEtag t .gzip ≠ variantEtag t .identity ∧ strongEq (variantEtag t .gzip) (variantEtag t .identity) = false := by
  constructor; (. intro heq; have := congrArg ETag.weak heq; simp [variantEtag, h] at this)
  · simp [strongEq, variantEtag]
end StaticBundleCspSafety
-- ============================================================================
-- 11. DevReloadProtocolSafety
-- ============================================================================
/- Mirrors `lib/web/dev_reload.aln`: `dev-reload-host-allowed-p` / `dev-reload-origin-allowed-p` (exact
   loopback forms for a port in `1..65535`), the check order of `dev-reload-upgrade-validate` (path 404, Host 403,
   RFC 6455 + Origin, then `alien-dev-v1` 400), the single-owner `hub-loop` (join with snapshot under the
   `DEV-RELOAD-MAX-CLIENTS` cap, publish `rev + 1` to every subscriber, leave/DOWN, stop with Close 1000), and
   `process-ws-buf` (Close -> 1000, cumulative rx > 1024 -> 1009, client data frames -> 1008, ping -> pong). -/
namespace DevReloadProtocolSafety
def allowedHosts (port : Nat) : List String :=
  ["localhost:" ++ toString port, "127.0.0.1:" ++ toString port, "[::1]:" ++ toString port]
def allowedOrigins (port : Nat) : List String :=
  ["http://localhost:" ++ toString port, "http://127.0.0.1:" ++ toString port, "http://[::1]:" ++ toString port]
def portOk (port : Nat) : Bool := 1 ≤ port && port ≤ 65535
def hostAllowed (host : String) (port : Nat) : Bool := portOk port && (allowedHosts port).contains host
def originAllowed (origin : String) (port : Nat) : Bool := portOk port && (allowedOrigins port).contains origin
theorem host_allowed_is_loopback (host : String) (port : Nat) (h : hostAllowed host port = true) :
    1 ≤ port ∧ port ≤ 65535 ∧
    (host = "localhost:" ++ toString port ∨ host = "127.0.0.1:" ++ toString port ∨ host = "[::1]:" ++ toString port) := by
  simp only [hostAllowed, portOk, allowedHosts, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem,
    List.mem_cons, List.not_mem_nil, or_false] at h
  exact ⟨h.1.1, h.1.2, h.2⟩
theorem origin_allowed_is_loopback (origin : String) (port : Nat) (h : originAllowed origin port = true) :
    1 ≤ port ∧ port ≤ 65535 ∧
    (origin = "http://localhost:" ++ toString port ∨ origin = "http://127.0.0.1:" ++ toString port ∨
     origin = "http://[::1]:" ++ toString port) := by
  simp only [originAllowed, portOk, allowedOrigins, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem,
    List.mem_cons, List.not_mem_nil, or_false] at h
  exact ⟨h.1.1, h.1.2, h.2⟩
theorem bad_port_rejects_everything (host : String) (port : Nat) (hp : port = 0 ∨ 65535 < port) :
    hostAllowed host port = false ∧ originAllowed host port = false := by
  have : portOk port = false := by simp only [portOk, Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
  simp [hostAllowed, originAllowed, this]
inductive UpgradeVerdict where
  | ok | notFound | forbidden | wsReject | badSubproto
deriving DecidableEq
def upgradeVerdict (pathOk hostOk wsOk subOk : Bool) : UpgradeVerdict :=
  if !pathOk then .notFound
  else if !hostOk then .forbidden
  else if !wsOk then .wsReject
  else if !subOk then .badSubproto
  else .ok
/-- `alien-dev-v1` negotiation is fail-closed: an accepted upgrade had every check pass. -/
theorem upgrade_ok_requires_all (p h w s : Bool) (hv : upgradeVerdict p h w s = .ok) :
    p = true ∧ h = true ∧ w = true ∧ s = true := by
  cases p <;> cases h <;> cases w <;> cases s <;> simp_all [upgradeVerdict]
theorem missing_subproto_rejected (p h w : Bool) : upgradeVerdict p h w false ≠ .ok := by
  cases p <;> cases h <;> cases w <;> simp [upgradeVerdict]
/-- Hub state: authoritative revision plus `(client, last revision delivered)` subscriptions. -/
structure Hub where
  rev : Nat
  clients : List (Nat × Nat)
  stopped : Bool
def maxClients : Nat := 8
inductive HubStep : Hub → Hub → Prop where
  | join {h : Hub} (c : Nat) :
      h.stopped = false → h.clients.length < maxClients →
      HubStep h { h with clients := (c, h.rev) :: h.clients.filter (fun p => p.1 != c) }
  | joinFull {h : Hub} (c : Nat) :
      h.clients.length ≥ maxClients → HubStep h h
  | publish {h : Hub} :
      h.stopped = false → HubStep h { h with rev := h.rev + 1, clients := h.clients.map (fun p => (p.1, h.rev + 1)) }
  | leave {h : Hub} (c : Nat) :
      HubStep h { h with clients := h.clients.filter (fun p => p.1 != c) }
  | stop {h : Hub} :
      HubStep h { h with clients := [], stopped := true }
inductive Reachable (r0 : Nat) : Hub → Prop where
  | init : Reachable r0 ⟨r0, [], false⟩
  | step {h h'} : Reachable r0 h → HubStep h h' → Reachable r0 h'
def Inv (r0 : Nat) (h : Hub) : Prop :=
  r0 ≤ h.rev ∧ h.clients.length ≤ maxClients ∧ ∀ p ∈ h.clients, p.2 = h.rev
theorem hub_inv {r0 : Nat} {h : Hub} (hr : Reachable r0 h) : Inv r0 h := by
  induction hr with
  | init => exact ⟨Nat.le_refl _, by simp [maxClients], by simp⟩
  | @step hh _ _ hs ih =>
    obtain ⟨hrev, hlen, hseen⟩ := ih
    cases hs with
    | join c _ hcap =>
      have hf := List.length_filter_le (fun p : Nat × Nat => p.1 != c) hh.clients
      refine ⟨hrev, by simp only [List.length_cons]; simp only [maxClients] at hcap ⊢; omega, ?_⟩
      intro p hp; rcases List.mem_cons.mp hp with rfl | hp; (. rfl); (. exact hseen p (List.mem_filter.mp hp).1)
    | joinFull _ _ => exact ⟨hrev, hlen, hseen⟩
    | publish _ =>
      (refine (.intro (by simp; omega) (.intro (by simpa using hlen) ?_))); intro p hp; simp at hp
      obtain ⟨a, b, _, rfl⟩ := hp
      rfl
    | leave c =>
      refine (.intro hrev (.intro (Nat.le_trans (List.length_filter_le _ _) hlen) ?_)); intro p hp
      exact hseen p (List.mem_filter.mp hp).1
    | stop => exact ⟨hrev, by simp [maxClients], by simp⟩
/-- Every publish strictly increases the authoritative revision. -/
theorem publish_rev_monotonic {h h' : Hub} (hs : HubStep h h') : h.rev ≤ h'.rev ∧
    (h'.rev ≠ h.rev → h'.rev = h.rev + 1) := by
  cases hs <;> simp
/-- Atomic subscribe + snapshot: every live subscriber is exactly at the current revision, so the next publish
    delivers precisely its successor (no revision is ever skipped after the snapshot). -/
theorem subscriber_never_misses_revision {r0 : Nat} {h : Hub} (hr : Reachable r0 h) (hns : h.stopped = false)
    (c last : Nat) (hc : (c, last) ∈ h.clients) :
    last = h.rev ∧ ∃ h', HubStep h h' ∧ (c, last + 1) ∈ h'.clients ∧ h'.rev = last + 1 := by
  have hl := (hub_inv hr).2.2 _ hc; simp at hl
  (refine (.intro hl (.intro _ (.intro (HubStep.publish hns) (.intro ?_ (by simp [hl])))))); simp only [List.mem_map]
  exact ⟨(c, last), hc, by simp [hl]⟩
theorem client_cap_respected {r0 : Nat} {h : Hub} (hr : Reachable r0 h) : h.clients.length ≤ 8 :=
  (hub_inv hr).2.1
/-- Client inbound frame handling outcome (`process-ws-buf`). -/
inductive RxAction where
  | continue_ (rx : Nat) | pong (rx : Nat) | close (code : Nat)
deriving DecidableEq
def maxRx : Nat := 1024
def onClientFrame (rx consumed op : Nat) : RxAction :=
  if op = 8 then .close 1000
  else if rx + consumed > maxRx then .close 1009
  else if op = 0 ∨ op = 1 ∨ op = 2 then .close 1008
  else if op = 9 then .pong (rx + consumed)
  else .continue_ (rx + consumed)
/-- The connection only keeps running while the cumulative client payload stays within 1 KiB. -/
theorem rx_cap_enforced (rx consumed op r : Nat) (h : onClientFrame rx consumed op = .continue_ r ∨
    onClientFrame rx consumed op = .pong r) : r ≤ 1024 ∧ r = rx + consumed := by
  unfold onClientFrame at h
  repeat (split at h; (· simp at h))
  rename_i _ hcap _; split at h <;> (rcases h with h | h <;> simp at h) <;> (subst h; simp [maxRx] at hcap; omega)
theorem client_data_frames_closed (rx consumed op : Nat) (hop : op = 0 ∨ op = 1 ∨ op = 2) :
    onClientFrame rx consumed op = .close 1008 ∨ onClientFrame rx consumed op = .close 1009 := by
  unfold onClientFrame
  have : op ≠ 8 := by omega
  simp only [this, ite_false]; split; (. exact Or.inr rfl); (. simp)
/-- Clean shutdown: stop sends Close 1000 to each subscriber and leaves no subscriptions. -/
def stopFrames (h : Hub) : List (Nat × Nat) := h.clients.map (fun p => (p.1, 1000))
theorem clean_shutdown_close_1000 {h h' : Hub} (hs : HubStep h h') (hstop : h'.stopped = true)
    (hwas : h.stopped = false) : h'.clients = [] ∧ ∀ f ∈ stopFrames h, f.2 = 1000 := by
  cases hs with
  | stop => refine ⟨rfl, ?_⟩; intro f hf; simp [stopFrames] at hf; obtain ⟨_, _, _, rfl⟩ := hf; rfl
  | join => simp_all | joinFull => simp_all | publish => simp_all | leave => simp_all
end DevReloadProtocolSafety
-- ============================================================================
-- 12. ByteRangeAndRateLimitSafety
-- ============================================================================
/- Specification model for RFC 9110 section 14 single byte-range resolution and the token-bucket admission
   behind `WebErrRateLimited (retry-after)` in `lib/web/types.aln`. A satisfiable range always yields
   `0 <= start <= end < total` with `content_len = end - start + 1 <= total`; an empty representation never
   yields a partial response. The bucket never exceeds capacity, refill is capped, allow deducts exactly `cost`,
   and deny leaves the state untouched with a strictly positive `retry_after`. -/
namespace ByteRangeAndRateLimitSafety
inductive RangeSpec where
  | fromTo (a b : Nat)
  | from_ (a : Nat)
  | suffix (n : Nat)
inductive RangeOutcome where
  | full
  | part (s e : Nat)
  | unsatisfiable
deriving DecidableEq
/-- RFC 9110 14.1.2 resolution; a syntactically invalid `a > b` spec is ignored (full 200 response), and so is a
    non-zero suffix of an empty representation: satisfiable by 14.1.2, yet no 206 `Content-Range` can express it (14.2). -/
def resolveRange (total : Nat) : RangeSpec → RangeOutcome
  | .fromTo a b =>
    if b < a then .full
    else if total ≤ a then .unsatisfiable
    else .part a (min b (total - 1))
  | .from_ a => if total ≤ a then .unsatisfiable else .part a (total - 1)
  | .suffix n =>
    if n = 0 then .unsatisfiable
    else if total = 0 then .full
    else .part (total - min n total) (total - 1)
def wellFormed : RangeSpec → Prop
  | .fromTo a b => a ≤ b
  | _ => True
theorem range_partial_valid (total : Nat) (r : RangeSpec) (s e : Nat) (h : resolveRange total r = .part s e) :
    s ≤ e ∧ e < total := by
  cases r with
  | fromTo a b =>
    simp only [resolveRange] at h; split at h; (. cases h)
    . split at h; (. cases h); (. cases h; constructor <;> omega)
  | from_ a => simp only [resolveRange] at h; split at h; (. cases h); (. cases h; constructor <;> omega)
  | suffix n =>
    simp only [resolveRange] at h; split at h; (. cases h)
    . split at h; (. cases h); (. cases h; constructor <;> omega)
theorem range_content_length_bounded (total : Nat) (r : RangeSpec) (s e : Nat)
    (h : resolveRange total r = .part s e) : e - s + 1 ≤ total := by
  have := range_partial_valid total r s e h; omega
/-- On an empty representation every well-formed spec is unsatisfiable except a non-zero suffix-range, which
    resolves to the full (empty) response. -/
theorem empty_resource_unsatisfiable (r : RangeSpec) (hw : wellFormed r) :
    resolveRange 0 r = (match r with | .suffix (_ + 1) => .full | _ => .unsatisfiable) := by
  cases r with
  | fromTo a b => simp [wellFormed] at hw; simp [resolveRange]; omega | from_ a => simp [resolveRange]
  | suffix n => cases n <;> simp [resolveRange]
theorem empty_resource_never_partial (r : RangeSpec) (s e : Nat) : resolveRange 0 r ≠ .part s e := by
  intro h; have := range_partial_valid 0 r s e h; omega
theorem oversized_suffix_is_whole (total n : Nat) (ht : 0 < total) (hn : total ≤ n) :
    resolveRange total (.suffix n) = .part 0 (total - 1) := by
  have h1 : n ≠ 0 := by omega
  have h2 : total ≠ 0 := by omega
  simp [resolveRange, h1, h2, Nat.min_eq_right hn]
structure Bucket where
  tokens : Nat
  cap : Nat
  rate : Nat
def Bucket.ok (b : Bucket) : Prop := b.tokens ≤ b.cap
def refill (b : Bucket) (dt : Nat) : Bucket := { b with tokens := min b.cap (b.tokens + dt * b.rate) }
inductive Decision where
  | allow (b : Bucket)
  | deny (b : Bucket) (retryAfter : Nat)
/-- `retry_after` rounds the missing tokens up to whole refill intervals (at least 1). -/
def take (b : Bucket) (cost : Nat) : Decision :=
  if cost ≤ b.tokens then .allow { b with tokens := b.tokens - cost }
  else .deny b ((cost - b.tokens + b.rate - 1) / max b.rate 1 + 1)
theorem refill_capped (b : Bucket) (dt : Nat) : (refill b dt).tokens ≤ b.cap ∧ (refill b dt).cap = b.cap := by
  simp [refill]; omega
theorem refill_monotone (b : Bucket) (dt : Nat) (hb : b.ok) : b.tokens ≤ (refill b dt).tokens := by
  simp [refill, Bucket.ok] at *; omega
theorem take_allow_exact (b b' : Bucket) (cost : Nat) (h : take b cost = .allow b') :
    cost ≤ b.tokens ∧ b'.tokens = b.tokens - cost ∧ b'.tokens + cost = b.tokens ∧ b'.cap = b.cap := by
  unfold take at h; split at h; (. cases h; rename_i hc; simp; omega); (. cases h)
theorem take_deny_conservative (b b' : Bucket) (cost r : Nat) (h : take b cost = .deny b' r) :
    b' = b ∧ b.tokens < cost ∧ 0 < r := by
  unfold take at h; split at h; (. cases h)
  · cases h; rename_i hc; exact ⟨rfl, by omega, Nat.succ_pos _⟩
theorem bucket_inv_preserved (b : Bucket) (cost dt : Nat) (hb : b.ok) :
    (refill b dt).ok ∧ (match take b cost with
      | .allow b' => b'.ok
      | .deny b' _ => b'.ok) := by
  refine (.intro ((refill_capped b dt).1) ?_); cases ht : take b cost with
  | allow b' => have := take_allow_exact b b' cost ht; show b'.tokens <= b'.cap; simp [Bucket.ok] at hb; omega
  | deny b' r => have := take_deny_conservative b b' cost r ht; show b'.ok; rw [this.1]; exact hb
end ByteRangeAndRateLimitSafety
-- ============================================================================
-- 13. JwtAuthAndMultipartSafety
-- ============================================================================
/- Specification model for the Wave-4 hardened `lib/web/{auth,upload,static_bundle,otel}.aln` gates.
   * HS256 JWT acceptance (`jwt-verify-hs256` over `webauth/jwt-verify-opts`): the algorithm is pinned by the
     caller, a secret shorter than 32 bytes, a non-positive clock, a missing or reached `exp` and a future `nbf` are
     always rejected, and under an injective MAC a token whose signing input differs from the signed one never
     verifies with the original signature.
   * RFC 7636 PKCE verifier length/charset soundness and a mismatch-accumulating constant-time equality (no early
     exit) that is reflexive, symmetric and sound.
   * Multipart framing (`multipart-stream-feed` / `multipart-stream-finish`): without a close delimiter the stream
     never reaches the done state, so finish fails closed; the cumulative byte and part counts never exceed their caps.
   * Filename sanitization (`upload-sanitize-filename`): after the last `/` or `\` and the dot-collapse loop (whose
     stripped bytes keep the previous-dot state), no separator, NUL/C0 byte or `..` survives leading-strip and
     truncation.
   * Encoding-aware ETags (`variant-etag`) never collide across identity/br/gzip, a listed coding with q=0 or a
     malformed weight is never selected (`static-negotiate-encoding`), W3C traceparent version gating (`ff`
     rejected, version 00 exactly 55 bytes, all-zero IDs rejected), and the rate limiter's saturating elapsed time and
     clamped cost stay inside the 61-bit fixnum range.
   Bytes are modelled as `Nat` lists; the MAC is an abstract function and only its injectivity is assumed. -/
namespace JwtAuthAndMultipartSafety
/-! ### HS256 JWT verification -/
/-- Abstract claims carried by a decoded token (`none` = claim absent). -/
structure Claims where
  exp : Option Int
  nbf : Option Int
/-- `jwt-verify-hs256`: secret >= 32 bytes, trusted clock > 0, header `alg` equal to the pinned "HS256", signature
    equal to the MAC of the exact signing input `header || '.' || payload`, required `exp > now`, and `nbf <= now`. -/
def verify (mac : List Nat → List Nat → List Nat) (secret : List Nat) (alg : String)
    (hdr pl sig : List Nat) (c : Claims) (now : Int) : Bool :=
  decide (32 ≤ secret.length) && decide (0 < now) && alg == "HS256" &&
    sig == mac secret (hdr ++ 46 :: pl) &&
    (match c.exp with | some e => decide (now < e) | none => false) &&
    (match c.nbf with | some n => decide (n ≤ now) | none => true)
theorem jwt_alg_pinned (mac : List Nat → List Nat → List Nat) (secret : List Nat) (alg : String)
    (hdr pl sig : List Nat) (c : Claims) (now : Int) (h : verify mac secret alg hdr pl sig c now = true) :
    alg = "HS256" := by simp only [verify, Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.2
theorem jwt_short_secret_rejected (mac : List Nat → List Nat → List Nat) (secret : List Nat) (alg : String)
    (hdr pl sig : List Nat) (c : Claims) (now : Int) (hs : secret.length < 32) :
    verify mac secret alg hdr pl sig c now = false := by
  (have : decide (32 <= secret.length) = false := by simp; omega); simp [verify, this]
theorem jwt_empty_secret_rejected (mac : List Nat → List Nat → List Nat) (alg : String)
    (hdr pl sig : List Nat) (c : Claims) (now : Int) : verify mac [] alg hdr pl sig c now = false :=
  jwt_short_secret_rejected mac [] alg hdr pl sig c now (by simp)
theorem jwt_nonpositive_clock_rejected (mac : List Nat → List Nat → List Nat) (secret : List Nat) (alg : String)
    (hdr pl sig : List Nat) (c : Claims) (now : Int) (hn : now ≤ 0) :
    verify mac secret alg hdr pl sig c now = false := by
  (have : decide (0 < now) = false := by simp; omega); simp [verify, this]
theorem jwt_expired_rejected (mac : List Nat → List Nat → List Nat) (secret : List Nat) (alg : String)
    (hdr pl sig : List Nat) (c : Claims) (now e : Int) (he : c.exp = some e) (hle : e ≤ now) :
    verify mac secret alg hdr pl sig c now = false := by
  (have : decide (now < e) = false := by simp; omega); simp [verify, he, this]
theorem jwt_missing_exp_rejected (mac : List Nat → List Nat → List Nat) (secret : List Nat) (alg : String)
    (hdr pl sig : List Nat) (c : Claims) (now : Int) (he : c.exp = none) :
    verify mac secret alg hdr pl sig c now = false := by simp [verify, he]
theorem jwt_nbf_future_rejected (mac : List Nat → List Nat → List Nat) (secret : List Nat) (alg : String)
    (hdr pl sig : List Nat) (c : Claims) (now n : Int) (hn : c.nbf = some n) (hlt : now < n) :
    verify mac secret alg hdr pl sig c now = false := by
  (have : decide (n <= now) = false := by simp; omega); simp [verify, hn, this]
/-- Under an injective MAC, a signature minted for one signing input never verifies a token whose signing input
    differs (tampered header, payload, or a moved segment boundary). -/
theorem jwt_tamper_rejected (mac : List Nat → List Nat → List Nat)
    (hinj : ∀ k m1 m2, mac k m1 = mac k m2 → m1 = m2) (secret : List Nat) (alg : String)
    (hdr pl hdr' pl' : List Nat) (c : Claims) (now : Int)
    (hdiff : hdr' ++ 46 :: pl' ≠ hdr ++ 46 :: pl) :
    verify mac secret alg hdr' pl' (mac secret (hdr ++ 46 :: pl)) c now = false := by
  have hne : (mac secret (hdr ++ 46 :: pl) == mac secret (hdr' ++ 46 :: pl')) = false := by
    rw [beq_eq_false_iff_ne]; intro h; exact hdiff (hinj secret _ _ h).symm
  simp [verify, hne]
/-! ### RFC 7636 PKCE and constant-time equality -/
/-- RFC 7636 unreserved verifier byte `[A-Za-z0-9-._~]`. -/
def pkceChar (b : Nat) : Bool :=
  (65 ≤ b && b ≤ 90) || (97 ≤ b && b ≤ 122) || (48 ≤ b && b ≤ 57) || b == 45 || b == 46 || b == 95 || b == 126
/-- `pkce-verifier-valid-p`: 43..128 bytes, all unreserved. -/
def pkceValid (v : List Nat) : Bool := decide (43 ≤ v.length) && decide (v.length ≤ 128) && v.all pkceChar
theorem pkce_valid_sound (v : List Nat) (h : pkceValid v = true) :
    43 ≤ v.length ∧ v.length ≤ 128 ∧ ∀ b ∈ v, pkceChar b = true := by
  simp only [pkceValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.1.1, h.1.2, h.2⟩
/-- A verifier containing `+`, `/`, `=`, space, `%` or NUL (base64 / percent / control leakage) is always rejected. -/
theorem pkce_rejects_reserved (v : List Nat) (b : Nat) (hb : b ∈ v)
    (hr : b = 43 ∨ b = 47 ∨ b = 61 ∨ b = 32 ∨ b = 37 ∨ b = 0) : pkceValid v = false := by
  have hc : pkceChar b = false := by rcases hr with h | h | h | h | h | h <;> subst h <;> decide
  cases hv : pkceValid v with
  | false => rfl | true => have := (pkce_valid_sound v hv).2.2 b hb; rw [hc] at this; exact absurd this (by decide)
/-- Mismatch count over the whole common length plus a length penalty: every byte pair is visited (no early exit). -/
def ctDiff : List Nat → List Nat → Nat
  | [], [] => 0
  | x :: xs, y :: ys => (if x = y then 0 else 1) + ctDiff xs ys
  | _, _ => 1
/-- `auth-ct-eq` / `crypto/ct-eq`: equal iff no mismatch was accumulated. -/
def ctEq (a b : List Nat) : Bool := ctDiff a b == 0
private theorem ctDiff_zero_iff (a b : List Nat) : ctDiff a b = 0 ↔ a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp [ctDiff]
  | cons x xs ih =>
    cases b with
    | nil => simp [ctDiff]
    | cons y ys => simp only [ctDiff, List.cons.injEq]; by_cases hxy : x = y; (. simp [hxy, ih]); (. simp [hxy])
private theorem ctDiff_symm (a b : List Nat) : ctDiff a b = ctDiff b a := by
  induction a generalizing b with
  | nil => cases b <;> simp [ctDiff]
  | cons x xs ih =>
    cases b with
    | nil => simp [ctDiff]
    | cons y ys =>
      simp only [ctDiff, ih ys]; by_cases hxy : x = y; (. simp [hxy])
      · have : ¬ y = x := fun h => hxy h.symm
        simp [hxy, this]
theorem ct_eq_refl (a : List Nat) : ctEq a a = true := by simp [ctEq, (ctDiff_zero_iff a a).2 rfl]
theorem ct_eq_symm (a b : List Nat) : ctEq a b = ctEq b a := by simp [ctEq, ctDiff_symm a b]
theorem ct_eq_sound (a b : List Nat) (h : ctEq a b = true) : a = b := by
  simp only [ctEq, beq_iff_eq] at h; exact (ctDiff_zero_iff a b).1 h
/-! ### Multipart framing -/
/-- Framing tokens after boundary recognition: body/preamble bytes, a part delimiter, or the close delimiter. -/
inductive Tok where
  | bytes (n : Nat)
  | delim
  | close
deriving DecidableEq
inductive Phase where
  | pre
  | part
  | done
deriving DecidableEq
structure MState where
  phase : Phase
  total : Nat
  parts : Nat
def tokSize : Tok → Nat
  | .bytes n => n
  | .delim => 1
  | .close => 1
/-- One `multipart-stream-feed` transition: 413 (`none`) past `maxTotal` or `maxParts`, epilogue ignored once done. -/
def step (maxTotal maxParts : Nat) (m : MState) (t : Tok) : Option MState :=
  if maxTotal < m.total + tokSize t then none
  else
    match m.phase, t with
    | .done, _ => some { m with total := m.total + tokSize t }
    | _, .close => some { m with phase := .done, total := m.total + tokSize t }
    | _, .delim =>
      if maxParts ≤ m.parts then none
      else some { phase := .part, total := m.total + tokSize t, parts := m.parts + 1 }
    | p, .bytes _ => some { m with phase := p, total := m.total + tokSize t }
def run (maxTotal maxParts : Nat) : MState → List Tok → Option MState
  | m, [] => some m
  | m, t :: ts =>
    match step maxTotal maxParts m t with
    | none => none
    | some m' => run maxTotal maxParts m' ts
/-- `multipart-stream-finish`: succeeds only in the done state. -/
def finish (m : MState) : Bool := m.phase == .done
theorem multipart_no_close_fails_closed (maxTotal maxParts : Nat) (ts : List Tok) (m m' : MState)
    (hm : m.phase ≠ .done) (hc : Tok.close ∉ ts) (hr : run maxTotal maxParts m ts = some m') :
    finish m' = false := by
  induction ts generalizing m with
  | nil => simp [run] at hr; subst hr; simp [finish, hm]
  | cons t ts ih =>
    have htc : t ≠ .close := fun h => hc (h ▸ List.mem_cons_self ..)
    have hcs : Tok.close ∉ ts := fun h => hc (List.mem_cons_of_mem _ h)
    simp only [run] at hr; cases hs : step maxTotal maxParts m t with
    | none => rw [hs] at hr; cases hr
    | some m1 =>
      rw [hs] at hr; apply ih m1 _ hcs hr; unfold step at hs; split at hs; (. cases hs)
      · cases hp : m.phase with
        | done => exact absurd hp hm
        | pre =>
          cases t with
          | close => exact absurd rfl htc | delim => simp only [hp] at hs; split at hs; (. cases hs); (. cases hs; simp)
          | bytes n => simp only [hp] at hs; cases hs; simp
        | part =>
          cases t with
          | close => exact absurd rfl htc | delim => simp only [hp] at hs; split at hs; (. cases hs); (. cases hs; simp)
          | bytes n => simp only [hp] at hs; cases hs; simp
theorem multipart_total_bounded (maxTotal maxParts : Nat) (ts : List Tok) (m m' : MState)
    (hm : m.total ≤ maxTotal) (hr : run maxTotal maxParts m ts = some m') : m'.total ≤ maxTotal := by
  induction ts generalizing m with
  | nil => simp [run] at hr; subst hr; exact hm
  | cons t ts ih =>
    simp only [run] at hr; cases hs : step maxTotal maxParts m t with
    | none => rw [hs] at hr; cases hr
    | some m1 =>
      rw [hs] at hr; apply ih m1 _ hr; unfold step at hs; split at hs; (. cases hs)
      · rename_i hle
        split at hs; (. cases hs; simp; omega); (. cases hs; simp; omega)
        (. split at hs; (. cases hs); (. cases hs; simp; omega)); (. cases hs; simp; omega)
theorem multipart_parts_bounded (maxTotal maxParts : Nat) (ts : List Tok) (m m' : MState)
    (hm : m.parts ≤ maxParts) (hr : run maxTotal maxParts m ts = some m') : m'.parts ≤ maxParts := by
  induction ts generalizing m with
  | nil => simp [run] at hr; subst hr; exact hm
  | cons t ts ih =>
    simp only [run] at hr; cases hs : step maxTotal maxParts m t with
    | none => rw [hs] at hr; cases hr
    | some m1 =>
      rw [hs] at hr; apply ih m1 _ hr; unfold step at hs; split at hs; (. cases hs)
      · split at hs
        (. cases hs; exact hm); (. cases hs; exact hm)
        (. split at hs; (. cases hs); (. rename_i hlt; cases hs; simp; omega)); (. cases hs; exact hm)
/-! ### Filename sanitization -/
/-- Bytes the sanitizer strips: C0 controls, DEL, `"`, `*`, `:`, `;`, `<`, `>`, `?`, `|`. -/
def stripped (b : Nat) : Bool :=
  b < 32 || b == 127 || b == 34 || b == 42 || b == 58 || b == 59 || b == 60 || b == 62 || b == 63 || b == 124
/-- `sanitize-fn-loop`: a stripped byte keeps the previous-dot state (the Wave-4 fix), a dot after a dot is dropped. -/
def collapse : List Nat → Bool → List Nat
  | [], _ => []
  | b :: r, pd =>
    if stripped b then collapse r pd
    else if b = 46 then (if pd then collapse r true else 46 :: collapse r true)
    else b :: collapse r false
/-- Bytes after the last `/` or `\` (`last-sep-next`). -/
def lastSeg (s : List Nat) : List Nat := s.foldl (fun acc b => if b = 47 ∨ b = 92 then [] else acc ++ [b]) []
/-- Leading `.`, space and `-` stripped (`strip-leading-dots`). -/
def leadByte (b : Nat) : Bool := b == 46 || b == 32 || b == 45
/-- `upload-sanitize-filename` core: last segment, collapse, leading strip, then truncation to `k` bytes. -/
def sanitize (s : List Nat) (k : Nat) : List Nat := ((collapse (lastSeg s) false).dropWhile leadByte).take k
/-- No two adjacent dots. -/
def noDD : List Nat → Bool
  | a :: b :: r => !(a == 46 && b == 46) && noDD (b :: r)
  | _ => true
private theorem lastSeg_no_sep (s : List Nat) : ∀ b ∈ lastSeg s, b ≠ 47 ∧ b ≠ 92 := by
  have key : ∀ (acc : List Nat), (∀ b ∈ acc, b ≠ 47 ∧ b ≠ 92) →
      ∀ b ∈ s.foldl (fun acc b => if b = 47 ∨ b = 92 then [] else acc ++ [b]) acc, b ≠ 47 ∧ b ≠ 92 := by
    induction s with
    | nil => intro acc h; simpa using h
    | cons x xs ih =>
      intro acc h
      simp only [List.foldl_cons]
      apply ih
      split
      · simp
      · rename_i hx
        intro b hb
        rcases List.mem_append.1 hb with hb | hb
        · exact h b hb
        · simp at hb; subst hb; omega
  exact key [] (by simp)
private theorem collapse_mem (s : List Nat) (pd : Bool) : ∀ b ∈ collapse s pd, b ∈ s ∧ stripped b = false := by
  induction s generalizing pd with
  | nil => simp [collapse]
  | cons x xs ih =>
    intro b hb; simp only [collapse] at hb; split at hb
    · exact ⟨List.mem_cons_of_mem _ (ih pd b hb).1, (ih pd b hb).2⟩
    · rename_i hs
      split at hb
      · split at hb
        · exact ⟨List.mem_cons_of_mem _ (ih true b hb).1, (ih true b hb).2⟩
        · rcases List.mem_cons.1 hb with h | h
          · rename_i hx _; subst h; subst hx; exact ⟨List.mem_cons_self .., by simpa using hs⟩
          · exact ⟨List.mem_cons_of_mem _ (ih true b h).1, (ih true b h).2⟩
      · rcases List.mem_cons.1 hb with h | h
        · subst h; exact ⟨List.mem_cons_self .., by simpa using hs⟩
        · exact ⟨List.mem_cons_of_mem _ (ih false b h).1, (ih false b h).2⟩
private theorem collapse_noDD (s : List Nat) (pd : Bool) :
    (pd = true → (collapse s pd).head? ≠ some 46) ∧ noDD (collapse s pd) = true := by
  induction s generalizing pd with
  | nil => simp [collapse, noDD]
  | cons x xs ih =>
    simp only [collapse]; split; (. exact ih pd)
    · split
      · rename_i hx
        cases pd with
        | true => exact ⟨fun _ => (ih true).1 rfl, (ih true).2⟩
        | false =>
          simp only [Bool.false_eq_true, ite_false]; (refine (.intro (by simp) ?_)); have h1 := (ih true).1 rfl
          have h2 := (ih true).2; cases hc : collapse xs true with
          | nil => simp [noDD]
          | cons y ys =>
            rw [hc] at h1 h2
            have hy : y ≠ 46 := by intro h; apply h1; simp [h]
            simp [noDD, h2, hy]
      · rename_i hx
        (refine (.intro (by simp [hx]) ?_)); have h2 := (ih false).2; cases hc : collapse xs false with
        | nil => simp [noDD] | cons y ys => rw [hc] at h2; simp [noDD, h2, hx]
private theorem noDD_tail (a : Nat) (l : List Nat) (h : noDD (a :: l) = true) : noDD l = true := by
  cases l with
  | nil => rfl | cons b r => simp only [noDD, Bool.and_eq_true] at h; exact h.2
private theorem noDD_dropWhile (p : Nat → Bool) (l : List Nat) (h : noDD l = true) :
    noDD (l.dropWhile p) = true := by
  induction l with
  | nil => simp [noDD]
  | cons a r ih => simp only [List.dropWhile_cons]; split; (. exact ih (noDD_tail a r h)); (. exact h)
private theorem noDD_take (k : Nat) (l : List Nat) (h : noDD l = true) : noDD (l.take k) = true := by
  induction l generalizing k with
  | nil => simp [noDD]
  | cons a r ih =>
    cases k with
    | zero => simp [noDD]
    | succ k =>
      simp only [List.take_succ_cons]; have hr := ih k (noDD_tail a r h); cases r with
      | nil => cases k <;> simp [noDD]
      | cons b r' =>
        cases k with
        | zero => simp [noDD]
        | succ k =>
          simp only [List.take_succ_cons] at hr |-; simp only [noDD, Bool.and_eq_true] at h |-; exact (.intro h.1 hr)
private theorem mem_dropWhile (p : Nat → Bool) (l : List Nat) (b : Nat) (h : b ∈ l.dropWhile p) : b ∈ l := by
  induction l with
  | nil => simp at h
  | cons a r ih =>
    simp only [List.dropWhile_cons] at h; split at h; (. exact List.mem_cons_of_mem _ (ih h)); (. exact h)
theorem sanitize_no_separator_or_control (s : List Nat) (k : Nat) :
    ∀ b ∈ sanitize s k, b ≠ 47 ∧ b ≠ 92 ∧ 32 ≤ b ∧ b ≠ 127 := by
  intro b hb; have h1 := mem_dropWhile _ _ b (List.mem_of_mem_take hb); have h2 := collapse_mem _ false b h1
  have h3 := lastSeg_no_sep s b h2.1; have h4 := h2.2
  simp only [stripped, Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne] at h4
  exact ⟨h3.1, h3.2, by omega, h4.1.1.1.1.1.1.1.1.2⟩
theorem sanitize_no_dotdot (s : List Nat) (k : Nat) : noDD (sanitize s k) = true :=
  noDD_take k _ (noDD_dropWhile _ _ (collapse_noDD (lastSeg s) false).2)
theorem sanitize_bounded (s : List Nat) (k : Nat) : (sanitize s k).length ≤ k := by
  simp [sanitize]; omega
/-! ### Encoding-aware ETags, q=0 exclusion, Trace Context and fixnum ranges -/
/-- `variant-etag`: a quoted tag `"x"` becomes `"x-enc"`, any other tag `t` becomes `t-enc`. -/
def variantEtag (base : List Nat) : Option (List Nat) → List Nat
  | none => base
  | some e => if base.getLast? = some 34 then base.dropLast ++ 45 :: e ++ [34] else base ++ 45 :: e
private theorem variantEtag_length (base e : List Nat) :
    (variantEtag base (some e)).length = base.length + e.length + 1 := by
  simp only [variantEtag]; split
  · rename_i h
    have hne : base ≠ [] := by intro hb; subst hb; simp at h
    have hpos : 0 < base.length := List.length_pos_iff.2 hne; simp [List.length_dropLast]; omega
  · simp; omega
theorem etag_variant_ne_identity (base e : List Nat) : variantEtag base (some e) ≠ variantEtag base none := by
  intro h; have := congrArg List.length h; rw [variantEtag_length] at this; simp [variantEtag] at this; omega
theorem etag_br_ne_gzip (base : List Nat) :
    variantEtag base (some [98, 114]) ≠ variantEtag base (some [103, 122, 105, 112]) := by
  intro h; have := congrArg List.length h; rw [variantEtag_length, variantEtag_length] at this; simp at this
/-- A listed coding's parsed weight: malformed (-1) is recorded as q=0 (the Wave-4 fix), absent stays -1. -/
def listedQ (parsed : Int) : Int := if parsed < 0 then 0 else parsed
/-- `static-negotiate-encoding` over milli-qvalues (-1 = coding not listed, falling back to `*`). -/
def negotiate (qbr qgz qstar : Int) (hasBr hasGz : Bool) : Option String :=
  let qb := if 0 ≤ qbr then qbr else qstar
  let qg := if 0 ≤ qgz then qgz else qstar
  let okB := hasBr && decide (0 < qb)
  let okG := hasGz && decide (0 < qg)
  if okB && okG then (if qg ≤ qb then some "br" else some "gzip")
  else if okB then some "br" else if okG then some "gzip" else none
theorem q0_never_selects_br (qgz qstar : Int) (hasBr hasGz : Bool) :
    negotiate 0 qgz qstar hasBr hasGz ≠ some "br" := by
  simp only [negotiate]; split <;> (try split) <;> (try split) <;> simp_all
theorem q0_never_selects_gzip (qbr qstar : Int) (hasBr hasGz : Bool) :
    negotiate qbr 0 qstar hasBr hasGz ≠ some "gzip" := by
  simp only [negotiate]; split <;> (try split) <;> (try split) <;> simp_all
theorem malformed_q_never_selects_br (p qgz qstar : Int) (hasBr hasGz : Bool) (hp : p < 0) :
    negotiate (listedQ p) qgz qstar hasBr hasGz ≠ some "br" := by
  (have : listedQ p = 0 := by simp [listedQ, hp]); rw [this]; exact q0_never_selects_br qgz qstar hasBr hasGz
theorem star_q0_identity (qstar : Int) (hasBr hasGz : Bool) (hs : qstar ≤ 0) :
    negotiate (-1) (-1) qstar hasBr hasGz = none := by
  (have h1 : decide (0 < qstar) = false := by simp; omega); simp [negotiate, h1]
/-- `otel-parse-traceparent` version/length gate: `ff` is invalid, version 00 is exactly 55 bytes, a future version is
    55 bytes or longer with a `-` at byte 55. -/
def tpShapeOk (ver len : Nat) (dash55 : Bool) : Bool :=
  decide (ver < 255) && (if ver = 0 then len == 55 else (len == 55 || (decide (55 < len) && dash55)))
theorem traceparent_ff_rejected (len : Nat) (d : Bool) : tpShapeOk 255 len d = false := by simp [tpShapeOk]
theorem traceparent_v00_exact_length (len : Nat) (d : Bool) (h : tpShapeOk 0 len d = true) : len = 55 := by
  simpa [tpShapeOk] using h
theorem traceparent_min_length (ver len : Nat) (d : Bool) (h : tpShapeOk ver len d = true) : 55 ≤ len := by
  simp only [tpShapeOk, Bool.and_eq_true, decide_eq_true_eq] at h; split at h; (. simp at h; omega)
  . simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at h; rcases h.2 with h | h <;> omega
/-- A trace-id/parent-id nibble string is accepted only if some nibble is non-zero. -/
def idOk (l : List Nat) : Bool := l.all (· < 16) && l.any (· ≠ 0)
theorem all_zero_id_rejected (n : Nat) : idOk (List.replicate n 0) = false := by simp [idOk]
/-- 61-bit fixnum maximum. -/
def fxMax : Int := 1152921504606846975
/-- `elapsed-ms-sat`: 0 on a backwards clock, saturating at `fxMax` instead of wrapping. -/
def elapsedSat (prev now : Int) : Int :=
  if now ≤ prev then 0 else if prev < 0 ∧ prev + fxMax < now then fxMax else now - prev
theorem elapsed_in_fixnum_range (prev now : Int) (hp : -fxMax - 1 ≤ prev ∧ prev ≤ fxMax)
    (hn : -fxMax - 1 ≤ now ∧ now ≤ fxMax) : 0 ≤ elapsedSat prev now ∧ elapsedSat prev now ≤ fxMax := by
  unfold elapsedSat fxMax at *; split; (. omega); (. split <;> omega)
/-- `rate-limiter-check` cost clamp: negative costs are free, a cost above capacity becomes `cap + 1`. -/
def costEff (cost cap : Int) : Int := if cost < 0 then 0 else if cap < cost then cap + 1 else cost
theorem cost_clamp_no_overflow (cost cap : Int) (hc : 1 ≤ cap ∧ cap ≤ 1000000000) :
    0 ≤ costEff cost cap * 1000 ∧ costEff cost cap * 1000 ≤ fxMax := by
  unfold costEff fxMax; split; (. omega); (. split <;> omega)
theorem oversized_cost_always_denied (cost cap tokens : Int) (hcap : cap < cost) (ht : tokens ≤ cap * 1000) :
    tokens < costEff cost cap * 1000 := by unfold costEff; split <;> (try split) <;> omega
end JwtAuthAndMultipartSafety
end AlienWebSafety
-- Axiom audits (every public theorem uses only standard Lean axioms, 0 sorryAx, 0 custom axioms)
#print axioms AlienWebSafety.HtmlEscapeSafety.escapeByte_no_raw
#print axioms AlienWebSafety.HtmlEscapeSafety.escapeText_no_raw
#print axioms AlienWebSafety.HtmlEscapeSafety.escapeJsonScript_no_angle_or_amp
#print axioms AlienWebSafety.HtmlEscapeSafety.hasBadUrlByte_false_forall
#print axioms AlienWebSafety.HtmlEscapeSafety.safeUrl_no_controls_or_backslash
#print axioms AlienWebSafety.HtmlEscapeSafety.safeUrl_not_protocol_relative
#print axioms AlienWebSafety.HtmlEscapeSafety.safeUrl_enforces_prefix_allowlist
#print axioms AlienWebSafety.HtmlEscapeSafety.safeUrl_blocks_javascript_and_tab
#print axioms AlienWebSafety.HtmlEscapeSafety.prefixUserId_never_starts_aw
#print axioms AlienWebSafety.HtmlEscapeSafety.html_escape_witness
#print axioms AlienWebSafety.AlpnTlsSafety.init_inv
#print axioms AlienWebSafety.AlpnTlsSafety.step_inv
#print axioms AlienWebSafety.AlpnTlsSafety.reachable_inv
#print axioms AlienWebSafety.AlpnTlsSafety.tls_nonce_unique
#print axioms AlienWebSafety.AlpnTlsSafety.tls_close_once_and_single_budget
#print axioms AlienWebSafety.AlpnTlsSafety.tls_never_closes_while_half_alive
#print axioms AlienWebSafety.AlpnTlsSafety.tls_crash_close_witness
#print axioms AlienWebSafety.AlnrStreamSafety.init_inv
#print axioms AlienWebSafety.AlnrStreamSafety.step_inv
#print axioms AlienWebSafety.AlnrStreamSafety.reachable_inv
#print axioms AlienWebSafety.AlnrStreamSafety.alnr_stream_ids_odd_unique
#print axioms AlienWebSafety.AlnrStreamSafety.alnr_credit_conservation
#print axioms AlienWebSafety.AlnrStreamSafety.alnr_goaway_freezes_last_sid
#print axioms AlienWebSafety.AlnrStreamSafety.alnr_draining_early_witness
#print axioms AlienWebSafety.WebSessionProto.dualStep_involutive
#print axioms AlienWebSafety.WebSessionProto.dualGraph_involutive
#print axioms AlienWebSafety.WebSessionProto.builtin_protocols_dual_involutive
#print axioms AlienWebSafety.LiveCdcFreshness.init_inv
#print axioms AlienWebSafety.LiveCdcFreshness.step_inv
#print axioms AlienWebSafety.LiveCdcFreshness.reachable_inv
#print axioms AlienWebSafety.LiveCdcFreshness.cdc_monotonic_step
#print axioms AlienWebSafety.LiveCdcFreshness.cdc_resync_reaches_advertised_head
#print axioms AlienWebSafety.ReaderFenceLease.init_inv
#print axioms AlienWebSafety.ReaderFenceLease.step_inv
#print axioms AlienWebSafety.ReaderFenceLease.reachable_inv
#print axioms AlienWebSafety.ReaderFenceLease.lease_no_active_reader_after_pin_release
#print axioms AlienWebSafety.ReaderFenceLease.lease_multi_reader_fence_witness
#print axioms AlienWebSafety.Http1FramingSafety.routeLookup_hit_implies_canonical
#print axioms AlienWebSafety.Http1FramingSafety.routeLookup_noncanonical_is_404
#print axioms AlienWebSafety.Http1FramingSafety.hasBadHdrValByte_false_forall
#print axioms AlienWebSafety.Http1FramingSafety.parseDecLoop_all_digits
#print axioms AlienWebSafety.Http1FramingSafety.parseDec_all_digits
#print axioms AlienWebSafety.Http1FramingSafety.parseDec_valid_hdr_val
#print axioms AlienWebSafety.Http1FramingSafety.chunkedValue_valid_hdr_val
#print axioms AlienWebSafety.Http1FramingSafety.cl_name_is_cl
#print axioms AlienWebSafety.Http1FramingSafety.cl_name_not_te
#print axioms AlienWebSafety.Http1FramingSafety.te_name_is_te
#print axioms AlienWebSafety.Http1FramingSafety.te_name_not_cl
#print axioms AlienWebSafety.Http1FramingSafety.init_inv
#print axioms AlienWebSafety.Http1FramingSafety.step_inv
#print axioms AlienWebSafety.Http1FramingSafety.reachable_inv
#print axioms AlienWebSafety.Http1FramingSafety.accepted_request_has_unique_body_length
#print axioms AlienWebSafety.Http1FramingSafety.accepted_header_val_valid
#print axioms AlienWebSafety.Http1FramingSafety.h1_framing_witness
#print axioms AlienWebSafety.SafeHtmlStreamingSoundness.pushTextLoop_eq_append
#print axioms AlienWebSafety.SafeHtmlStreamingSoundness.pushText_equiv_escapeText
#print axioms AlienWebSafety.SafeHtmlStreamingSoundness.pushText_no_raw_specials
#print axioms AlienWebSafety.SafeHtmlStreamingSoundness.pushText_buf_preserves_no_raw
#print axioms AlienWebSafety.SafeHtmlStreamingSoundness.pushAttrLoop_eq_append
#print axioms AlienWebSafety.SafeHtmlStreamingSoundness.pushAttr_equiv_escapeAttr
#print axioms AlienWebSafety.SafeHtmlStreamingSoundness.escapeAttrByte_no_raw_specials
#print axioms AlienWebSafety.SafeHtmlStreamingSoundness.escapeAttr_no_raw_specials
#print axioms AlienWebSafety.SafeHtmlStreamingSoundness.pushAttr_no_raw_specials
#print axioms AlienWebSafety.SafeHtmlStreamingSoundness.pushAttr_buf_preserves_no_raw
#print axioms AlienWebSafety.SafeHtmlStreamingSoundness.safeUrlStream_safe
#print axioms AlienWebSafety.SafeHtmlStreamingSoundness.streaming_url_attr_safe
#print axioms AlienWebSafety.SafeHtmlStreamingSoundness.streaming_soundness_witness
#print axioms AlienWebSafety.WsRfc6455FramingSafety.encodeLen_canonical
#print axioms AlienWebSafety.WsRfc6455FramingSafety.encodeLen_len
#print axioms AlienWebSafety.WsRfc6455FramingSafety.canonical_unique
#print axioms AlienWebSafety.WsRfc6455FramingSafety.header_len_by_payload
#print axioms AlienWebSafety.WsRfc6455FramingSafety.ext64_msb_clear
#print axioms AlienWebSafety.WsRfc6455FramingSafety.reserved_opcodes_rejected
#print axioms AlienWebSafety.WsRfc6455FramingSafety.accepted_header_wellformed
#print axioms AlienWebSafety.WsRfc6455FramingSafety.accepted_control_bounds
#print axioms AlienWebSafety.WsRfc6455FramingSafety.accepted_mask_policy
#print axioms AlienWebSafety.WsRfc6455FramingSafety.control_preserves_fragment_state
#print axioms AlienWebSafety.WsRfc6455FramingSafety.no_nested_data_start
#print axioms AlienWebSafety.WsRfc6455FramingSafety.orphan_continuation_rejected
#print axioms AlienWebSafety.WsRfc6455FramingSafety.fragment_state_closed
#print axioms AlienWebSafety.WsRfc6455FramingSafety.reserved_close_codes_rejected
#print axioms AlienWebSafety.WsRfc6455FramingSafety.close_payload_never_reserved
#print axioms AlienWebSafety.WsRfc6455FramingSafety.mask_involutive
#print axioms AlienWebSafety.WsRfc6455FramingSafety.mask_length
#print axioms AlienWebSafety.WsRfc6455FramingSafety.origin_gate_sound
#print axioms AlienWebSafety.WsRfc6455FramingSafety.origin_gate_empty_allowlist
#print axioms AlienWebSafety.WsRfc6455FramingSafety.origin_gate_rejects_duplicates
#print axioms AlienWebSafety.StaticBundleCspSafety.safeLoop_no_bad_byte
#print axioms AlienWebSafety.StaticBundleCspSafety.safeLoop_no_dotdot
#print axioms AlienWebSafety.StaticBundleCspSafety.safePath_sound
#print axioms AlienWebSafety.StaticBundleCspSafety.manifest_keys_safe
#print axioms AlienWebSafety.StaticBundleCspSafety.resolve_in_manifest
#print axioms AlienWebSafety.StaticBundleCspSafety.traversal_never_resolves
#print axioms AlienWebSafety.StaticBundleCspSafety.nosniff_on_every_branch
#print axioms AlienWebSafety.StaticBundleCspSafety.sw_files_no_cache
#print axioms AlienWebSafety.StaticBundleCspSafety.profileA_empty_nonce
#print axioms AlienWebSafety.StaticBundleCspSafety.profileA_never_unsafe
#print axioms AlienWebSafety.StaticBundleCspSafety.strict_dynamic_requires_nonce
#print axioms AlienWebSafety.StaticBundleCspSafety.gzip_etag_distinct_from_raw
#print axioms AlienWebSafety.DevReloadProtocolSafety.host_allowed_is_loopback
#print axioms AlienWebSafety.DevReloadProtocolSafety.origin_allowed_is_loopback
#print axioms AlienWebSafety.DevReloadProtocolSafety.bad_port_rejects_everything
#print axioms AlienWebSafety.DevReloadProtocolSafety.upgrade_ok_requires_all
#print axioms AlienWebSafety.DevReloadProtocolSafety.missing_subproto_rejected
#print axioms AlienWebSafety.DevReloadProtocolSafety.hub_inv
#print axioms AlienWebSafety.DevReloadProtocolSafety.publish_rev_monotonic
#print axioms AlienWebSafety.DevReloadProtocolSafety.subscriber_never_misses_revision
#print axioms AlienWebSafety.DevReloadProtocolSafety.client_cap_respected
#print axioms AlienWebSafety.DevReloadProtocolSafety.rx_cap_enforced
#print axioms AlienWebSafety.DevReloadProtocolSafety.client_data_frames_closed
#print axioms AlienWebSafety.DevReloadProtocolSafety.clean_shutdown_close_1000
#print axioms AlienWebSafety.ByteRangeAndRateLimitSafety.range_partial_valid
#print axioms AlienWebSafety.ByteRangeAndRateLimitSafety.range_content_length_bounded
#print axioms AlienWebSafety.ByteRangeAndRateLimitSafety.empty_resource_unsatisfiable
#print axioms AlienWebSafety.ByteRangeAndRateLimitSafety.empty_resource_never_partial
#print axioms AlienWebSafety.ByteRangeAndRateLimitSafety.oversized_suffix_is_whole
#print axioms AlienWebSafety.ByteRangeAndRateLimitSafety.refill_capped
#print axioms AlienWebSafety.ByteRangeAndRateLimitSafety.refill_monotone
#print axioms AlienWebSafety.ByteRangeAndRateLimitSafety.take_allow_exact
#print axioms AlienWebSafety.ByteRangeAndRateLimitSafety.take_deny_conservative
#print axioms AlienWebSafety.ByteRangeAndRateLimitSafety.bucket_inv_preserved
#print axioms AlienWebSafety.JwtAuthAndMultipartSafety.jwt_alg_pinned
#print axioms AlienWebSafety.JwtAuthAndMultipartSafety.jwt_short_secret_rejected
#print axioms AlienWebSafety.JwtAuthAndMultipartSafety.jwt_empty_secret_rejected
#print axioms AlienWebSafety.JwtAuthAndMultipartSafety.jwt_nonpositive_clock_rejected
#print axioms AlienWebSafety.JwtAuthAndMultipartSafety.jwt_expired_rejected
#print axioms AlienWebSafety.JwtAuthAndMultipartSafety.jwt_missing_exp_rejected
#print axioms AlienWebSafety.JwtAuthAndMultipartSafety.jwt_nbf_future_rejected
#print axioms AlienWebSafety.JwtAuthAndMultipartSafety.jwt_tamper_rejected
#print axioms AlienWebSafety.JwtAuthAndMultipartSafety.pkce_valid_sound
#print axioms AlienWebSafety.JwtAuthAndMultipartSafety.pkce_rejects_reserved
#print axioms AlienWebSafety.JwtAuthAndMultipartSafety.ct_eq_refl
#print axioms AlienWebSafety.JwtAuthAndMultipartSafety.ct_eq_symm
#print axioms AlienWebSafety.JwtAuthAndMultipartSafety.ct_eq_sound
#print axioms AlienWebSafety.JwtAuthAndMultipartSafety.multipart_no_close_fails_closed
#print axioms AlienWebSafety.JwtAuthAndMultipartSafety.multipart_total_bounded
#print axioms AlienWebSafety.JwtAuthAndMultipartSafety.multipart_parts_bounded
#print axioms AlienWebSafety.JwtAuthAndMultipartSafety.sanitize_no_separator_or_control
#print axioms AlienWebSafety.JwtAuthAndMultipartSafety.sanitize_no_dotdot
#print axioms AlienWebSafety.JwtAuthAndMultipartSafety.sanitize_bounded
#print axioms AlienWebSafety.JwtAuthAndMultipartSafety.etag_variant_ne_identity
#print axioms AlienWebSafety.JwtAuthAndMultipartSafety.etag_br_ne_gzip
#print axioms AlienWebSafety.JwtAuthAndMultipartSafety.q0_never_selects_br
#print axioms AlienWebSafety.JwtAuthAndMultipartSafety.q0_never_selects_gzip
#print axioms AlienWebSafety.JwtAuthAndMultipartSafety.malformed_q_never_selects_br
#print axioms AlienWebSafety.JwtAuthAndMultipartSafety.star_q0_identity
#print axioms AlienWebSafety.JwtAuthAndMultipartSafety.traceparent_ff_rejected
#print axioms AlienWebSafety.JwtAuthAndMultipartSafety.traceparent_v00_exact_length
#print axioms AlienWebSafety.JwtAuthAndMultipartSafety.traceparent_min_length
#print axioms AlienWebSafety.JwtAuthAndMultipartSafety.all_zero_id_rejected
#print axioms AlienWebSafety.JwtAuthAndMultipartSafety.elapsed_in_fixnum_range
#print axioms AlienWebSafety.JwtAuthAndMultipartSafety.cost_clamp_no_overflow
#print axioms AlienWebSafety.JwtAuthAndMultipartSafety.oversized_cost_always_denied
