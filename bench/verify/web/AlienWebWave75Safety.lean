/- AlienWeb + AlienMVC Wave 7.5 safety models (W75-M1 .. W75-M3).
   Init only (no Mathlib, zero external imports), 0 sorry, 0 admit, 0 custom axioms,
   zero warnings under `lean -DwarningAsError=true`, explicit `#print axioms` for every
   public theorem. Faithfully models the shipped Wave 7.5 cores in:
     - `lib/web/types.aln`, `lib/web/server.aln`, `lib/web/tls_split.aln`,
       `lib/web/h3_server.aln`, `lib/web/conditional.aln` (W75-M1 & W75-M3)
     - `lib/web/http_cond.aln`, `lib/mvc/storage_core.aln`, `lib/mvc/storage.aln` (W75-M2) -/
namespace AlienWebWave75Safety
/-! ## W75-M1. RFC 9110 §8.6 HEAD Framing & Zero-Body-Smuggling across H1/H2/H3 -/
namespace HeadFramingSoundness
/-- Supported HTTP wire transports framing `WebBody` responses. -/
inductive Transport where
  | h1
  | h2
  | h3
  deriving DecidableEq
/-- Response body variants matching `web.types/RespBody` (excluding startup-manifest assets
    which carry their own verified manifest framing). `respHtmlDeferred` carries its true
    rendered byte length so GET/HEAD parity and non-fabrication can be proved directly. -/
inductive WebBody where
  | respEmpty
  | respBytes (byteLen : Nat)
  | respHtmlKnown (byteLen : Nat)
  | respHtmlDeferred (renderedLen : Nat)
  | respHeadLen (n : Int)
  deriving DecidableEq
/-- RFC 9110 bodyless status codes (`web.types/resp-status-bodyless-p`): 1xx, 204, 304. -/
def statusBodyless (st : Nat) : Bool :=
  (100 ≤ st && st < 200) || st == 204 || st == 304
/-- Final response status codes handlers may emit (`web.types/resp-status-final-p`): 200..599. -/
def statusFinal (st : Nat) : Bool :=
  200 ≤ st && st ≤ 599
/-- Convert a GET body into its bodyless HEAD declaration (`web.types/resp-head-body`):
    exact length for empty/bytes/known HTML, `-1` (omit Content-Length) for deferred HTML. -/
def respHeadBody : WebBody → WebBody
  | .respEmpty => .respHeadLen 0
  | .respBytes k => .respHeadLen (Int.ofNat k)
  | .respHtmlKnown k => .respHeadLen (Int.ofNat k)
  | .respHtmlDeferred _ => .respHeadLen (-1)
  | .respHeadLen n => .respHeadLen n
/-- Declared HEAD length of a `RespHeadLen` body, or `-2` for any other variant
    (`web.types/resp-head-len`). -/
def respHeadLenOf : WebBody → Int
  | .respHeadLen n => if n < 0 then -1 else n
  | _ => -2
/-- Serialized wire frame summary across H1, H2, and H3. -/
structure WireFrame where
  status : Nat
  contentLength : Option Nat
  bodyBytes : Nat
  deriving DecidableEq
/-- Result of wire serialization: accepted frame or fail-closed 500 error. -/
inductive FrameResult where
  | ok (frame : WireFrame)
  | err (code : Nat)
  deriving DecidableEq
/-- HTTP/1.1 response serializer (`web.server/web-serialize-h1-response` and `build-h1-head`):
    emits `Content-Length` on non-bodyless final statuses, suppresses body bytes on `HEAD` and 204/304,
    and rejects `RespHeadLen` on non-`HEAD` requests with `err 500`. -/
def serializeH1 (isHead : Bool) (status : Nat) (body : WebBody) : FrameResult :=
  if !statusFinal status then
    .err 500
  else
    let bodyless := statusBodyless status
    match body with
    | .respHeadLen n =>
      if !isHead then
        .err 500
      else
        let cl := if decide (0 ≤ n) && !bodyless then some n.toNat else none
        .ok { status := status, contentLength := cl, bodyBytes := 0 }
    | .respEmpty =>
      let cl := if bodyless then none else some 0
      .ok { status := status, contentLength := cl, bodyBytes := 0 }
    | .respBytes k =>
      let cl := if bodyless then none else some k
      .ok { status := status, contentLength := cl, bodyBytes := if isHead || bodyless then 0 else k }
    | .respHtmlKnown k =>
      let cl := if bodyless then none else some k
      .ok { status := status, contentLength := cl, bodyBytes := if isHead || bodyless then 0 else k }
    | .respHtmlDeferred k =>
      let cl := if bodyless then none else some k
      .ok { status := status, contentLength := cl, bodyBytes := if isHead || bodyless then 0 else k }
/-- HTTP/2 response serializer (`web.tls_split/webresp-to-h2` and `head-len-to-h2`):
    omits `content-length` on non-`RespHeadLen` frames (DATA frames delimit the body), emits exact
    `content-length` for non-negative `RespHeadLen` on non-bodyless `HEAD`, and fails closed on non-`HEAD`. -/
def serializeH2 (isHead : Bool) (status : Nat) (body : WebBody) : FrameResult :=
  if !statusFinal status then
    .err 500
  else
    let bodyless := statusBodyless status
    match body with
    | .respHeadLen n =>
      if !isHead then
        .err 500
      else
        let cl := if decide (0 ≤ n) && !bodyless then some n.toNat else none
        .ok { status := status, contentLength := cl, bodyBytes := 0 }
    | .respEmpty =>
      .ok { status := status, contentLength := none, bodyBytes := 0 }
    | .respBytes k =>
      .ok { status := status, contentLength := none, bodyBytes := if isHead || bodyless then 0 else k }
    | .respHtmlKnown k =>
      .ok { status := status, contentLength := none, bodyBytes := if isHead || bodyless then 0 else k }
    | .respHtmlDeferred k =>
      .ok { status := status, contentLength := none, bodyBytes := if isHead || bodyless then 0 else k }
/-- HTTP/3 response serializer (`web.h3_server/h3-finalize-resp-for` and `finalize-validated`):
    omits `content-length` on non-`HEAD` responses, emits exact GET length on non-bodyless `HEAD`,
    and matches H1/H2 identically on every `RespHeadLen` response. -/
def serializeH3 (isHead : Bool) (status : Nat) (body : WebBody) : FrameResult :=
  if !statusFinal status then
    .err 500
  else
    let bodyless := statusBodyless status
    match body with
    | .respHeadLen n =>
      if !isHead then
        .err 500
      else
        let cl := if decide (0 ≤ n) && !bodyless then some n.toNat else none
        .ok { status := status, contentLength := cl, bodyBytes := 0 }
    | .respEmpty =>
      let cl := if isHead && !bodyless then some 0 else none
      .ok { status := status, contentLength := cl, bodyBytes := 0 }
    | .respBytes k =>
      let cl := if isHead && !bodyless then some k else none
      .ok { status := status, contentLength := cl, bodyBytes := if isHead || bodyless then 0 else k }
    | .respHtmlKnown k =>
      let cl := if isHead && !bodyless then some k else none
      .ok { status := status, contentLength := cl, bodyBytes := if isHead || bodyless then 0 else k }
    | .respHtmlDeferred k =>
      let cl := if isHead && !bodyless then some k else none
      .ok { status := status, contentLength := cl, bodyBytes := if isHead || bodyless then 0 else k }
/-- Transport-dispatched H1/H2/H3 response serializer (`web.server`, `web.tls_split`, `web.h3_server`). -/
def serializeWire (tr : Transport) (isHead : Bool) (status : Nat) (body : WebBody) : FrameResult :=
  match tr with
  | .h1 => serializeH1 isHead status body
  | .h2 => serializeH2 isHead status body
  | .h3 => serializeH3 isHead status body
/-- Wave 7 bodyless-HEAD predicate (`web.conditional/bodyless-head-p`): `RespHeadLen`,
    `RespEmpty`, or empty `RespBytes` on a `HEAD` request. -/
def isBodylessHead (isHead : Bool) (body : WebBody) : Bool :=
  isHead && match body with
    | .respEmpty => true
    | .respHeadLen _ => true
    | .respBytes k => k == 0
    | .respHtmlKnown _ => false
    | .respHtmlDeferred _ => false
/-- Wave 7 synthetic ETag eligibility: bodyless HEAD never synthesizes a validator. -/
def canSynthesizeEtag (isHead : Bool) (body : WebBody) : Bool :=
  !isBodylessHead isHead body
/-- Wave 7 BREACH compression eligibility: bodyless HEAD never compresses. -/
def canCompress (isHead : Bool) (body : WebBody) : Bool :=
  !isBodylessHead isHead body
/-- (a) `RespHeadLen` on any non-HEAD request ALWAYS fails closed (`err 500`) on H1, H2, and H3. -/
theorem respHeadLen_non_head_fails_closed (tr : Transport) (status : Nat) (n : Int) :
    serializeWire tr false status (.respHeadLen n) = .err 500 := by
  cases tr <;> unfold serializeWire serializeH1 serializeH2 serializeH3 <;> cases statusFinal status <;> rfl
/-- (b) Any accepted `HEAD` response ALWAYS emits `bodyBytes = 0` across every transport. -/
theorem head_always_zero_body_bytes (tr : Transport) (status : Nat) (body : WebBody) (f : WireFrame)
    (hok : serializeWire tr true status body = .ok f) :
    f.bodyBytes = 0 := by
  cases tr <;> unfold serializeWire serializeH1 serializeH2 serializeH3 at hok
  · cases hfin : statusFinal status with
    | false => rw [hfin] at hok; cases hok | true => rw [hfin] at hok; cases body <;> simp at hok <;> cases hok <;> rfl
  · cases hfin : statusFinal status with
    | false => rw [hfin] at hok; cases hok | true => rw [hfin] at hok; cases body <;> simp at hok <;> cases hok <;> rfl
  · cases hfin : statusFinal status with
    | false => rw [hfin] at hok; cases hok | true => rw [hfin] at hok; cases body <;> simp at hok <;> cases hok <;> rfl
/-- Explicit H1/H2/H3 conjunction for zero body smuggling on `HEAD`. -/
theorem head_zero_body_across_h1_h2_h3 (status : Nat) (body : WebBody)
    (f1 f2 f3 : WireFrame)
    (h1 : serializeWire .h1 true status body = .ok f1)
    (h2 : serializeWire .h2 true status body = .ok f2)
    (h3 : serializeWire .h3 true status body = .ok f3) :
    f1.bodyBytes = 0 ∧ f2.bodyBytes = 0 ∧ f3.bodyBytes = 0 :=
  ⟨head_always_zero_body_bytes .h1 status body f1 h1,
   head_always_zero_body_bytes .h2 status body f2 h2,
   head_always_zero_body_bytes .h3 status body f3 h3⟩
/-- (c1) `RespHeadLen n` with `n >= 0` on any final non-204/304 status emits exact `Content-Length = some n.toNat`
    and `bodyBytes = 0`. -/
theorem respHeadLen_nonneg_emits_exact_cl (tr : Transport) (status : Nat) (n : Int)
    (hfin : statusFinal status = true) (hnb : statusBodyless status = false) (hn : 0 ≤ n) :
    serializeWire tr true status (.respHeadLen n) =
      .ok { status := status, contentLength := some n.toNat, bodyBytes := 0 } := by
  cases tr <;> unfold serializeWire serializeH1 serializeH2 serializeH3 <;> simp [hfin, hnb, hn]
/-- (c2) `RespHeadLen n` with `n < 0` on any final status emits `Content-Length = none`
    (never fabricates `some 0` for an unknown deferred representation). -/
theorem respHeadLen_neg_omits_cl (tr : Transport) (status : Nat) (n : Int)
    (hfin : statusFinal status = true) (hn : n < 0) :
    serializeWire tr true status (.respHeadLen n) =
      .ok { status := status, contentLength := none, bodyBytes := 0 } := by
  have hnot : ¬ (0 ≤ n) := by omega
  cases tr <;> unfold serializeWire serializeH1 serializeH2 serializeH3 <;> simp [hfin, hnot]
/-- (c3) `RespHeadLen n` on `204 No Content` ALWAYS omits `Content-Length`. -/
theorem respHeadLen_204_omits_cl (tr : Transport) (n : Int) :
    serializeWire tr true 204 (.respHeadLen n) =
      .ok { status := 204, contentLength := none, bodyBytes := 0 } := by
  cases tr <;> unfold serializeWire serializeH1 serializeH2 serializeH3 statusFinal statusBodyless <;> simp
/-- (c4) `RespHeadLen n` on `304 Not Modified` ALWAYS omits `Content-Length`. -/
theorem respHeadLen_304_omits_cl (tr : Transport) (n : Int) :
    serializeWire tr true 304 (.respHeadLen n) =
      .ok { status := 304, contentLength := none, bodyBytes := 0 } := by
  cases tr <;> unfold serializeWire serializeH1 serializeH2 serializeH3 statusFinal statusBodyless <;> simp
/-- Any non-final status (1xx or >= 600) fails closed (`err 500`). -/
theorem nonfinal_status_fails_closed (tr : Transport) (isHead : Bool) (status : Nat) (body : WebBody)
    (hbad : statusFinal status = false) :
    serializeWire tr isHead status body = .err 500 := by
  cases tr <;> unfold serializeWire serializeH1 serializeH2 serializeH3 <;> simp [hbad]
/-- Converting a `RespBytes k` GET response with `respHeadBody` preserves exact GET `Content-Length = some k`
    with `bodyBytes = 0` on any final non-bodyless status. -/
theorem respHeadBody_bytes_cl_parity (tr : Transport) (status k : Nat)
    (hfin : statusFinal status = true) (hnb : statusBodyless status = false) :
    serializeWire tr true status (respHeadBody (.respBytes k)) =
      .ok { status := status, contentLength := some k, bodyBytes := 0 } := by
  cases tr <;> unfold respHeadBody serializeWire serializeH1 serializeH2 serializeH3 <;> simp [hfin, hnb]
/-- Converting a deferred HTML page via `respHeadBody` yields `RespHeadLen (-1)` and omits `Content-Length`,
    never fabricating `some 0` for a non-empty GET page. -/
theorem respHeadBody_deferred_never_fabricates_zero (tr : Transport) (status k : Nat)
    (hfin : statusFinal status = true) :
    serializeWire tr true status (respHeadBody (.respHtmlDeferred k)) =
      .ok { status := status, contentLength := none, bodyBytes := 0 } := by
  unfold respHeadBody; exact respHeadLen_neg_omits_cl tr status (-1) hfin (by omega)
/-- `respHeadLenOf` normalizes any negative declaration to `-1` and distinguishes non-HEAD bodies with `-2`. -/
theorem respHeadLenOf_normalizes_neg (n : Int) (hn : n < 0) :
    respHeadLenOf (.respHeadLen n) = -1 := by unfold respHeadLenOf; simp [hn]
/-- (d1) `RespHeadLen` on `HEAD` is classified as bodyless under Wave 7 conditional rules. -/
theorem respHeadLen_is_bodyless_head (n : Int) :
    isBodylessHead true (.respHeadLen n) = true := rfl
/-- (d2) `RespHeadLen` on `HEAD` NEVER triggers synthetic ETag generation. -/
theorem respHeadLen_no_synthetic_etag (n : Int) :
    canSynthesizeEtag true (.respHeadLen n) = false := rfl
/-- (d3) `RespHeadLen` on `HEAD` NEVER triggers BREACH-sensitive compression. -/
theorem respHeadLen_no_compression (n : Int) :
    canCompress true (.respHeadLen n) = false := rfl
/-- H1, H2, and H3 agree identically on every `RespHeadLen` framing decision despite distinct non-`RespHeadLen` rules. -/
theorem transport_parity_head_len (isHead : Bool) (status : Nat) (n : Int) :
    serializeWire .h1 isHead status (.respHeadLen n) = serializeWire .h2 isHead status (.respHeadLen n) ∧
    serializeWire .h2 isHead status (.respHeadLen n) = serializeWire .h3 isHead status (.respHeadLen n) := by
  constructor; (. unfold serializeWire serializeH1 serializeH2; cases statusFinal status <;> cases isHead <;> rfl)
  . unfold serializeWire serializeH2 serializeH3; cases statusFinal status <;> cases isHead <;> rfl
/-- Concrete kernel-checked witness covering H1/H2/H3 HEAD framing, transport-specific GET Content-Length rules,
    omission, 204/304, and GET rejection. -/
theorem head_framing_witness :
    serializeWire .h1 false 200 (.respHeadLen 1234) = .err 500 ∧
    serializeWire .h2 false 200 (.respHeadLen 1234) = .err 500 ∧
    serializeWire .h3 false 200 (.respHeadLen 1234) = .err 500 ∧
    serializeWire .h1 true 200 (.respHeadLen 1234) = .ok { status := 200, contentLength := some 1234, bodyBytes := 0 } ∧
    serializeWire .h2 true 200 (.respHeadLen (-1)) = .ok { status := 200, contentLength := none, bodyBytes := 0 } ∧
    serializeWire .h3 true 204 (.respHeadLen 99) = .ok { status := 204, contentLength := none, bodyBytes := 0 } ∧
    serializeWire .h3 true 304 (.respHeadLen 99) = .ok { status := 304, contentLength := none, bodyBytes := 0 } ∧
    serializeWire .h1 false 200 (.respBytes 10) = .ok { status := 200, contentLength := some 10, bodyBytes := 10 } ∧
    serializeWire .h2 false 200 (.respBytes 10) = .ok { status := 200, contentLength := none, bodyBytes := 10 } ∧
    serializeWire .h3 false 200 (.respBytes 10) = .ok { status := 200, contentLength := none, bodyBytes := 10 } ∧
    serializeWire .h2 true 200 (.respBytes 10) = .ok { status := 200, contentLength := none, bodyBytes := 0 } ∧
    serializeWire .h3 true 200 (.respBytes 10) = .ok { status := 200, contentLength := some 10, bodyBytes := 0 } := by
  decide +kernel
end HeadFramingSoundness
/-! ## W75-M2. RFC 9110 §14 Single Byte-Range, If-Range Strong-ETag & Bounded S3/LocalFs Slicing -/
namespace ByteRangeSoundness
/-- Parsed single byte-range-spec (`web.http_cond/RangeSpec`). -/
inductive RangeSpec where
  | bounds (first last : Nat)
  | fromStart (first : Nat)
  | suffix (n : Nat)
  deriving DecidableEq
/-- Syntactic validity enforced by `web.http_cond/range-spec-parse` (`first <= last`). -/
def rangeSpecValid : RangeSpec → Bool
  | .bounds a b => decide (a ≤ b)
  | .fromStart _ => true
  | .suffix _ => true
/-- Outcome of resolving one spec against `total` bytes (`web.http_cond/RangeOutcome`). -/
inductive RangeOutcome where
  | rangeSlice (start finish : Nat)
  | rangeUnsat
  | rangeIgnore
  deriving DecidableEq
/-- Select the single `Range` header line (`web.http_cond/range-field`):
    0 or >= 2 header lines yield `none` (RFC 9110 §5.3 multi-range ignored). -/
def rangeField {α : Type} : List α → Option α
  | [x] => some x
  | _ => none
/-- Parsed `If-Range` header classification (`web.http_cond/if-range-permits-p`). -/
inductive IfRangeHdr where
  | absent
  | weakTag (opaqueTag : List Char)
  | strongTag (opaqueTag : List Char)
  | malformed
  | repeated
  deriving DecidableEq
/-- True iff `If-Range` permits a partial response against the blob's strong ETag. -/
def ifRangePermits (hdr : IfRangeHdr) (currentStrong : List Char) : Bool :=
  match hdr with
  | .absent => true
  | .strongTag tag => tag == currentStrong
  | .weakTag _ => false
  | .malformed => false
  | .repeated => false
/-- Download plan (`mvc.storage_core/DownloadPlan`). -/
inductive DownloadPlan where
  | planHead
  | planFull
  | planRange (spec : RangeSpec)
  deriving DecidableEq
/-- Plan a GET/HEAD download (`mvc.storage_core/storage-download-plan`). -/
def downloadPlan (isHead : Bool) (rangeLines : List RangeSpec) (ifRange : IfRangeHdr)
    (currentStrong : List Char) : DownloadPlan :=
  if isHead then
    .planHead
  else
    match rangeField rangeLines with
    | none => .planFull
    | some spec =>
      if ifRangePermits ifRange currentStrong && rangeSpecValid spec then
        .planRange spec
      else
        .planFull
/-- Resolve a `RangeSpec` against `total` bytes (`web.http_cond/range-resolve`), matching the live
    implementation with no hidden model-only guard (syntactic `first <= last` is enforced by `range-spec-parse`
    and stated explicitly as `rangeSpecValid`). -/
def rangeResolve (spec : RangeSpec) (total : Nat) : RangeOutcome :=
  match spec with
  | .suffix k =>
    if k == 0 then
      .rangeUnsat
    else if total == 0 then
      .rangeIgnore
    else
      .rangeSlice (if k ≥ total then 0 else total - k) (total - 1)
  | .fromStart st =>
    if total == 0 || st ≥ total then
      .rangeUnsat
    else
      .rangeSlice st (total - 1)
  | .bounds st en =>
    if total == 0 || st ≥ total then
      .rangeUnsat
    else
      .rangeSlice st (if en ≥ total then total - 1 else en)
/-- Bounded pread window (`mvc.storage_core/storage-range-clamp`). -/
inductive ClampResult where
  | window (start finish : Nat)
  | emptyCap
  deriving DecidableEq
/-- Clamp `[start, finish]` to at most `cap` bytes; `cap = 0` fails closed (`emptyCap`). -/
def clampSlice (start finish cap : Nat) : ClampResult :=
  if cap == 0 then
    .emptyCap
  else if finish - start + 1 > cap then
    .window start (start + cap - 1)
  else
    .window start finish
/-- Bound a `RangeSpec` to at most `cap` bytes before `total` is known (`mvc.storage_core/storage-range-spec-cap`),
    shared across LocalFs, Memory, and S3 so suffix ranges always select the true RFC 9110 tail. -/
def rangeSpecCap (spec : RangeSpec) (cap : Nat) : Option RangeSpec :=
  if cap == 0 then
    none
  else
    match spec with
    | .bounds a b =>
      if b ≥ a && b - a + 1 > cap then some (.bounds a (a + cap - 1)) else some (.bounds a b)
    | .fromStart a => some (.bounds a (a + cap - 1))
    | .suffix k => some (.suffix (if k > cap then cap else k))
/-- Storage backend kind (`mvc.storage/StorageBackend`). -/
inductive Backend where
  | localFs
  | memory
  | s3
  deriving DecidableEq
/-- Unified ranged-read reply (`mvc.storage/RangeRead` + `plan-reply`). -/
inductive BackendReply where
  | partialSlice (start finish total : Nat)
  | unsat416 (total : Nat)
  | whole200 (total : Nat)
  | failClosed
  deriving DecidableEq
/-- `LocalFsStore` ranged read (`mvc.storage/fd-range`): caps the spec first via `storage-range-spec-cap`,
    resolves against `fstat` `total`, and preads only `[st, en]` (failing closed if `en < st`). -/
def resolveLocalFs (spec : RangeSpec) (total cap : Nat) : BackendReply :=
  match rangeSpecCap spec cap with
  | none => .failClosed
  | some capped =>
    match rangeResolve capped total with
    | .rangeIgnore => .whole200 total
    | .rangeUnsat => .unsat416 total
    | .rangeSlice s e => if e < s then .failClosed else .partialSlice s e total
/-- `MemoryStore` ranged read (`mvc.storage/range-read` MemoryStore arm): caps the spec first via
    `storage-range-spec-cap`, verifies the stored blob digest, and slices `[s, e]` of `total`. -/
def resolveMemory (spec : RangeSpec) (total cap : Nat) : BackendReply :=
  match rangeSpecCap spec cap with
  | none => .failClosed
  | some capped =>
    match rangeResolve capped total with
    | .rangeIgnore => .whole200 total
    | .rangeUnsat => .unsat416 total
    | .rangeSlice s e => if e < s then .failClosed else .partialSlice s e total
/-- Honest S3 origin response to a forwarded `capped` spec against a blob of `total` bytes. -/
inductive S3OriginReply where
  | r206 (start finish total : Nat)
  | r416 (total : Nat)
  | r200 (total : Nat)
  deriving DecidableEq
/-- Model of an honest RFC 9110 S3 origin serving a forwarded `capped` range-spec. -/
def s3HonestOrigin (capped : RangeSpec) (total : Nat) : S3OriginReply :=
  match rangeResolve capped total with
  | .rangeSlice s e => if e < s then .r416 total else .r206 s e total
  | .rangeUnsat => .r416 total
  | .rangeIgnore => if total == 0 then .r416 0 else .r200 total
/-- `S3SigV4Store` ranged read (`mvc.storage/s3-range`, `s3-partial`, `s3-unsat`, `s3-whole`):
    caps the spec before forwarding to S3, then verifies the origin's 206/416/200 against `rangeResolve capped total`. -/
def resolveS3 (spec : RangeSpec) (total cap : Nat) : BackendReply :=
  match rangeSpecCap spec cap with
  | none => .failClosed
  | some capped =>
    match s3HonestOrigin capped total with
    | .r206 a z tot =>
      match rangeResolve capped tot with
      | .rangeSlice s e => if s == a && e == z && s ≤ e then .partialSlice a z tot else .failClosed
      | _ => .failClosed
    | .r416 tot =>
      match rangeResolve capped tot with
      | .rangeUnsat => .unsat416 tot
      | .rangeIgnore => if tot == 0 then .whole200 0 else .failClosed
      | .rangeSlice _ _ => .failClosed
    | .r200 tot =>
      match rangeResolve capped tot with
      | .rangeUnsat => .unsat416 tot
      | _ => .whole200 tot
/-- Backend-dispatched ranged-read semantics across `LocalFs`, `Memory`, and `S3`. -/
def resolveForBackend (b : Backend) (spec : RangeSpec) (total cap : Nat) : BackendReply :=
  match b with
  | .localFs => resolveLocalFs spec total cap
  | .memory => resolveMemory spec total cap
  | .s3 => resolveS3 spec total cap
/-- (a1) Duplicate `Range` header lines (`length >= 2`) ALWAYS yield `rangeField = none`. -/
theorem duplicate_range_field_none {α : Type} (lines : List α) (hdup : lines.length ≥ 2) :
    rangeField lines = none := by
  cases lines with
  | nil => simp at hdup
  | cons x xs =>
    cases xs with
    | nil => simp at hdup | cons y ys => rfl
/-- (a2) Duplicate `Range` header lines (`length >= 2`) ALWAYS yield `planFull` (full 200, never 206/416). -/
theorem duplicate_range_headers_yield_full (lines : List RangeSpec) (ifRange : IfRangeHdr)
    (etag : List Char) (hdup : lines.length ≥ 2) :
    downloadPlan false lines ifRange etag = .planFull := by
  unfold downloadPlan; rw [duplicate_range_field_none lines hdup]; rfl
/-- (b1) A weak `If-Range` ALWAYS disables partial responses (full 200, never 206/416). -/
theorem weak_if_range_disables_partial (lines : List RangeSpec) (tag etag : List Char) :
    downloadPlan false lines (.weakTag tag) etag = .planFull := by
  unfold downloadPlan; cases rangeField lines with
  | none => rfl | some spec => rfl
/-- (b2) A non-matching strong `If-Range` ALWAYS disables partial responses (full 200, never 206/416). -/
theorem nonmatching_if_range_disables_partial (lines : List RangeSpec) (tag etag : List Char)
    (hne : tag ≠ etag) :
    downloadPlan false lines (.strongTag tag) etag = .planFull := by
  have hbeq : (tag == etag) = false := beq_false_of_ne hne; unfold downloadPlan; cases rangeField lines with
  | none => rfl | some spec => simp [ifRangePermits, hbeq]
/-- (b3) Malformed or repeated `If-Range` ALWAYS disables partial responses. -/
theorem malformed_or_repeated_if_range_disables_partial (lines : List RangeSpec) (etag : List Char) :
    downloadPlan false lines .malformed etag = .planFull ∧
    downloadPlan false lines .repeated etag = .planFull := by
  constructor <;> (unfold downloadPlan; cases rangeField lines <;> rfl)
/-- `HEAD` requests NEVER enter byte-range slicing (`planHead`). -/
theorem head_never_ranges (lines : List RangeSpec) (ifRange : IfRangeHdr) (etag : List Char) :
    downloadPlan true lines ifRange etag = .planHead := rfl
/-- (c) Whenever `rangeResolve` yields `rangeSlice s e` for any parsed (`rangeSpecValid`) spec,
    strictly `s <= e < total` and `e - s + 1 <= total`. -/
theorem rangeResolve_slice_bounds (spec : RangeSpec) (total s e : Nat)
    (hvalid : rangeSpecValid spec = true)
    (h : rangeResolve spec total = .rangeSlice s e) :
    s ≤ e ∧ e < total ∧ e - s + 1 ≤ total := by
  cases spec with
  | suffix k =>
    unfold rangeResolve at h; by_cases hk : k = 0; (. simp [hk] at h)
    · by_cases ht : total = 0
      · simp [hk, ht] at h
      · simp [hk, ht] at h
        rcases h with ⟨rfl, rfl⟩
        by_cases hge : total <= k; (. simp [hge]; omega); (. simp [hge]; omega)
  | fromStart st =>
    unfold rangeResolve at h; by_cases ht : total = 0; (. simp [ht] at h)
    · by_cases hge : total ≤ st
      · simp [hge] at h
      · simp [ht, hge] at h
        rcases h with ⟨rfl, rfl⟩
        omega
  | bounds st en =>
    simp only [rangeSpecValid, decide_eq_true_eq] at hvalid; unfold rangeResolve at h; by_cases ht : total = 0
    · simp [ht] at h
    · by_cases hge : total ≤ st
      · simp [hge] at h
      · simp [ht, hge] at h
        rcases h with ⟨rfl, rfl⟩
        by_cases hen : total <= en; (. simp [hen]; omega); (. simp [hen]; omega)
/-- (d1) Whenever `clampSlice s e cap` runs with `s <= e < total` and `cap > 0`, the returned window
    satisfies `0 < len <= cap`, `s <= e' <= e < total`, with zero underflow/overflow. -/
theorem clampSlice_bounded_memory (s e total cap : Nat)
    (hle : s ≤ e) (hlt : e < total) (hcap : cap > 0) :
    ∃ e', clampSlice s e cap = .window s e' ∧
          s ≤ e' ∧ e' ≤ e ∧ e' < total ∧ 0 < e' - s + 1 ∧ e' - s + 1 ≤ cap := by
  have hcap0 : (cap == 0) = false := by
    cases cap with
    | zero => omega | succ _ => rfl
  unfold clampSlice; rw [hcap0]
  simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases hbig : e - s + 1 > cap
  · refine ⟨s + cap - 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    (. simp [hbig]); (. omega); (. omega); (. omega); (. omega); (. omega)
  · refine ⟨e, ?_, hle, Nat.le_refl e, hlt, ?_, ?_⟩
    (. simp [hbig]); (. omega); (. omega)
/-- (d2) Zero cap ALWAYS fails closed in both `clampSlice` and `rangeSpecCap`. -/
theorem zero_cap_fails_closed (s e : Nat) (spec : RangeSpec) :
    clampSlice s e 0 = .emptyCap ∧ rangeSpecCap spec 0 = none := ⟨rfl, rfl⟩
/-- (d3) Any `rangeSpecCap` with `cap > 0` guarantees every resolved slice across LocalFs/Memory/S3 has `len <= cap`. -/
theorem rangeSpecCap_slice_bounded (spec spec' : RangeSpec) (total cap s e : Nat)
    (hcap : cap > 0) (hvalid : rangeSpecValid spec = true)
    (hcapEq : rangeSpecCap spec cap = some spec')
    (hres : rangeResolve spec' total = .rangeSlice s e) :
    s ≤ e ∧ e < total ∧ 0 < e - s + 1 ∧ e - s + 1 ≤ cap := by
  have hcap0 : (cap == 0) = false := by
    cases cap with
    | zero => omega | succ _ => rfl
  unfold rangeSpecCap at hcapEq; rw [hcap0] at hcapEq
  simp only [Bool.false_eq_true, ↓reduceIte] at hcapEq
  cases spec with
  | bounds a b =>
    simp only [rangeSpecValid, decide_eq_true_eq] at hvalid; by_cases hbig : b - a + 1 > cap
    · simp only [hvalid, hbig, Bool.and_self, decide_true, ↓reduceIte, Option.some.injEq] at hcapEq
      subst hcapEq; unfold rangeResolve at hres; by_cases h2 : total = 0; (. simp [h2] at hres)
      · by_cases h3 : total ≤ a
        · simp [h3] at hres
        · simp [h2, h3] at hres
          rcases hres with ⟨rfl, rfl⟩
          by_cases h4 : total <= a + cap - 1; (. simp [h4]; omega); (. simp [h4]; omega)
    · simp only [hvalid, hbig, decide_true, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
        Option.some.injEq] at hcapEq
      subst hcapEq
      unfold rangeResolve at hres
      by_cases h2 : total = 0
      · simp [h2] at hres
      · by_cases h3 : total ≤ a
        · simp [h3] at hres
        · simp [h2, h3] at hres
          rcases hres with ⟨rfl, rfl⟩
          by_cases h4 : total ≤ b
          · simp [h4]; omega
          · simp [h4]; omega
  | fromStart a =>
    simp only [Option.some.injEq] at hcapEq; subst hcapEq; unfold rangeResolve at hres; by_cases h2 : total = 0
    · simp [h2] at hres
    · by_cases h3 : total ≤ a
      · simp [h3] at hres
      · simp [h2, h3] at hres
        rcases hres with ⟨rfl, rfl⟩
        by_cases h4 : total <= a + cap - 1; (. simp [h4]; omega); (. simp [h4]; omega)
  | suffix k =>
    simp only [Option.some.injEq] at hcapEq; subst hcapEq; unfold rangeResolve at hres
    let k' := if k > cap then cap else k
    have hk'le : k' <= cap := by dsimp [k']; by_cases hgt : k > cap; (. simp [hgt]); (. simp [hgt]; omega)
    change (if (k' == 0) = true then RangeOutcome.rangeUnsat
            else if (total == 0) = true then RangeOutcome.rangeIgnore
            else RangeOutcome.rangeSlice (if k' ≥ total then 0 else total - k') (total - 1)) =
           RangeOutcome.rangeSlice s e at hres
    by_cases hk0 : k' = 0; (. simp [hk0] at hres)
    · by_cases ht0 : total = 0
      · simp [hk0, ht0] at hres
      · simp [hk0, ht0] at hres
        rcases hres with ⟨rfl, rfl⟩
        by_cases hge : total <= k'; (. simp [hge]; omega); (. simp [hge]; omega)
/-- (e1) `total = 0` with `suffix k (k > 0)` and `cap > 0` yields `rangeIgnore` and `.whole200 0`
    across LocalFs, Memory, and S3. -/
theorem empty_total_pos_suffix_yields_whole (b : Backend) (k cap : Nat) (hk : k > 0) (hcap : cap > 0) :
    rangeResolve (.suffix k) 0 = .rangeIgnore ∧
    resolveForBackend b (.suffix k) 0 cap = .whole200 0 := by
  have hk0 : (k == 0) = false := by cases k with | zero => omega | succ _ => rfl
  have hcap0 : (cap == 0) = false := by cases cap with | zero => omega | succ _ => rfl
  have hk'pos : (if k > cap then cap else k) > 0 := by by_cases h : k > cap <;> simp [h] <;> omega
  have hk'0 : ((if k > cap then cap else k) == 0) = false := by
    generalize h : (if k > cap then cap else k) = m at hk'pos; cases m with | zero => omega | succ _ => rfl
  constructor; (. unfold rangeResolve; simp [hk0])
  · cases b <;> unfold resolveForBackend resolveLocalFs resolveMemory resolveS3 rangeSpecCap s3HonestOrigin rangeResolve <;>
      simp [hcap0, hk'0]
/-- (e2) `suffix 0` with `cap > 0` ALWAYS yields `rangeUnsat` and `.unsat416 total`
    across LocalFs, Memory, and S3. -/
theorem zero_suffix_yields_unsat (b : Backend) (total cap : Nat) (hcap : cap > 0) :
    rangeResolve (.suffix 0) total = .rangeUnsat ∧
    resolveForBackend b (.suffix 0) total cap = .unsat416 total := by
  (have hcap0 : (cap == 0) = false := by cases cap with | zero => omega | succ _ => rfl); constructor; (. rfl)
  · cases b <;> unfold resolveForBackend resolveLocalFs resolveMemory resolveS3 rangeSpecCap s3HonestOrigin rangeResolve <;>
      simp [hcap0]
/-- (e3) `start >= total` with `cap > 0` yields `rangeUnsat` and `.unsat416 total` for both `fromStart`
    and valid `bounds` across LocalFs, Memory, and S3. -/
theorem start_ge_total_yields_unsat (b : Backend) (st en total cap : Nat)
    (hge : st ≥ total) (hvalid : st ≤ en) (hcap : cap > 0) :
    rangeResolve (.fromStart st) total = .rangeUnsat ∧
    rangeResolve (.bounds st en) total = .rangeUnsat ∧
    resolveForBackend b (.fromStart st) total cap = .unsat416 total ∧
    resolveForBackend b (.bounds st en) total cap = .unsat416 total := by
  have hcap0 : (cap == 0) = false := by cases cap with | zero => omega | succ _ => rfl
  refine (.intro ?_ (.intro ?_ (.intro ?_ ?_))); (. unfold rangeResolve; simp [hge])
  · unfold rangeResolve; simp [hge]
  · cases b <;> unfold resolveForBackend resolveLocalFs resolveMemory resolveS3 rangeSpecCap s3HonestOrigin rangeResolve <;>
      simp [hcap0, hge]
  · by_cases hbig : en - st + 1 > cap
    · cases b <;> unfold resolveForBackend resolveLocalFs resolveMemory resolveS3 rangeSpecCap s3HonestOrigin rangeResolve <;>
        simp [hcap0, hvalid, hbig, hge]
    · cases b <;> unfold resolveForBackend resolveLocalFs resolveMemory resolveS3 rangeSpecCap s3HonestOrigin rangeResolve <;>
        simp [hcap0, hvalid, hbig, hge]
/-- Non-trivial backend parity: `LocalFs`, `Memory`, and `S3` (each modeled via its distinct
    resolution and origin-validation path) return identical range verdicts on every input. -/
theorem backend_range_parity (spec : RangeSpec) (total cap : Nat) :
    resolveForBackend .localFs spec total cap = resolveForBackend .memory spec total cap ∧
    resolveForBackend .memory spec total cap = resolveForBackend .s3 spec total cap := by
  constructor; (. rfl)
  · unfold resolveForBackend resolveMemory resolveS3
    cases hcap : rangeSpecCap spec cap with
    | none => rfl
    | some capped =>
      simp only [s3HonestOrigin]; cases hres : rangeResolve capped total with
      | rangeUnsat => simp [hres]
      | rangeIgnore => by_cases ht0 : total = 0; (. subst ht0; simp [hres]); (. simp [ht0, hres])
      | rangeSlice s e =>
        by_cases hlt : e < s; (. simp [hlt, hres]); (. (have hle : s <= e := by omega); simp [hlt, hle, hres])
/-- Concrete kernel-checked witness exercising duplicate Range, If-Range, clamping, empty-blob parity,
    and the `total=10, cap=4, bytes=-6 -> 6..9/10` true RFC 9110 suffix-tail parity across LocalFs, Memory, and S3. -/
theorem byte_range_witness :
    downloadPlan false [.bounds 0 1, .bounds 2 3] .absent ['a'] = .planFull ∧
    downloadPlan false [.bounds 0 1] (.weakTag ['a']) ['a'] = .planFull ∧
    downloadPlan false [.bounds 0 1] (.strongTag ['a']) ['a'] = .planRange (.bounds 0 1) ∧
    clampSlice 10 1000 64 = .window 10 73 ∧
    resolveForBackend .localFs (.suffix 6) 10 4 = .partialSlice 6 9 10 ∧
    resolveForBackend .memory (.suffix 6) 10 4 = .partialSlice 6 9 10 ∧
    resolveForBackend .s3 (.suffix 6) 10 4 = .partialSlice 6 9 10 ∧
    resolveForBackend .localFs (.suffix 5) 0 64 = .whole200 0 ∧
    resolveForBackend .s3 (.suffix 0) 0 64 = .unsat416 0 := by decide +kernel
end ByteRangeSoundness
/-! ## W75-M3. RFC 8297 103 Early Hints Injection Freedom & Protocol Suppression -/
namespace EarlyHintsSoundness
/-- Raw byte sequence representing a header field value (each `Nat` is an octet 0..255). -/
abbrev Bytes := List Nat
/-- Hard cap on early hints per response (`web.types/EARLY-HINTS-MAX`). -/
def EARLY_HINTS_MAX : Nat := 16
/-- Hard cap on the bytes of one early hint Link value (`web.types/EARLY-HINT-MAX-BYTES`). -/
def EARLY_HINT_MAX_BYTES : Nat := 2048
/-- Visible ASCII or SP (`32..126`), rejecting CR (13), LF (10), NUL (0), HTAB (9), CTL, DEL (127), obs-text. -/
def hintByteOk (b : Nat) : Bool :=
  decide (32 ≤ b) && decide (b ≤ 126)
/-- Structurally recursive check that every octet is in `[32..126]` (`web.types/hint-bytes-ok-p`). -/
def hintBytesOk : Bytes → Bool
  | [] => true
  | b :: bs => hintByteOk b && hintBytesOk bs
/-- True iff `v` starts with `<` (60), has a non-empty URI byte before `>` (62), and contains `>` at index `> 1`
    (matching `web.types/early-hint-value-ok-p`: `(byte v 0) = 60` and `(bytes-find-byte v 1 62) > 1`). -/
def hasNonEmptyUriGt : Bytes → Bool
  | 60 :: c :: rest => c != 62 && rest.contains 62
  | _ => false
/-- Complete RFC 8297 Link value validator (`web.types/early-hint-value-ok-p`). -/
def earlyHintValid (v : Bytes) : Bool :=
  decide (v.length > 2) &&
  decide (v.length ≤ EARLY_HINT_MAX_BYTES) &&
  (v.head? == some 60) &&
  (v.getLast? != some 32) &&
  hasNonEmptyUriGt v &&
  hintBytesOk v
/-- Validated list of at most 16 early-hint Link values (`web.types/early-hints-validate`). -/
def earlyHintsValidList (vs : List Bytes) : Bool :=
  decide (vs.length ≤ EARLY_HINTS_MAX) && vs.all earlyHintValid
/-- Final statuses eligible to be preceded by `103 Early Hints` (`web.types/early-hints-status-p`):
    2xx and 3xx except 304 (never 1xx, 304, 4xx, or 5xx). -/
def earlyHintsStatusEligible (st : Nat) : Bool :=
  decide (200 ≤ st) && decide (st ≤ 399) && (st != 304)
/-- Protocol variants for `103 Early Hints` emission (`web.server`, `web.tls_split`, `web.h3_server`). -/
inductive HintProto where
  | http10
  | http11
  | http2
  | http3
  deriving DecidableEq
/-- `103 Early Hints` frame emission rule across HTTP/1.0, HTTP/1.1, HTTP/2, and HTTP/3. -/
def emit103 (proto : HintProto) (finalStatus : Nat) (hints : List Bytes) : Option (List Bytes) :=
  match proto with
  | .http10 => none
  | .http3 => none
  | .http11 | .http2 =>
    if earlyHintsStatusEligible finalStatus && !hints.isEmpty && earlyHintsValidList hints then
      some hints
    else
      none
private theorem hintBytesOk_mem {v : Bytes} {b : Nat} (hok : hintBytesOk v = true) (hmem : b ∈ v) :
    32 ≤ b ∧ b ≤ 126 := by
  induction v with
  | nil => cases hmem
  | cons x xs ih =>
    simp only [hintBytesOk, hintByteOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases List.mem_cons.mp hmem with rfl | htail; (. exact hok.1); (. exact ih hok.2 htail)
/-- (a1) Every byte of a validated early hint lies strictly in `[32..126]`. -/
theorem valid_hint_bytes_in_range (v : Bytes) (b : Nat)
    (hv : earlyHintValid v = true) (hmem : b ∈ v) :
    32 ≤ b ∧ b ≤ 126 := by
  unfold earlyHintValid at hv; simp only [Bool.and_eq_true] at hv; exact hintBytesOk_mem hv.2 hmem
/-- (a2) No validated early hint contains CR (13), preventing HTTP/1.1 header splitting. -/
theorem valid_hint_no_cr (v : Bytes) (hv : earlyHintValid v = true) :
    13 ∉ v := by
  intro hmem; have h := valid_hint_bytes_in_range v 13 hv hmem; omega
/-- (a3) No validated early hint contains LF (10), preventing HTTP/1.1 header splitting. -/
theorem valid_hint_no_lf (v : Bytes) (hv : earlyHintValid v = true) :
    10 ∉ v := by
  intro hmem; have h := valid_hint_bytes_in_range v 10 hv hmem; omega
/-- (a4) No validated early hint contains NUL (0). -/
theorem valid_hint_no_nul (v : Bytes) (hv : earlyHintValid v = true) :
    0 ∉ v := by
  intro hmem; have h := valid_hint_bytes_in_range v 0 hv hmem; omega
/-- (a5) No validated early hint contains HTAB (9). -/
theorem valid_hint_no_htab (v : Bytes) (hv : earlyHintValid v = true) :
    9 ∉ v := by
  intro hmem; have h := valid_hint_bytes_in_range v 9 hv hmem; omega
/-- (a6) No validated early hint contains any C0 control (`< 32`), DEL (`127`), or obs-text (`>= 128`). -/
theorem valid_hint_no_ctl_or_del (v : Bytes) (b : Nat)
    (hv : earlyHintValid v = true) (hmem : b ∈ v) :
    ¬ (b < 32) ∧ b ≠ 127 ∧ b ≤ 126 := by
  have h := valid_hint_bytes_in_range v b hv hmem; omega
/-- (a7) No validated early hint ends with trailing SP (32), preventing RFC 9113 §8.2.1 H2 drop. -/
theorem valid_hint_no_trailing_sp (v : Bytes) (hv : earlyHintValid v = true) :
    v.getLast? ≠ some 32 := by
  unfold earlyHintValid at hv; simp only [Bool.and_eq_true, bne_iff_ne] at hv; exact hv.1.1.2
/-- (a8) Every validated early hint is bounded (`2 < len <= 2048`) and begins with `<` (60). -/
theorem valid_hint_bounded_and_uri (v : Bytes) (hv : earlyHintValid v = true) :
    2 < v.length ∧ v.length ≤ 2048 ∧ v.head? = some 60 := by
  unfold earlyHintValid EARLY_HINT_MAX_BYTES at hv; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
  exact ⟨hv.1.1.1.1.1, hv.1.1.1.1.2, hv.1.1.1.2⟩
/-- Combined end-to-end guarantee: every emitted `103` hint list is non-empty, bounded (`<= 16`),
    and every Link value is injection-free and trailing-SP-free. -/
theorem emitted_103_injection_free (proto : HintProto) (st : Nat) (hints out : List Bytes)
    (hemit : emit103 proto st hints = some out) :
    out ≠ [] ∧ out.length ≤ 16 ∧
    ∀ v ∈ out, 13 ∉ v ∧ 10 ∉ v ∧ 0 ∉ v ∧ 9 ∉ v ∧ v.getLast? ≠ some 32 ∧
               ∀ b ∈ v, 32 ≤ b ∧ b ≤ 126 := by
  have hcond : (earlyHintsStatusEligible st && !hints.isEmpty && earlyHintsValidList hints) = true ∧ hints = out := by
    cases proto <;> unfold emit103 at hemit; (. cases hemit)
    · by_cases hc : (earlyHintsStatusEligible st && !hints.isEmpty && earlyHintsValidList hints) = true
      (. simp [hc] at hemit; exact (.intro hc hemit)); (. simp [hc] at hemit)
    · by_cases hc : (earlyHintsStatusEligible st && !hints.isEmpty && earlyHintsValidList hints) = true
      (. simp [hc] at hemit; exact (.intro hc hemit)); (. simp [hc] at hemit)
    · cases hemit
  rcases hcond with ⟨hc, rfl⟩
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
             earlyHintsValidList, EARLY_HINTS_MAX, List.all_eq_true] at hc
  refine ⟨hc.1.2, of_decide_eq_true hc.2.1, fun v hv => ?_⟩
  have hv' := hc.2.2 v hv
  exact ⟨valid_hint_no_cr v hv', valid_hint_no_lf v hv', valid_hint_no_nul v hv',
         valid_hint_no_htab v hv', valid_hint_no_trailing_sp v hv',
         fun b hb => valid_hint_bytes_in_range v b hv' hb⟩
/-- (b1) `103 Early Hints` is NEVER emitted on HTTP/1.0. -/
theorem suppress_http10 (st : Nat) (hints : List Bytes) :
    emit103 .http10 st hints = none := rfl
/-- (b2) `103 Early Hints` is NEVER emitted on HTTP/3. -/
theorem suppress_http3 (st : Nat) (hints : List Bytes) :
    emit103 .http3 st hints = none := rfl
/-- (b3) `103 Early Hints` is NEVER emitted on `304 Not Modified`. -/
theorem suppress_304 (proto : HintProto) (hints : List Bytes) :
    emit103 proto 304 hints = none := by cases proto <;> rfl
/-- (b4) `103 Early Hints` is NEVER emitted on any `4xx` status. -/
theorem suppress_4xx (proto : HintProto) (st : Nat) (hints : List Bytes)
    (h4xx : 400 ≤ st ∧ st ≤ 499) :
    emit103 proto st hints = none := by
  (have hle : Not (st <= 399) := by omega); cases proto <;> simp [emit103, earlyHintsStatusEligible, hle]
/-- (b5) `103 Early Hints` is NEVER emitted on any `5xx` status. -/
theorem suppress_5xx (proto : HintProto) (st : Nat) (hints : List Bytes)
    (h5xx : 500 ≤ st ∧ st ≤ 599) :
    emit103 proto st hints = none := by
  (have hle : Not (st <= 399) := by omega); cases proto <;> simp [emit103, earlyHintsStatusEligible, hle]
/-- (b6) `103 Early Hints` is NEVER emitted on any `1xx` or `< 200` status. -/
theorem suppress_below_200 (proto : HintProto) (st : Nat) (hints : List Bytes)
    (hlow : st < 200) :
    emit103 proto st hints = none := by
  (have hge : Not (200 <= st) := by omega); cases proto <;> simp [emit103, earlyHintsStatusEligible, hge]
/-- (c) An empty hint list NEVER emits a `103` frame on H1 or H2 (or any transport). -/
theorem empty_hints_never_emit_103 (proto : HintProto) (st : Nat) :
    emit103 proto st [] = none := by cases proto <;> simp [emit103]
/-- More than 16 hints NEVER emit a `103` frame on any transport. -/
theorem over_max_hints_never_emit_103 (proto : HintProto) (st : Nat) (hints : List Bytes)
    (hgt : hints.length > 16) :
    emit103 proto st hints = none := by
  have hle : ¬ (hints.length ≤ 16) := by omega
  cases proto <;> simp [emit103, earlyHintsValidList, EARLY_HINTS_MAX, hle]
/-- Concrete kernel-checked witness exercising valid H1.1/H2 emission, HTTP/1.0 and 304/404/500
    suppression, CRLF/trailing-SP rejection, and empty-list suppression. -/
theorem early_hints_witness :
    let good : Bytes := [60, 47, 97, 62] -- "</a>"
    let badCr : Bytes := [60, 47, 97, 62, 13, 10]
    let badSp : Bytes := [60, 47, 97, 62, 32]
    let emptyUri : Bytes := [60, 62, 59, 97]
    emit103 .http11 200 [good] = some [good] ∧
    emit103 .http2 200 [good] = some [good] ∧
    emit103 .http10 200 [good] = none ∧
    emit103 .http11 304 [good] = none ∧
    emit103 .http11 404 [good] = none ∧
    emit103 .http2 500 [good] = none ∧
    emit103 .http11 200 [] = none ∧
    emit103 .http11 200 [badCr] = none ∧
    emit103 .http2 200 [badSp] = none ∧
    earlyHintValid emptyUri = false := by
  decide +kernel
end EarlyHintsSoundness
end AlienWebWave75Safety
-- W75-M1 HeadFramingSoundness (16 public theorems)
#print axioms AlienWebWave75Safety.HeadFramingSoundness.respHeadLen_non_head_fails_closed
#print axioms AlienWebWave75Safety.HeadFramingSoundness.head_always_zero_body_bytes
#print axioms AlienWebWave75Safety.HeadFramingSoundness.head_zero_body_across_h1_h2_h3
#print axioms AlienWebWave75Safety.HeadFramingSoundness.respHeadLen_nonneg_emits_exact_cl
#print axioms AlienWebWave75Safety.HeadFramingSoundness.respHeadLen_neg_omits_cl
#print axioms AlienWebWave75Safety.HeadFramingSoundness.respHeadLen_204_omits_cl
#print axioms AlienWebWave75Safety.HeadFramingSoundness.respHeadLen_304_omits_cl
#print axioms AlienWebWave75Safety.HeadFramingSoundness.nonfinal_status_fails_closed
#print axioms AlienWebWave75Safety.HeadFramingSoundness.respHeadBody_bytes_cl_parity
#print axioms AlienWebWave75Safety.HeadFramingSoundness.respHeadBody_deferred_never_fabricates_zero
#print axioms AlienWebWave75Safety.HeadFramingSoundness.respHeadLenOf_normalizes_neg
#print axioms AlienWebWave75Safety.HeadFramingSoundness.respHeadLen_is_bodyless_head
#print axioms AlienWebWave75Safety.HeadFramingSoundness.respHeadLen_no_synthetic_etag
#print axioms AlienWebWave75Safety.HeadFramingSoundness.respHeadLen_no_compression
#print axioms AlienWebWave75Safety.HeadFramingSoundness.transport_parity_head_len
#print axioms AlienWebWave75Safety.HeadFramingSoundness.head_framing_witness
-- W75-M2 ByteRangeSoundness (15 public theorems)
#print axioms AlienWebWave75Safety.ByteRangeSoundness.duplicate_range_field_none
#print axioms AlienWebWave75Safety.ByteRangeSoundness.duplicate_range_headers_yield_full
#print axioms AlienWebWave75Safety.ByteRangeSoundness.weak_if_range_disables_partial
#print axioms AlienWebWave75Safety.ByteRangeSoundness.nonmatching_if_range_disables_partial
#print axioms AlienWebWave75Safety.ByteRangeSoundness.malformed_or_repeated_if_range_disables_partial
#print axioms AlienWebWave75Safety.ByteRangeSoundness.head_never_ranges
#print axioms AlienWebWave75Safety.ByteRangeSoundness.rangeResolve_slice_bounds
#print axioms AlienWebWave75Safety.ByteRangeSoundness.clampSlice_bounded_memory
#print axioms AlienWebWave75Safety.ByteRangeSoundness.zero_cap_fails_closed
#print axioms AlienWebWave75Safety.ByteRangeSoundness.rangeSpecCap_slice_bounded
#print axioms AlienWebWave75Safety.ByteRangeSoundness.empty_total_pos_suffix_yields_whole
#print axioms AlienWebWave75Safety.ByteRangeSoundness.zero_suffix_yields_unsat
#print axioms AlienWebWave75Safety.ByteRangeSoundness.start_ge_total_yields_unsat
#print axioms AlienWebWave75Safety.ByteRangeSoundness.backend_range_parity
#print axioms AlienWebWave75Safety.ByteRangeSoundness.byte_range_witness
-- W75-M3 EarlyHintsSoundness (18 public theorems)
#print axioms AlienWebWave75Safety.EarlyHintsSoundness.valid_hint_bytes_in_range
#print axioms AlienWebWave75Safety.EarlyHintsSoundness.valid_hint_no_cr
#print axioms AlienWebWave75Safety.EarlyHintsSoundness.valid_hint_no_lf
#print axioms AlienWebWave75Safety.EarlyHintsSoundness.valid_hint_no_nul
#print axioms AlienWebWave75Safety.EarlyHintsSoundness.valid_hint_no_htab
#print axioms AlienWebWave75Safety.EarlyHintsSoundness.valid_hint_no_ctl_or_del
#print axioms AlienWebWave75Safety.EarlyHintsSoundness.valid_hint_no_trailing_sp
#print axioms AlienWebWave75Safety.EarlyHintsSoundness.valid_hint_bounded_and_uri
#print axioms AlienWebWave75Safety.EarlyHintsSoundness.emitted_103_injection_free
#print axioms AlienWebWave75Safety.EarlyHintsSoundness.suppress_http10
#print axioms AlienWebWave75Safety.EarlyHintsSoundness.suppress_http3
#print axioms AlienWebWave75Safety.EarlyHintsSoundness.suppress_304
#print axioms AlienWebWave75Safety.EarlyHintsSoundness.suppress_4xx
#print axioms AlienWebWave75Safety.EarlyHintsSoundness.suppress_5xx
#print axioms AlienWebWave75Safety.EarlyHintsSoundness.suppress_below_200
#print axioms AlienWebWave75Safety.EarlyHintsSoundness.empty_hints_never_emit_103
#print axioms AlienWebWave75Safety.EarlyHintsSoundness.over_max_hints_never_emit_103
#print axioms AlienWebWave75Safety.EarlyHintsSoundness.early_hints_witness
