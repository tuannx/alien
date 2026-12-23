/**
 * Hardened Wasm32 FFI bridges for AlienDB Mobile (`WasmBridge` + lazy-loaded `WasmSealBridge`).
 * Enforces owned snapshots, (ptr, size) frees, bounds/disjoint checks, trap poisoning, and zeroized
 * scratch while routing profile, ABI, seal manifest-select, and seal error mapping through `web_codec.wasm`.
 */
import * as C from './admp_codec.mjs';
const SEAL_MAX_BUF = 68 * 1024 * 1024, { dbErr, toOwnedBytes, zeroSpan, safeFree } = C;
const ENGINE_EXPORTS = (
  'adm_profile_level adm_open adm_exec adm_read_response adm_close alien_wasm_alloc alien_wasm_free'
).split(' ');
const SEAL_EXPORTS = ['alien_wasm_alloc', 'alien_wasm_free'].concat(
  ('version suite is_sealed_manifest is_sealed_magic keyring_open keyring_close manifest_seal '
    + 'manifest_select_open segment_seal segment_open log_header_seal log_header_open log_frame_seal '
    + 'log_frame_open log_unseal sync_seal sync_open').split(' ').map((s) => `adm_seal_${s}`),
);
export function profileLevelFromName(p) {
  const l = C.rpcEnum(6, p);
  if (l < 0) throw dbErr('unsupported-profile', 'unsupported profile');
  return l;
}
function packBin(parts) {
  let tot = 0, o = 0;
  for (const [k, v] of parts) tot += k || v.byteLength;
  const out = new Uint8Array(tot);
  for (const [k, v] of parts) {
    if (k === 4) { C.writeU32LE(out, o, v); o += 4; }
    else if (k === 8) { C.writeU64LE(out, o, v); o += 8; }
    else { out.set(v, o); o += v.byteLength; }
  }
  return out;
}
function sealU60(val, name) {
  let b; try { b = BigInt(val ?? 0n); } catch { throw dbErr('bad-argument', `${name} u60`); }
  if (b < 0n || b > C.U60_MAX) throw dbErr('bad-argument', `${name} OOB`);
  return b;
}
function snapLim(b, max, lbl, exact = false) {
  if (!(b instanceof Uint8Array) || (exact ? b.byteLength !== max : b.byteLength > max))
    throw dbErr('bad-argument', lbl);
  const s = toOwnedBytes(b);
  if (exact ? s.byteLength !== max : s.byteLength > max) { s.fill(0); throw dbErr('bad-argument', lbl); }
  return s;
}
export class WasmBridge {
  constructor(wasmSource, options = {}) {
    const o = options ?? {}, reqB = o.reqBufBytes ?? C.ADMQ_MAX_BYTES, respB = o.respBufBytes ?? C.ADMR_MAX_BYTES;
    if (reqB < C.ADMP_MIN_BYTES || reqB > C.ADMQ_MAX_BYTES) throw dbErr('bad-argument', `reqB ${reqB}`);
    if (respB < C.ADMP_MIN_BYTES || respB > C.ADMR_MAX_BYTES) throw dbErr('bad-argument', `respB ${respB}`);
    const { inst, e } = C.instantiateZeroImportMod(wasmSource, 'engine', ENGINE_EXPORTS);
    const [reqPtr, respPtr] = C.allocDisjointPair(e, reqB, respB, 'req alloc', 'resp alloc');
    const freeBoth = () => { safeFree(e, respPtr, respB); safeFree(e, reqPtr, reqB); };
    Object.assign(this, {
      _instance: inst, _exports: e, _reqCap: reqB, _respCap: respB, _decodeCap: o.decodeCap ?? C.ADMP_WASM_TOTAL_CAP,
      _trapped: false, _poisoned: false, _disposed: false, _allocCount: 2, _reqPtr: reqPtr, _respPtr: respPtr,
      _profileLevel: Number(e.adm_profile_level()),
    });
    const expLvl = o.expectedProfileLevel !== undefined
      ? o.expectedProfileLevel : (o.profile !== undefined ? profileLevelFromName(o.profile) : null);
    if (expLvl !== null && this._profileLevel !== expLvl) {
      freeBoth(); this._disposed = true; this._instance = this._exports = null;
      throw dbErr('unsupported-profile', `profile ${this._profileLevel} != ${expLvl}`);
    }
    const h = e.adm_open();
    if (typeof h !== 'bigint' || h < 1n) {
      freeBoth(); throw C.mapAbiError(typeof h === 'bigint' ? h : BigInt(h), 'adm_open');
    }
    this._handle = C.assertI61(h, 'h'); this._initialMemoryBytes = e.memory.buffer.byteLength;
  }
  get memoryByteLength() { return this._exports ? this._exports.memory.buffer.byteLength : 0; }
  _discard(c, m, d) {
    const e = this._exports;
    if (e) { zeroSpan(e, this._reqPtr, this._reqCap); zeroSpan(e, this._respPtr, this._respCap); }
    this._trapped = this._poisoned = this._disposed = true; this._instance = this._exports = null;
    return dbErr(c, m, 0, d);
  }
  _onTrap(cause, ctx) {
    return this._discard('unknown-outcome', `trap(${ctx}): ${cause?.message ?? cause}`, { trapped: true, cause });
  }
  _onAbi(msg) { return this._discard('protocol-error', msg, { trapped: true, abiViolation: true }); }
  _callAbi(ctx, fn) {
    let rc; try { rc = fn(); } catch (err) { throw this._onTrap(err, ctx); }
    if (typeof rc !== 'bigint') throw this._onTrap(new Error(`non-bigint ${ctx}`), ctx);
    if (rc < 0n) { if (rc === C.ABI_ERR.POISONED) this._poisoned = true; throw C.mapAbiError(rc, ctx); }
    return rc;
  }
  execRaw(reqBytes, callerBudget = this._decodeCap) {
    if (this._disposed || this._trapped || !this._exports || this._poisoned) throw dbErr('handle-poisoned', 'closed');
    if (!(reqBytes instanceof Uint8Array)) throw dbErr('bad-argument', 'Uint8Array');
    if (reqBytes.byteLength < C.ADMP_MIN_BYTES || reqBytes.byteLength > this._reqCap)
      throw dbErr('bad-argument', 'len');
    const snap = toOwnedBytes(reqBytes), len = snap.byteLength, e = this._exports;
    let wipeReq = 0, wipeResp = 0;
    try {
      if (len < C.ADMP_MIN_BYTES || len > this._reqCap) throw dbErr('bad-argument', 'len');
      if (C.admqWasmBudget(len, callerBudget) < C.ADMP_VALUE_CHARGE) throw dbErr('capacity-exceeded', '12 MiB cap');
      const h = C.assertI61(this._handle, 'h'), len64 = C.assertI61(BigInt(len), 'len');
      if (this._reqPtr + len > e.memory.buffer.byteLength) throw this._onAbi('req OOB');
      new Uint8Array(e.memory.buffer, this._reqPtr, len).set(snap); wipeReq = len;
      const rlen = this._callAbi('adm_exec', () => e.adm_exec(h, this._reqPtr, len64));
      if (rlen === 0n) throw this._onTrap(new Error('adm_exec 0'), 'adm_exec');
      if (rlen < BigInt(C.ADMP_MIN_BYTES) || rlen > BigInt(this._respCap)) throw this._onAbi(`rlen ${rlen}`);
      wipeResp = this._respCap;
      const rRc = this._callAbi('adm_read_response', () => (
        e.adm_read_response(h, this._respPtr, BigInt(this._respCap))
      ));
      if (rRc !== rlen) throw this._onAbi(`rRc ${rRc}`);
      const outLen = Number(rRc);
      if (this._respPtr + outLen > e.memory.buffer.byteLength) throw this._onAbi('resp OOB');
      wipeResp = outLen;
      return new Uint8Array(e.memory.buffer, this._respPtr, outLen).slice();
    } finally {
      snap.fill(0);
      if (this._exports === e) {
        if (wipeReq > 0) zeroSpan(e, this._reqPtr, this._reqCap, wipeReq);
        if (wipeResp > 0) zeroSpan(e, this._respPtr, this._respCap, wipeResp);
      }
    }
  }
  exec(op, body, { callerBudget = this._decodeCap, throwOnError = false } = {}) {
    const raw = this.execRaw(C.admqEncode(op, body), callerBudget), dec = C.admrDecode(raw);
    if (throwOnError && dec.code !== 0)
      throw dbErr(C.errorCodeFromStatus(dec.code), typeof dec.body === 'string' ? dec.body : `s${dec.code}`, dec.code);
    return { status: dec.code, body: dec.body, raw };
  }
  dispose() {
    if (this._disposed) return;
    this._disposed = true; const e = this._exports;
    if (e && !this._trapped) {
      zeroSpan(e, this._reqPtr, this._reqCap); zeroSpan(e, this._respPtr, this._respCap);
      try { e.adm_close(this._handle); } catch {}
      safeFree(e, this._respPtr, this._respCap); safeFree(e, this._reqPtr, this._reqCap);
    }
    this._instance = this._exports = null;
  }
}
for (const k of (
  'profileLevel handle reqPtr respPtr reqCap respCap allocCount initialMemoryBytes trapped poisoned disposed'
).split(' ')) Object.defineProperty(WasmBridge.prototype, k, { get() { return this[`_${k}`]; } });
export class WasmSealBridge {
  constructor(wasmSource, options = {}) {
    const o = options ?? {}, inC = Math.min(SEAL_MAX_BUF, Math.max(65536, o.inBufBytes ?? 1048576));
    const outC = Math.min(SEAL_MAX_BUF, Math.max(65536, o.outBufBytes ?? 1048576));
    const { inst, e } = C.instantiateZeroImportMod(wasmSource, 'seal', SEAL_EXPORTS, 'unsupported-profile');
    const [inPtr, outPtr] = C.allocDisjointPair(e, inC, outC, 'seal in', 'seal out');
    Object.assign(this, {
      _instance: inst, _exports: e, _inPtr: inPtr, _outPtr: outPtr, _inCap: inC, _outCap: outC,
      _disposed: false, _trapped: false,
    });
  }
  get trapped() { return this._trapped; }
  _checkLive() { if (this._disposed || this._trapped || !this._exports) throw dbErr('handle-poisoned', 'seal gone'); }
  _poisonAbi(msg, discardOnly = false) {
    this._trapped = true;
    if (discardOnly) { this._disposed = true; this._instance = this._exports = null; } else this.dispose();
    return dbErr('protocol-error', msg, 0, { trapped: true });
  }
  _call(ctx, fn) {
    try { return fn(); } catch {
      this._trapped = true; this.dispose(); throw dbErr('handle-poisoned', `${ctx}: trap`, null, { trapped: true });
    }
  }
  _growBuf(isOut, need) {
    const cap = isOut ? this._outCap : this._inCap; if (need <= cap) return;
    if (need > SEAL_MAX_BUF) throw dbErr('capacity-exceeded', `cap ${need}`);
    const nextCap = Math.min(SEAL_MAX_BUF, Math.max(need, cap * 2)), e = this._exports;
    const newPtr = this._call('alien_wasm_alloc', () => Number(e.alien_wasm_alloc(nextCap)) >>> 0);
    if (!newPtr) throw dbErr('capacity-exceeded', `grow ${nextCap}`);
    const otherPtr = isOut ? this._inPtr : this._outPtr, otherCap = isOut ? this._inCap : this._outCap;
    const oldPtr = isOut ? this._outPtr : this._inPtr;
    try {
      C.assertDisjointPair(e, newPtr, nextCap, oldPtr, cap, 'sealGrow(old)');
      C.assertDisjointPair(e, newPtr, nextCap, otherPtr, otherCap, 'sealGrow(other)');
    } catch (err) {
      // On overlap or OOB allocation, discard faulty core without wiping or freeing aliased spans.
      throw this._poisonAbi(err instanceof Error ? err.message : String(err), true);
    }
    zeroSpan(e, oldPtr, cap); this._call('alien_wasm_free', () => e.alien_wasm_free(oldPtr, cap));
    if (isOut) { this._outPtr = newPtr; this._outCap = nextCap; } else { this._inPtr = newPtr; this._inCap = nextCap; }
  }
  _writeIn(bytes, off = 0) {
    if (ArrayBuffer.isView(bytes) && off + bytes.byteLength > SEAL_MAX_BUF) throw dbErr('capacity-exceeded', 'in cap');
    const s = toOwnedBytes(bytes), len = s.byteLength;
    try { this._growBuf(false, off + len); new Uint8Array(this._exports.memory.buffer, this._inPtr + off, len).set(s); }
    finally { s.fill(0); }
    return { ptr: this._inPtr + off, len };
  }
  _execSeal(ctx, req, outCap, okFn, invoke, wipeReq = true) {
    let rc = 0n, inLen = 0;
    try {
      this._checkLive(); this._growBuf(true, outCap);
      const wr = this._writeIn(req, 0); inLen = wr.len;
      rc = this._call(ctx, () => invoke(wr.ptr, BigInt(inLen), this._outPtr, BigInt(this._outCap)));
      if (!okFn(rc)) throw C.mapSealError(rc, ctx);
      const n = Number(rc);
      if (!Number.isSafeInteger(n) || n < 0 || n > this._outCap
          || this._outPtr + n > this._exports.memory.buffer.byteLength) throw this._poisonAbi(`${ctx}: out ${n} OOB`);
      const out = new Uint8Array(this._exports.memory.buffer, this._outPtr, n).slice();
      zeroSpan(this._exports, this._outPtr, this._outCap, n); return out;
    } finally {
      if (wipeReq && req instanceof Uint8Array) req.fill(0);
      if (inLen > 0) zeroSpan(this._exports, this._inPtr, this._inCap, inLen);
      if (rc > 0n) zeroSpan(this._exports, this._outPtr, this._outCap, Math.min(Number(rc), this._outCap));
    }
  }
  _probe(ctx, b) {
    this._checkLive(); const { ptr, len } = this._writeIn(b, 0);
    try { return this._call(ctx, () => this._exports[ctx](ptr, BigInt(len))) === 1n; }
    finally { zeroSpan(this._exports, this._inPtr, this._inCap, len); }
  }
  isSealedManifest(s) { return this._probe('adm_seal_is_sealed_manifest', s); }
  isSealedMagic(b) {
    this._checkLive(); return this._probe('adm_seal_is_sealed_magic', b.subarray(0, Math.min(b.byteLength, 4)));
  }
  openKeyring(cfg) {
    this._checkLive();
    const { dbId, dekAtRest, groupId = 0n, dekSync = null } = cfg ?? {};
    for (const [v, n] of [[dbId, 'dbId'], [dekAtRest, 'dekAtRest'], ...(dekSync != null ? [[dekSync, 'dekSync']] : [])])
      if (!(v instanceof Uint8Array) || v.byteLength !== 32) throw dbErr('wrong-key', `${n} != 32B`);
    const gid = sealU60(groupId ?? 0n, 'groupId'); let h;
    try {
      const w1 = this._writeIn(dbId, 0), w2 = this._writeIn(dekAtRest, 32);
      const w3 = dekSync != null ? this._writeIn(dekSync, 64) : { ptr: 0, len: 0 };
      if (w1.len !== 32 || w2.len !== 32 || (dekSync != null && w3.len !== 32)) throw dbErr('wrong-key', 'changed');
      h = this._call('adm_seal_keyring_open', () => (
        this._exports.adm_seal_keyring_open(w1.ptr, 32n, w2.ptr, 32n, gid, w3.ptr, BigInt(w3.len))
      ));
    } finally { zeroSpan(this._exports, this._inPtr, this._inCap, 96); }
    if (h < 1n) throw C.mapSealError(h, 'adm_seal_keyring_open');
    return h;
  }
  closeKeyring(kr) {
    if (!this._disposed && this._exports && kr && kr >= 1n) try { this._exports.adm_seal_keyring_close(kr); } catch {}
  }
  _s(fn, pre, req, cap, ok, wipe = true) {
    return this._execSeal(fn, req, cap, ok, (p, l, o, c) => this._exports[fn](...pre, p, l, o, c), wipe);
  }
  _packS(fn, pre, parts, cap, ok = (r) => r > 0n) { return this._s(fn, pre, packBin(parts), cap, ok); }
  sealManifest(kr, slot, ms24, ls) {
    const ps = [[0, ms24], [4, ls.length]];
    for (const l of ls) ps.push([8, l.seq], [0, l.salt]);
    return this._packS('adm_seal_manifest_seal', [kr], [...ps, [0, slot]], 65536, (r) => r === 65536n);
  }
  selectAndOpenManifest(kr, minGen, slot0, slot1) {
    const s0 = slot0 ? toOwnedBytes(slot0) : new Uint8Array(0), s1 = slot1 ? toOwnedBytes(slot1) : new Uint8Array(0);
    const out = this._packS(
      'adm_seal_manifest_select_open', [kr, sealU60(minGen ?? 0n, 'minGen')],
      [[4, s0.byteLength], [4, s1.byteLength], [0, s0], [0, s1]], 40 + 16 * 48 + 65536, (r) => r >= 40n + 65536n,
    );
    try {
      // Wasm op 17 validates the full layout and parses header, 48B seal-log ring, and unsealed slot.
      const sel = C.wcCtl(17, [out]);
      if (!sel) throw this._poisonAbi('select_open layout');
      return sel;
    } finally { out.fill(0); }
  }
  sealSegment(kr, sk, fn, s24, raw, cs = 65536) {
    const f = C.te.encode(fn);
    return this._packS('adm_seal_segment_seal', [kr, sealU60(sk, 'sk')],
      [[0, s24], [4, cs], [4, f.byteLength], [0, f], [0, raw]], raw.byteLength + 263268);
  }
  openSegment(kr, ek, fn, sb) {
    const f = C.te.encode(fn);
    return this._packS('adm_seal_segment_open', [kr, sealU60(ek, 'ek')],
      [[4, f.byteLength], [0, f], [0, sb]], Math.max(1024, sb.byteLength));
  }
  sealLogHeader(kr, seq, fl, s24) {
    const s = sealU60(seq, 'seq'), f = sealU60(fl, 'fl');
    return this._execSeal('adm_seal_log_header_seal', s24, 100, (r) => r === 100n,
      (p, _l, o, c) => this._exports.adm_seal_log_header_seal(kr, s, f, p, o, c), false);
  }
  openLogHeader(kr, raw) {
    const o = this._s('adm_seal_log_header_open', [kr], raw, 40, (r) => r === 40n, false);
    try { return { logSeq: C.readU64LE(o, 0), firstLsn: C.readU64LE(o, 8), salt: o.slice(16, 40) }; }
    finally { o.fill(0); }
  }
  sealLogFrame(kr, seq, s24, off, lsn, op, pay) {
    return this._packS('adm_seal_log_frame_seal', [kr], [[8, sealU60(seq, 's')], [0, s24], [8, sealU60(off, 'o')],
      [8, sealU60(lsn, 'l')], [4, op], [0, pay]], pay.byteLength + 64);
  }
  unsealLog(kr, seq, s24, fL, cL, rL, eL, eR, mF, raw) {
    return this._packS('adm_seal_log_unseal', [kr], [[8, sealU60(seq, 's')], [0, s24], [8, fL], [8, cL], [8, rL],
      [8, eL < 0n ? 0n : eL + 1n], [4, eR ? 1 : 0], [4, mF], [0, raw]], raw.byteLength + 4096);
  }
  checkHigherUnlistedLog(kr, seq, raw) {
    return this._packS('adm_seal_log_unseal', [kr], [[8, sealU60(seq, 's')], [0, new Uint8Array(24).fill(1)],
      [8, 1n], [8, 0n], [8, 0n], [8, 0n], [4, 2], [4, 0], [0, raw]], 64, (r) => r === 36n);
  }
  sealSync(kr, dir, s24, admc) {
    const d = sealU60(dir, 'dir'), salt = snapLim(s24, 24, 'salt24', true), wire = snapLim(admc, 3669952, 'admc');
    try { return this._packS('adm_seal_sync_seal', [kr, d], [[0, salt], [0, wire]], wire.byteLength + 128); }
    finally { salt.fill(0); wire.fill(0); }
  }
  openSync(kr, dir, env) {
    const d = sealU60(dir, 'dir'), s = snapLim(env, 3670016, 'env');
    return this._s('adm_seal_sync_open', [kr, d], s, Math.max(1024, s.byteLength), (r) => r > 0n, false);
  }
  dispose() {
    if (this._disposed) return;
    const e = this._exports;
    if (e) {
      zeroSpan(e, this._inPtr, this._inCap); zeroSpan(e, this._outPtr, this._outCap);
      if (!this._trapped) { safeFree(e, this._outPtr, this._outCap); safeFree(e, this._inPtr, this._inCap); }
    }
    this._disposed = true; this._instance = this._exports = null;
  }
}
