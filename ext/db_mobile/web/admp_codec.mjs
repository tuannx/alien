/**
 * Pure-Alien Wasm32 host-codec and state-machine bridge for AlienDB Mobile Web SDK.
 * Requires `web_codec.wasm` (0 host imports) for CRC32C, ADMP framing/validation/heap-charge,
 * streaming ADMS/ADMB/ADRS verification, unified `adm_web_ctl` codec/OPFS/policy planners, and
 * MvRec (tag 8/9) result shaping into plain JS objects.
 */
export const ADMP_VERSION = 1, ADMP_HEADER_BYTES = 16, ADMP_MIN_BYTES = 21, ADMQ_MAX_BYTES = 16777216;
export const ADMR_MAX_BYTES = 4194304, ADMP_MAX_DEPTH = 8, ADMP_MAX_LIST_ITEMS = 65536;
export const ADMP_VALUE_CHARGE = 64, ADMP_SLOT_CHARGE = 32, ADMP_MAX_HEAP_BYTES = 25165824;
export const ADMP_MAX_TOTAL_BYTES = 35651584, ADMP_WASM_TOTAL_CAP = 12582912;
export const STORE_REC_VERSION = 1, STORE_MAX_NAME_BYTES = 120, STORE_MAX_ENC_NAME_BYTES = 240;
export const STORE_MAX_BOOT_BYTES = 128, STORE_QUAR_CAP = 64, STORE_HANDLE_CACHE_CAP = 16;
export const STORE_EARLY_FLUSH_CAP = 448, ADMN_VERSION = 1, ADMN_SLOT_BYTES = 65536;
export const ADML_HEADER_BYTES = 36, ADMS_MIN_BYTES = 84, ADMS_MAX_FILE_BYTES = 67108948;
export const ADMS_V2_MIN_BYTES = 100, ADMS_V2_MAX_FILE_BYTES = 67113060;
export const I61_MIN = -(1n << 60n), I61_MAX = (1n << 60n) - 1n, U60_MAX = (1n << 60n) - 1n;
export const DUR_MODE_NONE = 0, DUR_MODE_NORMAL = 1, DUR_MODE_FULL = 2;
export const DUR_CLASS_NONE = 0, DUR_CLASS_TERM = 1, DUR_CLASS_POWER = 2;
export const PROFILE_LOCAL = 0, PROFILE_CORE = 1, PROFILE_SEARCH = 2, PROFILE_FULL = 3;
export const OP = Object.freeze({
  CREATE: 1, OPEN_SELECT: 2, OPEN_BEGIN: 3, INSPECT: 4, LOAD: 5, OPEN_END: 6, STATS: 7, POLL: 8, LOAD_CHUNK: 9,
  OPEN_DEFS: 10, WRITE: 16, NEW_ID: 17, GET: 18, QUERY: 19, SEARCH: 20, VECTOR_SEARCH: 21, SUBSCRIBE: 32,
  UNSUBSCRIBE: 33, SUBSCRIPTION_RESULT: 34, SYNC_CREATE_GROUP: 48, SYNC_JOIN: 49, SYNC_PASS: 50, SYNC_STEP: 51,
  SYNC_ABORT: 52, PERSISTED: 64, FLUSHED: 65, PERSIST_FAILED: 66, WRITTEN: 67, MANIFEST_PUBLISHED: 68,
  MANIFEST_FAILED: 69, MAINTAIN: 70, CHECKPOINT_READ_CHUNK: 71, CHECKPOINT_ATTACH_EXT: 72,
});
export const STATUS = Object.freeze({
  OK: 0, BAD_REQUEST: 901, NOT_OPEN: 902, ALREADY_OPEN: 903, UNSUPPORTED_PROFILE: 904, DURABILITY_UNAVAILABLE: 905,
  SCHEMA_TOO_NEW: 906, SCHEMA_OLDER: 907, INDEX_UNAVAILABLE: 908, HANDLE_POISONED: 909, UNKNOWN_OP: 910,
  DUPLICATE_KEY: 911, NOT_FOUND: 912, BUSY: 913, CORRUPT: 914,
});
export const ABI_ERR = Object.freeze({
  BAD_HANDLE: -1n, SPAN: -2n, RANGE: -4n, NO_RESP: -5n, RESP_PENDING: -6n, POISONED: -7n, BUSY: -8n, FULL: -9n,
});
export class AlienDBError extends Error {
  constructor(code, message, status = 0, details = undefined) {
    super(message); this.name = 'AlienDBError'; this.code = code; this.status = status;
    if (details !== undefined) this.details = details;
  }
}
export const dbErr = (c, m, s = 0, d = undefined) => new AlienDBError(c, m, s, d);
export const te = new TextEncoder(), tdFatal = new TextDecoder('utf-8', { fatal: true, ignoreBOM: true });
const f64Buf = new ArrayBuffer(8), f64View = new DataView(f64Buf), f64Bytes = new Uint8Array(f64Buf);
function copyOwned(raw, len, st = {}) {
  if (ArrayBuffer.isView(raw)) {
    const b = raw.buffer, o = raw.byteOffset, n = len ?? raw.byteLength;
    if (o < 0 || n < 0 || o + n > b.byteLength) throw st.e = dbErr('bad-argument', 'buffer bounds');
    return new Uint8Array(b, o, n).slice();
  }
  if (raw instanceof ArrayBuffer || (typeof SharedArrayBuffer !== 'undefined' && raw instanceof SharedArrayBuffer))
    return new Uint8Array(raw).slice();
  throw st.e = dbErr('bad-argument', 'expected binary buffer');
}
export const toOwnedBytes = (raw) => copyOwned(raw);
export const wipeSealCfg = (s) => {
  if (!s || typeof s !== 'object') return;
  for (const k of ['dbId', 'dekAtRest', 'dekSync']) if (s[k] instanceof Uint8Array) s[k].fill(0);
};
export function snapSealCfg(v) {
  if (!v || typeof v !== 'object') return v;
  const out = Object.assign(Object.create(null), { groupId: v.groupId, minGeneration: v.minGeneration });
  try {
    for (const k of ['dbId', 'dekAtRest', 'dekSync']) {
      const val = v[k]; out[k] = val instanceof Uint8Array ? toOwnedBytes(val) : val;
    }
    return out;
  } catch (e) { wipeSealCfg(out); throw e; }
}
export const isValidSpan = (e, p, s) => Boolean(
  e?.memory?.buffer && Number.isSafeInteger(p) && p > 0 && Number.isSafeInteger(s) && s >= 0
  && p + s <= e.memory.buffer.byteLength,
);
export const safeFree = (e, p, s) => {
  if (isValidSpan(e, p, s)) try { e.alien_wasm_free(p >>> 0, s >>> 0); } catch {}
};
export function zeroSpan(e, ptr, cap, len = cap) {
  if (!e || !ptr || len <= 0) return;
  try {
    const b = e.memory?.buffer, n = Math.min(len, cap);
    if (b && ptr > 0 && ptr + n <= b.byteLength) new Uint8Array(b, ptr, n).fill(0);
  } catch {}
}
export function assertDisjointPair(e, pA, sA, pB, sB, label) {
  if (!isValidSpan(e, pA, sA) || !isValidSpan(e, pB, sB)) throw dbErr('protocol-error', `${label}: OOB`);
  if (pA + sA > pB && pB + sB > pA) throw dbErr('protocol-error', `${label}: overlap`);
}
export function allocDisjointPair(e, capA, capB, msgA, msgB) {
  const pA = Number(e.alien_wasm_alloc(capA)) >>> 0; if (!pA) throw dbErr('capacity-exceeded', msgA);
  if (!isValidSpan(e, pA, capA)) throw dbErr('protocol-error', 'allocPair: span A');
  const pB = Number(e.alien_wasm_alloc(capB)) >>> 0;
  if (!pB) { safeFree(e, pA, capA); throw dbErr('capacity-exceeded', msgB); }
  // On invalid span B or overlap, discard faulty core without wiping or freeing aliased spans.
  assertDisjointPair(e, pA, capA, pB, capB, 'allocPair');
  return [pA, pB];
}
export function instantiateZeroImportMod(src, label, requiredFns, missingCode = 'unsupported-platform') {
  const mod = src instanceof WebAssembly.Module ? src : new WebAssembly.Module(toOwnedBytes(src));
  if (WebAssembly.Module.imports(mod).length !== 0) throw dbErr('unsupported-platform', `${label}: imports`);
  const inst = new WebAssembly.Instance(mod, {}), e = inst.exports;
  if (!(e.memory instanceof WebAssembly.Memory)) throw dbErr(missingCode, `${label}: no memory`);
  for (const fn of requiredFns)
    if (!Object.hasOwn(e, fn) || typeof e[fn] !== 'function') throw dbErr(missingCode, `${label}: no ${fn}`);
  const rc = typeof e.alien_lib_init === 'function' ? e.alien_lib_init() : 0;
  if (rc !== 0 && rc !== 0n) throw dbErr('unsupported-platform', `${label} init ${rc}`);
  return { mod, inst, e };
}
const WC_IO_CAP = 524288, WC_CTL_IN_CAP = 327680, WC_SC_CAP = WC_IO_CAP - WC_CTL_IN_CAP, WC_OUT_CAP = 8192;
export const defaultRng = (n) => globalThis.crypto.getRandomValues(new Uint8Array(n));
export const errStr = (e) => (e instanceof Error ? e.message : String(e));
export const hasSyncAccessHandle = (env) => env?.FileSystemSyncAccessHandle !== undefined
  || typeof env?.FileSystemFileHandle?.prototype?.createSyncAccessHandle === 'function';
export function takeHead(q, ak = 'a', hk = 'h') {
  const a = q[ak], v = a[q[hk]++]; a[q[hk] - 1] = undefined;
  if (q[hk] === a.length) { a.length = 0; q[hk] = 0; }
  else if (q[hk] >= 64 && q[hk] * 2 >= a.length) { q[ak] = a.slice(q[hk]); q[hk] = 0; }
  return v;
}
const WC_FNS = (
  'alien_lib_init alien_wasm_alloc alien_wasm_free adm_web_crc32c_update adm_web_admp_validate '
  + 'adm_web_admp_frame adm_web_seg_verify_init adm_web_seg_verify_step adm_web_ctl_i adm_web_clamp_free adm_web_ctl'
).split(' ');
let _wc = null, _autoInitTried = false, _autoInitDisabled = false;
const wcU8 = (w, p, n) => {
  const b = w.e.memory.buffer; if (p < 0 || n < 0 || p + n > b.byteLength) throw dbErr('protocol-error', 'span OOB');
  return new Uint8Array(b, p, n);
};
const teardownWc = (c) => {
  if (!c) return;
  zeroSpan(c.e, c.ioPtr, c.ioCap); zeroSpan(c.e, c.outPtr, c.outCap);
  safeFree(c.e, c.outPtr, c.outCap); safeFree(c.e, c.ioPtr, c.ioCap);
};
function instantiateWebCodecMod(src) {
  const { mod, e } = instantiateZeroImportMod(src, 'web_codec.wasm', WC_FNS);
  const [ioPtr, outPtr] = allocDisjointPair(e, WC_IO_CAP, WC_OUT_CAP, 'scratch alloc', 'out alloc');
  const w = { mod, e, ioPtr, ioCap: WC_IO_CAP, outPtr, outCap: WC_OUT_CAP };
  // Op 0 ABI probe ([] -> MvU32 5): older (v1..v4) or trapping codecs fail closed here, never at first use.
  let r = -1, ok = false;
  try {
    wcU8(w, ioPtr, 5).set([7, 0, 0, 0, 0]);
    r = e.adm_web_ctl(0, ioPtr, 5, ioPtr + WC_CTL_IN_CAP, outPtr, WC_OUT_CAP);
    const o = r === 5 ? wcU8(w, outPtr, 5) : null;
    ok = o !== null && o[0] === 9 && readU32LE(o, 1) === 5;
  } catch { ok = false; }
  if (!ok) { teardownWc(w); throw dbErr('unsupported-platform', `web_codec.wasm: incompatible ctl ABI (${r})`); }
  return w;
}
export function initWebCodec(src) {
  if (src === null) { const prev = _wc; _wc = null; _autoInitDisabled = true; teardownWc(prev); return false; }
  if (!src) return false;
  const next = instantiateWebCodecMod(src), prev = _wc;
  _wc = next; _autoInitDisabled = false; _autoInitTried = true; teardownWc(prev); return true;
}
function getWc() {
  if (_wc || _autoInitTried || _autoInitDisabled) return _wc;
  _autoInitTried = true;
  try {
    const p = globalThis.process; if (typeof p?.getBuiltinModule !== 'function') return null;
    const fs = p.getBuiltinModule('node:fs'), url = p.getBuiltinModule('node:url');
    const path = p.getBuiltinModule('node:path'), dir = path.dirname(url.fileURLToPath(import.meta.url));
    const ps = [p.env?.DBM_WEB_CODEC_WASM, path.join(dir, 'dist', 'web_codec.wasm'), path.join(dir, 'web_codec.wasm')];
    for (const f of ps) if (f && fs.existsSync(f)) { initWebCodec(new Uint8Array(fs.readFileSync(f))); break; }
  } catch {}
  return _wc;
}
const requireWc = () => {
  const wc = getWc();
  if (!wc) throw dbErr('unsupported-platform', 'web_codec.wasm is not initialized; call initWebCodec(...)');
  return wc;
};
export const hasWebCodec = () => _wc !== null;
export const webCodecMemoryBytes = () => (_wc ? _wc.e.memory.buffer.byteLength : 0);
function wcRun(wc, fn, wIo = 0, wOut = 0) {
  try { return fn(wc); } catch (err) {
    if (err instanceof WebAssembly.RuntimeError) {
      zeroSpan(wc.e, wc.ioPtr, wc.ioCap, wIo); zeroSpan(wc.e, wc.outPtr, wc.outCap, wOut);
      const mod = wc.mod; _wc = null; try { _wc = instantiateWebCodecMod(mod); } catch { _wc = null; }
      throw dbErr('unknown-outcome', `web_codec trap: ${err.message}`, 0, { trapped: true });
    }
    throw err;
  } finally {
    if (_wc === wc) { zeroSpan(wc.e, wc.ioPtr, wc.ioCap, wIo); zeroSpan(wc.e, wc.outPtr, wc.outCap, wOut); }
  }
}
const wcCall = (fn, wIo = 0, wOut = 0) => wcRun(requireWc(), fn, wIo, wOut);
function allocDyn(w, cap, spans, tag) {
  const ptr = Number(w.e.alien_wasm_alloc(cap)) >>> 0;
  if (!ptr) throw dbErr('capacity-exceeded', 'wasm alloc');
  let err = null;
  for (const [p, s] of spans) {
    try { assertDisjointPair(w.e, ptr, cap, p, s, tag); } catch (e) { if (!err) err = e; }
  }
  if (err) { for (const [, , st] of spans) if (st) st.aliased = true; _wc = null; throw err; }
  return ptr;
}
function wcWithBuf(w, n, fn, maxStatic = w.ioCap) {
  if (n <= maxStatic) { try { return fn(w.ioPtr, maxStatic, null); } finally { zeroSpan(w.e, w.ioPtr, w.ioCap, n); } }
  const ptr = allocDyn(w, n, [[w.ioPtr, w.ioCap], [w.outPtr, w.outCap]], 'wcBuf'), inSt = { aliased: false };
  try { return fn(ptr, n, inSt); }
  finally { if (!inSt.aliased) { zeroSpan(w.e, ptr, n, n); safeFree(w.e, ptr, n); } }
}
function wcCtlExec(w, op, inP, inCap, inSt, bLen, needOut, needSc = 0) {
  const dynOut = needOut > w.outCap, outCap = dynOut ? needOut : w.outCap;
  const dynSc = needSc > WC_SC_CAP, scCap = dynSc ? needSc : WC_SC_CAP;
  const sp = dynOut || dynSc ? [[w.ioPtr, w.ioCap], [w.outPtr, w.outCap]] : null;
  if (sp && inP !== w.ioPtr) sp.push([inP, inCap, inSt]);
  let outP = w.outPtr, scP = w.ioPtr + WC_CTL_IN_CAP, outSt = null, vOut = false, vSc = false, r = -1, ok = false;
  if (dynOut) {
    outP = allocDyn(w, outCap, sp, 'ctlOut'); outSt = { aliased: false }; vOut = true; sp.push([outP, outCap, outSt]);
  }
  if (dynSc) {
    try { scP = allocDyn(w, scCap, sp, 'ctlSc'); vSc = true; }
    catch (err) {
      if (_wc === w && vOut && !outSt.aliased) { zeroSpan(w.e, outP, outCap); safeFree(w.e, outP, outCap); }
      throw err;
    }
  }
  try {
    r = w.e.adm_web_ctl(op, inP, bLen, scP, outP, outCap);
    if (r > outCap) { _wc = null; throw dbErr('protocol-error', 'ctl output overflow'); }
    if (r <= 0) return r < 0 ? undefined : null;
    let dec; const copies = [];
    try { dec = decodeTrustedMv(wcU8(w, outP, r), 0, r, 0, copies); }
    catch (err) { for (const b of copies) b.fill(0); _wc = null; throw err; }
    if (dec.next !== r) {
      for (const b of copies) b.fill(0); _wc = null; throw dbErr('protocol-error', 'ctl trailing bytes');
    }
    ok = true; return dec.val;
  } finally {
    // Ctl ABI v5 zeroizes the scratch each op wrote before returning; JS wipes the whole span after failed calls.
    if (!dynSc || vSc) { if (!ok) zeroSpan(w.e, scP, scCap); if (vSc) safeFree(w.e, scP, scCap); }
    if (!dynOut || (vOut && !outSt.aliased)) {
      zeroSpan(w.e, outP, outCap, ok ? r : outCap); if (vOut) safeFree(w.e, outP, outCap);
    }
  }
}
const wcCtlBuf = (op, buf, bLen, needOut, needSc = 0) => wcCall((w) => wcWithBuf(w, bLen, (p, cap, st) => {
  wcU8(w, p, bLen).set(buf.subarray(0, bLen)); return wcCtlExec(w, op, p, cap, st, bLen, needOut, needSc);
}, WC_CTL_IN_CAP));
export function wcCtl(op, args, lim = ADMQ_MAX_BYTES - 20) {
  const maxB = ADMQ_MAX_BYTES - 20, cap = Number.isFinite(lim) && lim > 0 ? Math.min(lim, maxB) : maxB;
  const nEd = op === 20 && Array.isArray(args[2]) ? args[2].length : 0, needSc = nEd > 5000 ? nEd * 40 + 64 : 0;
  const sr = mvSer(needSc ? [...args.slice(0, 3), needSc] : args, cap);
  const cols = op === 30 && Array.isArray(args[6]) ? args[6].length : 0;
  const needOut = op === 30 ? Math.min(ADMQ_MAX_BYTES, sr.bLen + 32 * (cols + 1) + 64)
    : op === 32 || op === 17 ? Math.min(ADMQ_MAX_BYTES, sr.bLen + 2048)
      : (nEd ? Math.min(ADMQ_MAX_BYTES, nEd * 124 + 256) : 0);
  try { return wcCtlBuf(op, sr.buf, sr.bLen, needOut, needSc); } finally { serFree(sr); }
}
// wcCtl over caller SDK values: serializer input rejects yield null (callers raise their own code); Wasm checks types.
// Inputs cap at 64 KiB (schema 30 / query 32) or 4 KiB, so oversized values fail in O(1) and never grow Wasm memory.
export function wcCtlIn(op, args) {
  try { return wcCtl(op, args, op === 30 || op === 32 ? 65536 : 4096); } catch (e) {
    if (e?.code === 'bad-argument' || (e?.code === 'protocol-error' && e.status)) return null;
    throw e;
  }
}
const wcErrStr = (k, c) => wcCtl(1, [k, c]) ?? 'protocol-error';
const protoErr = (c) => {
  const k = c >= 1 && c <= 16 ? c : 16;
  return dbErr('protocol-error', getWc() ? wcErrStr(1, k) : `admp: (${k})`, k);
};
const raise = (e) => { throw e; };
const throwProtoErr = (c) => raise(protoErr(c));
const isIntIn = (v, lo, hi) => Number.isSafeInteger(v) && v >= lo && v <= hi;
// Caller-list map, one length read: cap (code 12 / bad-argument msg), budget b.r -= 5 + u * n (code 1); null f defers.
export function mapCap(xs, f, cap = ADMP_MAX_LIST_ITEMS, msg = '', b = null, u = 0) {
  const n = Array.isArray(xs) ? xs.length : -1, out = isIntIn(n, 0, cap) ? new Array(n) : null;
  if (!out && !msg && typeof n === 'number' && n > cap) throwProtoErr(12);
  if (!out) throw dbErr('bad-argument', msg || 'admp: list', msg ? 0 : 16);
  if (b && (b.r -= 5 + u * n) < 0) throwProtoErr(1);
  const run = (g) => { for (let i = 0; i < n; i++) if (i in xs) out[i] = g(xs[i]); return out; };
  return f ? run(f) : run;
}
const isByte = (v) => isIntIn(v, 0, 255), isI31 = (v) => isIntIn(v, 0, 0x7fffffff);
const isI32 = (v) => isIntIn(v, -0x80000000, 0x7fffffff), isU32 = (v) => isIntIn(v, 0, 0xffffffff);
export const isI61 = (v) => typeof v === 'bigint' && v >= I61_MIN && v <= I61_MAX;
export const isU60 = (v) => typeof v === 'bigint' && v >= 0n && v <= U60_MAX;
const chkBig = (v, lo, hi, l, d) => {
  if (typeof v !== 'bigint') throw dbErr('bad-argument', `${l}: expected bigint`);
  if (v < lo || v > hi) throw dbErr('bad-argument', `${l}: outside ${d}`); return v;
};
export const assertI61 = (v, l = 'i64') => chkBig(v, I61_MIN, I61_MAX, l, 'signed 61-bit range');
export const assertU60 = (v, l = 'u60') => chkBig(v, 0n, U60_MAX, l, 'unsigned 60-bit range');
export const readU16LE = (b, o) => (b[o] | (b[o + 1] << 8)) >>> 0;
export const writeU16LE = (b, o, v) => { b[o] = v & 0xff; b[o + 1] = (v >>> 8) & 0xff; };
export const readU32LE = (b, o) => (b[o] | (b[o + 1] << 8) | (b[o + 2] << 16) | (b[o + 3] << 24)) >>> 0;
export const writeU32LE = (b, o, v) => {
  b[o] = v & 255; b[o + 1] = (v >>> 8) & 255; b[o + 2] = (v >>> 16) & 255; b[o + 3] = (v >>> 24) & 255;
};
export const writeU64LE = (b, o, v) => {
  const u = BigInt.asUintN(64, BigInt(v));
  writeU32LE(b, o, Number(u & 0xffffffffn) >>> 0); writeU32LE(b, o + 4, Number((u >> 32n) & 0xffffffffn) >>> 0);
};
export const readU64LE = (b, o) => BigInt(readU32LE(b, o)) | (BigInt(readU32LE(b, o + 4)) << 32n);
export function crc32cUpdate(seed, bytes, offset = 0, length = bytes.byteLength - offset, wipe = false) {
  const start = Math.max(0, offset | 0), rem0 = Math.min(bytes.byteLength, start + Math.max(0, length | 0)) - start;
  if (rem0 <= 0) return seed >>> 0;
  const wc = requireWc(); let cur = seed >>> 0;
  for (let pos = start, rem = rem0; rem > 0;) {
    const ch = Math.min(65536, rem);
    cur = wcRun(wc, (w) => {
      wcU8(w, w.ioPtr, ch).set(bytes.subarray(pos, pos + ch)); return w.e.adm_web_crc32c_update(cur, w.ioPtr, ch) >>> 0;
    }, wipe ? ch : 0);
    pos += ch; rem -= ch;
  }
  return cur;
}
export const crc32c = (b, o = 0, l = b.byteLength - o) => crc32cUpdate(0, b, o, l);
const mkErrName = (k, fb) => (v) => (isI32(v) ? wcErrStr(k, v) : fb);
export const errorCodeFromStatus = mkErrName(0, 'protocol-error'), edStateName = mkErrName(6, 'corrupt');
export const durModeToName = mkErrName(4, 'unknown'), durClassToName = mkErrName(5, 'unknown');
export const planErrName = mkErrName(7, 'persist-failed');
const mapWasmErr = (k, def) => (rc, ctx) => {
  const n = Number(rc), [c, m] = wcErrStr(k, isI32(n) ? n : def).split('|'); return dbErr(c, `${ctx}: ${m} (${rc})`, n);
};
export const mapAbiError = mapWasmErr(2, -99), mapSealError = mapWasmErr(3, -999);
const wcCtlI = (k, a, b = 0) => wcCall((w) => w.e.adm_web_ctl_i(k, a, b));
export const admqWasmBudget = (rl, b = ADMP_WASM_TOTAL_CAP) => (!Number.isSafeInteger(rl) || rl < 0
  || !Number.isSafeInteger(b) || b < 0 ? 0
  : wcCtlI(0, Math.min(rl, ADMP_WASM_TOTAL_CAP + 1), Math.min(b, ADMP_WASM_TOTAL_CAP)));
export const admqOpValid = (op) => isI31(op) && wcCtlI(1, op) === 1;
export const admrStatusValid = (s) => isI31(s) && wcCtlI(2, s) === 1;
export const isDurabilityValid = (m, c) => isByte(m) && isByte(c) && wcCtlI(3, m, c) === 1;
export const isWellFormedStr = (s, max = 128) => typeof s === 'string' && utf8LenWithin(s, max) >= 0;
function utf8LenWithin(s, maxB) {
  if (maxB < 0 || s.length > maxB) return -1;
  let n = 0;
  for (let i = 0; i < s.length; i++) {
    const c = s.charCodeAt(i);
    if (c >= 0xd800 && c <= 0xdfff) {
      if (c > 0xdbff || i + 1 >= s.length) return -2;
      const c2 = s.charCodeAt(++i); if (c2 < 0xdc00 || c2 > 0xdfff) return -2;
      n += 4;
    } else n += c < 0x80 ? 1 : c < 0x800 ? 2 : 3;
    if (n > maxB) return -1;
  }
  return n;
}
// Unified zero-closure ADMP value walker: mode 0=serialize, 1=shape+early-stop, 2=snapshot/freeze.
const _serPool = new Uint8Array(65536);
let _serBusy = false;
const serFree = (sr) => { if (sr) { sr.buf.fill(0, 0, sr.endPos); if (sr.pooled) _serBusy = false; } };
// Shape mode stops; others raise (msg ? bad-argument : protocol-error c), recorded in s.e for snapshotArgs.
const serFail = (s, c, msg = '') => s.m !== 1 && raise(s.e = msg ? dbErr('bad-argument', msg, c) : protoErr(c));
function serGrow(s, n) {
  if (s.pos + n > s.end) return serFail(s, 1);
  if (s.pos + n + s.trail > s.buf.byteLength) {
    const nxt = new Uint8Array(Math.min(s.end + s.trail, Math.max(s.buf.byteLength * 2, s.pos + n + s.trail)));
    nxt.set(s.buf.subarray(0, s.pos)); s.buf.fill(0, 0, s.pos);
    if (s.pooled) { _serBusy = false; s.pooled = false; }
    s.buf = nxt;
  }
  return true;
}
function mvWalk(s, x, d, rsv) {
  const m = s.m;
  if (d > ADMP_MAX_DEPTH) return serFail(s, 13);
  if (m < 2 ? s.end - s.pos < rsv + 1 : s.r < 1) return serFail(s, 1);
  if (x === null || typeof x === 'boolean') {
    if (m === 2) { s.r -= 1; return x; }
    if (!serGrow(s, 1)) return false; s.buf[s.pos++] = m ? 0 : (x === null ? 0 : x ? 2 : 1); return true;
  }
  if (typeof x === 'bigint' || typeof x === 'number') {
    const isB = typeof x === 'bigint';
    if (isB ? !isI61(x) : !Number.isFinite(x))
      return serFail(s, isB ? 0 : 10, isB ? 'admp: outside signed 61-bit range' : '');
    if (m === 2) { if (s.r < 9) serFail(s, 1); s.r -= 9; return x; }
    if (m === 1) { if (!serGrow(s, 1)) return false; s.buf[s.pos++] = 0; return true; }
    if (s.end - s.pos < rsv + 9 || !serGrow(s, 9)) throwProtoErr(1);
    s.buf[s.pos++] = isB ? 3 : 4;
    if (isB) writeU64LE(s.buf, s.pos, x); else { f64View.setFloat64(0, x, true); s.buf.set(f64Bytes, s.pos); }
    s.pos += 8; return true;
  }
  if (typeof x === 'string' || x instanceof Uint8Array) {
    const isS = typeof x === 'string', xb = isS ? 0 : x.byteLength;
    const maxB = m === 1 ? (s.left >= 8 ? (s.left & ~7) - 1 : -1) : (m === 2 ? s.r - 5 : s.end - s.pos - rsv - 5);
    const bl = isS ? utf8LenWithin(x, maxB) : (isIntIn(xb, 0, maxB) ? xb : -1);
    if (bl < 0) return serFail(s, bl === -2 ? 11 : 1);
    // Serialize mode writes bytes straight into the wiped walker buffer: no unwiped temporary plaintext copy.
    if (m === 2) { s.r -= 5 + bl; return isS ? x : copyOwned(x, bl, s); }
    if (m === 1) s.left -= (bl + 8) & ~7;
    if (!serGrow(s, m === 1 ? 5 : 5 + bl)) return false;
    s.buf[s.pos++] = isS ? 5 : 6; writeU32LE(s.buf, s.pos, bl); s.pos += 4;
    if (m === 0 && bl > 0) {
      if (isS) te.encodeInto(x, s.buf.subarray(s.pos, s.pos + bl));
      else s.buf.set(new Uint8Array(x.buffer, x.byteOffset, bl), s.pos);
      s.pos += bl;
    }
    return true;
  }
  if (!Array.isArray(x)) return serFail(s, 16, `admp: ${typeof x}`);
  const len = x.length; if (len > ADMP_MAX_LIST_ITEMS) return serFail(s, 12);
  if (len > 0 && d >= ADMP_MAX_DEPTH) return serFail(s, 13);
  if (m === 1) { const nd = 32 + len * 64; if (nd > s.left) return false; s.left -= nd; }
  else if (m === 2) { if (5 + len > s.r) serFail(s, 1); s.r -= 5; }
  else if (5 + len > s.end - s.pos - rsv) throwProtoErr(1);
  const out = m === 2 ? new Array(len) : null;
  if (m < 2) { if (!serGrow(s, 5)) return false; s.buf[s.pos++] = 7; writeU32LE(s.buf, s.pos, len); s.pos += 4; }
  for (let i = 0; i < len; i++) {
    if (m === 2 ? s.r < len - i : (m === 0 && s.end - s.pos < rsv + (len - i))) serFail(s, 1);
    if (!Object.hasOwn(x, i)) return serFail(s, 16, 'admp: sparse array');
    const res = mvWalk(s, x[i], d + 1, m === 0 ? rsv + (len - i - 1) : 0);
    if (m === 2) out[i] = res; else if (!res) return false;
  }
  return m === 2 ? Object.freeze(out) : true;
}
function mvSer(v, lim, lead = 0, trail = 0, shape = false, left = 0) {
  const end = shape ? Math.ceil((lim / 64) * 5) + 64 : lead + lim, pooled = !_serBusy;
  if (pooled) _serBusy = true;
  const s = { m: shape ? 1 : 0, buf: pooled ? _serPool
    : new Uint8Array(Math.min(Math.max(lead + trail + 256, 256), end + trail)), pos: lead, end, trail, left, pooled };
  try {
    if (!mvWalk(s, v, 1, 0)) { s.buf.fill(0, 0, s.buf.length); if (s.pooled) _serBusy = false; return null; }
    return { buf: s.buf, bLen: s.pos - lead, endPos: s.pos, pooled: s.pooled };
  } catch (e) { s.buf.fill(0, 0, s.buf.length); if (s.pooled) _serBusy = false; throw e; }
}
// Short pure-ASCII spans decode without TextDecoder (ASCII is always valid UTF-8); others use the fatal decoder.
function decodeStr(raw, s, n) {
  let j = s;
  if (n <= 32) while (j < s + n && raw[j] < 128) j++;
  const sub = raw.subarray(s, s + n);
  return n <= 32 && j === s + n ? String.fromCharCode.apply(null, sub) : tdFatal.decode(sub);
}
function decodeTrustedMv(raw, off, end = raw.byteLength, depth = 0, copies = null) {
  if (depth > 16 || off < 0 || off >= end) throw dbErr('protocol-error', 'mv OOB');
  const tag = raw[off], p = off + 1;
  if (tag <= 2) return { val: tag === 0 ? null : tag === 2, next: p };
  // Tag 9 (MvU32, web_codec.wasm output only): u32 LE decoded as a JS Number.
  if (tag === 9 && p + 4 <= end) return { val: readU32LE(raw, p), next: p + 4 };
  if (tag === 3 || tag === 4) {
    if (p + 8 > end) throw dbErr('protocol-error', 'mv num OOB');
    if (tag === 3) return { val: BigInt.asIntN(64, readU64LE(raw, p)), next: p + 8 };
    f64Bytes.set(raw.subarray(p, p + 8), 0); return { val: f64View.getFloat64(0, true), next: p + 8 };
  }
  if (tag > 8 || p + 4 > end) throw dbErr('protocol-error', 'mv tag/len');
  const n = readU32LE(raw, p), s = p + 4;
  if (tag === 5 || tag === 6) {
    if (n > end - s) throw dbErr('protocol-error', 'mv span OOB');
    if (tag === 5) return { val: decodeStr(raw, s, n), next: s + n };
    const b = raw.slice(s, s + n); if (copies) copies.push(b); return { val: b, next: s + n };
  }
  if (n > end - s) throw dbErr('protocol-error', 'mv list OOB');
  // Tag 8 (MvRec, web_codec.wasm output only): n (MvStr key, value) pairs decoded into a plain object.
  const items = tag === 8 ? {} : new Array(n); let cur = s;
  for (let i = 0; i < n; i++) {
    let key = i;
    if (tag === 8) {
      // Keys are short MvStr key-blob constants (<= 32 bytes); anything else, or `__proto__`, fails closed.
      const kl = cur + 5 <= end && raw[cur] === 5 ? readU32LE(raw, cur + 1) : 33;
      if (kl < 1 || kl > 32 || kl > end - cur - 5) throw dbErr('protocol-error', 'mv rec key');
      key = decodeStr(raw, cur + 5, kl); cur += 5 + kl;
      if (key === '__proto__') throw dbErr('protocol-error', 'mv rec key');
    }
    const el = decodeTrustedMv(raw, cur, end, depth + 1, copies); items[key] = el.val; cur = el.next;
  }
  return { val: items, next: cur };
}
export const snapshotMv = (v, room = ADMQ_MAX_BYTES - 20) => mvWalk({ m: 2, r: room }, v, 1, 0);
// Only this walk's own raised error keeps its code; any other throw (getter, trap, stale codec error) is bad-arg.
export function snapshotArgs(v) {
  const s = { m: 2, r: ADMQ_MAX_BYTES - 20 };
  try { return mvWalk(s, v, 1, 0); } catch (e) { throw e && e === s.e ? e : dbErr('bad-arg', 'invalid args'); }
}
export function mvHeapCharge(v, cap = ADMP_MAX_HEAP_BYTES) {
  if (!Number.isSafeInteger(cap)) return ADMP_MAX_HEAP_BYTES + 1;
  if (cap < 0) return ADMP_VALUE_CHARGE;
  const eff = Math.min(cap, ADMP_MAX_HEAP_BYTES); if (eff < ADMP_VALUE_CHARGE) return cap + 1;
  const sr = mvSer(v, eff, 10, 9, true, eff - ADMP_VALUE_CHARGE); if (!sr) return cap + 1;
  const { buf, bLen } = sr, tot = bLen + 19;
  try {
    buf[0] = 7; writeU32LE(buf, 1, 2); buf[5] = 6; writeU32LE(buf, 6, bLen);
    buf[10 + bLen] = 3; writeU32LE(buf, 11 + bLen, eff >>> 0); writeU32LE(buf, 15 + bLen, 0);
    const r = Number(wcCtlBuf(29, buf, tot, 0)); return r < 0 ? cap + 1 : r;
  } finally { sr.endPos = Math.max(sr.endPos, tot); serFree(sr); }
}
function encodeMsg(isReq, code, body) {
  const lim = isReq ? ADMQ_MAX_BYTES : ADMR_MAX_BYTES;
  if (isReq ? !admqOpValid(code) : !admrStatusValid(code)) throwProtoErr(6);
  const sr = mvSer(body, lim - 20, 16, 4), { buf, bLen } = sr, tot = bLen + 20;
  try {
    return wcCall((w) => wcWithBuf(w, tot, (p, cap) => {
      wcU8(w, p + 16, bLen).set(buf.subarray(16, 16 + bLen));
      const rc = w.e.adm_web_admp_frame(isReq ? 1 : 0, code, p, bLen, cap);
      if (rc < 0) throwProtoErr(-rc);
      return wcU8(w, p, tot).slice();
    }));
  } finally { serFree(sr); }
}
export const admqEncode = (op, b) => encodeMsg(true, op, b), admrEncode = (st, b) => encodeMsg(false, st, b);
const chkMsgLen = (n, lim) => { if (n > lim) throwProtoErr(1); if (n < ADMP_MIN_BYTES) throwProtoErr(2); };
function decodeMsg(raw, isReq, budget = ADMP_MAX_HEAP_BYTES) {
  if (!(raw instanceof Uint8Array)) throwProtoErr(2);
  const lim = isReq ? ADMQ_MAX_BYTES : ADMR_MAX_BYTES; chkMsgLen(raw.byteLength, lim);
  const snap = toOwnedBytes(raw), n = snap.byteLength; chkMsgLen(n, lim);
  const effB = !Number.isSafeInteger(budget) || budget < 0 ? -1 : Math.min(budget, ADMP_MAX_HEAP_BYTES);
  const rc = wcCall((w) => wcWithBuf(w, n, (p) => {
    wcU8(w, p, n).set(snap); return w.e.adm_web_admp_validate(isReq ? 1 : 0, p, n, effB);
  }));
  if (rc < 0) throwProtoErr(-rc);
  return { code: readU32LE(snap, 12), body: decodeTrustedMv(snap, 16).val };
}
export const admqDecode = (r, b = ADMP_MAX_HEAP_BYTES) => decodeMsg(r, true, b);
export const admrDecode = (r, b = ADMP_MAX_HEAP_BYTES) => decodeMsg(r, false, b);
const chkS = (s, max) => typeof s === 'string' && s.length > 0 && utf8LenWithin(s, max) > 0;
// Ops 4/5 take [kind Number, MvStr] via the wiped mvSer pool; non-string, empty, ill-formed or over-max -> undefined.
const strCtl = (op, k, s, max) => (requireWc(), chkS(s, max) ? wcCtl(op, [k, s]) : undefined);
export const rpcEnum = (k, s) => { const r = strCtl(4, k, s, 64); return r === undefined ? -1 : Number(r); };
export const durModeFromName = (n) => {
  const m = rpcEnum(5, n); if (m < 0) throw dbErr('bad-argument', 'invalid durability mode'); return m;
};
const mkStrChk = (k, max) => (s) => strCtl(5, k, s, max) === true;
export const isValidDbName = mkStrChk(0, 120), isValidEncodedName = mkStrChk(1, 240);
export const isValidEditionId = mkStrChk(2, 16), isValidEditionDir = mkStrChk(3, 19);
export const isValidBootId = mkStrChk(4, 128), isLogFileName = mkStrChk(5, 32);
export const isSegFileName = mkStrChk(6, 32), isEngineFileName = mkStrChk(7, 32);
export const isPostCreateEngineFile = mkStrChk(8, 32);
export function encodeDbName(name) {
  requireWc(); const out = chkS(name, 120) ? wcCtl(6, [name]) : null;
  if (typeof out !== 'string') throw dbErr('bad-argument', 'invalid database name');
  return out;
}
export const isProtectedDbFile = (fn, act = null) => (
  requireWc(), !chkS(fn, 256) ? true : wcCtl(7, [fn, chkS(act, 256) ? act : null]) === true
);
export const parseLogSeq = (f) => (requireWc(), chkS(f, 32) ? wcCtl(8, [f]) : null);
export const segKindFromName = (f) => (requireWc(), chkS(f, 64) ? Number(wcCtl(9, [0n, f, 0n])) : 0);
export const segKindFromAdms = (b, fb = 0) => (
  (requireWc(), !(b instanceof Uint8Array) || b.byteLength < 9 || !isI32(fb))
    ? fb : Number(wcCtl(9, [1n, b.subarray(0, 9), fb]))
);
export function checkAdmlFrame(fb, expLsn = null) {
  requireWc();
  if (!(fb instanceof Uint8Array) || fb.byteLength < 24 || !isI31(fb.byteLength))
    throw dbErr('protocol-error', 'short');
  // Wasm op 10 takes expLsn as null, a u60 bigint, or a non-negative safe-integer Number (else MvNull).
  const r = wcCtlIn(10, [fb.subarray(0, 24), fb.byteLength, expLsn]);
  if (r === null) throw dbErr('bad-argument', 'expLsn');
  if (!r || typeof r !== 'object') throw dbErr('protocol-error', r === -3n ? 'ADML LSN' : 'ADML len');
  return r;
}
// Wasm op 11 checks byte Number mode/cls, edId/encName/bootId (<= 16/240/128 B), and ADMK/ADMT u60 heapBudget >= 1.
function encRec(kind, r) {
  requireWc(); const k3 = kind === 3;
  const out = !r || typeof r !== 'object' ? null : wcCtlIn(11, [kind, k3 ? (r.bootKnown ? 1 : 0) : r.mode,
    k3 ? 0 : r.cls, kind <= 1 ? r.heapBudget : 0n, r.edId, r.encName, k3 ? (r.bootId ?? '') : '']);
  if (!(out instanceof Uint8Array)) throw dbErr('bad-argument', 'invalid record'); return out;
}
// Wasm op 12 answers MvNull unless edId/encName are strings of <= 16/240 UTF-8 bytes.
const decRec = (kind, raw, expEd, expName) => (requireWc(), raw instanceof Uint8Array && raw.byteLength <= 404
  ? wcCtlIn(12, [kind, raw, expEd, expName]) ?? null : null);
export const admkEncode = (r) => encRec(0, r), admkDecode = (b, e, n) => decRec(0, b, e, n);
export const admtEncode = (r) => encRec(1, r), admtDecode = (b, e, n) => decRec(1, b, e, n);
export const admdEncode = (r) => encRec(2, r), admdDecode = (b, e, n) => decRec(2, b, e, n);
export const admfEncode = (r) => encRec(3, r), admfDecode = (b, e, n) => decRec(3, b, e, n);
const isAdmn = (r) => (requireWc(), r instanceof Uint8Array && r.byteLength === ADMN_SLOT_BYTES);
export const parseAdmnSlotHeader = (raw) => (isAdmn(raw) ? wcCtl(13, [raw]) ?? null : null);
export const isAdmnStructurallyValid = (s) => parseAdmnSlotHeader(s) !== null;
export const isSealedManifestSlotBytes = (raw) => isAdmn(raw) && wcCtl(14, [raw]) === true;
export function findManifestSegMeta(raw, segName) {
  return isAdmn(raw) && chkS(segName, 32) ? wcCtl(15, [raw, segName]) ?? null : null;
}
export function verifySegReader(readAt, expLen, expCrc, expKind, expFmt, adrsOnly = false, wipe = false) {
  requireWc(); if (!isI31(expLen) || !isU32(expCrc) || !isByte(expKind) || !isI32(expFmt)) return false;
  return wcCall((w) => {
    const st = w.ioPtr + 196608;
    let rc = w.e.adm_web_seg_verify_init(st, expLen, expCrc >>> 0, expKind, expFmt, adrsOnly ? 1 : 0, w.outPtr);
    while (rc === 1 || rc === 2) {
      const o = wcU8(w, w.outPtr, 8), off = readU32LE(o, 0), need = readU32LE(o, 4);
      if (need > 65536) return false;
      const got = readAt(off, wcU8(w, w.ioPtr, need));
      if (rc === 2) return got === 0; if (got !== need) return false;
      rc = w.e.adm_web_seg_verify_step(st, w.ioPtr, got, w.outPtr);
    }
    return rc === 0;
  }, wipe ? 204800 : 0, wipe ? 16 : 0);
}
export const verifyAdrsFullStructSh = (sh, payLen) => (
  verifySegReader((off, dst) => sh.read(dst, { at: off }), payLen, 0, 2, 1, true, false)
);
export function verifySealedInnerV1(rawPt, expLen, expCrc, expKind = 2) {
  requireWc();
  if (!(rawPt instanceof Uint8Array) || !isIntIn(expLen, ADMS_MIN_BYTES, ADMS_MAX_FILE_BYTES)
      || rawPt.byteLength !== expLen || !isByte(expKind) || !isU32(expCrc)) return false;
  const pt = toOwnedBytes(rawPt);
  try {
    return pt.byteLength === expLen && verifySegReader((o, d) => {
      if (o < 0 || o >= pt.byteLength) return 0;
      const n = Math.min(d.byteLength, pt.byteLength - o); d.set(pt.subarray(o, o + n)); return n;
    }, expLen, expCrc >>> 0, expKind, 1, false, true);
  } finally { pt.fill(0); }
}
export function inspectEditionWasm(expEd, expName, aCls, sCls, m) {
  const { destRv, creRv, stbRv, slot0Rv, slot1Rv, log1Stat, log1HeadRv = null, filesLv } = m;
  if (!isWellFormedStr(expEd, 16) || !isWellFormedStr(expName, 240))
    throw dbErr('bad-argument', 'edition/name len');
  // Wasm op 19 enforces exact record/slot/log-head span lengths; JS only forwards bounded 'ok' payloads.
  let fl = log1Stat?.kind === 'size' ? 256 : 0;
  const rvB = [destRv, creRv, stbRv, slot0Rv, slot1Rv, log1Stat, filesLv, log1HeadRv].map((r, i) => {
    const k = r?.kind, b = k === 'ok' ? r.bytes : null; if (k === 'unreadable') fl |= 1 << i;
    return b instanceof Uint8Array && b.byteLength <= ADMN_SLOT_BYTES ? b : null;
  });
  // Op 5 kind 9 scans the listing in 4096-name chunks (O(1) per chunk call); op 19 takes only the hit flag.
  const names = filesLv?.kind === 'ok' && Array.isArray(filesLv.files) ? filesLv.files : [];
  let hit = false;
  for (let i = 0; i < names.length && !hit; i += 4096) hit = wcCtl(5, [9n, names.slice(i, i + 4096)]) === true;
  const r = wcCtl(19, [expEd, expName, aCls & 0xff, sCls & 0xff, fl, log1Stat?.kind === 'size' ? log1Stat.size : 0,
    ...rvB.slice(0, 5), rvB[7], hit]);
  if (!r) throw dbErr('persist-failed', 'inspect edition');
  return r;
}
export const planEditions = (isOpen, ids) => {
  if (ids.length > WC_IO_CAP) throw dbErr('limit-exceeded', 'editions cap');
  return Number(wcCtl(2, [Boolean(isOpen), Uint8Array.from(ids, (x) => x & 0xff)]));
};
export const planSealLogWindow = (hasN, curE, nxtF, durF) => {
  const r = wcCtl(3, [Boolean(hasN), curE, nxtF, durF]);
  if (!r) throw dbErr('database-corrupt', 'seal window');
  return r;
};
// Wasm ops 21/25 require i32 Numbers (and bigint heap budgets for op 21); op 21 answers MvNull on bad input.
export const planOpenPolicy = (fl, dm, dc, ac, sm = 0, sc = 0, rh = 0n, sh = 0n) => {
  const r = wcCtlIn(21, [fl, dm, dc, ac, sm, sc, rh, sh]);
  if (r == null) throw dbErr('bad-argument', 'planOpenPolicy'); return Number(r);
};
export const checkCkptChunk = (o, c, t, e, mx, d) => Number(wcCtlIn(25, [o, c, t, e, mx, Boolean(d)]) ?? -1);
// Wasm op 26 checks raw Numbers (exact u/rsv/nd, truncated u60-saturated mx/bud); mvSer needs finite values.
export function checkAdmission(u, mx, rsv, bud, nd, s2 = false) {
  const f = (x) => (typeof x !== 'number' || Number.isNaN(x) || x === -Infinity ? null : Math.min(x, 2 ** 60));
  return Number(wcCtl(26, [...[u, mx, rsv, bud, nd].map(f), Boolean(s2)]));
}
export function clampFreeSpace(q, u, w = 0n) {
  requireWc();
  if (typeof q !== 'bigint' || typeof u !== 'bigint' || typeof w !== 'bigint' || q < 0n || u < 0n || w < 0n) return 0n;
  const wC = w > U60_MAX ? U60_MAX : w, d = q - u;
  const a = q <= U60_MAX && u <= U60_MAX ? [q, u] : [d <= 0n ? 0n : d > U60_MAX ? U60_MAX : d, 0n];
  return wcCall((c) => c.e.adm_web_clamp_free(a[0], a[1], wC));
}
// Wasm op 36 resolves role (0/1 bigint or Number), reqSealed (non-bool is unset) and null/1/2 (else invalid) dirs.
export function checkSyncPolicy(dbS, reqS, role, inD, outD) {
  const rs = reqS === true || reqS === false ? reqS : null;
  const r = Number(wcCtlIn(36, [Boolean(dbS), rs, role, inD ?? null, outD ?? null]) ?? -1);
  return r >= 0 ? { ok: true, inDir: r & 255, outDir: r >>> 8 } : { ok: false, rc: r };
}
export const RPC_SPEC = [
  'newId flush stats poll',
  'query:spec search:req vectorSearch:req maintain:args setSegFormat:segFormat syncStep:req syncAbort:peerId',
  'syncSeal:direction:rawAdmc syncOpen:expectedDir:sealedEnv',
];
export function buildRpcDispatch(host, extra = null) {
  const m = Object.assign(Object.create(null), {
    checkCapabilities: () => host.checkCapabilities(), initCodec: (a) => host.initCodec(a),
    create: (a) => host.create(a), open: (a) => host.open(a), close: (a) => host.close(a.dbId),
    setPersisted: (a) => (host.setPersisted(Boolean(a?.persisted)), { persisted: host.persisted }),
    syncPass: (a) => host.syncPass(a.dbId, a.peerId, a.passId, a.budgetRoundTrips),
  });
  const hostOnly = 'syncCreateGroup:groupId syncJoin:groupId unsubscribe:subId write:ops:options get:tableId:pk';
  for (const s of [...RPC_SPEC, hostOnly].join(' ').split(' ')) {
    const [k, ...fs] = s.split(':'); m[k] = (a) => host[k](a.dbId, ...fs.map((f) => a[f]));
  }
  return extra ? Object.assign(m, extra) : m;
}
