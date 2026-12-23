/**
 * Dedicated Worker shell for AlienDB Mobile (Storage Design sections 8, 9; Design section 5.6).
 * Binary codecs, ADMN/ADML/ADMS/ADMB/ADRS verifiers, CRC32C, option/enum/RPC/schema/query/
 * checkpoint/seal-ring/open/durability planners, admission checks, and MvRec result/stats shaping run in
 * Pure-Alien Wasm32 (`web_codec.wasm`).
 */
import * as C from './admp_codec.mjs';
import { OpfsAdapter } from './opfs_adapter.mjs';
import { WasmBridge, WasmSealBridge, profileLevelFromName } from './wasm_bridge.mjs';

export const DEFAULT_MAX_SLOTS = 4, DEFAULT_WORKER_MEMORY_BUDGET = 256 * 1024 * 1024;
export const DEFAULT_DB_HEAP_BUDGET = 16 * 1024 * 1024, DEFAULT_GC_HEADROOM = 1024 * 1024;
export const STATIC_QUARANTINE_OVERHEAD = 8192, BOOTSTRAP_ALLOWANCE = 262144;
export const DESTROY_ALLOWANCE = 262144, BASE_WASM_RUNTIME_OVERHEAD = 2 * 1024 * 1024;
const WEB_CHUNK_BYTES = 1048576, WEB_MAX_SEALED_SEG = 67371192;
const { OP, dbErr, assertI61: i61, assertU60: u60, toOwnedBytes, snapSealCfg, wipeSealCfg, defaultRng, errStr } = C;
const randomU60 = (rng) => (C.readU64LE(rng(8), 0) & C.U60_MAX) || 1n;
const wipeAll = (...xs) => { for (const x of xs) if (x instanceof Uint8Array) x.fill(0); };
const execOk = (br, op, body) => br.exec(op, body, { throwOnError: true }).body;
const yieldTick = () => new Promise((r) => setTimeout(r, 0));
const snapWasm = (s) => (!s ? null : (s instanceof WebAssembly.Module ? s : toOwnedBytes(s)));
const toWasmMod = (s) => (s instanceof WebAssembly.Module ? s : new WebAssembly.Module(toOwnedBytes(s)));
const snapB = (x) => (x instanceof Uint8Array ? toOwnedBytes(x) : x);
const valSc = (v) => (typeof v === 'bigint' ? i61(v, 'val') : snapB(v));
const mapPairs = (xs) => xs.map(([pk, score]) => ({ pk, score }));
export const checkWorkerSyncHandleSupport = (env = globalThis) => C.hasSyncAccessHandle(env);
// Wasm op 30 validates every schema/column field type (enum strings too) and derives maxBytes/range flags/defaults.
const optCol = (v) => (v === undefined ? null : (v ?? 0n));
const encodeTableSchema = (t) => {
  const cols = t?.columns, nc = Array.isArray(cols) ? cols.length : 257;
  const out = nc > 256 ? null : C.wcCtlIn(30, [
    t.id ?? null, t.name ?? null, t.version ?? null, t.pkColumn ?? null, t.syncGranularity ?? 'local',
    t.extraLocalStructs ?? 0n, C.mapCap(cols, (c) => [
      c?.id ?? null, c?.name ?? null, c?.type ?? null, Boolean(c?.nullable), c?.maxBytes ?? null,
      optCol(c?.min), optCol(c?.max),
    ], nc),
  ]);
  if (!Array.isArray(out)) throw dbErr('bad-argument', 'invalid table schema');
  return out;
};
function encodeWriteOp(op) {
  if (!op || typeof op !== 'object') throw dbErr('bad-argument', 'write op');
  const k = C.rpcEnum(2, op.kind); if (k < 1) throw dbErr('bad-argument', 'invalid write op kind');
  const tid = i61(op.tableId, 'tableId');
  if (k <= 2) return [BigInt(k), tid, [i61(op.row.pk, 'pk'), C.mapCap(op.row.values, valSc)]];
  return k === 3 ? [3n, tid, i61(op.pk, 'pk'), C.mapCap(op.patches, ([ci, v]) => [i61(ci, 'c'), valSc(v)])]
    : [4n, tid, i61(op.pk, 'pk')];
}
// Wasm op 32 resolves access/page kinds and validates every tableId/pk/limit/col/budget/aggMode/groupCol as a bigint.
function encodeQuerySpec(spec) {
  const { access: a, page: p, tableId, predicate, sorts, projection, budget, aggMode: amO, aggOps, groupCol } = spec;
  const ak = a ? (a.kind ?? '') : null, pk = p ? (p.kind ?? '') : null, am = amO ?? 0n;
  const nS = sorts == null ? 0 : (Array.isArray(sorts) ? sorts.length : 257);
  const out = nS > 256 ? null : C.wcCtlIn(32, [
    tableId, ak, !a ? null : ak === 'pk' ? [a.pk] : ak === 'pk-range' ? [a.lo, a.hi] : [], null,
    sorts ? C.mapCap(sorts, (s) => [s.col, Boolean(s.desc), Boolean(s.nullsLast)], nS) : null, pk,
    !p ? null : pk === 'all' ? [p.limit] : pk === 'pk-cursor' ? [Boolean(p.hasAfter), p.afterPk, p.limit]
      : pk === 'offset' ? [p.handleId, p.lsn, p.offset, p.limit] : [],
    projection || null, budget ? [budget.maxWork, budget.maxHeap, budget.maxRows] : null, am, null,
    am === 2n ? groupCol : 0n,
  ]);
  if (!Array.isArray(out)) throw dbErr('bad-argument', 'invalid query spec');
  if (predicate != null) out[2] = C.snapshotMv(predicate);
  if (am === 1n || am === 2n) out[8] = aggOps ? C.snapshotMv(aggOps) : [];
  return out;
}
function decodeQueryBody(b) {
  if (!Array.isArray(b)) throw dbErr('protocol-error', 'bad query body');
  const is7 = b.length === 7;
  return {
    handleId: b[0], lsn: b[1], hasMore: is7 ? b[3] : false, nextPk: is7 ? b[4] : 0n, rawBody: b,
    rows: is7 && Array.isArray(b[2]) ? b[2].map(([pk, values]) => ({ pk, values })) : [],
    workCharged: is7 ? b[5] : (b[3] ?? 0n), heapCharged: is7 ? b[6] : (b[4] ?? 0n),
  };
}
const encodeSearchDefs = (defs) => C.mapCap(defs, (sd) => {
  const mf = (f) => (Array.isArray(f) ? [BigInt(f[0]), Number(f[1])] : [BigInt(f.colIdx), Number(f.weight)]);
  return Array.isArray(sd)
    ? [BigInt(sd[0]), BigInt(sd[1]), C.mapCap(sd[2] || [], mf), Boolean(sd[3]), BigInt(sd[4]), Boolean(sd[5])]
    : [BigInt(sd.tableId ?? sd.tid), BigInt(sd.defVersion ?? sd.def_version ?? 1), C.mapCap(sd.fields || [], mf),
      Boolean(sd.hasRank ?? sd.rankHasCol ?? false), BigInt(sd.rankCol ?? sd.rankColIdx ?? 0), Boolean(sd.rankDesc)];
});

export class WorkerAdmission {
  constructor(o = {}) {
    const so = o.staticOverhead ?? STATIC_QUARANTINE_OVERHEAD;
    Object.assign(this, {
      _maxSlots: o.maxSlots ?? DEFAULT_MAX_SLOTS, _totalBudget: o.workerMemoryBudget ?? DEFAULT_WORKER_MEMORY_BUDGET,
      _staticOverhead: so, _usedSlots: 0, _reservedBytes: so,
    });
  }
  get remainingBytes() { return Math.max(0, this._totalBudget - this._reservedBytes); }
  reserve(initB) {
    const rc = C.checkAdmission(this._usedSlots, this._maxSlots, this._reservedBytes, this._totalBudget, initB, false);
    if (rc !== 0) throw dbErr('capacity-exceeded', rc === -1 ? `slots (${this._maxSlots})` : `mem (${initB})`);
    this._usedSlots++; this._reservedBytes += initB;
    let cur = initB, rel = false; const self = this;
    return {
      get bytes() { return cur; }, get released() { return rel; },
      addBytes(ex) {
        if (rel) throw dbErr('handle-poisoned', 'released');
        if (C.checkAdmission(self._usedSlots, self._maxSlots, self._reservedBytes, self._totalBudget, ex, true) !== 0)
          throw dbErr('capacity-exceeded', 'stage 2 budget');
        self._reservedBytes += ex; cur += ex;
      },
      release() {
        if (rel) return;
        rel = true; self._usedSlots = Math.max(0, self._usedSlots - 1);
        self._reservedBytes = Math.max(self._staticOverhead, self._reservedBytes - cur); cur = 0;
      },
    };
  }
}
for (const k of ['maxSlots', 'usedSlots', 'reservedBytes'])
  Object.defineProperty(WorkerAdmission.prototype, k, { get() { return this[`_${k}`]; } });

export class AlienDBWorkerHost {
  constructor(options = {}) {
    const o = options ?? {}, rb = o.randomBytes ?? defaultRng;
    if (o.codecWasmBytes) C.initWebCodec(o.codecWasmBytes);
    const reqB = o.reqBufBytes ?? C.ADMQ_MAX_BYTES, respB = o.respBufBytes ?? C.ADMR_MAX_BYTES;
    Object.assign(this, {
      _randomBytes: rb, _reqBufBytes: reqB, _respBufBytes: respB,
      _runtimeOverhead: BASE_WASM_RUNTIME_OVERHEAD + reqB + respB,
      adapter: o.adapter ?? new OpfsAdapter({ storage: o.storage, locks: o.locks, randomBytes: rb, nowMs: o.nowMs,
        durabilityClass: o.durabilityClass }),
      admission: new WorkerAdmission({ maxSlots: o.maxSlots, workerMemoryBudget: o.workerMemoryBudget }),
      _bridgeFactory: o.bridgeFactory ?? ((mod, opts) => new WasmBridge(mod, opts)),
      _compiledModules: new Map(), _fetchedModules: new Map(), _persisted: Boolean(o.persisted),
      _workerEnv: o.workerEnv ?? globalThis,
      _enforceSyncHandleProbe: o.enforceSyncHandleProbe ?? !(o.storage || o.adapter),
      _nextDbHandle: 1, _nextIncarnation: 1n, _openDbs: new Map(), _droppedLateReports: 0,
      _classProbeCount: 0, _codecInitPromise: null, _codecFetchTried: false,
    });
    if (o.wasmModules) for (const k of Object.keys(o.wasmModules)) this.registerWasmModule(k, o.wasmModules[k]);
  }
  get openDbCount() { return this._openDbs.size; }
  setPersisted(v) { this._persisted = Boolean(v); }
  initCodec(o = {}) {
    return this._ensureWebCodec(snapWasm(o?.codecWasmBytes), o?.codecWasmUrl, o?.wasmUrl).then((a) => ({ active: a }));
  }
  registerWasmModule(p, src) { this._compiledModules.set(p, toWasmMod(src)); }
  checkCapabilities() {
    if (this._enforceSyncHandleProbe && !checkWorkerSyncHandleSupport(this._workerEnv))
      throw dbErr('unsupported-platform', 'OPFS sync handle unavailable');
    return { opfsSyncHandle: true };
  }
  async _fetchBytes(url, errCode, label) {
    let r; try { r = await fetch(url); } catch (e) { throw dbErr(errCode, `fetch ${label}: ${errStr(e)}`); }
    if (!r.ok) throw dbErr(errCode, `fetch ${label} (${r.status})`);
    return toOwnedBytes(await r.arrayBuffer());
  }
  async _ensureWebCodec(bytes, urlOpt, wasmUrl) {
    if (bytes) { C.initWebCodec(bytes); return true; }
    if (C.hasWebCodec()) return true;
    const exp = urlOpt != null;
    if ((!exp && this._codecFetchTried) || this._codecInitPromise) return this._codecInitPromise ?? false;
    let url = exp ? String(urlOpt) : null;
    if (!exp && typeof fetch === 'function') {
      try {
        const b = globalThis.location?.href || import.meta.url;
        url = wasmUrl ? new URL('web_codec.wasm', new URL(String(wasmUrl), b)).href
          : new URL('./dist/web_codec.wasm', import.meta.url).href;
      } catch { url = null; }
    }
    if (!url) { this._codecFetchTried = true; return false; }
    return await (this._codecInitPromise = (async () => {
      try { C.initWebCodec(await this._fetchBytes(url, 'unsupported-platform', 'web_codec.wasm')); return true; }
      catch (e) {
        if (exp) throw e instanceof C.AlienDBError ? e : dbErr('unsupported-platform', `codec: ${errStr(e)}`);
        this._codecFetchTried = true; return false;
      } finally { this._codecInitPromise = null; }
    })());
  }
  _createBridge(mod, expLvl) {
    const o = { reqBufBytes: this._reqBufBytes, respBufBytes: this._respBufBytes, expectedProfileLevel: expLvl };
    const br = this._bridgeFactory(mod, o);
    if (br.profileLevel !== expLvl) { br.dispose(); throw dbErr('unsupported-profile', `lvl ${br.profileLevel}`); }
    return br;
  }
  async _resolveMod(key, bytes, url, errCode, label, cache = true, store = this._compiledModules) {
    if (bytes) return toWasmMod(bytes);
    if (store.has(key)) return store.get(key);
    if (!url) return null;
    const mod = new WebAssembly.Module(await this._fetchBytes(String(url), errCode, label));
    if (cache) store.set(key, mod); return mod;
  }
  async _resolveWasm(p = 'core', bytes, urlOpt) {
    if (bytes) return toWasmMod(bytes);
    if (this._compiledModules.has(p)) return this._compiledModules.get(p);
    const u = urlOpt ?? (typeof fetch === 'function' ? new URL(`./dist/profile_${p}.wasm`, import.meta.url).href : '');
    const mod = u ? await this._resolveMod(String(u), null, u, 'unsupported-platform',
      `profile_${p}.wasm`, true, this._fetchedModules) : null;
    if (!mod) throw dbErr('unsupported-platform', `no wasm for ${p}`);
    return mod;
  }
  async _resolveSealBridge(bytes, urlOpt) {
    const key = !bytes && urlOpt ? `seal:${String(urlOpt)}` : 'seal';
    const mod = await this._resolveMod(key, bytes, urlOpt, 'unsupported-profile', 'profile_seal.wasm', false);
    if (!mod) throw dbErr('unsupported-profile', 'seal wasm not provided');
    const b = new WasmSealBridge(mod); this._compiledModules.set(key, mod); return b;
  }
  _withSalts(n, fn) {
    if (typeof globalThis.crypto?.getRandomValues !== 'function') throw dbErr('unsupported-platform', 'crypto rng');
    const xs = new Array(n);
    try {
      for (let i = 0; i < n; i++) {
        let s = null;
        for (let t = 0; t < 8 && !s; t++) { const b = defaultRng(24); if (b.some((x) => x !== 0)) s = b; }
        if (!s) throw dbErr('internal-error', 'zero salt'); xs[i] = s;
      }
      return fn(xs);
    } finally { wipeAll(...xs); }
  }
  _requireSeal(db, msg = 'database not opened with ADME v1 seal') {
    if (!db.sealed || !db.sealBridge || db.sealKr < 1n) throw dbErr('unsupported-profile', msg);
  }
  _teardownSeal(db) {
    if (!db) return;
    wipeAll(db.activeLogSalt);
    if (Array.isArray(db.sealLogs)) { for (const l of db.sealLogs) wipeAll(l?.salt); db.sealLogs = []; }
    if (db.sealBridge) {
      if (db.sealKr >= 1n) db.sealBridge.closeKeyring(db.sealKr);
      db.sealKr = 0n; db.sealBridge.dispose(); db.sealBridge = null;
    }
    db.sealed = false;
  }
  _recSealLog(logs, seq, salt, fl, el) {
    const i = logs.findIndex((e) => e.seq === seq), ent = { seq, salt: salt.slice(), firstLsn: fl, replayEndLsn: el };
    if (i >= 0) logs[i] = ent; else { logs.push(ent); if (logs.length > 16) logs.shift(); }
  }
  _sealLogAndMan(sb, kr, seq, hdrB, manB, prevLogs = null) {
    const firstLsn = hdrB.byteLength >= 36 ? C.readU64LE(hdrB, 24) : 1n;
    return this._withSalts(2, ([lS, mS]) => {
      const hdrW = sb.sealLogHeader(kr, seq, firstLsn, lS);
      const nl = prevLogs ? prevLogs.map((e) => ({ ...e, salt: e.salt.slice() })) : [];
      this._recSealLog(nl, seq, lS, firstLsn, 0n); let manW;
      try { manW = sb.sealManifest(kr, manB, mS, nl); } finally { for (const e of nl) wipeAll(e.salt); }
      return { hdrW, manW, firstLsn, salt: lS.slice() };
    });
  }
  _probeCls(dm) {
    if (dm === C.DUR_MODE_NONE) return C.DUR_CLASS_NONE;
    this._classProbeCount++; return this.adapter.durabilityClass;
  }
  async _withSetup(options, fn) {
    this.checkCapabilities(); let sealSnap = null;
    try {
      const o = options ?? {}, cS = snapWasm(o.codecWasmBytes), wS = snapWasm(o.wasmBytes);
      const sS = snapWasm(o.sealWasmBytes); sealSnap = snapSealCfg(o.seal);
      await this._ensureWebCodec(cS, o.codecWasmUrl, o.wasmUrl);
      return await fn(o, wS, sS, sealSnap);
    } finally { wipeSealCfg(sealSnap); }
  }
  create(options) {
    return this._withSetup(options, async (o, wasmSrc, sealSrc, sealSnap) => {
      const {
        name, tables, schemaVersion: sv = 1n, durabilityMode: dm = 'normal',
        heapBudget: hb = BigInt(DEFAULT_DB_HEAP_BUDGET), gcHeadroom: gc = BigInt(DEFAULT_GC_HEADROOM),
        replicaId: rid = randomU60(this._randomBytes), structs, profile = 'core', wasmUrl, sealWasmUrl,
      } = o;
      i61(sv, 'sv');
      const expLvl = profileLevelFromName(profile), cr = C.wcCtlIn(33, [profile, dm, hb, gc, rid]);
      if (!Array.isArray(cr)) throw dbErr('bad-argument', 'invalid create options');
      const mode = Number(cr[1]), cls = this._probeCls(mode);
      const rsv = this.admission.reserve(this._runtimeOverhead + BOOTSTRAP_ALLOWANCE + Number(hb));
      let br = null, sb = null, kr = 0n;
      try {
        await this.adapter.sampleFreeSpace(true);
        br = this._createBridge(await this._resolveWasm(profile, wasmSrc, wasmUrl), expLvl);
        const req = [C.mapCap(tables, encodeTableSchema), sv, BigInt(mode), BigInt(cls), hb, gc, rid,
          this._randomBytes(8), this._nextIncarnation++];
        if (structs?.length) req.push(C.mapCap(structs, (s) => [
          i61(s.id, 'i'), i61(s.defVersion, 'v'), i61(s.kind, 'k'), s.available !== false,
        ]));
        let [genB, log1B, man0B] = execOk(br, OP.CREATE, req);
        if (sealSnap) {
          sb = await this._resolveSealBridge(sealSrc, sealWasmUrl); kr = sb.openKeyring(sealSnap);
          const gk = C.segKindFromAdms(genB, 1);
          genB = this._withSalts(1, ([gS]) => sb.sealSegment(kr, gk, 'genesis.adms', gS, genB, 65536));
          const lm = this._sealLogAndMan(sb, kr, 1n, log1B, man0B);
          log1B = lm.hdrW; man0B = lm.manW; wipeAll(lm.salt);
        }
        const { edId } = await this.adapter.createEdition(
          name, { genesisBytes: genB, log1HeaderBytes: log1B, manifest0Bytes: man0B }, { mode, cls, heapBudget: hb },
        );
        return { created: true, editionId: edId, manifestGeneration: 1n, persisted: this._persisted };
      } finally {
        if (sb) { if (kr >= 1n) sb.closeKeyring(kr); sb.dispose(); }
        if (br) br.dispose(); rsv.release();
      }
    });
  }
  async destroy(name, opts = null) {
    this.checkCapabilities();
    await this._ensureWebCodec(snapWasm(opts?.codecWasmBytes), opts?.codecWasmUrl);
    const rsv = this.admission.reserve(DESTROY_ALLOWANCE);
    try { await this.adapter.destroyDatabase(name); } finally { rsv.release(); }
  }
  async _publishWritableOpen(br, ctx, openOut, sealSt, dm, dc, hb, reqWr, toRo) {
    const [, , tgtSlot, manB, newLog, newHdr, newlyObs] = openOut.endBody;
    try { await this.adapter.runCreationBarrierAndStabilize(ctx); }
    catch (e) { if (ctx.isUnstable || reqWr) throw e; await toRo(); return { fallbackRo: true }; }
    const sess = ctx.createSession(dm, dc, hb), doFl = dm !== C.DUR_MODE_NONE, newGen = openOut.selGen + 1n;
    let pSeq = 0n, pFirst = 0n, pSalt = null;
    try {
      let hdrW = newHdr, manW = manB;
      if (sealSt) {
        pSeq = C.parseLogSeq(newLog) ?? 0n;
        const lm = this._sealLogAndMan(sealSt.bridge, sealSt.kr, pSeq, newHdr, manB, sealSt.logs);
        hdrW = lm.hdrW; manW = lm.manW; pFirst = lm.firstLsn; pSalt = lm.salt;
      }
      await sess.writeFile(newLog, hdrW, { pin: true, truncate: true });
      if (doFl) await sess.flushFile(newLog);
      await sess.writeManifestSlot(Number(tgtSlot), manW, doFl);
      if (sealSt && pSalt) {
        this._recSealLog(sealSt.logs, pSeq, pSalt, pFirst, 0n);
        sealSt.activeLogSeq = pSeq; sealSt.activeLogSalt = pSalt.slice(); sealSt.activeLogOffset = 100n;
        wipeAll(pSalt); pSalt = null;
      }
    } catch (e) { wipeAll(pSalt); sess.closeHandles(); if (reqWr) throw e; await toRo(); return { fallbackRo: true }; }
    try {
      execOk(br, OP.MANIFEST_PUBLISHED, [newGen]);
      await sess.pinFile('manifest.0', false); await sess.pinFile('manifest.1', false);
      await sess.setActiveLog(newLog, false);
      if (Array.isArray(newlyObs)) await this._deleteObsoleteFiles(sess, newLog, newlyObs);
      return { fallbackRo: false, session: sess, activeLogName: newLog, finalManifestGen: newGen };
    } catch (e) { sess.closeHandles(); throw e; }
  }
  async _openPrepareSeal(ctx, sealSnap, sealSrc, sealWasmUrl) {
    let s0 = ctx.slot0Bytes, s1 = ctx.slot1Bytes;
    if (!sealSnap) {
      if (C.isSealedManifestSlotBytes(s0) || C.isSealedManifestSlotBytes(s1))
        throw dbErr('unsupported-profile', 'sealed db requires seal key');
      return { s0, s1, sb: null, kr: 0n, sealSt: null };
    }
    const sb = await this._resolveSealBridge(sealSrc, sealWasmUrl); let kr = 0n;
    try {
      kr = sb.openKeyring(sealSnap);
      const pk = sb.selectAndOpenManifest(kr, sealSnap.minGeneration ?? 0n, s0, s1);
      const sealSt = {
        bridge: sb, kr, cutLsn: pk.cutLsn, durableFrontier: pk.durableFrontier, logs: pk.logs,
        activeLogSeq: 0n, activeLogSalt: new Uint8Array(24), activeLogOffset: 100n,
      };
      s0 = pk.selectedSlot === 0 ? pk.unsealedSlot : new Uint8Array(0);
      s1 = pk.selectedSlot === 1 ? pk.unsealedSlot : new Uint8Array(0);
      return { s0, s1, sb, kr, sealSt };
    } catch (e) { if (kr >= 1n) sb.closeKeyring(kr); sb.dispose(); throw e; }
  }
  open(options) {
    return this._withSetup(options, async (o, wasmSrc, sealSrc, sealSnap) => {
      const {
        name, expectedSchemaVersion: sv = 1n, requireWritable: reqWr = false,
        gcHeadroom: gc = BigInt(DEFAULT_GC_HEADROOM), profile = 'core', wasmUrl, openVerify, segFormat,
        sealWasmUrl, searchDefs,
      } = o;
      i61(sv, 'sv'); u60(gc, 'gc');
      // Wasm op 34 takes openVerify as an enum string or safe Number, segFormat as a Number or 1n/2n, gc as u60 bigint,
      // and answers the OPEN_BEGIN [openVerify, segFormat] tail ([] when both are 0).
      const expLvl = profileLevelFromName(profile);
      const obTail = C.wcCtlIn(34, [profile, openVerify ?? null, segFormat ?? null, Boolean(sealSnap), gc]);
      if (!Array.isArray(obTail)) throw dbErr('bad-arg', 'invalid open options');
      const rsv = this.admission.reserve(this._runtimeOverhead + BOOTSTRAP_ALLOWANCE);
      let ctx = null, br = null, sess = null, ok = false, sb = null, kr = 0n, sealSt = null;
      try {
        ctx = await this.adapter.openPrepare(name);
        const { mode: dm, cls: dc } = ctx.rec, aCls = this._probeCls(dm);
        const pol0 = C.planOpenPolicy((ctx.quarantined ? 1 : 0) | (ctx.isUnstable ? 2 : 0), dm, dc, aCls);
        if (pol0 === -2) throw dbErr('durability-unavailable', 'unstable requires writable');
        const sr = await this._openPrepareSeal(ctx, sealSnap, sealSrc, sealWasmUrl); ({ sb, kr, sealSt } = sr);
        const mod = await this._resolveWasm(profile, wasmSrc, wasmUrl);
        const selectMan = (b) => {
          const sel = execOk(b, OP.OPEN_SELECT, [sr.s0, sr.s1]), [, , mB, cB, hb] = sel[0];
          if (C.planOpenPolicy(4, dm, dc, aCls, Number(mB), Number(cB), ctx.rec.heapBudget, hb) === -1)
            throw dbErr('database-corrupt', 'manifest mismatch');
          return { sel, hb };
        };
        br = this._createBridge(mod, expLvl);
        const { sel, hb } = selectMan(br); rsv.addBytes(Number(hb));
        const freeB = await this.adapter.sampleFreeSpace(true); let inc = this._nextIncarnation++;
        const cOpts = {
          expectedSchemaVersion: sv, adapterClass: aCls, freeBytes: freeB,
          gcHeadroom: gc, sealState: sealSt, searchDefs: searchDefs ?? null, obTail,
        };
        const out = await this._continueOpen(br, ctx, sel, {
          ...cOpts, requireWritable: Boolean(reqWr || ctx.isUnstable), adapterWritable: pol0 === 1, incarnation: inc,
        });
        const [wr, deg, , , , , , needFence] = out.endBody;
        const st = {
          ro: !wr, deg: Boolean(deg), log: `log-${out.activeLogSeq}.adml`, lsn: out.finalLsn, gen: out.selGen,
        };
        const toRo = async () => {
          if (sess) sess.closeHandles(); br.dispose();
          const b2 = this._createBridge(mod, expLvl), i2 = this._nextIncarnation++;
          try {
            const roOut = await this._continueOpen(b2, ctx, selectMan(b2).sel, {
              ...cOpts, requireWritable: false, adapterWritable: false, incarnation: i2,
            });
            br = b2; inc = i2; st.ro = st.deg = true; st.lsn = roOut.finalLsn;
            st.gen = roOut.selGen; st.log = `log-${roOut.activeLogSeq}.adml`; sess = ctx.createSession(dm, dc, hb);
          } catch (e) { b2.dispose(); throw e; }
        };
        if (!wr) {
          if (ctx.isUnstable) throw dbErr('capacity-exceeded', 'refused writable for unstable');
          sess = ctx.createSession(dm, dc, hb);
        } else {
          const pub = await this._publishWritableOpen(br, ctx, out, sealSt, dm, dc, hb, reqWr, toRo);
          if (!pub.fallbackRo) { sess = pub.session; st.log = pub.activeLogName; st.gen = pub.finalManifestGen; }
        }
        const dbId = `db-${this._nextDbHandle++}`;
        const ledger = new Map([[st.log, { appendedLsn: st.lsn, flushedLsn: st.lsn }]]);
        sess.onLogFlushed = (fn) => {
          const l = ledger.get(fn); if (l && l.appendedLsn > l.flushedLsn) l.flushedLsn = l.appendedLsn;
        };
        const meta = {
          dbId, name, profile, readOnly: st.ro, durabilityDegraded: st.deg,
          manifestGeneration: st.gen, persisted: this._persisted,
        };
        const rec = {
          ...meta, incarnation: inc, durMode: dm, durClass: dc, heapBudget: hb, bridge: br, session: sess,
          reservation: rsv, activeLogName: st.log, nextCkptId: (out.maxCkptId ?? 0n) + 1n,
          hasMoreObsolete: out.hasMoreObsolete, logLedger: ledger, inFlightStorageOps: new Set(),
          pendingQueue: [], pendingHead: 0, pendingCancelTokens: new Map(), running: false, subscriptions: new Map(),
          trapped: false, draining: false, drainPromise: null, closing: false, closePromise: null, closed: false,
          sealed: Boolean(sealSt), sealBridge: sealSt?.bridge ?? null, sealKr: sealSt?.kr ?? 0n,
          sealLogs: sealSt?.logs ?? [], activeLogSeq: sealSt ? sealSt.activeLogSeq : (C.parseLogSeq(st.log) ?? 0n),
          activeLogSalt: sealSt?.activeLogSalt ?? new Uint8Array(0), activeLogOffset: sealSt?.activeLogOffset ?? 0n,
        };
        this._openDbs.set(dbId, rec);
        if (!st.ro && needFence) {
          try { await this.maintainCheckpoint(dbId); meta.manifestGeneration = rec.manifestGeneration; }
          catch (e) { this._openDbs.delete(dbId); throw e; }
        }
        ok = true; return meta;
      } finally {
        if (!ok) {
          this._teardownSeal({
            activeLogSalt: sealSt?.activeLogSalt, sealLogs: sealSt?.logs, sealBridge: sb, sealKr: kr,
          });
          try { if (sess) await sess.close(); else if (ctx) await ctx.release(); }
          finally { if (br) br.dispose(); rsv.release(); }
        }
      }
    });
  }
  async _readReq(dir, fn, opts = null) {
    const rv = await this.adapter._readFileVal(dir, fn, opts);
    if (rv.kind !== 'ok') throw dbErr(rv.kind === 'absent' ? 'database-corrupt' : 'persist-failed', `load ${fn}`);
    return rv;
  }
  _loadChunked(br, nm, total, readFn) {
    for (let off = 0; off < total;) {
      const ch = readFn(off, Math.min(WEB_CHUNK_BYTES, total - off));
      if (!ch?.length) throw dbErr('persist-failed', `chunk ${nm}`);
      execOk(br, OP.LOAD_CHUNK, [nm, BigInt(off), BigInt(total), ch, false]); off += ch.length;
    }
  }
  async _loadOpenSeg(br, edDir, seg, sealSt) {
    const nm = seg[1], expL = Number(seg[2] ?? 0n);
    if (!sealSt && expL > WEB_CHUNK_BYTES) {
      const rd = await this.adapter._openChunkReader(edDir, nm);
      if (rd.kind !== 'ok') throw dbErr(rd.kind === 'absent' ? 'database-corrupt' : 'persist-failed', `open ${nm}`);
      try {
        if (rd.totalSize !== expL) throw dbErr('database-corrupt', `${nm} size`);
        this._loadChunked(br, nm, expL, (o, n) => rd.readAt(o, n));
      } finally { rd.close(); }
      return;
    }
    const opts = sealSt
      ? { maxBytes: WEB_MAX_SEALED_SEG } : (expL > 0 ? { exactBytes: expL } : { maxBytes: WEB_CHUNK_BYTES });
    const rv = await this._readReq(edDir, nm, opts);
    if ((!sealSt && expL > 0 && rv.actualSize !== expL) || (sealSt && rv.actualSize > WEB_MAX_SEALED_SEG))
      throw dbErr('database-corrupt', `${nm} size`);
    let sb = rv.bytes;
    if (sealSt) {
      sb = sealSt.bridge.openSegment(sealSt.kr, C.segKindFromName(nm), nm, sb);
      if (sb.byteLength < 8 || C.wcCtl(18, [sb.subarray(0, 8), sb.byteLength]) !== true)
        throw dbErr('database-corrupt', `${nm} inner ADMS`);
      if (sb.length > WEB_CHUNK_BYTES) {
        this._loadChunked(br, nm, sb.length, (o, n) => sb.subarray(o, o + n)); return;
      }
    }
    execOk(br, OP.LOAD, [0n, nm, sb, false]);
  }
  async _continueOpen(br, ctx, selBody, opts) {
    const {
      expectedSchemaVersion, requireWritable, adapterWritable, adapterClass, freeBytes, gcHeadroom,
      incarnation, sealState = null, searchDefs = null, obTail = [],
    } = opts;
    const [hdr, , actSeq, , segs, logs] = selBody, [, selGen] = hdr;
    execOk(br, OP.OPEN_BEGIN, [
      expectedSchemaVersion, requireWritable, adapterWritable,
      BigInt(adapterClass), freeBytes, gcHeadroom, incarnation, ...obTail,
    ]);
    const engFiles = [];
    for await (const [fn] of ctx.ed.edDir.entries()) if (C.isEngineFileName(fn)) engFiles.push(fn);
    let [maxSeq, maxCk, , , suspects, moreObs] = execOk(br, OP.INSPECT, [engFiles, [], 64n]);
    while (Array.isArray(suspects) && suspects.length > 0) {
      const samps = [];
      for (const sn of suspects) {
        const seq = C.parseLogSeq(sn); if (seq === null) throw dbErr('database-corrupt', `suspect ${sn}`);
        const rv = await this.adapter._readFileVal(ctx.ed.edDir, sn);
        if (rv.kind !== 'ok') throw dbErr('persist-failed', `read ${sn}`);
        let raw = rv.bytes;
        if (sealState && raw.byteLength >= 100 && sealState.bridge.isSealedMagic(raw))
          try { raw = sealState.bridge.checkHigherUnlistedLog(sealState.kr, seq, raw); } catch {}
        samps.push([seq, raw]);
      }
      [maxSeq, maxCk, , , suspects, moreObs] = execOk(br, OP.INSPECT, [null, samps, 64n]);
    }
    if (Array.isArray(searchDefs) && searchDefs.length > 0) execOk(br, OP.OPEN_DEFS, encodeSearchDefs(searchDefs));
    for (const seg of segs) await this._loadOpenSeg(br, ctx.ed.edDir, seg, sealState);
    for (const lg of logs) {
      const ln = lg[1]; let lb = (await this._readReq(ctx.ed.edDir, ln)).bytes;
      if (sealState) {
        const lseq = C.parseLogSeq(ln) ?? 0n, ls = sealState.logs;
        const w = C.wcCtl(23, [lseq, ls.map((e) => [e.seq, e.firstLsn, e.replayEndLsn]), sealState.durableFrontier]);
        if (!Array.isArray(w)) throw dbErr('database-corrupt', `sealed log ${ln}`);
        const ent = ls[Number(w[3])];
        lb = sealState.bridge.unsealLog(
          sealState.kr, lseq, ent.salt, ent.firstLsn, sealState.cutLsn, w[0], w[1], w[2], 1000000, lb,
        );
      }
      execOk(br, OP.LOAD, [1n, ln, lb, false]);
    }
    const [finalLsn] = execOk(br, OP.LOAD, [0n, '', new Uint8Array(0), true]);
    return {
      selGen, activeLogSeq: actSeq, maxCkptId: maxCk, finalLsn, hasMoreObsolete: Boolean(moreObs),
      endBody: execOk(br, OP.OPEN_END, [maxSeq + 1n, this._randomBytes(8)]),
    };
  }
  _isTrap(db, e) {
    return (e instanceof C.AlienDBError && Boolean(e.details?.trapped))
      || Boolean(db?.bridge?.trapped) || Boolean(db?.sealBridge?.trapped);
  }
  async _deleteObsoleteFiles(sess, actLog, files) {
    let del = 0n; if (!Array.isArray(files)) return del;
    for (const f of files) {
      if (C.isProtectedDbFile(f, actLog)) continue;
      let sz = 0n;
      try { const sv = await this.adapter._statFileVal(sess.edDir, f); if (sv.kind === 'size') sz = BigInt(sv.size); }
      catch {}
      try { await sess.deleteFile(f); del += sz; } catch {}
    }
    return del;
  }
  _emitDurLost(db, ln, fL, tL) {
    const l = db.logLedger.get(ln), ev = C.wcCtl(24, [l?.lostReportedLsn ?? 0n, fL, tL, ln]);
    if (!ev) return;
    if (l) l.lostReportedLsn = ev.toLsn;
    for (const sub of db.subscriptions.values()) { try { sub.emit(ev); } catch {} }
  }
  trackStorageOp(id, p) {
    const db = this._openDbs.get(id); if (!db) return p;
    db.inFlightStorageOps.add(p); const rm = () => db.inFlightStorageOps.delete(p); p.then(rm, rm); return p;
  }
  deliverStorageReport(id, inc, op, body) {
    const db = this._openDbs.get(id);
    if (!db || db.incarnation !== inc || db.trapped || db.closed || !db.bridge) {
      this._droppedLateReports++; return null;
    }
    return this._execEngine(db, op, body);
  }
  _tryDel(db, id, inc, op, body) {
    try { return this.deliverStorageReport(id, inc, op, body); }
    catch (e) { if (this._isTrap(db, e)) throw e; return null; }
  }
  _enqueue(id, taskFn, { allowClosing = false, cancelToken = null } = {}) {
    const db = this._openDbs.get(id);
    if (!db || db.trapped || db.draining || db.closed || (!allowClosing && db.closing))
      return Promise.reject(dbErr('handle-poisoned', 'handle closed'));
    return new Promise((resolve, reject) => {
      const it = { taskFn, resolve, reject, cancelToken, cancelled: false }; db.pendingQueue.push(it);
      if (cancelToken != null) {
        let s = db.pendingCancelTokens.get(cancelToken);
        if (!s) { s = new Set(); db.pendingCancelTokens.set(cancelToken, s); }
        s.add(it);
      }
      if (!db.running) this._pumpQueue(db);
    });
  }
  cancelCheckpoint(id, tok) {
    if (tok == null) return false;
    const db = this._openDbs.get(id); if (!db) return false;
    if (db.activeCancelToken === tok) { db.activeCancelObserved = true; return true; }
    const s = db.pendingCancelTokens.get(tok); if (!s || !s.size) return false;
    for (const it of s) it.cancelled = true;
    db.pendingCancelTokens.delete(tok); return true;
  }
  _dequeue(db) {
    const it = C.takeHead(db, 'pendingQueue', 'pendingHead');
    if (it.cancelToken != null) {
      const s = db.pendingCancelTokens.get(it.cancelToken);
      if (s) { s.delete(it); if (!s.size) db.pendingCancelTokens.delete(it.cancelToken); }
    }
    return it;
  }
  async _pumpQueue(db) {
    db.running = true;
    while (db.pendingHead < db.pendingQueue.length && !db.trapped && !db.closed) {
      const it = this._dequeue(db);
      if (it.cancelled) { it.reject(dbErr('aborted', 'checkpoint cancelled')); continue; }
      db.activeCancelToken = it.cancelToken ?? null; db.activeCancelObserved = false;
      try { it.resolve(await it.taskFn(db)); } catch (e) {
        it.reject(e);
        if (e instanceof C.AlienDBError && e.details?.trapped) { this._startTrapDrain(db); break; }
      } finally { db.activeCancelToken = null; db.activeCancelObserved = false; }
    }
    db.running = false;
  }
  _execEngine(db, op, body) {
    if (db.trapped || db.closed || !db.bridge) throw dbErr('handle-poisoned', 'handle closed');
    const r = db.bridge.exec(op, body, { throwOnError: false });
    if (r.status !== 0) {
      const c = C.errorCodeFromStatus(r.status);
      if (c === 'storage-full' || c === 'maintenance-required') this.adapter.invalidateSpaceSample();
      throw dbErr(c, typeof r.body === 'string' ? r.body : `engine ${r.status}`, r.status);
    }
    return r.body;
  }
  async _flushPendingLogs(db, { allowDuringDrain = false, recordErr = false } = {}) {
    let first = null;
    for (const [ln, l] of db.logLedger.entries()) {
      if (l.appendedLsn <= l.flushedLsn) continue;
      const fL = l.flushedLsn + 1n, tL = l.appendedLsn;
      try {
        await db.session.flushFile(ln, allowDuringDrain ? { allowDuringDrain: true } : undefined); l.flushedLsn = tL;
      } catch {
        this._emitDurLost(db, ln, fL, tL);
        if (recordErr && !first)
          first = dbErr('durability-lost', `flush ${ln}`, 0, { logName: ln, fromLsn: fL, toLsn: tL });
      }
    }
    return first;
  }
  async _teardownDb(db, reason, closeFirst = false) {
    db.closed = true;
    try {
      if (reason) {
        for (const s of db.subscriptions.values()) { try { s.end(reason); } catch {} }
        db.subscriptions.clear();
      }
      try { this._teardownSeal(db); } catch {}
      if (closeFirst && db.session) { try { db.session.closeHandles(); } catch {} }
      if (db.bridge) { const br = db.bridge; db.bridge = null; try { br.dispose(); } catch {} }
      if (db.session) await db.session.close();
    } finally { this._openDbs.delete(db.dbId); db.reservation.release(); }
  }
  async _drainOps(d) {
    if (d.inFlightStorageOps.size) await Promise.allSettled(Array.from(d.inFlightStorageOps));
  }
  _startTrapDrain(db) {
    if (db.drainPromise) return db.drainPromise;
    db.trapped = db.draining = true;
    while (db.pendingHead < db.pendingQueue.length) this._dequeue(db).reject(dbErr('unknown-outcome', 'trapped'));
    db.pendingCancelTokens.clear();
    db.drainPromise = (async () => {
      try {
        await this._drainOps(db);
        if (db.durMode !== C.DUR_MODE_NONE) await this._flushPendingLogs(db, { allowDuringDrain: true });
      } finally { await this._teardownDb(db, 'trapped', true); }
    })();
    return db.drainPromise;
  }
  async awaitDrain(id) { const db = this._openDbs.get(id); if (db?.drainPromise) await db.drainPromise; }
  getDbInternalForTest(id) { return this._openDbs.get(id) ?? null; }
  _qExec(id, op, body, map) {
    return this._enqueue(id, async (db) => { const r = this._execEngine(db, op, body); return map ? map(r, db) : r; });
  }
  newId(id) { return this._qExec(id, OP.NEW_ID, [this._randomBytes(8)], (r) => r[0]); }
  async _flushLogRep(db, id, inc, ln, l, tgtL, reqB) {
    const prev = l ? l.flushedLsn : 0n, lost = l ? l.appendedLsn : tgtL;
    try { await this.trackStorageOp(id, db.session.flushFile(ln)); } catch (e) {
      this.deliverStorageReport(id, inc, OP.PERSIST_FAILED, null);
      if (l && prev < lost) this._emitDurLost(db, ln, prev + 1n, lost);
      throw e;
    }
    const pub = this.deliverStorageReport(id, inc, OP.FLUSHED, [tgtL]);
    if (reqB && !pub) throw dbErr('unknown-outcome', 'retired before flush');
    if (pub && l && tgtL > l.flushedLsn) l.flushedLsn = tgtL; return pub;
  }
  async _pumpStage(db, id, inc, lsn, fr, flB, expFl = false) {
    const ln = db.activeLogName;
    try {
      let toA = fr;
      if (db.sealed) {
        const { opcode, plen, flsn } = C.checkAdmlFrame(fr, lsn);
        toA = db.sealBridge.sealLogFrame(
          db.sealKr, db.activeLogSeq, db.activeLogSalt, db.activeLogOffset, flsn, opcode, fr.subarray(20, 20 + plen),
        );
      }
      await this.trackStorageOp(id, db.session.appendLog(ln, toA));
      if (db.sealed) db.activeLogOffset += BigInt(toA.byteLength);
      const l = db.logLedger.get(ln) ?? { appendedLsn: 0n, flushedLsn: 0n };
      if (lsn > l.appendedLsn) l.appendedLsn = lsn; db.logLedger.set(ln, l);
    } catch (e) {
      this.deliverStorageReport(id, inc, OP.PERSIST_FAILED, null);
      const l = db.logLedger.get(ln);
      if (db.durMode !== C.DUR_MODE_NONE && l && l.flushedLsn < l.appendedLsn)
        this._emitDurLost(db, ln, l.flushedLsn + 1n, l.appendedLsn);
      throw e;
    }
    let pub = this.deliverStorageReport(id, inc, OP.PERSISTED, [lsn]);
    if (!pub) throw dbErr('unknown-outcome', 'retired');
    if (db.durMode !== C.DUR_MODE_NONE && (db.durMode === C.DUR_MODE_FULL || flB || expFl === true))
      pub = await this._flushLogRep(db, id, inc, ln, db.logLedger.get(ln), lsn, true);
    await this._notifyDirty(db, pub[2]); return pub;
  }
  async _stageIf(db, id, lsn, fr, fl) {
    if (lsn > 0n && fr?.length > 0) await this._pumpStage(db, id, db.incarnation, lsn, fr, fl);
  }
  async write(id, ops, opts = {}) {
    const enc = C.mapCap(ops, encodeWriteOp), fl = Boolean(opts?.flush);
    const pt = opts?.physicalTimeMs !== undefined ? u60(opts.physicalTimeMs, 'pt') : 0n;
    return await this._enqueue(id, async (db) => {
      const fb = await this.adapter.sampleFreeSpace(false);
      const [lsn, fr, fbp] = this._execEngine(db, OP.WRITE, pt > 0n ? [enc, fb, pt] : [enc, fb]);
      const [publishedLsn, durableFrontier, dirtySubscriptionIds] = await this._pumpStage(
        db, id, db.incarnation, lsn, fr, fbp, fl,
      );
      return { lsn, publishedLsn, durableFrontier, dirtySubscriptionIds };
    });
  }
  async _flushActive(db, id, inc) {
    if (db.durMode === C.DUR_MODE_NONE) return 0n;
    const ln = db.activeLogName, l = db.logLedger.get(ln);
    if (!l || l.appendedLsn <= l.flushedLsn) return l ? l.flushedLsn : 0n;
    const pub = await this._flushLogRep(db, id, inc, ln, l, l.appendedLsn, false);
    if (pub) await this._notifyDirty(db, pub[2]); return l.flushedLsn;
  }
  flush(id) { return this._enqueue(id, async (d) => ({ flushedLsn: await this._flushActive(d, id, d.incarnation) })); }
  get(id, t, p) {
    return this._qExec(id, OP.GET, [i61(t, 't'), i61(p, 'p')],
      ([k, r]) => (k && r ? { pk: r[0], values: r[1] } : null));
  }
  query(id, spec) { return this._qExec(id, OP.QUERY, encodeQuerySpec(spec), decodeQueryBody); }
  search(id, r) {
    const uo = Boolean(r.unrankedOnly);
    return this._qExec(id, OP.SEARCH, [i61(r.tableId, 't'), r.query, i61(r.k, 'k'), Boolean(r.allPrefix), uo],
      ([handleId, lsn, hp, cacheHit, indexGen]) => (uo ? { handleId, lsn, hits: [], pks: hp, cacheHit, indexGen }
        : { handleId, lsn, hits: mapPairs(hp), cacheHit, indexGen }));
  }
  vectorSearch(id, r) {
    const pks = (xs) => (xs ? C.mapCap(xs, (p) => i61(p, 'p')) : null);
    return this._qExec(id, OP.VECTOR_SEARCH, [i61(r.structId, 's'), r.vector, i61(r.k, 'k'),
      i61(r.efSearch ?? 64n, 'e'), Boolean(r.exact), pks(r.allowedPks), pks(r.bm25Pks), r.rrfK ?? 60.0],
    (res) => mapPairs(res[0]));
  }
  async maintain(id, args) {
    let s; // Codec validation errors keep their code; any other thrown value (never inspected) is bad-arg.
    try { s = C.snapshotMv(args); } catch (e) { throw C.isValErr(e) ? e : dbErr('bad-arg', 'invalid args'); }
    // Only an i32 Number/bigint head consults Wasm op 37 (exact act 1/2/30 -> raw act); others skip the codec.
    const hd = Array.isArray(s) ? s[0] : null, n = typeof hd === 'bigint' ? Number(hd) : hd;
    if (Number.isInteger(n) && n >= -0x80000000 && n <= 0x7fffffff && C.wcCtlIn(37, [hd]) === true)
      throw dbErr('bad-arg', 'raw checkpoint/rotate/set-seg-format disallowed');
    return await this._qExec(id, OP.MAINTAIN, s);
  }
  async setSegFormat(id, fmt) {
    // O(1) exact 1/2 (Number or bigint) check before any codec or handle work; never walks or coerces fmt.
    const nf = fmt === 1 || fmt === 1n ? 1 : (fmt === 2 || fmt === 2n ? 2 : 0);
    if (nf === 0) throw dbErr('bad-arg', 'invalid segFormat');
    return await this._enqueue(id, async (db) => {
      if (db.sealed && nf === 2) throw dbErr('bad-arg', 'ADMS v2 on sealed');
      this._execEngine(db, OP.MAINTAIN, [30n, BigInt(nf), await this.adapter.sampleFreeSpace(true)]);
      return { segFormat: nf };
    });
  }
  async _abandonCkpt(db, id, inc, seg, reg) {
    this._tryDel(db, id, inc, OP.MAINTAIN, [3n]);
    const rec = await this._deleteObsoleteFiles(db.session, db.activeLogName, [seg, reg].filter(Boolean));
    this._tryDel(db, id, inc, OP.MAINTAIN, [4n, rec]);
  }
  async _streamChunks(db, name, lbl, maxB, onCh) {
    let off = 0, expT = -1, done = false;
    while (!done) {
      await yieldTick();
      if (db.activeCancelObserved) throw dbErr('aborted', `cancelled ${lbl}`);
      const [ch, tB, cD] = this._execEngine(db, OP.CHECKPOINT_READ_CHUNK, [name, BigInt(off), BigInt(WEB_CHUNK_BYTES)]);
      const tot = Number(tB); done = Boolean(cD);
      if (C.checkCkptChunk(off, ch.length, tot, expT, maxB, done) !== 0) throw dbErr('protocol-error', `bad ${lbl}`);
      if (expT < 0) expT = tot;
      if (ch.length > 0) { await onCh(ch, off, expT); off += ch.length; }
    }
  }
  async _writeCkptSegs(db, id, items, manB, doFl) {
    const hook = this._ckptPostFlushHook;
    const fin = async (n, s) => {
      if (doFl) await this.trackStorageOp(id, db.session.flushFile(n));
      if (typeof hook === 'function') await hook.call(this, db.session, n, s);
    };
    if (!db.sealed) {
      for (const [n, inl, mt, k, fmt] of items) {
        if (inl.length > 0) await this.trackStorageOp(id, db.session.writeFile(n, inl, { truncate: true }));
        else await this._streamChunks(db, n, n, C.ADMS_V2_MAX_FILE_BYTES,
          (c, o) => this.trackStorageOp(id, db.session.writeFileChunk(n, o, c)));
        await fin(n, false);
        const sh = (await db.session._acquireHandle(n, false)).handle;
        if (sh.getSize() !== mt.length
            || !C.verifySegReader((o, d) => sh.read(d, { at: o }), mt.length, mt.crc32c >>> 0, k, fmt))
          throw dbErr('database-corrupt', `readback ${n}`);
      }
      return manB;
    }
    const pts = []; let curPt = null;
    try {
      for (const [n, inl, mt, k] of items) {
        let pt = curPt = inl;
        if (!pt.length) {
          pt = curPt = null;
          await this._streamChunks(db, n, n, C.ADMS_MAX_FILE_BYTES, (c, o, t) => {
            if (!pt) curPt = pt = new Uint8Array(t); pt.set(c, o);
          });
        }
        pts.push([n, pt, mt, C.segKindFromAdms(pt, C.segKindFromName(n))]); curPt = null;
        if (!C.verifySealedInnerV1(pt, mt.length, mt.crc32c, k)) throw dbErr('database-corrupt', `inner ${n}`);
      }
      let cts, manW;
      this._withSalts(pts.length + 1, (ss) => {
        cts = pts.map(([n, pt, , k], i) => db.sealBridge.sealSegment(db.sealKr, k, n, ss[i], pt, 65536));
        manW = db.sealBridge.sealManifest(db.sealKr, manB, ss[pts.length], db.sealLogs);
      });
      for (let i = 0; i < pts.length; i++) {
        const [n, , mt, k] = pts[i], ct = cts[i];
        await this.trackStorageOp(id, db.session.writeFile(n, ct, { truncate: true })); await fin(n, true);
        const bk = await db.session.readFile(n), pt = db.sealBridge.openSegment(db.sealKr, k, n, bk);
        let ok = false;
        try {
          ok = bk.byteLength === ct.byteLength && C.verifySealedInnerV1(pt, mt.length, mt.crc32c, k === 3 ? 3 : 2);
        } finally { wipeAll(pt); }
        if (!ok) throw dbErr('database-corrupt', `sealed readback ${n}`);
      }
      return manW;
    } finally { wipeAll(curPt); for (const [, pt] of pts) wipeAll(pt); for (const [, inl] of items) wipeAll(inl); }
  }
  maintainCheckpoint(id, { cancelToken = null } = {}) {
    return this._enqueue(id, async (db) => {
      const inc = db.incarnation, doFl = db.durMode !== C.DUR_MODE_NONE;
      if (db.activeCancelObserved) throw dbErr('aborted', 'checkpoint cancelled');
      if (doFl) await this._flushActive(db, id, inc);
      if (db.activeCancelObserved) throw dbErr('aborted', 'checkpoint cancelled');
      const freeB = await this.adapter.sampleFreeSpace(false), ckId = db.nextCkptId ?? 1n;
      const [segN, segB, tgtS, manGen, manB, regN, regB] = this._execEngine(db, OP.MAINTAIN, [1n, ckId, freeB]);
      db.nextCkptId = ckId + 1n;
      const regOpt = typeof regN === 'string' && regN ? regN : null;
      const cp = C.wcCtl(16, [manB, segN, regOpt, db.sealed]);
      if (!cp || (regOpt && !cp.reg)) {
        await this._abandonCkpt(db, id, inc, segN, regOpt); throw dbErr('protocol-error', `missing ${segN}`);
      }
      const items = [[segN, segB, cp.seg, 2, cp.fmt]];
      if (regOpt) items.push([regN, regB, cp.reg, 3, 1]);
      let manW, wrB;
      try {
        manW = await this._writeCkptSegs(db, id, items, manB, doFl); await yieldTick();
        if (db.activeCancelObserved) throw dbErr('aborted', 'cancelled before manifest');
        wrB = this.deliverStorageReport(id, inc, OP.WRITTEN, null);
      } catch (e) { if (this._isTrap(db, e)) throw e; await this._abandonCkpt(db, id, inc, segN, regOpt); throw e; }
      if (!wrB) throw dbErr('unknown-outcome', 'retired');
      try { await this.trackStorageOp(id, db.session.writeManifestSlot(Number(tgtS), manW, doFl)); }
      catch (e) { this._tryDel(db, id, inc, OP.MANIFEST_FAILED, [manGen]); throw e; }
      const pub = this.deliverStorageReport(id, inc, OP.MANIFEST_PUBLISHED, [manGen]);
      if (!pub) throw dbErr('unknown-outcome', 'retired');
      const obs = Array.isArray(pub[0]) ? pub[0] : [];
      const delB = await this._deleteObsoleteFiles(db.session, db.activeLogName, obs);
      if (obs.length > 0 || db.hasMoreObsolete)
        this._tryDel(db, id, inc, OP.MAINTAIN, [5n, delB, db.hasMoreObsolete]);
      db.manifestGeneration = manGen;
      return { checkpointId: ckId, manifestGen: manGen, manifestGeneration: manGen, segmentName: segN,
        registerSegmentName: regOpt, obsoleteFiles: obs };
    }, { cancelToken });
  }
  async _syncGroup(id, op, gid) {
    const g = i61(gid, 'groupId');
    return await this._enqueue(id, async (db) => {
      const [outG, lsn, fr, fl] = this._execEngine(db, op, [g, await this.adapter.sampleFreeSpace(false)]);
      await this._stageIf(db, id, lsn, fr, fl); return { groupId: outG, lsn, flushBeforePublish: Boolean(fl) };
    });
  }
  syncCreateGroup(id, g) { return this._syncGroup(id, OP.SYNC_CREATE_GROUP, g); }
  syncJoin(id, g) { return this._syncGroup(id, OP.SYNC_JOIN, g); }
  _sealSyncWire(db, dir, wire) {
    if (!db.sealed || !wire?.byteLength) return wire ?? null;
    return this._withSalts(1, ([s]) => db.sealBridge.sealSync(db.sealKr, dir, s, wire));
  }
  async syncPass(id, peerId, passId, bud = 16n) {
    const pid = i61(passId, 'passId'), b = i61(bud, 'budget');
    return await this._enqueue(id, async (db) => {
      if (db.sealed) this._requireSeal(db, 'sealed sync requires keyring');
      const [kind, wire, skew, lsn, fr, fl] = this._execEngine(db, OP.SYNC_PASS, [peerId, pid, b]);
      await this._stageIf(db, id, lsn, fr, fl);
      return { kind, wire: this._sealSyncWire(db, 1, wire), clockSkew: Boolean(skew), stageLsn: lsn };
    });
  }
  async syncStep(id, r) {
    const role = i61(r.role, 'role'); if (role !== 0n && role !== 1n) throw dbErr('bad-argument', `role ${role}`);
    const pt = u60(r.physicalTimeMs ?? 0n, 'pt'), mr = i61(r.maxRespRows ?? 256n, 'maxResp'), ws = snapB(r.wire);
    const { peerId, sealed: reqS, inDirection: inD, outDirection: outD } = r;
    return await this._enqueue(id, async (db) => {
      const fb = await this.adapter.sampleFreeSpace(false);
      const pol = C.checkSyncPolicy(db.sealed, reqS, role, inD, outD);
      if (!pol.ok) throw dbErr(pol.rc === -1 ? 'bad-argument' : 'unsupported-profile', 'sync policy');
      const inW = !db.sealed ? ws : (this._requireSeal(db, 'sealed sync requires keyring'),
        db.sealBridge.openSync(db.sealKr, pol.inDir, ws));
      const [e0, e1, skew, lsn, fr, fl] = this._execEngine(db, OP.SYNC_STEP, [role, peerId, inW, pt, mr, fb]);
      await this._stageIf(db, id, lsn, fr, fl);
      const outW = this._sealSyncWire(db, pol.outDir, role === 0n ? e0 : e1);
      return role === 0n
        ? { role: 0n, responseWire: outW, changed: Boolean(e1), clockSkew: Boolean(skew), stageLsn: lsn }
        : { role: 1n, kind: e0, wire: outW, clockSkew: Boolean(skew), stageLsn: lsn };
    });
  }
  syncAbort(id, p) { return this._qExec(id, OP.SYNC_ABORT, [p], (r) => ({ remainingPasses: r[0] })); }
  _syncCry(id, d, b, open) {
    const s = snapB(b);
    return this._enqueue(id, (db) => (this._requireSeal(db),
      open ? db.sealBridge.openSync(db.sealKr, d, s) : this._sealSyncWire(db, d, s)));
  }
  syncSeal(id, d, a) { return this._syncCry(id, d, a, false); }
  syncOpen(id, d, e) { return this._syncCry(id, d, e, true); }
  // Wasm op 44 shapes the split [s1, s2] or flat engine stats body into the 14-field stats object.
  stats(id) {
    return this._qExec(id, OP.STATS, null, (b) => C.wcCtl(44, b) ?? Promise.reject(dbErr('protocol-error', 'stats')));
  }
  poll(id) {
    return this._qExec(id, OP.POLL, null,
      ([dirtyIds, poisoned, readOnly, rebuildFencePending]) => ({ dirtyIds, poisoned, readOnly, rebuildFencePending }));
  }
  async subscribe(id, spec, obs) {
    const tids = C.mapCap(spec.targetTableIds, (t) => i61(t, 'tid'));
    const sids = C.mapCap(spec.targetStructIds ?? [], (s) => i61(s, 'sid'));
    return await this._qExec(id, OP.SUBSCRIBE, [tids, sids, encodeQuerySpec(spec.query)], ([subId, lsn, mv], db) => {
      const result = decodeQueryBody(mv); db.subscriptions.set(subId, obs);
      obs.emit({ type: 'initial', subscriptionId: subId, lsn, result }); return { subscriptionId: subId, lsn, result };
    });
  }
  async unsubscribe(id, subId) {
    const sid = i61(subId, 'subId'), db = this._openDbs.get(id); if (!db || db.closed || db.trapped) return;
    const obs = db.subscriptions.get(sid); db.subscriptions.delete(sid);
    if (obs) { try { obs.end('unsubscribed'); } catch {} }
    try { await this._qExec(id, OP.UNSUBSCRIBE, [sid]); } catch {}
  }
  async _notifyDirty(db, dirtyIds) {
    if (!Array.isArray(dirtyIds)) return;
    for (const sid of dirtyIds) {
      const obs = db.subscriptions.get(sid); if (!obs) continue;
      try {
        const [ch, lsn, mv] = this._execEngine(db, OP.SUBSCRIPTION_RESULT, [sid]);
        if (ch) obs.emit({ type: 'update', subscriptionId: sid, lsn, result: decodeQueryBody(mv) });
      } catch (e) { if (this._isTrap(db, e)) throw e; }
    }
  }
  async close(id) {
    const db = this._openDbs.get(id); if (!db) return;
    if (db.drainPromise) { await db.drainPromise; return; }
    if (db.closePromise) return await db.closePromise;
    if (db.closed) return;
    db.closing = true;
    db.closePromise = (async () => {
      let durErr = null, closeErr = null, done = false;
      const fin = async (d) => {
        if (done) return; done = true; await this._drainOps(d); await this._teardownDb(d, 'closed', false);
      };
      try {
        await this._enqueue(id, async (d) => {
          await this._drainOps(d);
          if (d.durMode !== C.DUR_MODE_NONE && !d.readOnly && !d.session.poisoned)
            durErr = await this._flushPendingLogs(d, { recordErr: true });
          try { this._execEngine(d, OP.MAINTAIN, [6n]); this._execEngine(d, OP.MAINTAIN, [7n]); }
          catch (e) { if (this._isTrap(d, e)) throw e; }
          await fin(d);
        }, { allowClosing: true });
      } catch (e) { if (!this._isTrap(db, e)) closeErr = e; }
      if (db.drainPromise) { await db.drainPromise; return; }
      if (db.bridge?.trapped) { await this._startTrapDrain(db); return; }
      if (!done && !db.closed) { try { await fin(db); } catch (e) { if (!closeErr) closeErr = e; } }
      if (durErr) throw durErr; if (closeErr) throw closeErr;
    })();
    return await db.closePromise;
  }
  attachPort(port) {
    const pid = (this._nextPortId = (this._nextPortId ?? 0) + 1), scTok = (t) => (t == null ? null : `${pid}:${t}`);
    const ok = (p) => p.then(() => true);
    const handlers = C.buildRpcDispatch(this, {
      destroy: (a) => ok(this.destroy(a.name, a)),
      maintainCheckpoint: (a) => this.maintainCheckpoint(a.dbId, { cancelToken: scTok(a.cancelToken) }),
      subscribe: (a) => this.subscribe(a.dbId, a.spec, {
        emit: (event) => port.postMessage({ type: 'stream-event', streamId: a.streamId, event }),
        end: (reason) => port.postMessage({ type: 'stream-end', streamId: a.streamId, reason }),
      }),
      unsubscribe: (a) => ok(this.unsubscribe(a.dbId, a.subId)), close: (a) => ok(this.close(a.dbId)),
    });
    const onMsg = async (ev) => {
      const msg = ev && typeof ev === 'object' && 'data' in ev ? ev.data : ev;
      if (!msg || typeof msg !== 'object') return;
      if (msg.type === 'cancel-checkpoint') { this.cancelCheckpoint(msg.dbId, scTok(msg.cancelToken)); return; }
      const { id, cmd, args } = msg;
      try {
        if (typeof cmd !== 'string' || !Object.hasOwn(handlers, cmd) || (C.hasWebCodec() && C.rpcEnum(8, cmd) < 1))
          throw dbErr('bad-argument', `unknown: ${cmd}`);
        port.postMessage({ id, ok: true, result: await handlers[cmd](args) });
      } catch (e) {
        const isE = e instanceof C.AlienDBError;
        port.postMessage({ id, ok: false, error: { code: isE ? e.code : 'protocol-error', message: errStr(e),
          status: isE ? e.status : 0 } });
      }
    };
    const ev = typeof port.addEventListener === 'function';
    if (ev) { port.addEventListener('message', onMsg); if (typeof port.start === 'function') port.start(); }
    else port.onmessage = onMsg;
    return () => { if (ev) port.removeEventListener?.('message', onMsg); else port.onmessage = null; };
  }
}
for (const k of ['persisted', 'droppedLateReports', 'classProbeCount'])
  Object.defineProperty(AlienDBWorkerHost.prototype, k, { get() { return this[`_${k}`]; } });
const isDedicatedWorker = typeof self !== 'undefined' && typeof self.postMessage === 'function'
  && typeof globalThis.document === 'undefined' && typeof process === 'undefined';
if (isDedicatedWorker) new AlienDBWorkerHost().attachPort(self);
