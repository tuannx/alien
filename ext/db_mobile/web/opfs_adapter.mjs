/**
 * Web OPFS Storage Adapter for AlienDB Mobile (Storage Design sections 3, 5, 6.4, 7).
 * Delegates edition inspection, lifecycle action planning (create/open/destroy/stabilize),
 * destruction-gate resolution, free-space clamping, protected-file checks, and record codecs
 * to Pure-Alien Wasm32 (`web_codec.wasm` via `adm_web_ctl`).
 */
import * as C from './admp_codec.mjs';
export const { isProtectedDbFile } = C;
export const OPFS_ROOT_DIR = 'alien-db-mobile-v1', SPACE_SAMPLE_TTL_MS = 1000, ADAPTER_RECORD_MAX_BYTES = 512;
export const ED_STATE = Object.freeze({
  DESTROYING: 'destroying', UNREADABLE_META: 'unreadable-metadata', STABLE: 'stable',
  UNSTABLE: 'unstable', CORRUPT: 'corrupt', GARBAGE: 'garbage',
});
const { dbErr, toOwnedBytes, defaultRng, errStr: errMsg, DUR_MODE_NONE, DUR_CLASS_TERM, ADMN_SLOT_BYTES } = C;
const bytesToHex = (b) => Array.from(b, (x) => x.toString(16).padStart(2, '0')).join('');
const isNotFound = (e) => Boolean(e && (e.name === 'NotFoundError' || e.code === 'ENOENT'));
const isTypeMis = (e) => Boolean(e && e.name === 'TypeMismatchError');
const closeQuiet = (h) => { try { h.close(); } catch {} };
const rmQuiet = async (d, n) => { try { await d.removeEntry(n); } catch {} };
const rmEntry = async (d, n, ctx, opts) => {
  try { await d.removeEntry(n, opts); }
  catch (e) { if (!isNotFound(e)) throw dbErr('persist-failed', `${ctx}: ${errMsg(e)}`); }
};
async function openSyncHandle(dir, fn, opts = {}) {
  const { create = false, soft = false, notFoundCode = 'persist-failed', ctx = 'open', details } = opts;
  let fh;
  try { fh = await dir.getFileHandle(fn, { create }); } catch (e) {
    if (soft) return isNotFound(e) ? { kind: 'absent' } : { kind: 'unreadable', err: e };
    throw dbErr(isNotFound(e) ? notFoundCode : 'persist-failed', `${ctx} ${fn}: ${errMsg(e)}`, 0, details);
  }
  try { const sh = await fh.createSyncAccessHandle(); return soft ? { kind: 'ok', sh } : sh; } catch (e) {
    if (e?.name === 'NoModificationAllowedError') throw dbErr('locked', `${fn} locked`);
    if (soft) return isNotFound(e) ? { kind: 'absent' } : { kind: 'unreadable', err: e };
    throw dbErr('persist-failed', `${ctx} ${fn}: ${errMsg(e)}`, 0, details);
  }
}
export class QuarantineRegistry {
  constructor(cap = C.STORE_QUAR_CAP) { this._cap = cap; this._set = new Set(); this._latched = false; }
  get count() { return this._set.size; }
  get latched() { return this._latched; }
  mark(k) { if (!this._set.has(k)) { if (this._set.size >= this._cap) this._latched = true; else this._set.add(k); } }
  has(k) { return this._latched || this._set.has(k); }
}
export function classifyEditionValues(expEd, expName, m) {
  const { stateId, state, rec, destroyRec, stbValid } = C.inspectEditionWasm(expEd, expName, 0, 0, m);
  return { stateId, state, rec, destroyRec, stbValid };
}
export const resolveDestroyGate = (ed, nm, aCls, sCls, m) => C.inspectEditionWasm(ed, nm, aCls, sCls, m).gate;
export class OpfsDbSession {
  constructor(adapter, c) {
    Object.assign(this, {
      _adapter: adapter, name: c.name, encName: c.encName, edId: c.edId, edDir: c.edDirHandle, _lockLease: c.lockLease,
      durMode: c.durMode, durClass: c.durClass, heapBudget: c.heapBudget, _pinned: new Map(), _cache: new Map(),
      _earlyFlushed: new Set(), _activeLogName: null, onLogFlushed: null, _poisoned: false, _closed: false,
    });
  }
  get openHandleCount() { return this._pinned.size + this._cache.size; }
  get cachedHandleCount() { return this._cache.size; }
  get earlyFlushCount() { return this._earlyFlushed.size; }
  get quarantineKey() { return `${this.encName}/${this.edId}`; }
  async poisonAndQuarantine(wr = true) {
    this._poisoned = true; this._adapter.quarantineRegistry.mark(this.quarantineKey);
    if (wr) await this._adapter.bestEffortWriteFailed(this.edDir, this.edId, this.encName);
  }
  async _openSyncHandle(fn, create = false) {
    const sh = await openSyncHandle(this.edDir, fn, { create, notFoundCode: 'not-found' });
    return { handle: sh, size: sh.getSize(), dirty: false };
  }
  async _flushEnt(fn, ent, closeAfter, thrP, onFl, ctx) {
    if (ent.dirty && this.durMode !== DUR_MODE_NONE) {
      if (this._poisoned) {
        if (closeAfter) closeQuiet(ent.handle);
        if (thrP) throw dbErr('persist-failed', `poisoned ${ctx} ${fn}`);
        return false;
      }
      try { ent.handle.flush(); ent.dirty = false; if (onFl) onFl(fn); } catch (e) {
        if (closeAfter) closeQuiet(ent.handle);
        await this.poisonAndQuarantine(true); throw dbErr('persist-failed', `${ctx} ${fn}: ${errMsg(e)}`);
      }
    }
    if (closeAfter) closeQuiet(ent.handle);
    return true;
  }
  async pinFile(fn, cr = false) {
    if (this._pinned.has(fn)) return this._pinned.get(fn);
    const e = this._cache.get(fn) ?? (await this._openSyncHandle(fn, cr));
    this._cache.delete(fn); this._pinned.set(fn, e); return e;
  }
  async setActiveLog(ln, cr = false) {
    if (this._activeLogName && this._activeLogName !== ln && this._pinned.has(this._activeLogName)) {
      const old = this._activeLogName, ent = this._pinned.get(old), cb = this.onLogFlushed;
      this._pinned.delete(old);
      await this._flushEnt(old, ent, true, false, typeof cb === 'function' ? (f) => cb.call(this, f) : null, 'rotate');
    }
    this._activeLogName = ln; return await this.pinFile(ln, cr);
  }
  async _acquireHandle(fn, cr = false) {
    if (this._pinned.has(fn)) return this._pinned.get(fn);
    if (this._cache.has(fn)) {
      const e = this._cache.get(fn); this._cache.delete(fn); this._cache.set(fn, e); return e;
    }
    if (this._cache.size >= C.STORE_HANDLE_CACHE_CAP) {
      const ev = this._cache.keys().next().value, e = this._cache.get(ev);
      this._cache.delete(ev);
      await this._flushEnt(ev, e, true, true, (f) => {
        if (this._earlyFlushed.has(f)) this._earlyFlushed.delete(f);
        else if (this._earlyFlushed.size >= C.STORE_EARLY_FLUSH_CAP)
          this._earlyFlushed.delete(this._earlyFlushed.values().next().value);
        this._earlyFlushed.add(f);
      }, 'evict');
    }
    const e = await this._openSyncHandle(fn, cr); this._cache.set(fn, e); return e;
  }
  async readFile(fn) {
    const e = await this._acquireHandle(fn, false), sz = e.handle.getSize(), o = new Uint8Array(sz);
    if (sz > 0 && e.handle.read(o, { at: 0 }) !== sz) throw dbErr('persist-failed', `short read ${fn}`);
    return o;
  }
  async _put(op, fn, b, at, pin, tr, append = false) {
    if (this._poisoned) throw dbErr('persist-failed', `poisoned ${op}`);
    const snap = toOwnedBytes(b);
    const e = append ? await this.setActiveLog(fn, false)
      : (pin ? await this.pinFile(fn, true) : await this._acquireHandle(fn, at === 0));
    const off = append ? e.size : at;
    if (!append && off > 0 && off > e.size) throw dbErr('bad-argument', `offset ${off} > ${e.size}`);
    let w;
    try {
      if (tr && e.size > 0) { e.handle.truncate(0); e.size = 0; }
      w = snap.byteLength === 0 ? 0 : e.handle.write(snap, { at: off });
    } catch (err) { this._poisoned = true; throw dbErr('persist-failed', `write ${fn}: ${errMsg(err)}`); }
    if (w !== snap.byteLength) { this._poisoned = true; throw dbErr('persist-failed', `short write ${fn}`); }
    e.size = tr ? w : Math.max(e.size, off + w);
    e.dirty = true; this._earlyFlushed.delete(fn); this._adapter.recordBytesWritten(w); return e.size;
  }
  appendLog(ln, fb) { return this._put('append', ln, fb, 0, true, false, true); }
  writeFile(fn, b, { pin = false, truncate = true } = {}) { return this._put('write', fn, b, 0, pin, truncate); }
  writeFileChunk(fn, off, b) {
    if (!Number.isSafeInteger(off) || off < 0) throw dbErr('bad-argument', `offset ${off}`);
    return this._put('chunk', fn, b, off, false, off === 0);
  }
  async writeManifestSlot(idx, b, fl = true) {
    const fn = idx === 0 ? 'manifest.0' : 'manifest.1';
    await this._put('write', fn, b, 0, true, false); if (fl) await this.flushFile(fn);
  }
  async flushFile(fn, { allowDuringDrain = false } = {}) {
    if (this.durMode === DUR_MODE_NONE) return false;
    if (this._poisoned) throw dbErr('persist-failed', `poisoned ${allowDuringDrain ? 'drain ' : ''}flush ${fn}`);
    const ent = this._pinned.get(fn) || this._cache.get(fn);
    if ((!ent || !ent.dirty) && this._earlyFlushed.has(fn)) { this._earlyFlushed.delete(fn); return false; }
    const tgt = ent || (await this._acquireHandle(fn, false));
    tgt.dirty = true;
    return await this._flushEnt(fn, tgt, false, true, () => this._earlyFlushed.delete(fn), 'flush');
  }
  async deleteFile(fn) {
    if (this._poisoned) throw dbErr('poisoned', `del ${fn} poisoned`);
    if (C.isProtectedDbFile(fn, this._activeLogName)) throw dbErr('bad-arg', `protected: ${fn}`);
    for (const m of [this._pinned, this._cache]) if (m.has(fn)) { closeQuiet(m.get(fn).handle); m.delete(fn); }
    this._earlyFlushed.delete(fn); await rmEntry(this.edDir, fn, `del ${fn}`); this._adapter.invalidateSpaceSample();
  }
  async listEngineFiles() {
    const o = []; for await (const [n] of this.edDir.entries()) if (C.isEngineFileName(n)) o.push(n); return o;
  }
  closeHandles() {
    for (const m of [this._pinned, this._cache]) { for (const e of m.values()) closeQuiet(e.handle); m.clear(); }
    this._earlyFlushed.clear(); this._activeLogName = null;
  }
  async close() {
    if (this._closed) return;
    this._closed = true; this.closeHandles();
    if (this._lockLease) { const l = this._lockLease; this._lockLease = null; await l.release(); }
  }
}
for (const k of ['poisoned', 'closed'])
  Object.defineProperty(OpfsDbSession.prototype, k, { get() { return this[`_${k}`]; } });
async function rmEdDir(s, nd, ed, keep) {
  await s._rmDirEntries(ed.edDir, keep); if (keep) await rmEntry(ed.edDir, keep, `rm ${keep}`);
  await rmEntry(nd, ed.edDirName, `rm ${ed.edDirName}`, { recursive: false }); s.invalidateSpaceSample();
}
export class OpfsAdapter {
  constructor(p = {}) {
    const o = p ?? {};
    Object.assign(this, {
      _storage: o.storage ?? globalThis.navigator?.storage, _locks: o.locks ?? globalThis.navigator?.locks,
      _randomBytes: o.randomBytes ?? defaultRng, _nowMs: o.nowMs ?? (() => Date.now()),
      _durabilityClass: o.durabilityClass ?? DUR_CLASS_TERM,
      _strongestRootClass: o.strongestRootClass ?? DUR_CLASS_TERM,
      quarantineRegistry: new QuarantineRegistry(C.STORE_QUAR_CAP),
      _heldLocks: new Set(), _spaceCache: null, _writtenSinceSample: 0n,
    });
  }
  recordBytesWritten(n) { if (n > 0) this._writtenSinceSample += BigInt(n); }
  invalidateSpaceSample() { this._spaceCache = null; this._writtenSinceSample = 0n; }
  async _quarantine(d, id, nm) {
    this.quarantineRegistry.mark(`${nm}/${id}`); await this.bestEffortWriteFailed(d, id, nm);
  }
  async sampleFreeSpace(force = false) {
    if (!force && this._spaceCache && this._nowMs() - this._spaceCache.sampledAt < SPACE_SAMPLE_TTL_MS)
      return C.clampFreeSpace(this._spaceCache.freeBytes, 0n, this._writtenSinceSample);
    let fb = 0n;
    try {
      const est = typeof this._storage?.estimate === 'function' ? await this._storage.estimate() : null;
      const toB = (v) => (typeof v === 'bigint' ? v : Number.isFinite(v) && v >= 0 ? BigInt(Math.floor(v)) : -1n);
      if (est?.quota !== undefined && est.usage !== undefined) {
        const q = toB(est.quota), u = toB(est.usage); if (q >= 0n && u >= 0n) fb = C.clampFreeSpace(q, u, 0n);
      }
    } catch { fb = 0n; }
    this._spaceCache = { freeBytes: fb, sampledAt: this._nowMs() }; this._writtenSinceSample = 0n; return fb;
  }
  async acquireNameLock(encName) {
    const reqFn = this._locks?.request;
    if (typeof reqFn !== 'function') throw dbErr('unsupported-platform', 'Web Locks unavailable');
    if (this._heldLocks.has(encName)) throw dbErr('locked', `${encName} locked`);
    const lockName = `${OPFS_ROOT_DIR}/${encName}`;
    return await new Promise((resolve, reject) => {
      let rel = null, acq = false;
      const lp = reqFn.call(this._locks, lockName, { mode: 'exclusive', ifAvailable: true }, (lock) => {
        if (!lock) { reject(dbErr('locked', `${encName} locked`)); return; }
        acq = true; this._heldLocks.add(encName);
        return new Promise((done) => {
          rel = async () => { this._heldLocks.delete(encName); done(); try { await lp; } catch {} };
          resolve({ lockName, release: async () => { if (rel) { const fn = rel; rel = null; await fn(); } } });
        });
      });
      lp.catch((e) => {
        if (!acq) reject(e instanceof C.AlienDBError ? e : dbErr('persist-failed', `Lock: ${errMsg(e)}`));
      });
    });
  }
  async _withLock(name, fn) {
    const encName = C.encodeDbName(name), lock = await this.acquireNameLock(encName);
    try { return await fn(encName, lock); } finally { await lock.release(); }
  }
  async _getDir(p, n, cr, mis, ctx) {
    try { return await p.getDirectoryHandle(n, { create: cr }); } catch (e) {
      if (isNotFound(e)) return null; throw dbErr(isTypeMis(e) ? mis : 'persist-failed', `${ctx}: ${errMsg(e)}`);
    }
  }
  async _getRootDir(cr = false) {
    if (typeof this._storage?.getDirectory !== 'function') throw dbErr('unsupported-platform', 'OPFS unavailable');
    return await this._getDir(await this._storage.getDirectory(), OPFS_ROOT_DIR, cr, 'database-corrupt', 'root');
  }
  async _withReadSync(d, fn, f) {
    const op = await openSyncHandle(d, fn, { soft: true }); if (op.kind !== 'ok') return op;
    try { return f(op.sh); } catch (e) { return { kind: 'unreadable', err: e }; } finally { closeQuiet(op.sh); }
  }
  _readFileVal(d, fn, opts = null) {
    const ex = typeof opts === 'number' ? opts : (opts?.exactBytes ?? null);
    const mx = typeof opts === 'object' && opts !== null ? (opts.maxBytes ?? null) : null;
    return this._withReadSync(d, fn, (sh) => {
      const sz = sh.getSize();
      if ((ex !== null && sz !== ex) || (mx !== null && sz > mx))
        return { kind: 'ok', bytes: new Uint8Array(0), actualSize: sz };
      const b = this._readSh(sh, 0, sz, sz);
      return b === null ? { kind: 'unreadable' } : { kind: 'ok', bytes: b, actualSize: sz };
    });
  }
  _readSh(sh, off, maxL, sz) {
    if (off >= sz) return new Uint8Array(0);
    const w = Math.min(maxL, sz - off), b = new Uint8Array(w);
    return sh.read(b, { at: off }) === w ? b : null;
  }
  async _openChunkReader(d, fn) {
    const op = await openSyncHandle(d, fn, { soft: true }); if (op.kind !== 'ok') return op;
    const { sh } = op, totalSize = sh.getSize();
    return { kind: 'ok', totalSize, close: () => closeQuiet(sh), readAt: (o, n) => this._readSh(sh, o, n, totalSize) };
  }
  _readFileChunk(d, fn, off, maxL) {
    return this._withReadSync(d, fn, (sh) => {
      const sz = sh.getSize(), b = this._readSh(sh, off, maxL, sz);
      return b === null ? { kind: 'unreadable' } : { kind: 'ok', bytes: b, totalSize: sz, done: off + b.length >= sz };
    });
  }
  _statFileVal(d, fn) { return this._withReadSync(d, fn, (sh) => ({ kind: 'size', size: sh.getSize() })); }
  async _listDirVal(d) {
    try { const files = []; for await (const [n] of d.entries()) files.push(n); return { kind: 'ok', files }; }
    catch (err) { return { kind: 'unreadable', err }; }
  }
  async _writeOneShot(d, fn, rawBytes, { flush = true, deleteOnFlushError = false } = {}) {
    const bytes = toOwnedBytes(rawBytes), sh = await openSyncHandle(d, fn, { create: true, ctx: 'create' });
    const qDet = (e, k) => ({ [k]: true, quotaExceeded: e?.name === 'QuotaExceededError', cause: e });
    let caught = null, flFail = false;
    try {
      if (sh.getSize() > 0) sh.truncate(0);
      let w;
      try { w = bytes.byteLength ? sh.write(bytes, { at: 0 }) : 0; }
      catch (e) { throw dbErr('persist-failed', `write ${fn}: ${errMsg(e)}`, 0, qDet(e, 'writeFailed')); }
      if (w !== bytes.byteLength) throw dbErr('persist-failed', `short write ${fn}`);
      this.recordBytesWritten(w);
      if (flush) try { sh.flush(); } catch (e) {
        flFail = true; throw dbErr('persist-failed', `flush ${fn}: ${errMsg(e)}`, 0, qDet(e, 'flushFailed'));
      }
    } catch (e) {
      caught = e instanceof C.AlienDBError ? e : dbErr('persist-failed', `write ${fn}: ${errMsg(e)}`, 0, { cause: e });
    } finally { closeQuiet(sh); }
    if (caught) { if (flFail && deleteOnFlushError) await rmQuiet(d, fn); throw caught; }
  }
  async _writeMetaOrQuar(d, pairs, fl, edId, encName) {
    try { for (const [fn, by] of pairs) await this._writeOneShot(d, fn, by, { flush: fl }); }
    catch (e) { if (e?.details?.flushFailed) await this._quarantine(d, edId, encName); throw e; }
  }
  async _flushExisting(d, fn) {
    const sh = await openSyncHandle(d, fn, { create: false, ctx: 'barrier', details: { flushFailed: true } });
    try { sh.flush(); } catch (e) {
      throw dbErr('persist-failed', `barrier ${fn}: ${errMsg(e)}`, 0, { flushFailed: true, cause: e });
    } finally { closeQuiet(sh); }
  }
  async bestEffortWriteFailed(d, id, nm) {
    try {
      await rmQuiet(d, '.write-failed');
      const b = C.admfEncode({ bootKnown: false, bootId: '', edId: id, encName: nm });
      await this._writeOneShot(d, '.write-failed', b);
    } catch {}
  }
  async inspectEdition(edDir, edDirName, encName) {
    const edId = edDirName.slice(3), rb = { maxBytes: ADAPTER_RECORD_MAX_BYTES }, ab = { kind: 'absent' };
    const destRv = await this._readFileVal(edDir, '.destroying', rb);
    const fast = destRv.kind === 'ok' && C.admdDecode(destRv.bytes, edId, encName) !== null;
    const [creRv, stbRv, slot0Rv, slot1Rv, log1Stat, filesLv] = fast ? [ab, ab, ab, ab, ab, ab] : [
      await this._readFileVal(edDir, '.created', rb), await this._readFileVal(edDir, '.stable', rb),
      await this._readFileVal(edDir, 'manifest.0', ADMN_SLOT_BYTES),
      await this._readFileVal(edDir, 'manifest.1', ADMN_SLOT_BYTES),
      await this._statFileVal(edDir, 'log-1.adml'), await this._listDirVal(edDir),
    ];
    const log1HeadRv = !fast && log1Stat.kind === 'size' && log1Stat.size === 100
      ? await this._readFileVal(edDir, 'log-1.adml', 100) : null;
    const cl = C.inspectEditionWasm(edId, encName, this._durabilityClass, this._strongestRootClass,
      { destRv, creRv, stbRv, slot0Rv, slot1Rv, log1Stat, log1HeadRv, filesLv });
    return { edDirName, edId, edDir, ...cl, stbInvalidPresent: stbRv.kind === 'ok' && !cl.stbValid,
      destRv, creRv, stbRv, slot0Rv, slot1Rv, log1Stat, filesLv };
  }
  async classifyNameDir(nameDir, encName) {
    const entries = [], eds = [];
    try { for await (const [n, h] of nameDir.entries()) entries.push([n, h]); }
    catch (e) { throw dbErr('persist-failed', `list ${encName}: ${errMsg(e)}`); }
    for (const [nm, h] of entries) {
      if (!C.isValidEditionDir(nm)) continue;
      if (h.kind !== 'directory') throw dbErr('database-corrupt', `${nm} not a dir`);
      eds.push(await this.inspectEdition(h, nm, encName));
    }
    return eds;
  }
  async _rmDirEntries(dir, keep = null) {
    const toRemove = [];
    for await (const [n, h] of dir.entries()) {
      if (keep !== null && n === keep) continue;
      if ((h?.kind ?? 'file') !== 'file') throw dbErr('database-corrupt', `non-file ${n}`);
      toRemove.push(n);
    }
    for (const tgt of toRemove) {
      try { await dir.removeEntry(tgt, { recursive: false }); } catch (e) {
        if (isNotFound(e)) continue;
        const c = (e?.name === 'InvalidModificationError' || isTypeMis(e)) ? 'database-corrupt' : 'persist-failed';
        throw dbErr(c, `rm ${tgt}: ${errMsg(e)}`);
      }
    }
    if (toRemove.length > 0) this.invalidateSpaceSample();
  }
  // Wasm op 20 packs each 10-field edition summary (JS Number or bigint fields) into its 12-byte plan struct.
  _edSums(eds) {
    return eds.map((e) => [
      e.stateId, e.rec?.mode ?? 0, e.rec?.cls ?? 0, e.gate?.ok ? 1 : 0, e.gate?.mode ?? 0, e.gate?.cls ?? 0,
      e.gate?.alreadyDestroying ? 1 : 0, (e.destRv?.kind === 'ok' ? 1 : 0) | (e.stbValid ? 2 : 0)
        | (e.stbInvalidPresent ? 4 : 0), e.destroyRec?.mode ?? 0, e.destroyRec?.cls ?? 0,
    ]);
  }
  async removeGarbageEdition(nd, ed) { await rmEdDir(this, nd, ed, null); }
  async finishDestroyingEdition(nd, ed, { skipBarrier = false } = {}) {
    const rec = ed.destroyRec;
    if (rec.mode !== DUR_MODE_NONE && this._durabilityClass < rec.cls)
      throw dbErr('durability-unavailable', `class ${this._durabilityClass} < ${rec.cls}`);
    if (rec.mode !== DUR_MODE_NONE && !skipBarrier) await this._flushExisting(ed.edDir, '.destroying');
    await rmEntry(ed.edDir, '.created', 'rm .created'); this.invalidateSpaceSample();
    await rmEdDir(this, nd, ed, '.destroying');
  }
  // Execute a Pure-Alien Wasm32 lifecycle plan (0=CREATE, 1=OPEN, 2=DESTROY, 3=STABILIZE).
  async _execPlan(op, nd, eds, encName) {
    const [errB, acts] = C.wcCtl(20, [op, this._durabilityClass & 0xff, this._edSums(eds)]) ?? [6n, []];
    const err = Number(errB); if (err) throw dbErr(C.planErrName(err), `lifecycle ${op} (${err})`);
    let selected = -1;
    for (const [act, idx, a0, a1] of acts) { // Wasm op 20: JS Numbers, except acts 3/4 name their meta file in a0
      const ed = eds[idx];
      if (act === 1) await this.finishDestroyingEdition(nd, ed, { skipBarrier: Boolean(a0) });
      else if (act === 2) { try { await this.removeGarbageEdition(nd, ed); } catch (e) { if (!a0) throw e; } }
      else if (act === 3) await rmEntry(ed.edDir, a0, `rm ${a0}`);
      else if (act === 4) {
        try { await this._flushExisting(ed.edDir, a0); }
        catch (e) { if (a1) await this._quarantine(ed.edDir, ed.edId, encName); throw e; }
      } else if (act === 5) {
        const ir = { mode: a0, cls: a1, edId: ed.edId, encName };
        try {
          await this._writeOneShot(ed.edDir, '.destroying', C.admdEncode(ir),
            { flush: a0 !== DUR_MODE_NONE, deleteOnFlushError: true });
        } catch (e) { await rmQuiet(ed.edDir, '.destroying'); throw e; }
        ed.destroyRec = ir;
      } else if (act === 6)
        await this._writeMetaOrQuar(ed.edDir, [['.stable', C.admtEncode(ed.rec)]], a0 === 1, ed.edId, encName);
      else if (act === 7) selected = idx;
      else if (act === 8) throw dbErr(C.planErrName(idx), `lifecycle ${op}`);
    }
    return selected;
  }
  async _loadNameEditions(name, create = false) {
    const encName = C.encodeDbName(name), root = await this._getRootDir(create);
    const nd = root ? await this._getDir(root, encName, create, create ? 'exists' : 'database-corrupt', encName) : null;
    const eds = nd ? await this.classifyNameDir(nd, encName) : [];
    return { encName, nd, eds, garb: eds.filter((e) => e.stateId === 5) };
  }
  _preflight(op, list, msgOp) {
    const dc = this._durabilityClass & 0xff; let def = 0;
    for (let i = 0; i < list.length; i += 4096) {
      const e = Number((C.wcCtl(20, [op, dc, this._edSums(list.slice(i, i + 4096))]) ?? [6n])[0]);
      if (!e) continue;
      if (op === 4 ? e === 1 : e === 5) { def = e; continue; }
      throw dbErr(C.planErrName(e), `lifecycle ${msgOp} (${e})`);
    }
    if (def) throw dbErr(C.planErrName(def), `lifecycle ${msgOp} (${def})`);
  }
  async _runChunks(op, nd, list, encName) {
    for (let i = 0; i < list.length; i += 4096) await this._execPlan(op, nd, list.slice(i, i + 4096), encName);
  }
  async _planDir(op, nd, eds, encName, garb) {
    if (eds.length <= 4096) return await this._execPlan(op, nd, eds, encName);
    const ng = eds.filter((e) => e.stateId !== 5);
    if (op === 1) {
      if (ng.length > 4096) throw dbErr('database-corrupt', 'lifecycle 1');
      if (!ng.length || (ng.length === 1 && ng[0].stateId === 0)) {
        if (ng.length) { await this._execPlan(4, nd, ng, encName); await this._execPlan(6, nd, ng, encName); }
        await this._runChunks(ng.length ? 8 : 6, nd, garb, encName); throw dbErr('not-found', `${encName} not found`);
      }
      return eds.indexOf(ng[await this._execPlan(1, nd, ng, encName)]);
    }
    this._preflight(op === 0 ? 7 : 4, op === 0 ? ng : eds, op);
    if (op === 2) { await this._runChunks(5, nd, ng, encName); await this._runChunks(6, nd, ng, encName); }
    else if (ng.length) await this._runChunks(0, nd, ng, encName);
    await this._runChunks(op === 0 ? 0 : 6, nd, garb, encName);
    return -1;
  }
  createEdition(name, initF, { mode, cls, heapBudget }) {
    const snaps = [
      ['genesis.adms', toOwnedBytes(initF.genesisBytes)], ['log-1.adml', toOwnedBytes(initF.log1HeaderBytes)],
      ['manifest.0', toOwnedBytes(initF.manifest0Bytes)], ['manifest.1', new Uint8Array(0)],
    ];
    return this._withLock(name, async (encName) => {
      const { nd, eds, garb } = await this._loadNameEditions(name, true);
      await this._planDir(0, nd, eds, encName, garb);
      const edId = bytesToHex(this._randomBytes(8)), doFl = mode !== DUR_MODE_NONE;
      const edDir = await nd.getDirectoryHandle(`ed-${edId}`, { create: true });
      const cre = { mode, cls, heapBudget, edId, encName };
      for (const [fn, by] of snaps) await this._writeOneShot(edDir, fn, by, { flush: doFl });
      await this._writeMetaOrQuar(edDir, [['.created', C.admkEncode(cre)], ['.stable', C.admtEncode(cre)]],
        doFl, edId, encName);
      return { edId, encName };
    });
  }
  async openPrepare(name) {
    const encName = C.encodeDbName(name), lock = await this.acquireNameLock(encName);
    let handedOff = false;
    try {
      const { nd, eds, garb } = await this._loadNameEditions(name, false);
      if (!nd) throw dbErr('not-found', `${name} not found`);
      const ed = eds[await this._planDir(1, nd, eds, encName, garb)];
      const wf = await this._readFileVal(ed.edDir, '.write-failed', { maxBytes: 512 });
      const slotB = (rv) => (rv.kind === 'ok' ? rv.bytes : new Uint8Array(0));
      const ctx = {
        name, encName, nameDir: nd, ed, garbage: garb, lock, rec: ed.rec, stableValid: ed.stateId === 2,
        isUnstable: ed.stateId === 3, stbInvalidPresent: ed.stbInvalidPresent,
        quarantined: wf.kind !== 'absent' || this.quarantineRegistry.has(`${encName}/${ed.edId}`),
        slot0Bytes: slotB(ed.slot0Rv), slot1Bytes: slotB(ed.slot1Rv), release: () => lock.release(),
        createSession: (dm, dc, hb) => new OpfsDbSession(this, {
          name, encName, edId: ed.edId, edDirHandle: ed.edDir, lockLease: lock,
          durMode: dm, durClass: dc, heapBudget: hb,
        }),
      };
      handedOff = true; return ctx;
    } finally { if (!handedOff) await lock.release(); }
  }
  async runCreationBarrierAndStabilize(c) {
    await this._execPlan(3, c.nameDir, [c.ed, ...c.garbage.slice(0, 4095)], c.encName);
    if (c.garbage.length > 4095) await this._runChunks(8, c.nameDir, c.garbage.slice(4095), c.encName);
  }
  destroyDatabase(name) {
    return this._withLock(name, async (encName) => {
      const { nd, eds, garb } = await this._loadNameEditions(name, false);
      if (nd && eds.length) await this._planDir(2, nd, eds, encName, garb);
    });
  }
}
for (const k of ['durabilityClass', 'strongestRootClass'])
  Object.defineProperty(OpfsAdapter.prototype, k, { get() { return this[`_${k}`]; } });
