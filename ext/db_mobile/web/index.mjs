/**
 * AlienDB Mobile main-thread zero-dependency Web ESM SDK (Design sections 2, 5.4, 5.6; Storage Design section 7.1).
 * Thin browser API shim: feature-floor probe, `navigator.storage.persist()`, Dedicated Worker /
 * MessagePort RPC transport, `AbortSignal` cancellation forwarding, and `AsyncIterable` live queries.
 */
import * as C from './admp_codec.mjs';
export {
  ADMP_WASM_TOTAL_CAP, AlienDBError, DUR_CLASS_NONE, DUR_CLASS_POWER, DUR_CLASS_TERM, DUR_MODE_FULL, DUR_MODE_NONE,
  DUR_MODE_NORMAL, I61_MAX, I61_MIN, OP, PROFILE_CORE, PROFILE_FULL, PROFILE_LOCAL, PROFILE_SEARCH, STATUS, U60_MAX,
  assertI61, assertU60, hasWebCodec, initWebCodec,
} from './admp_codec.mjs';

const { assertI61, dbErr, toOwnedBytes, takeHead } = C;
const WASM_TAIL_CALL_PROBE = new Uint8Array([
  0, 97, 115, 109, 1, 0, 0, 0, 1, 4, 1, 96, 0, 0, 3, 2, 1, 0, 10, 6, 1, 4, 0, 18, 0, 11,
]);
export function checkPlatformSupport(env = globalThis, { allowInsecureTestHost = false } = {}) {
  const secureContext = allowInsecureTestHost ? true : env.isSecureContext === true, nav = env.navigator;
  let wasmTailCalls = false;
  try {
    const wa = env.WebAssembly, validateFn = wa?.validate;
    wasmTailCalls = typeof validateFn === 'function' && validateFn.call(wa, WASM_TAIL_CALL_PROBE) === true;
  } catch {}
  const opfs = typeof nav?.storage?.getDirectory === 'function' && C.hasSyncAccessHandle(env);
  const webLocks = typeof nav?.locks?.request === 'function';
  const details = { secureContext, wasmTailCalls, opfs, webLocks };
  const missing = [
    !secureContext && 'secure-context', !wasmTailCalls && 'wasm-tail-calls',
    !opfs && 'opfs-sync-access-handle', !webLocks && 'web-locks',
  ].filter(Boolean);
  return { supported: !missing.length, missing, details };
}
async function requestPersist(env = globalThis) {
  try {
    const st = env.navigator?.storage, fn = st?.persist;
    return typeof fn === 'function' && (await fn.call(st)) === true;
  } catch { return false; }
}
class AsyncEventQueue {
  constructor(onCancel) {
    this._buf = { a: [], h: 0 }; this._wait = { a: [], h: 0 }; this._ended = false; this._onCancel = onCancel;
  }
  push(item) {
    if (this._ended) return;
    if (this._wait.h < this._wait.a.length) takeHead(this._wait)({ value: item, done: false });
    else this._buf.a.push(item);
  }
  end(fin) {
    if (this._ended) return;
    if (fin !== undefined) this.push(fin); this._ended = true;
    while (this._wait.h < this._wait.a.length) takeHead(this._wait)({ value: undefined, done: true });
  }
  [Symbol.asyncIterator]() {
    const s = this;
    return {
      next: () => (s._buf.h < s._buf.a.length ? Promise.resolve({ value: takeHead(s._buf), done: false })
        : s._ended ? Promise.resolve({ value: undefined, done: true }) : new Promise((r) => s._wait.a.push(r))),
      async return() { s.end(); if (s._onCancel) await s._onCancel(); return { value: undefined, done: true }; },
    };
  }
}
class WorkerTransport {
  constructor({ host = null, port = null, workerUrl = null, WorkerCtor = null } = {}) {
    const dispatch = host ? C.buildRpcDispatch(host, {
      destroy: (a) => host.destroy(a.name, a),
      maintainCheckpoint: (a) => host.maintainCheckpoint(a.dbId, { cancelToken: a.cancelToken }),
    }) : null;
    Object.assign(this, {
      _host: host, _dispatch: dispatch, _port: port, _worker: null, _nextRpcId: 1, _nextStreamId: 1,
      _pending: new Map(), _streams: new Map(), _capabilitiesChecked: false, _terminated: false,
    });
    if (!host) {
      if (!port) {
        const Ctor = WorkerCtor ?? globalThis.Worker;
        if (typeof Ctor !== 'function') throw dbErr('unsupported-platform', 'Worker unavailable');
        this._port = this._worker = new Ctor(workerUrl ?? new URL('./worker.mjs', import.meta.url), { type: 'module' });
      }
      this._bindPort(this._port);
    }
  }
  get terminated() { return this._terminated; }
  _fail(err) {
    if (this._terminated) return;
    this._terminated = true;
    if (this._worker) {
      try { if (typeof this._worker.terminate === 'function') this._worker.terminate(); } catch {}
      this._worker = this._port = null;
    }
    if (sharedWorkerState?.transport === this) sharedWorkerState = null;
    for (const p of this._pending.values()) p.reject(err); this._pending.clear();
    for (const s of this._streams.values()) { try { s.end('closed'); } catch {} } this._streams.clear();
  }
  terminate() { this._fail(dbErr('handle-poisoned', 'transport terminated')); }
  async ensureCapabilities() {
    if (!this._capabilitiesChecked) { await this.call('checkCapabilities', {}); this._capabilitiesChecked = true; }
  }
  _bindPort(port) {
    const onMsg = (ev) => {
      const msg = ev && typeof ev === 'object' && 'data' in ev ? ev.data : ev;
      if (!msg || typeof msg !== 'object') return;
      if (msg.type === 'stream-event') { this._streams.get(msg.streamId)?.emit(msg.event); return; }
      if (msg.type === 'stream-end') {
        const s = this._streams.get(msg.streamId); if (s) { this._streams.delete(msg.streamId); s.end(msg.reason); }
        return;
      }
      const p = this._pending.get(msg.id); if (!p) return;
      this._pending.delete(msg.id);
      if (msg.ok === true) p.resolve(msg.result);
      else p.reject(dbErr(msg.error?.code || 'protocol-error', msg.error?.message || 'err', msg.error?.status || 0));
    };
    const onErr = (ev) => this._fail(dbErr('handle-poisoned', `worker: ${ev?.message || ev?.type || 'error'}`));
    if (typeof port.addEventListener === 'function') {
      port.addEventListener('message', onMsg); port.addEventListener('error', onErr);
      port.addEventListener('messageerror', onErr); if (typeof port.start === 'function') port.start();
    } else Object.assign(port, { onmessage: onMsg, onerror: onErr, onmessageerror: onErr });
  }
  async call(cmd, args) {
    if (this._terminated) throw dbErr('handle-poisoned', 'transport terminated');
    if (this._dispatch) {
      if (typeof cmd !== 'string' || !Object.hasOwn(this._dispatch, cmd)) throw dbErr('bad-argument', `cmd ${cmd}`);
      return await this._dispatch[cmd](args);
    }
    const id = this._nextRpcId++;
    return await new Promise((resolve, reject) => {
      this._pending.set(id, { resolve, reject });
      try { this._port.postMessage({ id, cmd, args }); } catch (e) {
        this._pending.delete(id);
        reject(dbErr('handle-poisoned', `postMessage: ${C.errStr(e)}`));
      }
    });
  }
  nextToken() { return this._nextRpcId++; }
  postCancelCheckpoint(dbId, tok) {
    if (this._terminated) return;
    if (this._host) this._host.cancelCheckpoint(dbId, tok);
    else this._port.postMessage({ type: 'cancel-checkpoint', dbId, cancelToken: tok });
  }
  async subscribeStream(dbId, spec, obs) {
    if (this._host) return await this._host.subscribe(dbId, spec, obs);
    const sid = this._nextStreamId++; this._streams.set(sid, obs);
    try { return await this.call('subscribe', { dbId, spec, streamId: sid }); }
    catch (e) { this._streams.delete(sid); throw e; }
  }
}
let sharedWorkerState = null;
export function disposeSharedWorker() {
  if (sharedWorkerState) { const s = sharedWorkerState; sharedWorkerState = null; s.transport.terminate(); }
}
function getTransport(options = {}) {
  const o = options ?? {};
  if (o.host || o.port) return {
    transport: new WorkerTransport(o.host ? { host: o.host } : { port: o.port }),
    isShared: false, isTransientWorker: false,
  };
  const env = o.env ?? globalThis;
  const sup = checkPlatformSupport(env, { allowInsecureTestHost: Boolean(o.allowInsecureTestHost) });
  if (!sup.supported) throw dbErr('unsupported-platform', `missing: ${sup.missing.join(', ')}`, 0, sup);
  const wUrl = o.workerUrl ?? null, key = wUrl ? String(wUrl) : 'default', Ctor = env.Worker ?? globalThis.Worker;
  const mkT = (isShared, isTransientWorker) => ({ transport: new WorkerTransport({ workerUrl: wUrl, WorkerCtor: Ctor }),
    isShared, isTransientWorker });
  if (o.dedicatedWorker || (sharedWorkerState && sharedWorkerState.workerUrlKey !== key)) return mkT(false, true);
  if (sharedWorkerState && !sharedWorkerState.transport.terminated)
    return { transport: sharedWorkerState.transport, isShared: true, isTransientWorker: false };
  const info = mkT(true, false); sharedWorkerState = { transport: info.transport, workerUrlKey: key, activeDbs: 0 };
  return info;
}
const OPT_CLS = Object.assign(Object.create(null), {
  host: 0, port: 0, env: 0, workerUrl: 0, dedicatedWorker: 0, allowInsecureTestHost: 0,
  wasmUrl: 1, codecWasmUrl: 1, sealWasmUrl: 1, wasmBytes: 2, codecWasmBytes: 2, sealWasmBytes: 2, seal: 3,
});
function sanitizeWorkerOptions(options = {}) {
  const clean = Object.create(null), src = options ?? {};
  try {
    for (const k of Object.keys(src)) {
      const cls = Object.hasOwn(OPT_CLS, k) ? OPT_CLS[k] : 4; if (cls === 0) continue;
      const v = src[k];
      if (cls === 1 && v != null) clean[k] = String(v);
      else if (cls === 2 && v != null && !(v instanceof WebAssembly.Module)) clean[k] = toOwnedBytes(v);
      else if (cls === 3) clean[k] = C.snapSealCfg(v);
      else clean[k] = v;
    }
    return clean;
  } catch (e) { C.wipeSealCfg(clean.seal); throw e; }
}
export class AlienDBMobile {
  constructor(transport, meta, { isShared = false, isTransientWorker = false } = {}) {
    Object.assign(this, {
      _transport: transport, _isShared: isShared, _isTransientWorker: isTransientWorker,
      _dbId: meta.dbId, name: meta.name, profile: meta.profile, readOnly: Boolean(meta.readOnly),
      durabilityDegraded: Boolean(meta.durabilityDegraded), persisted: Boolean(meta.persisted),
      manifestGeneration: meta.manifestGeneration ?? 0n, _closed: false,
    });
  }
  get closed() { return this._closed; }
  get dbId() { return this._dbId; }
  static checkPlatformSupport(env = globalThis, opts) { return checkPlatformSupport(env, opts); }
  static disposeSharedWorker() { disposeSharedWorker(); }
  static async _withClean(opts, persist, keepOpen, fn) {
    let clean = null, info = null, ok = false;
    try {
      clean = sanitizeWorkerOptions(opts); info = getTransport(opts); await info.transport.ensureCapabilities();
      if (persist) {
        const persisted = await requestPersist(opts?.env ?? globalThis);
        await info.transport.call('setPersisted', { persisted });
      }
      const res = await fn(info, clean); ok = true; return res;
    } finally {
      if (info?.isTransientWorker && (!ok || !keepOpen)) info.transport.terminate();
      C.wipeSealCfg(clean?.seal);
    }
  }
  static create(opts) { return AlienDBMobile._withClean(opts, true, false, (i, c) => i.transport.call('create', c)); }
  static open(opts) {
    return AlienDBMobile._withClean(opts, true, true, async (info, c) => {
      const m = await info.transport.call('open', c);
      if (info.isShared && sharedWorkerState?.transport === info.transport) sharedWorkerState.activeDbs++;
      return new AlienDBMobile(info.transport, m, info);
    });
  }
  static destroy(name, opts = {}) {
    return AlienDBMobile._withClean(opts, false, false, (i, c) => (c.name = name, i.transport.call('destroy', c)));
  }
  _c(cmd, ex) { return this._transport.call(cmd, ex ? { dbId: this._dbId, ...ex } : { dbId: this._dbId }); }
  write(ops, options = {}) { return this._c('write', { ops, options }); }
  async get(t, pk) { assertI61(t, 'tableId'); assertI61(pk, 'pk'); return await this._c('get', { tableId: t, pk }); }
  async syncCreateGroup(g) { assertI61(g, 'groupId'); return await this._c('syncCreateGroup', { groupId: g }); }
  async syncJoin(g) { assertI61(g, 'groupId'); return await this._c('syncJoin', { groupId: g }); }
  async syncPass(peerId, passId, budgetRoundTrips = 16n) {
    assertI61(passId, 'passId'); assertI61(budgetRoundTrips, 'budgetRoundTrips');
    return await this._c('syncPass', { peerId, passId, budgetRoundTrips });
  }
  async maintainCheckpoint(options = {}) {
    const sig = options?.signal ?? null; if (sig?.aborted) throw dbErr('aborted', 'checkpoint aborted');
    const tok = this._transport.nextToken();
    const onAb = sig ? () => this._transport.postCancelCheckpoint(this._dbId, tok) : null;
    if (onAb) sig.addEventListener('abort', onAb, { once: true });
    try { return await this._c('maintainCheckpoint', { cancelToken: tok }); }
    finally { if (onAb) sig.removeEventListener('abort', onAb); }
  }
  subscribe(spec) {
    let subId = null, cancelled = false;
    const q = new AsyncEventQueue(async () => {
      cancelled = true;
      if (subId !== null) { const s = subId; subId = null; await this._c('unsubscribe', { subId: s }); }
    });
    const obs = { emit: (ev) => q.push(ev), end: (reason) => q.end({ type: 'closed', reason }) };
    this._transport.subscribeStream(this._dbId, spec, obs).then(
      (r) => {
        if (cancelled) this._c('unsubscribe', { subId: r.subscriptionId }).catch(() => {});
        else subId = r.subscriptionId;
      },
      () => q.end({ type: 'closed', reason: 'closed' }),
    );
    return q;
  }
  async close() {
    if (this._closed) return;
    this._closed = true;
    try { await this._c('close'); } finally {
      if (this._isTransientWorker) this._transport.terminate();
      else if (this._isShared && sharedWorkerState?.transport === this._transport)
        sharedWorkerState.activeDbs = Math.max(0, sharedWorkerState.activeDbs - 1);
    }
  }
}
for (const s of C.RPC_SPEC.join(' ').split(' ')) {
  const [k, f0, f1] = s.split(':');
  AlienDBMobile.prototype[k] = f1 ? function (a, b) { return this._c(k, { [f0]: a, [f1]: b }); }
    : f0 ? function (a) { return this._c(k, { [f0]: a }); } : function () { return this._c(k); };
}
