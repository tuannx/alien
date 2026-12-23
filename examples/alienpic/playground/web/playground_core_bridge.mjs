// examples/alienpic/playground/web/playground_core_bridge.mjs
// Thin browser/Node bridge loading the Pure-Alien playground_core.wasm Wasm32 library.

import { compileWasmModule, createStatelessWasmCaller } from "./playground_wasm_rt.mjs";

const TE = new TextEncoder();
const TD = new TextDecoder("utf-8", { fatal: true, ignoreBOM: true });
const wellFormed = (s) => (typeof s.toWellFormed === "function" ? s.toWellFormed() : TD.decode(TE.encode(s)));

function normalizeWellFormed(v) {
  if (typeof v === "string") return wellFormed(v);
  if (typeof v === "function") return undefined;
  if (Array.isArray(v)) {
    const out = new Array(v.length);
    for (let i = 0; i < v.length; i++) out[i] = normalizeWellFormed(v[i]);
    return out;
  }
  if (ArrayBuffer.isView(v)) throw new TypeError("TypedArray not allowed in JSON RPC params");
  if (v && typeof v === "object") {
    const out = Object.create(null);
    for (const [k, val] of Object.entries(v)) {
      if (k === "toJSON" || typeof val === "function") continue;
      Object.defineProperty(out, wellFormed(k), {
        value: normalizeWellFormed(val), enumerable: true, configurable: true, writable: true,
      });
    }
    return out;
  }
  return v;
}

/** Fetch (or read under Node) a same-directory Pure-Alien Wasm32 module as a fail-closed stateless caller. */
export async function loadWasm(name, label) {
  const url = new URL(`./${name}.wasm`, import.meta.url), resp = url.protocol === "file:" ? null : await fetch(url);
  if (resp && !resp.ok) throw new Error(`HTTP ${resp.status} fetching ${name}.wasm`);
  const bytes = resp ? new Uint8Array(await resp.arrayBuffer()) : (await import("node:fs")).readFileSync(url);
  return createStatelessWasmCaller({ module: await compileWasmModule(bytes), label });
}

const coreCaller = await loadWasm("playground_core", "pg_core");

export function pgCoreCall(op, params = {}, initCap = 65536) {
  const req = params && typeof params === "object" ? normalizeWellFormed(params) : Object.create(null);
  Object.defineProperty(req, "op", { value: wellFormed(String(op)), enumerable: true, configurable: true, writable: true });
  return coreCaller.callJson("pg_core_call", TE.encode(JSON.stringify(req)), { initCap });
}

/** Pure-Alien step-machine protocol (op = app_script | os_script | ...): start {name, args, live}, then resume
 *  {k, res, live} with each yielded host step's result. Every response must be exactly one of a well-formed step
 *  {ok, step: [name, ...args], k} or a terminal {ok, done, result: object}; anything else fails closed with
 *  {ok: false, scriptFailed: true, error}. */
export const plain = (o) => Boolean(o) && typeof o === "object" && !Array.isArray(o);
const isStep = (s) => s?.ok === true && Array.isArray(s.step) && s.step.length > 0 && typeof s.step[0] === "string"
  && plain(s.k) && s.done === undefined && s.result === undefined;
const isDone = (s) => s?.ok === true && s.done === true && s.step === undefined && s.k === undefined && plain(s.result);
function* scriptSteps(op, name, args, live, call) {
  let s = call(op, { name, args, live: live() });
  for (let n = 0; isStep(s) && n < 100000; n++) {
    s = call(op, { k: s.k, res: (yield s.step) ?? null, live: live() });
  }
  if (isDone(s)) return s.result;
  return { ok: false, scriptFailed: true, error: s?.error || `${op}: malformed or unfinished Pure-Alien flow` };
}
const hostStep = (op, steps, [fn, ...a]) => {
  if (!Object.hasOwn(steps, fn)) throw new Error(`${op}: unknown host step ${fn}`);
  return steps[fn](...a);
};

/** Drive a step-machine flow, then fin(result) in the SAME turn as the last host step (a gate check and its
 *  effect never straddle a microtask). Only thenable host results are awaited; returns fin's value or a Promise. */
export function pgRunScriptThen(op, name, args, steps, live = () => ({}), call = pgCoreCall, fin = (x) => x) {
  const g = scriptSteps(op, name, args, live, call);
  const run = (r) => {
    while (!r.done) {
      const v = hostStep(op, steps, r.value);
      if (v && typeof v.then === "function") return Promise.resolve(v).then((x) => run(g.next(x)));
      r = g.next(v);
    }
    return fin(r.value);
  };
  return run(g.next());
}
/** Promise-returning pgRunScriptThen (synchronous host steps + effects still share one turn). */
export async function pgRunScript(...a) { return pgRunScriptThen(...a); }

/** Synchronous pgRunScript for flows whose host steps are all synchronous. */
export function pgRunScriptSync(op, name, args, steps, live = () => ({}), call = pgCoreCall) {
  const g = scriptSteps(op, name, args, live, call);
  for (let r = g.next(); ; r = g.next(hostStep(op, steps, r.value))) if (r.done) return r.value;
}

export function pgB64uEncode(bytes) {
  const u8 = bytes instanceof Uint8Array ? bytes : new Uint8Array(bytes || 0);
  const r = coreCaller.callBytes("pg_b64u_encode", u8, { initCap: Math.max(64, Math.ceil((u8.length * 4) / 3) + 16) });
  if (!r.ok) throw new Error(r.error || "pg_b64u_encode failed");
  return TD.decode(r.bytes);
}

export function pgB64uDecode(b64u, maxBytes) {
  if (!Number.isSafeInteger(maxBytes) || maxBytes < 0 || maxBytes > 0x7fffffff) {
    throw new Error(`Invalid maxBytes for pgB64uDecode: ${maxBytes}`);
  }
  const ascii = TE.encode(String(b64u ?? ""));
  const inp = new Uint8Array(4 + ascii.length);
  new DataView(inp.buffer).setUint32(0, maxBytes, true);
  inp.set(ascii, 4);
  const initCap = Math.min(Math.max(64, maxBytes + 64), 65536);
  const r = coreCaller.callBytes("pg_b64u_decode", inp, { initCap, hasErrSentinel: false });
  if (!r.ok || r.bytes.length < 1) throw new Error(r.error || "Invalid base64url share payload");
  const payload = r.bytes.subarray(1);
  if (r.bytes[0] !== 0) throw new Error(payload.length ? TD.decode(payload) : "Invalid base64url share payload");
  return payload.slice();
}

export function pgBuildMultipart(meta, photoBytes) {
  const metaBytes = TE.encode(JSON.stringify(normalizeWellFormed(meta)));
  const ph = photoBytes && photoBytes.length > 0 ? photoBytes : new Uint8Array(0);
  const inp = new Uint8Array(4 + metaBytes.length + ph.length);
  new DataView(inp.buffer).setUint32(0, metaBytes.length, true);
  inp.set(metaBytes, 4);
  if (ph.length > 0) inp.set(ph, 4 + metaBytes.length);
  const r = coreCaller.callBytes("pg_build_multipart", inp, { initCap: inp.length + 1024 });
  if (!r.ok || r.bytes.length < 4) throw new Error(r.error || "pg_build_multipart failed");
  const ctLen = new DataView(r.bytes.buffer, r.bytes.byteOffset, 4).getUint32(0, true);
  return {
    contentType: TD.decode(r.bytes.subarray(4, 4 + ctLen)),
    bodyBytes: r.bytes.slice(4 + ctLen),
  };
}

const VT_HTML = "div span pre button table thead tbody tr th td ul li details summary input label select option img";
const VT_SVG = "svg path rect line polyline circle text", VT_NS = "http://www.w3.org/2000/svg";
const VT_TAGS = new Map([["", new Set(VT_HTML.split(" "))], [VT_NS, new Set(VT_SVG.split(" "))]]);
const VT_ATTRS = new Map(Object.entries({
  input: "type accept placeholder value checked disabled readonly name", label: "for", select: "name disabled",
  option: "value selected", img: "alt width height", details: "open", th: "colspan rowspan", td: "colspan rowspan",
  svg: "viewBox width height", path: "d fill stroke stroke-width", rect: "x y width height rx fill",
  line: "x1 y1 x2 y2 stroke stroke-width stroke-dasharray", polyline: "points fill stroke stroke-width",
  circle: "cx cy r fill", text: "x y fill font-size font-family",
}).map(([t, a]) => [t, new Set(a.split(" "))]));
const VT_PAINT = /^(none|currentColor|#[0-9a-fA-F]{3,8}|rgba?\([0-9.,%\s]+\))$/;
const vtAttrOk = (tag, k, v) => /^(id|title|role|tabindex|aria-[a-z-]+|data-[a-z0-9-]+)$/.test(k)
  || (VT_ATTRS.get(tag)?.has(k) === true && (k !== "type" || /^(file|text|checkbox)$/.test(v))
    && ((k !== "fill" && k !== "stroke") || VT_PAINT.test(v)));

/** Build an allowlisted Pure-Alien view tree { tag, cls, text, attrs, ns, act, disabled, ref, kids } into DOM. */
export function buildTree(doc, n, onAct = null, refs = null) {
  if (!VT_TAGS.get(n.ns || "")?.has(n.tag)) throw new Error(`buildTree refused <${n.tag}> (ns=${n.ns || "html"})`);
  const attrs = Object.entries(n.attrs || {}).map(([k, v]) => [k, String(v)]);
  for (const [k, v] of attrs) if (!vtAttrOk(n.tag, k, v)) throw new Error(`buildTree refused <${n.tag} ${k}="${v}">`);
  const el = n.ns ? doc.createElementNS(n.ns, n.tag) : doc.createElement(n.tag);
  if (n.cls) el.setAttribute("class", String(n.cls));
  if (n.text !== undefined) el.textContent = String(n.text);
  for (const [k, v] of attrs) el.setAttribute(k, v);
  if (n.tag === "button") { el.type = "button"; el.disabled = !!n.disabled; }
  if (n.act) el.addEventListener("click", () => onAct?.(n, el));
  if (n.ref && refs) refs[n.ref] = el;
  for (const k of n.kids || []) el.appendChild(buildTree(doc, k, onAct, refs));
  return el;
}
