// examples/alienpic/playground/web/playground_wh_worker.mjs
// Thin ES-module Web Worker hosting alienpic_warehouse.wasm; 3-tuple fencing, 2-phase linear IPC staging, the catalog
// stripe allowlist & Wasm call plans run in the Pure-Alien whw_step (pg_ml_worker_core.aln).

import { attachWorkerLoop, bytesToBase64, initWorkerWasmCaller, rawTransferBytes } from "./playground_wasm_rt.mjs";
import { pgCoreCall, plain } from "./playground_core_bridge.mjs";

const TE = new TextEncoder(), stagedTransfers = new Map();
const WH_EXPORTS = new Set(["wh_validate_import", "wh_summary_fast", "wh_query_aql", "wh_extract_ml_split",
  "wh_encode_delta"]);
let wasmCaller = null, S = { workerGen: 0, resetEpoch: 0, catalogRev: 0 };
let catalog = { users_dim_b64: "", account_events_b64: "", engagement_events_b64: "", account_delta_b64: "", engagement_delta_b64: "" };

const callWasm = (fn, bytes, initCap = 524288) => { if (!wasmCaller) throw new Error("Warehouse Wasm not initialized"); return wasmCaller.callJson(fn, bytes, { initCap }); };

attachWorkerLoop(async (msg) => {
  const t0 = performance.now(), { id, type, catalog: c, transferBuf: _t, wasmBytes: _b, wasmModule: _m, bytes: _y,
    ...m } = msg;
  const xid = String(msg.xid || ""), st = stagedTransfers.get(xid), raw = rawTransferBytes(msg); // bytes stay in JS
  const p = pgCoreCall("whw_step", { S, msg: { ...m, type, xid, n: raw.length }, staged: st?.info });
  if (p?.ok !== true || !plain(p.S) || !plain(p.reply)) throw new Error(p?.error || "whw_step: malformed plan");
  S = p.S; // INIT adopts its fences before awaiting Wasm (a failed init still reports them)
  if (p.init === true) {
    stagedTransfers.clear();
    wasmCaller = await initWorkerWasmCaller(msg, "./alienpic_warehouse.wasm", { maxLinearBytes: 64 << 20,
      largePayloadThreshold: 48 << 20, label: "warehouse" });
  }
  if (plain(p.stage)) stagedTransfers.set(xid, { bytes: raw, info: p.stage }); // info: Alien-normalized {op, meta}
  if (p.drop === true) stagedTransfers.delete(xid);
  let out = {};
  if (p.call !== undefined) { // one allowlisted call: raw bytes, a candidate catalog, or catalog fields + args as JSON
    const [fn, src, cat, args, cap, field] = Array.isArray(p.call) && WH_EXPORTS.has(p.call[0]) ? p.call : [];
    if (!fn) throw new Error("whw_step: unexpected Warehouse Wasm call (fail-closed)");
    const base = src === "msg" ? c : src === "table" ? { ...catalog, [field]: bytesToBase64(st.bytes) } : catalog;
    const cand = { ...Object.fromEntries(cat.map((k) => [k, base?.[k] || ""])), ...args }; // msg / table: 5 stripes
    const input = src === "staged" ? st.bytes : src === "bytes" ? raw : TE.encode(JSON.stringify(cand));
    const r = callWasm(fn, input, cap), ok = Boolean(r?.ok), adopt = ok && plain(p.adopt);
    if (adopt) { catalog = cand; S = { ...S, ...p.adopt }; } // a candidate commits only once wh_summary_fast passes
    out = { ok, data: r, error: adopt ? "" : r?.error || p.dflt || "" };
  }
  return { id, type, ...S, ms: performance.now() - t0, ...p.reply, ...out };
}, () => ({ ...S }));
