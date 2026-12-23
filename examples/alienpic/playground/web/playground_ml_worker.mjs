// examples/alienpic/playground/web/playground_ml_worker.mjs
// Thin ES-module Web Worker hosting alienpic_ml.wasm; checkpoint state, 2-phase staging (incl. STAGE_TRANSFER
// admission) & generation fencing run in the Pure-Alien pg_ml_worker_core.aln step machine (playground_core.wasm).

import { attachWorkerLoop, base64ToBytes, bytesToBase64, initWorkerWasmCaller, rawTransferBytes } from "./playground_wasm_rt.mjs";
import { pgCoreCall, plain } from "./playground_core_bridge.mjs";

const TE = new TextEncoder(), stagedTransfers = new Map();
const ML_EXPORTS = new Set(["ml_validate_pack", "ml_init_pack", "ml_train_step", "ml_eval_split", "ml_score_online",
  "ml_check_config"]);
let wasmCaller = null, initSeq = 0, S = { bootId: 1, workerGen: 0, modelGen: 0 };
/** Disjoint mlw_step shapes: an allowlisted call (exactly one of b64/text + continuation) XOR a terminal {S, reply}. */
const isCall = (s) => s?.ok === true && plain(s.call) && plain(s.k) && s.S === undefined && s.reply === undefined
  && ML_EXPORTS.has(s.call.fn) && (typeof s.call.b64 === "string") !== (typeof s.call.text === "string");
const isTerminal = (s) => s?.ok === true && s.call === undefined && s.k === undefined && plain(s.S) && plain(s.reply);
const terminalOf = (s) => {
  if (!isTerminal(s)) throw new Error(s?.error || "mlw_step: malformed or unfinished worker step (fail-closed)");
  return s;
};

attachWorkerLoop(async (msg) => {
  const t0 = performance.now(), { id, type, transferBuf: _t, wasmBytes: _b, wasmModule: _m, bytes: _by, ...m } = msg;
  const xid = String(msg.xid || "");
  for (const k of ["expectBootId", "expectWorkerGen", "expectModelGen"]) { // NaN/Infinity fences never become null
    if (typeof m[k] === "number" && !Number.isFinite(m[k])) m[k] = String(m[k]); // "NaN" never equals any integer
  }
  const ret = (extra) => ({ id, type, bootId: S.bootId, workerGen: S.workerGen, modelGen: S.modelGen,
    ms: performance.now() - t0, ...extra });
  const req = { msg: { ...m, type, xid }, now: Math.floor(Date.now() / 1000) };
  if (type === "INIT") { // adopt boot/gen and drop staging before awaiting Wasm so no stale staging crosses generations
    const seq = ++initSeq;
    stagedTransfers.clear(); wasmCaller = null;
    S = terminalOf(pgCoreCall("mlw_step", { S, ...req, begin: true })).S; // adopt boot/gen (Alien rejects INIT_BEGIN)
    const wc = await initWorkerWasmCaller(msg, "./alienpic_ml.wasm", { maxLinearBytes: 24 << 20, label: "ml" });
    if (seq !== initSeq) return ret({ ok: false, error: "INIT superseded by a newer INIT", ms: 0 });
    wasmCaller = wc;
  } else if (type === "STAGE_TRANSFER") req.n = rawTransferBytes(msg).length; // admitted in Alien (S.ready, xid, bytes)
  else if (type === "IPC_DISCARD" || type === "IPC_RELEASE") { // a release hands the staged bytes over exactly once
    const st = stagedTransfers.get(xid);
    stagedTransfers.delete(xid);
    if (type === "IPC_RELEASE") Object.assign(req, { raw: st ? bytesToBase64(st.bytes) : null, xop: st?.op || "" });
  } else if (type === "SET_PACK" || type === "BOOTSTRAP_PRETRAINED") req.raw = bytesToBase64(rawTransferBytes(msg));
  let s = pgCoreCall("mlw_step", { S, ...req });
  for (let n = 0; isCall(s) && n < 16; n++) { // <= 16 allowlisted ML Wasm calls per message
    if (!wasmCaller) throw new Error("ML Wasm not initialized");
    const { fn, b64, text, cap } = s.call, input = typeof b64 === "string" ? base64ToBytes(b64) : TE.encode(text);
    s = pgCoreCall("mlw_step", { S, ...req, k: s.k, res: wasmCaller.callJson(fn, input, { initCap: cap }) });
  }
  S = terminalOf(s).S;
  if (plain(s.stage)) stagedTransfers.set(xid, { bytes: rawTransferBytes(msg), op: s.stage.op }); // Alien-normalized op
  return ret(s.reply);
}, () => ({ workerGen: S.workerGen, modelGen: S.modelGen }));
