// examples/alienpic/playground/web/playground_llm_worker.mjs
// Thin unloadable ES-module Web Worker hosting alienpic_llm.wasm (KV-cached Mini-GPT); routing, prompt framing,
// clamps, strict tool-call parsing & replies run in the Pure-Alien llmw_step (pg_ml_worker_core.aln).

import { attachWorkerLoop, initWorkerWasmCaller, rawTransferBytes } from "./playground_wasm_rt.mjs";
import { pgCoreCall, plain } from "./playground_core_bridge.mjs";

const TE = new TextEncoder(), LLM_EXPORTS = new Set(["llm_validate_pack", "llm_generate", "llm_eval_logits"]);
let wasmCaller = null, packB64 = "", packMeta = null;
const callWasm = (fn, bytes, initCap = 262144) => { if (!wasmCaller) throw new Error("LLM Wasm not initialized"); return wasmCaller.callJson(fn, bytes, { initCap }); };

attachWorkerLoop(async (msg) => {
  const t0 = performance.now(), { id, type, packBytes, packB64: pk, wasmBytes: _b, wasmModule: _m, ...m } = msg;
  if (type === "INIT") {
    wasmCaller = await initWorkerWasmCaller(msg, "./alienpic_llm.wasm", { maxLinearBytes: 64 << 20, largePayloadThreshold: 48 << 20, label: "llm" });
  }
  const base = { msg: { ...m, type, hasPack: Boolean(packBytes) }, meta: packMeta };
  let s = pgCoreCall("llmw_step", base);
  if (s?.call !== undefined) { // exactly one allowlisted LLM Wasm call; the (large) ALNM1 pack never enters Alien
    const { fn, req, cap } = plain(s.call) && LLM_EXPORTS.has(s.call.fn) && plain(s.k) ? s.call : {};
    if (!fn) throw new Error("llmw_step: unexpected LLM Wasm call (fail-closed)");
    const input = req ? TE.encode(JSON.stringify({ ...req, pack_b64: pk || packB64 }))
      : rawTransferBytes({ bytes: packBytes });
    s = pgCoreCall("llmw_step", { ...base, k: s.k, res: callWasm(fn, input, cap), ms: performance.now() - t0 });
  }
  if (s?.ok !== true || s.call !== undefined || !plain(s.reply)) throw new Error(s?.error || "llmw_step: bad reply");
  if (s.adopt === true) { packMeta = s.reply.data; packB64 = pk; }
  return { id, type, ms: performance.now() - t0, ...s.reply };
}, (m) => ({ llmGenId: m.llmGenId | 0, status: "error" }));
