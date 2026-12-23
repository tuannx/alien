// examples/alienpic/playground/web/playground_app.mjs
// Thin browser DOM/Worker orchestrator backed by Pure-Alien pg_wh_app_core.aln
// (Profile B CSP + Trusted Types compliant, zero innerHTML).

import {
  RELOAD_FLAG_AUTO_MIGRATE, RELOAD_FLAG_DIFF, applyDeltaAmdp, gestureTapeCount,
  hotReload, hotReloadLive, hotReloadReplayTape, startGestureTape, stopGestureTape,
} from "./am_web_dev_client.mjs";
import { createPlaygroundEngine } from "./playground_engine.mjs";
import { buildPresets, createCodeEditor, DB_PRESETS, WAREHOUSE_PRESETS } from "./playground_editor.mjs";
import { base64ToBytes, bytesToBase64, createPackManager, isFramedReadOnly } from "./playground_packs.mjs";
import { createWarehouseClient } from "./playground_wh_client.mjs";
import { createAlienOsHost } from "./playground_os_host.mjs";
import { assignTrustedSsrSrcdoc, createTrustedWorkerUrl } from "./playground_wasm_rt.mjs";
import { decodeShareHash, encodeShareHash } from "./playground_share.mjs";
import { createAlienOsUi } from "./playground_os_ui.mjs";
import { buildTree, pgCoreCall, pgRunScript } from "./playground_core_bridge.mjs";
import {
  buildMultipartBody, createLiveAlienPicHost, packFeedItemEvent,
  renderFunnelChartSvg, renderMlCurveSvg,
} from "./playground_live_host.mjs";

export { packFeedItemEvent, buildMultipartBody, renderFunnelChartSvg, renderMlCurveSvg, createLiveAlienPicHost };

const meta = (n) => document.querySelector(`meta[name="${n}"]`)?.content || "";
const fetchBytes = async (u) => { const r = await fetch(u); if (!r.ok) throw new Error(`HTTP ${r.status} fetching ${u}`); return new Uint8Array(await r.arrayBuffer()); };
const fetchText = async (u) => { const r = await fetch(u); if (!r.ok) throw new Error(`HTTP ${r.status} fetching ${u}`); return r.text(); };
const prettyJson = (s) => { try { return JSON.stringify(JSON.parse(s), null, 2); } catch { return s; } };

function makeWorkerRpc(relUrl) {
  const worker = new Worker(createTrustedWorkerUrl(relUrl, import.meta.url), { type: "module" });
  let nextId = 1, closed = false;
  const inflight = new Map();
  const rejectAll = (msg) => { for (const [, p] of inflight) p.reject(new Error(msg)); inflight.clear(); };
  worker.onmessage = (ev) => { const m = ev.data || {}, p = inflight.get(m.id); if (p) { inflight.delete(m.id); p.resolve(m); } };
  worker.onerror = (err) => { closed = true; rejectAll(err?.message || "Worker error"); };
  return {
    call(payload, transfer = []) {
      if (closed) return Promise.reject(new Error("Worker terminated"));
      const id = nextId++;
      return new Promise((resolve, reject) => {
        inflight.set(id, { resolve, reject });
        try { transfer?.length ? worker.postMessage({ ...payload, id }, transfer) : worker.postMessage({ ...payload, id }); }
        catch (err) { inflight.delete(id); reject(err); }
      });
    },
    terminate() { closed = true; rejectAll("Worker terminated"); worker.terminate(); },
  };
}

const runAppScript = (name, args, steps, live) => pgRunScript("app_script", name, args, steps, live);
const runHostScript = (name, args, steps, live) => pgRunScript("host_script", name, args, steps, live);
/** Await f(); a throw resolves to {err: message} for the Pure-Alien flow to report. */
const settle = async (f) => { try { return await f(); } catch (e) { return { err: String(e?.message || e) }; } };
/** Throw an AlienOS gate denial g so the surrounding flow step reports it. */
const mustOk = (g) => { if (!g.ok) throw new Error(g.error || "ERR_CAP_DENIED"); };
/** runHostScript resolving to its failure reason (null on success) for a rejected, malformed, or failed flow. */
const flowErr = (...a) => settle(() => runHostScript(...a))
  .then((r) => (r?.ok === true ? null : r?.err || r?.error || "Flow error"));
/** Pure-Alien pg_host_script Workbench button flow (a rejected or malformed flow re-enables the 50K button). */
const wbFlow = (ctx, name, args, run, more = {}) => {
  const steps = { status: ctx.ui.setStatus, gate: (l) => ctx.osHost.checkDwWrite(l), run: () => settle(run), ...more };
  return flowErr(name, { framed: ctx.framed, ...args }, steps)
    .then((e) => { if (e) { steps.btn?.(false, ""); steps.status("err", `Workbench ${name} failed: ${e}`); } });
};

/** AlienOS 2-phase linear IPC handoff of bytes to a staging Worker; resolves to the Worker's release reply. */
async function osTransfer(osHost, { src, dst, label, bytes, stagePost, releasePost, discardPost }) {
  const txBuf = bytes.slice().buffer;
  return (await osHost.transferLinearBuffer({
    src, dst, label, byteLen: txBuf.byteLength,
    onDetachPost: async (xid) => {
      const r = await stagePost(xid, txBuf);
      if (!r?.ok) throw new Error(r?.error || `${dst === "alienml" ? "ML" : "Warehouse"} STAGE_TRANSFER failed`);
    },
    onRelease: (xid) => releasePost(xid), onDiscard: (xid) => discardPost(xid),
  })).result;
}

function createUiRenderers(ctx) {
  const { doc, $, framed } = ctx;
  const statusDot = $("pg-status-dot"), statusText = $("pg-status-text"), statusMetrics = $("pg-status-metrics");
  const errBanner = $("pg-error-banner"), netList = $("pg-net-list"), netDetail = $("pg-net-detail"), dbCards = $("pg-db-cards");
  const setStatus = (kind, msg0, metrics = "") => {
    const msg = kind === "err" && ctx.editor ? ctx.editor.mapDiag(msg0, ctx.diagSnap) : msg0;
    statusDot.className = `pg-status-dot pg-dot-${kind}`; statusText.textContent = msg;
    if (metrics !== undefined) statusMetrics.textContent = metrics;
    errBanner.textContent = kind === "err" ? msg : ""; errBanner.classList.toggle("pg-hidden", kind !== "err");
  };
  const denyFramed = (msg) => { if (!framed) return false; setStatus("err", `${msg} disabled in framed read-only preview.`); return true; };
  const syncBtns = (sel, key, val, cls, aria = null) => {
    for (const b of doc.querySelectorAll(sel)) { const on = b.dataset[key] === val; b.classList.toggle(cls, on); if (aria) b.setAttribute(aria, on ? "true" : "false"); }
  };
  const renderTableInto = (target, parsed) => {
    const { kids = [] } = pgCoreCall("app_table_tree", { parsed }, 262144);
    target.replaceChildren(...kids.map((n) => buildTree(doc, n)));
  };
  function renderDbCards(stats) {
    if (!stats || !ctx.engine) return;
    const st = ctx.engine.getStorageStats(), req = { stats, ckptBytes: st.ckptBytes, walBytes: st.walBytes };
    dbCards.replaceChildren(...(pgCoreCall("app_db_cards", req).kids || []).map((n) => buildTree(doc, n)));
  }
  function recordNet(entry) {
    const nm = pgCoreCall("app_net_row", { method: entry.method, path: entry.path, status: entry.status | 0, route: entry.route || "", txId: entry.txId | 0, ms: entry.ms });
    const row = buildTree(doc, nm.row);
    row.addEventListener("click", () => { netDetail.textContent = `${nm.detailHeader}\n\n${prettyJson(entry.body)}`; });
    netList.prepend(row); while (netList.children.length > 40) netList.lastChild.remove();
    if (entry.stats) renderDbCards(entry.stats);
  }
  const renderWhSummary = (sum) => { // records the summary as ctx.whSummary, then renders it
    ctx.whSummary = sum; if (!sum) return;
    const st = ctx.whClient.getState();
    $("pg-wh-stats").textContent = pgCoreCall("app_wh_stats_line", { sum, deltaCount: st.deltaCount, resetEpoch: st.resetEpoch }).text;
    renderFunnelChartSvg(doc, $("pg-wh-chart"), sum.funnel || []);
  };
  return { setStatus, denyFramed, syncBtns, renderTableInto, renderDbCards, recordNet, renderWhSummary };
}

function createMlManager(ctx) {
  const { doc, $, ui } = ctx, mlMetricsEl = $("pg-ml-metrics"), mlChart = $("pg-ml-chart"), mlLog = $("pg-ml-log");
  const mlRankSelect = $("pg-ml-rank-select"), mlRankPill = $("pg-ml-rank-pill");
  const withMlCheckpointLock = (fn) => { const r = ctx.mlCheckpointLock.then(fn, fn); ctx.mlCheckpointLock = r.catch(() => {}); return r; };
  const renderMlEval = (ev) => { if (!ev) return; mlMetricsEl.textContent = pgCoreCall("app_ml_eval_line", { ev }).text; renderMlCurveSvg(doc, mlChart, ctx.mlTrainHistory, ev.base_eng_auc || 0.58); };
  const updateMlPill = () => { mlRankSelect.value = ctx.mlRankMode; mlRankPill.textContent = ctx.mlRankMode === "off" ? "ML Rank: Off" : `ML Rank: ${ctx.mlRankMode}`; mlRankPill.classList.toggle("pg-ml-pill-on", ctx.mlRankMode !== "off"); };

  function evalAndDisplayMl({ rpc, packB64, bootId, wGen, ckptRev, catRev, prefix, seedHistory = false, preGate = null,
    onDone = null, showStatus = false, rows = ctx.cachedMlSplitCatalogRev === catRev ? ctx.cachedMlSplit?.val : null,
  }) {
    // Pure-Alien pg_app_script "ml_eval": publish only while still live (rows default: the cached split of catRev)
    const live = () => ({ same: ctx.activeCheckpointRev === ckptRev && ctx.mlRpc === rpc
      && ctx.osHost.getBootId() === bootId && ctx.osHost.getDomainGen("alienml") === wGen
      && ctx.whClient.getState().catalogRev === catRev });
    const args = { prefix, seed: Boolean(seedHistory), rows: rows?.length || 0, preGate,
      showStatus: Boolean(showStatus) };
    let ev = null; // the worker reply object is kept in JS (onDone prints it verbatim)
    return runAppScript("ml_eval", args, { ...uiSteps,
      rpc: async (p) => (ev = await rpc.call({ ...p, packB64, expectBootId: bootId, expectWorkerGen: wGen, rows })
        .catch(() => null)),
      done: () => onDone?.(ev) }, live);
  }
  async function spawnMlWorker(packB64, bootId, wGen) {
    const rpc = makeWorkerRpc("./playground_ml_worker.mjs");
    ctx.mlPendingRpc = rpc;
    try {
      const ir = await rpc.call({ type: "INIT", wasmUrl: meta("ap-ml-wasm") || "./alienpic_ml.wasm", packB64, bootId, workerGen: wGen });
      if (!ir?.ok) { rpc.terminate(); return { ok: false, error: ir?.error || "ML worker INIT failed" }; }
      return { ok: true, rpc };
    } catch (e) { rpc.terminate(); return { ok: false, error: String(e?.message || e) }; }
    finally { if (ctx.mlPendingRpc === rpc) ctx.mlPendingRpc = null; }
  }
  /** Publish a spawned worker on its boot + alienml gen, then evaluate it (Pure-Alien pg_host_script "ml_publish");
   *  gate marks a crash respawn (respawn_eval pre-gate, unawaited eval), fresh a boot (split extracted first). */
  async function publishMl(rpc, bootId, wGen, prefix, { fresh = false, gate = false } = {}) {
    let preGate = null;
    try {
      return await runHostScript("ml_publish", { gate, fresh, boot: bootId, gen: wGen }, { ...uiSteps,
        pre: () => (preGate = ctx.osHost.checkMlRead("respawn_eval")),
        publish: () => {
          if (ctx.mlRpc && ctx.mlRpc !== rpc) ctx.mlRpc.terminate();
          ctx.mlRpc = rpc; ctx.mlReady = true; return [++ctx.activeCheckpointRev, ctx.whClient.getState().catalogRev];
        },
        split: () => ensureSplit(220, 130).then((x) => x.catRev), refresh: () => void ctx.osUi?.refresh(),
        eval: ([ckptRev, catRev], bg) => { // rows: the cached split of catRev
          const p = evalAndDisplayMl({ rpc, packB64: ctx.mlLastPackB64, bootId, wGen, ckptRev, catRev, prefix,
            seedHistory: true, preGate });
          return bg ? void p.catch(() => {}) : p;
        },
      }, () => ({ boot: ctx.osHost.getBootId(), gen: ctx.osHost.getDomainGen("alienml"), same: ctx.mlRpc === rpc }));
    } finally { if (ctx.mlRpc !== rpc) rpc.terminate(); } // never leak an unpublished replacement worker
  }
  /** Spawn a worker on the live OS boot + alienml gen, then publish it (boot and reboot). */
  const spawnPublish = (prefix, opts) => { const b = ctx.osHost.getBootId(), g = ctx.osHost.getDomainGen("alienml");
    return spawnMlWorker(ctx.mlLastPackB64, b, g).then((sr) => sr.ok && publishMl(sr.rpc, b, g, prefix, opts)); };
  function resetMlState(bannerText) {
    ctx.mlReady = false; ctx.mlLastEval = null; ctx.mlTrainHistory = [];
    mlMetricsEl.textContent = bannerText; mlChart.replaceChildren(); mlLog.textContent = "";
    for (const k of ["mlRpc", "mlPendingRpc"]) { ctx[k]?.terminate(); ctx[k] = null; }
    if (ctx.mlRankMode !== "off") ctx.host?.pushFeedToVm?.().catch(() => {});
  }
  async function ensureSplit(maxTr, maxVa) {
    const rev = ctx.whClient.getState().catalogRev;
    if (!ctx.cachedMlSplit || ctx.cachedMlSplitCatalogRev !== rev || ctx.cachedMlSplitMaxTrain !== maxTr || ctx.cachedMlSplitMaxVal !== maxVa) {
      ctx.cachedMlSplit = await ctx.whClient.extractMlSplit({ maxTrain: maxTr, maxVal: maxVa });
      ctx.cachedMlSplitCatalogRev = rev; ctx.cachedMlSplitMaxTrain = maxTr; ctx.cachedMlSplitMaxVal = maxVa;
    }
    return { split: ctx.cachedMlSplit, catRev: rev };
  }
  async function rankFeedCandidates(posts, _feedData, callerDomain = "alienpic-ui", modeOverride = null) {
    let scoreRpc = null, scoreCkptRev = -1; // Pure-Alien pg_host_script "rank_feed": OS gates, candidate filter, fences
    const r = await runHostScript("rank_feed", { posts, mode: modeOverride ?? ctx.mlRankMode }, {
      gate: (l) => ctx.osHost.checkMlRead(l, callerDomain), cands: () => ctx.engine.getFeedCandidates({ callerDomain }),
      score: (p) => {
        scoreRpc = ctx.mlRpc; scoreCkptRev = ctx.activeCheckpointRev;
        return scoreRpc.call({ ...p, packB64: ctx.mlLastPackB64, nowUnix: p.nowUnix || Math.floor(Date.now() / 1000) });
      },
    }, () => ({ ready: Boolean(ctx.mlReady && ctx.mlRpc && ctx.mlLastPackB64),
      same: ctx.mlRpc === scoreRpc && ctx.activeCheckpointRev === scoreCkptRev }));
    if (!Array.isArray(r.posts)) return r.denied === true ? { denied: true, error: r.error } : null;
    return {
      posts: r.posts, scores: r.scores,
      validateCommit: () => pgCoreCall("app_rank_commit", { // Pure-Alien: AlienOS gate first, then the fences
        gate: ctx.osHost.checkMlRead("score_online_commit", callerDomain),
        fresh: Boolean(ctx.mlReady && ctx.mlRpc === scoreRpc && ctx.activeCheckpointRev === scoreCkptRev) }),
    };
  }
  const uiSteps = { // shared Pure-Alien pg_app_script ML UI host steps
    gate: (kind, label) => ({ MlRead: ctx.osHost.checkMlRead, MlWrite: ctx.osHost.checkMlWrite })[kind](label),
    log: (t) => { mlLog.textContent = t; }, status: (kind, msg, ms) => ui.setStatus(kind, msg, ms),
    metrics: (t, chart, reset) => { // reset: drop the published eval/history and clear the chart before the banner
      if (reset) { ctx.mlLastEval = null; ctx.mlTrainHistory = []; mlChart.replaceChildren(); }
      mlMetricsEl.textContent = t; if (chart && !reset) mlChart.replaceChildren();
    },
    eval: (hist, ev) => {
      if (hist) ctx.mlTrainHistory = hist;
      if (ev) ctx.mlLastEval = ev;
      renderMlEval(ctx.mlLastEval);
    },
    push: () => { if (ctx.mlRankMode !== "off") ctx.host?.pushFeedToVm?.().catch(() => {}); },
  };
  return { withMlCheckpointLock, renderMlEval, updateMlPill, evalAndDisplayMl, spawnMlWorker, publishMl, resetMlState,
    spawnPublish, ensureSplit, rankFeedCandidates, uiSteps };
}

function bindMlAndWhControls(ctx) {
  const { doc, $, ui, ml } = ctx, mlLog = $("pg-ml-log"), mlRankSelect = $("pg-ml-rank-select"); let mlRankSeq = 0;
  $("pg-wh-dl50k-btn").addEventListener("click", (ev) => { // Pure-Alien "wh_dl50k" (+ per-pack cache write gate)
    const btn = ev.currentTarget, gate = () => mustOk(ctx.osHost.checkDwWrite("wh_dl_50k_cache"));
    return wbFlow(ctx, "wh_dl50k", {}, async () => {
      const [a, e] = await Promise.all(["account_events_10k", "engagement_events_40k"]
        .map((k) => ctx.packs.loadPack(k, { optional: true, preCacheCheck: gate })));
      ui.renderWhSummary(await ctx.whClient.loadPacks({ accountBytes: a.bytes, engagementBytes: e.bytes }));
      await ml.ensureSplit(480, 160); return { eng: ctx.whSummary.engagement_rows, acc: ctx.whSummary.account_rows };
    }, { btn: (off, text) => { btn.disabled = off; if (text) btn.textContent = text; } });
  });
  $("pg-wh-import-input").addEventListener("change", (ev) => { // Pure-Alien "wh_import"
    const f = ev.target.files?.[0]; ev.target.value = ""; if (!f) return;
    return wbFlow(ctx, "wh_import", { name: f.name }, async () => {
      const r = await ctx.whClient.validateAndImportPack((await ctx.packs.readLocalImportFile(f, "alndw")).bytes);
      ctx.cachedMlSplit = null; ctx.cachedMlSplitCatalogRev = -1; // a null split always re-extracts
      ui.renderWhSummary(r.summary); return { table: r.validation.table, rows: r.validation.rows };
    });
  });
  $("pg-wh-reset-btn").addEventListener("click", () =>
    wbFlow(ctx, "wh_reset", {}, async () => ui.renderWhSummary(await ctx.whClient.resetDeltas())));
  mlRankSelect.addEventListener("change", () => { // Pure-Alien "ml_rank" status line (silent once superseded)
    const mode = ctx.mlRankMode = mlRankSelect.value, seq = ++mlRankSeq; ml.updateMlPill();
    return wbFlow(ctx, "ml_rank", { mode }, () => ctx.host?.pushFeedToVm?.(),
      { status: (...a) => { if (seq === mlRankSeq && ctx.mlRankMode === mode) ui.setStatus(...a); } });
  });
  $("pg-ml-train-btn").addEventListener("click", async (ev) => {
    if (ui.denyFramed("Training writes")) return;
    const rpc = ctx.mlRpc, btn = ev.currentTarget;
    let split = null, release = null;
    const live = () => ({ ready: Boolean(ctx.mlReady && rpc && ctx.whReady), boot: ctx.osHost.getBootId(),
      gen: ctx.osHost.getDomainGen("alienml"), ckpt: ctx.activeCheckpointRev, cat: ctx.whClient.getState().catalogRev,
      same: ctx.mlRpc === rpc, hasEval: Boolean(ctx.mlLastEval) });
    const steps = { // Pure-Alien pg_app_script "ml_train" host steps (rows stay in JS; the flow logic runs in Alien)
      ...ml.uiSteps, rpc: (p) => rpc.call(p), rpcBg: (p) => void rpc.call(p).catch(() => {}),
      rows: (p, key, a, b) => rpc.call(key === "val" ? { ...p, rows: (split.val || []).slice(a, b) }
        : { ...p, batch: (split.train || []).slice(a, b) }),
      split: async (maxTr, maxVa) => {
        const r = await ml.ensureSplit(maxTr, maxVa); split = r.split;
        return { catRev: r.catRev, trLen: (split.train || []).length, valLen: (split.val || []).length,
          priors: JSON.stringify(split.world_priors || {}) };
      },
      lock: () => new Promise((acq, rej) => {
        ml.withMlCheckpointLock(() => new Promise((rel) => { release = rel; acq(); })).catch(rej);
      }),
      commit: (pack) => { ctx.activeCheckpointRev++; ctx.mlLastPackB64 = pack; },
      slot: () => ctx.osHost.findSlot("workbench", "o_ml", 2), // per-batch o_ml W re-check (fs_stat on the slot)
      stat: (slot) => ctx.osHost.execAs("workbench", "fs_stat", [slot, "/dev/ml/weights"]),
      begin: () => { btn.disabled = true; ctx.tabs.switchInsp("ml"); }, // after the ready check + train_browser gate
    };
    try {
      const modelSrc = ctx.activeTab === "ml" ? ctx.editor.getValue() : ctx.files.ml;
      const r = await runAppScript("ml_train", { modelSrc }, steps, live);
      if (!r.ok) throw new Error(r.error);
    } catch (e) {
      release?.(); release = null;
      await runAppScript("ml_train_abort", { msg: String(e?.message || e) }, steps, live);
    } finally { release?.(); btn.disabled = false; }
  });
  $("pg-ml-eval-btn").addEventListener("click", () => runHostScript("ml_eval_btn", {}, { // Pure-Alien gate + status
    ...ml.uiSteps,
    run: () => { // the checkpoint fences are taken once the eval_split gate admitted
      const rpc = ctx.mlRpc, bootId = ctx.osHost.getBootId(), wGen = ctx.osHost.getDomainGen("alienml");
      const ckptRev = ctx.activeCheckpointRev, show = (ev) => { mlLog.textContent = JSON.stringify(ev.data, null, 2); };
      ctx.tabs.switchInsp("ml");
      return settle(async () => {
        const { split, catRev } = await ml.ensureSplit(220, 130);
        return ml.evalAndDisplayMl({ rpc, packB64: ctx.mlLastPackB64, bootId, wGen, ckptRev, catRev,
          rows: split.val || [], prefix: "eval_split", onDone: show, showStatus: true });
      });
    },
  }, () => ({ ready: Boolean(ctx.mlReady && ctx.mlRpc && ctx.whReady) })));
  $("pg-ml-export-btn").addEventListener("click", () => runHostScript("ml_export", {}, { ...ml.uiSteps, save: () => {
    const bytes = base64ToBytes(ctx.mlLastPackB64), url = URL.createObjectURL(new Blob([bytes], { type: "application/octet-stream" }));
    const a = doc.createElement("a"); a.href = url; a.download = "alienpic_recsys_trained.alnm"; a.click();
    setTimeout(() => URL.revokeObjectURL(url), 1000); return bytes.length; // Pure-Alien gate + status
  } }, () => ({ ready: Boolean(ctx.mlReady && ctx.mlRpc && ctx.mlLastPackB64) })));
  $("pg-ml-import-input").addEventListener("change", async (ev) => {
    const f = ev.target.files?.[0]; ev.target.value = ""; if (!f || !ctx.mlReady || !ctx.mlRpc) return;
    const reject = (e) => ui.setStatus("err", `ALNM1 import rejected: ${e?.message || e}`);
    let rec, imp = null;
    try { mustOk(ctx.osHost.checkMlWrite("import_alnm")); rec = await ctx.packs.readLocalImportFile(f, "alnm"); }
    catch (e) { reject(e); return; }
    const steps = { ...ml.uiSteps, // Pure-Alien pg_host_script "ml_import": write gates, fences, commit + eval order
      xfer: () => { // snapshot the live worker, OS boot, and alienml gen, then stage over AlienOS linear IPC
        const rpc = ctx.mlRpc, b64 = bytesToBase64(rec.bytes), post = (type) => (xid) => rpc.call({ type, xid });
        imp = { rpc, boot: ctx.osHost.getBootId(), gen: ctx.osHost.getDomainGen("alienml"), b64 };
        return osTransfer(ctx.osHost, { src: "workbench", dst: "alienml", label: f.name, bytes: rec.bytes,
          stagePost: (xid, b) => rpc.call({ type: "STAGE_TRANSFER", xid, op: "VALIDATE_PACK", transferBuf: b }, [b]),
          releasePost: post("IPC_RELEASE"), discardPost: post("IPC_DISCARD") });
      },
      commit: () => {
        ctx.mlLastPackB64 = imp.b64; return [++ctx.activeCheckpointRev, ctx.whClient.getState().catalogRev];
      },
      eval: ([ckptRev, catRev]) => ml.evalAndDisplayMl({ rpc: imp.rpc, packB64: imp.b64, bootId: imp.boot,
        wGen: imp.gen, ckptRev, catRev, prefix: "Imported ALNM1 checkpoint" }),
    };
    const live = () => ({ ready: Boolean(ctx.mlReady && ctx.mlRpc), same: imp !== null && ctx.mlRpc === imp.rpc
      && ctx.osHost.getBootId() === imp.boot && ctx.osHost.getDomainGen("alienml") === imp.gen });
    await ml.withMlCheckpointLock(() => runHostScript("ml_import", { name: f.name, n: rec.bytes.length }, steps, live)
      .then((r) => { if (r.scriptFailed) reject(r.error); }, reject));
  });
}

function createAiManager(ctx) {
  const { doc, $, framed, ui } = ctx, aiStatus = $("pg-ai-status"), aiLog = $("pg-ai-log"), aiInput = $("pg-ai-input");
  const aiLoadBtn = $("pg-ai-load-btn"), aiUnloadBtn = $("pg-ai-unload-btn"), aiSendBtn = $("pg-ai-send-btn"), aiStopBtn = $("pg-ai-stop-btn");
  const appendAiMsg = (text) => aiLog.prepend(buildTree(doc, { tag: "div", cls: "pg-ai-msg", text }));
  const clearPendingConfirmCards = () => { ctx.engine?.invalidateConfirmTokens(); for (const el of aiLog.querySelectorAll(".pg-ai-confirm")) el.remove(); };
  function unloadLlm() {
    ctx.llmGenSeq++; ctx.llmGenerating = false; clearPendingConfirmCards();
    if (ctx.llmRpc) { ctx.llmRpc.terminate(); ctx.llmRpc = null; }
    ctx.llmLoaded = false; aiStatus.textContent = "AlienAI Mini-GPT (2L RoPE SwiGLU, INT8 q8_row, 153 KiB) -- Unloaded";
    aiLoadBtn.classList.remove("pg-hidden"); aiUnloadBtn.classList.add("pg-hidden"); aiSendBtn.disabled = true; aiStopBtn.classList.add("pg-hidden");
  }
  async function executeAgentReadOnly(validated) { // Pure-Alien pg_app_script "agent_ro" (dom:alienai, gated)
    const os = ctx.osHost, gateFns = { DbRead: os.checkDbRead, DwRead: os.checkDwRead, MlRead: os.checkMlRead };
    const gates = (list) => list.reduce((r, [k, l]) => (r.ok ? gateFns[k](l, "alienai") : r), { ok: true });
    const onCommit = (oc) => {
      if (!oc.rank) return ctx.host?.syncWorldFilterToVm?.(oc.world);
      ctx.mlRankMode = oc.rank; ctx.ml.updateMlPill();
    };
    const { action, normalizedArgs: args, summary } = validated;
    const r = await runAppScript("agent_ro", { action, args, summary }, {
      gate: (k, l) => gateFns[k](l, "alienai"), msg: appendAiMsg, insp: (n) => ctx.tabs.switchInsp(n),
      tab: (t) => ctx.tabs.switchTab(t), table: (id, parsed) => ui.renderTableInto($(id), parsed),
      feed: (query, rankMode, commitGates, oc) => ctx.host?.pushFeedToVm?.(query ?? undefined, {
        callerDomain: "alienai", ...(rankMode ? { rankMode } : {}), beforeCommit: () => gates(commitGates),
        onCommit: () => onCommit(oc) }),
      wh: (preset) => settle(async () => ({ res: await ctx.whClient.queryAql(WAREHOUSE_PRESETS[preset]
        || WAREHOUSE_PRESETS.funnel, { callerDomain: "alienai" }) })),
      db: (preset) => ctx.engine.request({ method: "POST", path: "/api/aql", callerDomain: "alienai", // parsed in Alien
        body: JSON.stringify({ aql: DB_PRESETS[preset] || DB_PRESETS.summary }) }),
    }, () => ({ whReady: ctx.whReady }));
    if (r.scriptFailed) appendAiMsg(`AlienAI tool failed closed: ${r.error}`);
  }
  function renderConfirmCard(validated, genId) {
    const tok = ctx.engine.createPendingConfirmToken({ action: validated.action, normalizedArgs: validated.normalizedArgs, llmGenId: genId, aiGen: ctx.osHost.getDomainGen("alienai"), uiGen: ctx.osHost.getDomainGen("alienpic-ui"), osBootId: ctx.osHost.getBootId() });
    const cc = pgCoreCall("app_confirm_card", { summary: validated.summary, args: validated.normalizedArgs });
    const refs = {}, card = buildTree(doc, cc.tree, null, refs), { okBtn, cancelBtn } = refs;
    okBtn.addEventListener("click", async () => { // Pure-Alien pg_app_script "confirm" (one-shot AlienOS capability)
      okBtn.disabled = cancelBtn.disabled = true;
      const { action, normalizedArgs: args } = validated, gen = (d) => ctx.osHost.getDomainGen(d);
      try {
        const r = await runAppScript("confirm", { action, args }, {
          msg: appendAiMsg, push: () => ctx.host?.pushFeedToVm?.(),
          prefill: () => ctx.uploadComposer.prefill(args.world, args.caption),
          like: () => ctx.engine.executeConfirmedLike(tok.nonce, { postId: args.post_id, llmGenId: ctx.llmGenSeq,
            liveAiGen: gen("alienai"), liveLlmGenId: ctx.llmGenSeq }),
          draft: () => ctx.engine.executeConfirmedDraft(tok.nonce, { world: args.world, caption: args.caption,
            llmGenId: ctx.llmGenSeq, liveAiGen: gen("alienai"), liveUiGen: gen("alienpic-ui") }),
        }, () => ({ session: ctx.llmLoaded && genId === ctx.llmGenSeq, composer: Boolean(ctx.uploadComposer) }));
        if (r.scriptFailed) appendAiMsg(`Confirmation failed: ${r.error}`);
      } catch (err) { appendAiMsg(`Confirmation failed: ${String(err?.message || err)}`); } finally { card.remove(); }
    });
    cancelBtn.addEventListener("click", () => { ctx.engine.cancelConfirmToken(tok.nonce); card.remove(); appendAiMsg(`Cancelled mutating tool: ${validated.action}`); });
    aiLog.prepend(card);
  }
  async function askAlienAi() {
    const q = aiInput.value.trim(); if (!q || !ctx.llmLoaded || !ctx.llmRpc || ctx.llmGenerating) return;
    aiInput.value = ""; clearPendingConfirmCards();
    const genId = ++ctx.llmGenSeq; ctx.llmGenerating = true; aiSendBtn.disabled = true; aiStopBtn.classList.remove("pg-hidden");
    try {
      const r = await runHostScript("ai_ask", { q, framed }, { // Pure-Alien: answer line, tool-call guard, dispatch
        gen: (p) => ctx.llmRpc.call({ ...p, llmGenId: genId }), msg: appendAiMsg, ro: executeAgentReadOnly,
        confirm: (v) => renderConfirmCard(v, genId) }, () => ({ cur: genId === ctx.llmGenSeq }));
      if (r.scriptFailed && genId === ctx.llmGenSeq) appendAiMsg(`AlienAI error: ${r.error}`);
    } catch (e) { if (genId === ctx.llmGenSeq) appendAiMsg(`AlienAI error: ${e?.message || e}`); }
    finally { if (genId === ctx.llmGenSeq) { ctx.llmGenerating = false; aiSendBtn.disabled = !ctx.llmLoaded; aiStopBtn.classList.add("pg-hidden"); } }
  }
  function bindAiControls() {
    aiLoadBtn.addEventListener("click", () => { // Pure-Alien "ai_load": status lines + OS boot / alienai gen fences
      const seq = ctx.llmGenSeq, os = ctx.osHost, d = "alienai";
      const fence = () => ({ boot: os.getPrincipal?.(d) ? os.getBootId() : 0, gen: os.getDomainGen(d) });
      let rpc = null, pk = null, published = false; aiLoadBtn.disabled = true;
      return flowErr("ai_load", fence(), {
        unload: () => { if (ctx.llmRpc === rpc) unloadLlm(); }, msg: appendAiMsg,
        text: (t) => { aiStatus.textContent = t; },
        pack: () => settle(async () => { pk = await ctx.packs.loadPack("alienpic_agent_llm_q8", { optional: true }); }),
        spawn: () => settle(() => { // only once the flow re-fenced boot + gen + live principal after pack download
          ctx.llmRpc = rpc = makeWorkerRpc("./playground_llm_worker.mjs");
          return rpc.call({ type: "INIT", wasmUrl: meta("ap-llm-wasm") || "./alienpic_llm.wasm",
            packBytes: pk.bytes, packB64: bytesToBase64(pk.bytes) });
        }),
        ready: () => { ctx.llmLoaded = true; aiSendBtn.disabled = false; ctx.osUi?.refresh();
          aiLoadBtn.classList.add("pg-hidden"); aiUnloadBtn.classList.remove("pg-hidden"); published = true; },
      }, () => ({ ...fence(), cur: ctx.llmRpc === rpc && seq === ctx.llmGenSeq })).then((e) => {
        if (rpc && !(published && ctx.llmRpc === rpc)) { if (ctx.llmRpc === rpc) unloadLlm(); rpc.terminate(); }
        aiLoadBtn.disabled = false; if (e) aiStatus.textContent = `Failed to load AlienAI: ${e}`;
      });
    });
    aiUnloadBtn.addEventListener("click", () => { unloadLlm(); appendAiMsg("Mini-GPT Worker terminated and Wasm heap freed."); });
    aiStopBtn.addEventListener("click", () => { ctx.llmGenSeq++; ctx.llmGenerating = false; clearPendingConfirmCards(); aiStopBtn.classList.add("pg-hidden"); aiSendBtn.disabled = !ctx.llmLoaded; appendAiMsg("Generation cancelled (no tool actions executed)."); });
    aiSendBtn.addEventListener("click", askAlienAi);
    aiInput.addEventListener("keydown", (ev) => { if (ev.key === "Enter") { ev.preventDefault(); askAlienAi(); } });
    $("pg-ai-toggle-btn").addEventListener("click", () => ctx.tabs.switchInsp("ai"));
  }
  return { clearPendingConfirmCards, unloadLlm, bindAiControls };
}

export function createEditorAndTabs(ctx) {
  const { doc, win, $, framed, ui } = ctx, autoChk = $("pg-auto-reload");
  /** Pure-Alien "ui_apply" hot-reload ladder; the host keeps the AMBC bytes and runs each reload step. */
  async function applyUiSource(source, mapSnap = null) {
    ctx.diagSnap = mapSnap; // this compile request's immutable ALMAP1 snapshot (null: S-expr / unmapped)
    const prev = { ambc: ctx.currentAmbc, src: ctx.lastAppliedUiSrc, hash: ctx.currentSchemaHash }, host = ctx.host;
    const flags = RELOAD_FLAG_DIFF | RELOAD_FLAG_AUTO_MIGRATE;
    const reloads = { tape: hotReloadReplayTape, live: hotReloadLive };
    let res = null, next = null;
    const r = await pgRunScript("host_script", "ui_apply", {}, {
      status: (k, m, x) => ui.setStatus(k, m, x ?? undefined),
      compile: () => {
        res = ctx.engine.compileUi(source); next = res.ok ? res.ambc : null;
        return { ok: res.ok, error: res.error ?? "", ms: res.ms, mode: res.mode ?? 2, amdp: res.amdp?.length || 0,
          fns: res.recompiledFns || 0, hash: res.schemaHash || "" };
      },
      delta: () => { // AMDP patch onto the previous AMBC; an empty patch keeps the full AMBC
        const p = applyDeltaAmdp(host, prev.ambc, res.amdp); if (p?.length) next = p; return Boolean(p?.length);
      },
      reload: (kind) => ((v) => (Number.isSafeInteger(v) ? v : null))(
        Object.hasOwn(reloads, kind) ? reloads[kind](host, next, flags) : hotReload(host, next)),
      restore: () => ctx.engine.setUiBase?.(prev.src, prev.ambc, prev.hash),
      commit: (hash, full) => { // full: adopt the new AMBC + schema hash as the engine's incremental base
        ctx.lastAppliedUiSrc = source; if (!full) return;
        ctx.currentAmbc = next; ctx.currentSchemaHash = hash; ctx.engine.setUiBase?.(source, next, hash);
      },
      mount: () => ctx.mountVm(next),
    }, () => ({ host: Boolean(ctx.host), prev: Boolean(prev.ambc), cur: ctx.currentSchemaHash || "",
      next: next?.length || 0, tape: ctx.host ? gestureTapeCount(ctx.host) : 0,
      failedTurn: ctx.host?.devReplayFailedTurn ?? -1 })).catch((e) => ({ ok: false, error: String(e?.message || e) }));
    if (r.ok !== true) ui.setStatus("err", `UI reload failed: ${r.error || "malformed flow"}`); // never stuck
    return r.applied === true;
  }
  function applyActiveTab(source, explicitTab = null, mapSnap = null) {
    const tab = explicitTab || ctx.activeTab, scheduledRev = ctx.tabRev[tab];
    const next = ctx.applyChain.then(async () => {
      if (ctx.tabRev[tab] !== scheduledRev) return;
      ctx.diagSnap = mapSnap;
      if ((await runAppScript("apply_tab", { tab, framed }, { // Pure-Alien framed lockout, then save + "apply_tab"
        status: (k, m, x) => ui.setStatus(k, m, x ?? undefined), insp: switchInsp,
        push: () => ctx.host?.pushFeedToVm?.(), ui: () => applyUiSource(source, mapSnap),
        vfs: (p) => (p ? ctx.osHost.vfsWrite("workbench", p, source) : { ok: true }), // "": framed / no path
        setBackend: () => ctx.engine.setBackendSrc(source), rank: (m) => { ctx.mlRankMode = m; ctx.ml.updateMlPill(); },
        ssr: () => ctx.refreshSsr(ctx.lastSsrPostId), // a throwing table render settles to {err} (never stuck busy)
        table: (id, parsed) => settle(() => ui.renderTableInto($(id), parsed)),
        aql: () => ctx.engine.request({ method: "POST", path: "/api/aql", // reply parsed in Pure Alien
          body: JSON.stringify({ aql: source.trim() }) }),
        wh: () => settle(async () => ({ res: await ctx.whClient.queryAql(source.trim()) })), // table step renders it
        gate: (k, l) => ctx.osHost.checkMlRead(l), save: () => { ctx.files[tab] = source; },
        mlCheck: () => ctx.mlRpc.call({ type: "CHECK_CONFIG", modelSrc: source }),
        log: (t) => { $("pg-ml-log").textContent = t; },
      }, () => ({ whReady: ctx.whReady, mlReady: Boolean(ctx.mlReady && ctx.mlRpc),
        rank: ctx.mlRankMode }))).scriptFailed) {
        const { label } = pgCoreCall("app_tab_meta", { tab }); // the tab's file label (ui.aln, backend.aln, ...)
        ui.setStatus("err", `${label} apply failed (fail-closed Pure-Alien flow error).`);
      }
    });
    ctx.applyChain = next.catch(() => {}); return next;
  }
  const saveCur = () => { // canonical .aln only; an invalid Alien-H buffer stays behind as an editor-side tab draft
    const cur = ctx.editor.tryGetValue(), t = ctx.activeTab;
    if (cur.ok && cur.value !== ctx.files[t]) { ctx.tabRev[t]++; ctx.files[t] = cur.value; }
  };
  const enqueueRun = (v, ms, t = ctx.activeTab) => { // save + bump: newest explicit run wins, tab switches keep it
    if (!framed) { ctx.files[t] = v; ctx.tabRev[t]++; }
    return applyActiveTab(v, t, ms);
  };
  const runActive = () => { // Run / Ctrl+Enter: drop any stale debounce, then compile the current input
    ctx.editor.cancelPending();
    const v = ctx.editor.getCompileInput();
    if (v.ok) enqueueRun(v.value, v.mapSnap);
  };
  function openVfsFile(vfsPath) {
    const r = ctx.osHost.vfsRead("workbench", vfsPath);
    if (!r.ok) { ui.setStatus("err", `VFS read failed: ${r.error}`); return; }
    const t = pgCoreCall("app_vfs_tab", { path: vfsPath }).tab;
    if (t && t !== ctx.activeTab) { saveCur(); ctx.editor.saveDraft(); } // keep departing edit/draft
    if (t) { ctx.tabRev[t]++; ctx.files[t] = r.content; switchTab(t, { saveCurrent: false }); }
    ui.setStatus("ok", `Opened ${vfsPath} from AlienOS canonical VFS`);
  }
  function switchTab(tab, { saveCurrent = true } = {}) {
    if (saveCurrent && tab === ctx.activeTab) return; // reselecting never replaces (or discards) the buffer
    ctx.editor.cancelPending();
    if (saveCurrent) saveCur();
    const ts = pgCoreCall("app_tab_stack", { tab }); // Pure-Alien stack + subtab toolbar visibility
    ctx.activeTab = tab; ctx.activeStack = ts.stack;
    for (const [id, hide] of ts.subtabs) $(id).classList.toggle("pg-hidden", hide);
    ui.syncBtns(".pg-stack-tabs .pg-tab", "stack", ctx.activeStack, "pg-tab-active", "aria-selected");
    ui.syncBtns("#pg-web-subtabs .pg-subtab", "tab", ctx.activeTab, "pg-subtab-active");
    ctx.editor.setValue(ctx.files[tab], "aln", { nav: saveCurrent });
  }
  function switchInsp(name) {
    ui.syncBtns(".pg-insp-tabs .pg-tab", "insp", name, "pg-tab-active");
    for (const id of ["net", "db", "ssr", "wh", "ml", "ai"]) $(`pg-insp-${id}`).classList.toggle("pg-hidden", id !== name);
  }
  ctx.editor = createCodeEditor({
    doc, textarea: $("pg-textarea"), highlightEl: $("pg-highlight"), highlightCodeEl: $("pg-highlight-code"), gutterEl: $("pg-gutter"),
    readOnly: framed, getContext: () => ctx.activeTab, onStatus: ui.setStatus,
    onInput: (v, t) => { const tt = t || ctx.activeTab; if (!framed && tt === ctx.activeTab) { ctx.tabRev[tt]++; ctx.files[tt] = v; } },
    onRun: (v, ms) => enqueueRun(v, ms),
    onChange: (v, t, ms = null) => {
      const tt = t || ctx.activeTab, live = autoChk.checked && (tt === "ui" || tt === "backend" || tt === "ml");
      if (!framed && tt === ctx.activeTab) { ctx.files[tt] = v; if (live) applyActiveTab(v, tt, ms); }
    },
  });
  for (const b of doc.querySelectorAll(".pg-stack-tabs .pg-tab")) b.addEventListener("click", () => {
    const m = pgCoreCall("app_stack_open", { stack: b.dataset.stack, cur: ctx.activeTab }); // Pure-Alien tab + panel
    switchTab(m.tab); if (m.insp) switchInsp(m.insp);
  });
  const loadQuery = (t, q) => { if (q) { switchTab(t); ctx.editor.setValue(q, "aln"); enqueueRun(q, null); } };
  const acts = { insp: (n) => switchInsp(n.arg), tab: (n) => switchTab(n.arg), os: (n) => ctx.setPlatform?.(n.arg),
    db: (n) => loadQuery("aql", DB_PRESETS[n.arg]), wh: (n) => loadQuery("wh", WAREHOUSE_PRESETS[n.arg]) };
  const sui = pgCoreCall("app_static_ui"); // Pure-Alien mount plan + framed read-only disabled controls
  for (const m of sui.mounts || []) {
    $(m.host)[m.at === "prepend" ? "prepend" : "append"](...m.kids.map((n) => buildTree(doc, n, acts[m.act])));
  }
  if (framed) for (const id of sui.framedOff) { const el = $(id); if (el) el.disabled = true; }
  $("pg-run-btn").addEventListener("click", runActive);
  $("pg-revert-tab-btn").addEventListener("click", () => { if (!ui.denyFramed("Revert")) { ctx.tabRev[ctx.activeTab]++; ctx.files[ctx.activeTab] = ctx.presets.default[ctx.activeTab]; ctx.editor.setValue(ctx.files[ctx.activeTab], "aln"); applyActiveTab(ctx.files[ctx.activeTab], ctx.activeTab); } });
  $("pg-preset").addEventListener("change", async (ev) => {
    if (ui.denyFramed("Presets")) return;
    const p = ctx.presets[ev.target.value]; if (!p) return;
    ctx.editor.clearDrafts(); for (const k of Object.keys(ctx.files)) { ctx.tabRev[k]++; ctx.files[k] = p[k]; }
    switchTab(p.tab, { saveCurrent: false }); // replace the editor before any await so no stale draft can be re-saved
    const pSrc = ctx.files[p.tab], pRev = ctx.tabRev[p.tab];
    ctx.engine.setBackendSrc(ctx.files.backend); if (p.mlMode) { ctx.mlRankMode = p.mlMode; ctx.ml.updateMlPill(); }
    if (p.tab !== "ui" && ctx.files.ui !== ctx.lastAppliedUiSrc) await applyActiveTab(ctx.files.ui, "ui"); // rev-gated
    if (ctx.tabRev[p.tab] === pRev) await applyActiveTab(pSrc, p.tab);
    if (p.tab === "ui" || p.mlMode) await ctx.host?.pushFeedToVm?.(); else if (p.testPath) { $("pg-test-path").value = p.testPath; $("pg-test-route-btn").click(); }
  });
  win.__alienTouchDev = {
    startGestureTape: () => (ctx.host ? startGestureTape(ctx.host) : -1), stopGestureTape: () => (ctx.host ? stopGestureTape(ctx.host) : -1),
    gestureTapeCount: () => (ctx.host ? gestureTapeCount(ctx.host) : 0),
    replayTape: () => (ctx.host && ctx.currentAmbc ? hotReloadReplayTape(ctx.host, ctx.currentAmbc, RELOAD_FLAG_DIFF | RELOAD_FLAG_AUTO_MIGRATE) : -1),
  };
  return { applyUiSource, applyActiveTab, switchTab, switchInsp, runActive, openVfsFile };
}

function createDomainCrashHandler(ctx) {
  const { $, ui, ml } = ctx;
  return async function handleCrashDomain(dom) {
    if (dom === "aliendb") {
      const r = await ctx.osHost.crashDomain("aliendb", async ({ phase }) => {
        if (phase === "crash") ctx.engine.invalidateConfirmTokens();
        else if (phase === "recover") await ctx.engine.crashAndRespawnBackend({ onReloadBackendSrc: () => { const vr = ctx.osHost.vfsRead("workbench", "/apps/alienpic/backend.aln"); return vr.ok ? vr.content : ctx.files.backend; } });
      });
      if (r.ok) { await ctx.host?.pushFeedToVm?.(); await ctx.refreshSsr(ctx.lastSsrPostId); }
      return r;
    }
    if (dom === "aliendw") {
      const r = await ctx.osHost.crashDomain("aliendw", async ({ phase }) => { if (phase === "crash" && ctx.whReady) await ctx.whClient.forceCrashAndRespawn(); });
      if (r.ok && ctx.whReady) ui.renderWhSummary(await ctx.whClient.summaryFast());
      return r;
    }
    if (dom === "alienml") {
      let stagedRpc = null, stagedBootId = 0;
      const r = await ctx.osHost.crashDomain("alienml", async ({ phase, newGen }) => {
        if (phase === "crash") ml.resetMlState("Alien-ML domain crashed; respawning replacement checkpoint...");
        else if (phase === "recover" && ctx.mlLastPackB64) { stagedBootId = ctx.osHost.getBootId(); const sr = await ml.spawnMlWorker(ctx.mlLastPackB64, stagedBootId, newGen); if (!sr.ok) throw new Error(sr.error || "ML replacement worker INIT failed"); stagedRpc = sr.rpc; }
      });
      if (r.ok && stagedRpc && ctx.mlLastPackB64 && ctx.osHost.getBootId() === stagedBootId) {
        const p = await ml.publishMl(stagedRpc, stagedBootId, r.newGen, "Alien-ML respawned", { gate: true });
        return p.ok === true ? r : p;
      }
      if (stagedRpc) { stagedRpc.terminate(); if (r.ok) return { ok: false, error: "ERR_REBOOTED: replacement ML worker discarded after boot change" }; }
      return r;
    }
    if (dom === "alienai") return ctx.osHost.crashDomain("alienai", async ({ phase }) => { if (phase === "crash") ctx.ai.unloadLlm(); });
    if (dom === "alienpic-ui") return ctx.osHost.crashDomain("alienpic-ui", async ({ phase }) => { if (phase === "crash") { ctx.host?.destroy(); ctx.host = null; $("app").replaceChildren(); } else if (phase === "recover") await ctx.mountVm(ctx.currentAmbc); });
    return ctx.osHost.crashDomain(dom);
  };
}

export function bindShellControlsAndShare(ctx) {
  const { doc, win, $, framed, ui } = ctx, themeBtn = $("pg-theme-btn");
  function setTheme(theme) {
    const isLight = theme === "light"; doc.documentElement.dataset.theme = isLight ? "light" : "dark";
    themeBtn.textContent = isLight ? "Dark Mode" : "Light Mode"; ctx.host?.syncThemeToVm?.(isLight);
    if (!framed) try { win.localStorage?.setItem("alienpic_pg_theme", theme); } catch {}
  }
  themeBtn.addEventListener("click", () => setTheme(doc.documentElement.dataset.theme === "light" ? "dark" : "light"));
  if (!framed) try { const sv = win.localStorage?.getItem("alienpic_pg_theme"); if (sv === "light" || sv === "dark") setTheme(sv); } catch {}
  function setPlatform(os) {
    const mode = os === "android" ? "android" : "ios";
    for (const id of ["pg-phone-shell", "app"]) if ($(id)) $(id).dataset.amPlatform = mode;
    ui.syncBtns(".pg-os-btn", "os", mode, "pg-os-active", "aria-pressed"); ctx.host?.viewport();
  }
  ctx.setPlatform = setPlatform;
  $("pg-viewport-btn").addEventListener("click", (ev) => { ev.target.textContent = $("pg-phone-shell").classList.toggle("pg-shell-full") ? "Phone Frame" : "Full Width"; ctx.host?.viewport(); });
  $("pg-ssr-refresh-btn").addEventListener("click", () => ctx.refreshSsr(ctx.lastSsrPostId));
  $("pg-test-route-btn").addEventListener("click", async () => {
    const rt = pgCoreCall("app_parse_route", { raw: $("pg-test-path").value });
    const r = await ctx.engine.request({ method: "GET", path: rt.path, query: rt.query }); ctx.tabs.switchInsp("net");
    $("pg-net-detail").textContent = `GET ${rt.raw}  [${r.status}]  route=${r.route}  (${r.ms.toFixed(1)} ms)\n\n${prettyJson(r.body)}`;
  });
  $("pg-reset-db-btn").addEventListener("click", () => wbFlow(ctx, "db_reset", {}, async () => { // Pure-Alien status
    ui.renderDbCards(await ctx.engine.resetDb()); if (ctx.whReady) ui.renderWhSummary(await ctx.whClient.resetDeltas());
    await ctx.packs.clearCache(); await ctx.host?.pushFeedToVm?.(); await ctx.refreshSsr(24);
  }));
  async function createSharePermalink() {
    ctx.files[ctx.activeTab] = ctx.editor.getValue();
    const t = ctx.activeTab, ws = $("pg-root")?.dataset?.osMode || "playground", syn = ctx.editor.getSyntax();
    const { snap } = pgCoreCall("app_share_diff", { tab: t, ws, cur: ctx.files[t], def: ctx.presets.default[t], syn });
    const hash = await encodeShareHash(snap), fullUrl = `${win.location ? `${win.location.origin}${win.location.pathname}${win.location.search}` : ""}${hash}`;
    if (!framed && win.history?.replaceState) try { win.history.replaceState(null, "", hash); } catch {}
    let copied = false; try { if (win.navigator?.clipboard?.writeText) { await win.navigator.clipboard.writeText(fullUrl); copied = true; } } catch {}
    ui.setStatus("ok", pgCoreCall("app_share_status", { hashLen: hash.length, copied, framed }).text); return fullUrl;
  }
  $("pg-share-btn")?.addEventListener("click", () => { createSharePermalink().catch((e) => ui.setStatus("err", `Share link failed: ${e?.message || e}`)); });
  doc.addEventListener("keydown", (ev) => {
    const skip = ["pg-ai-input", "pg-os-term-input", "pg-textarea"].includes(ev.target?.id);
    if ((ev.ctrlKey || ev.metaKey) && ev.key === "Enter" && !skip) { ev.preventDefault(); ctx.tabs.runActive(); }
  });
  return { setTheme, setPlatform, createSharePermalink };
}

export async function bootPlayground() {
  const doc = document, win = window, $ = (id) => doc.getElementById(id), framed = isFramedReadOnly(win);
  if (framed) $("pg-framed-banner")?.classList.remove("pg-hidden");
  const packsBase = meta("ap-packs-base") || "./packs/";
  const [osWasmBytes, vmBytes, compBytes, backBytes, initAmbc, defaultUiSrc, defaultBackendSrc, defaultModelSrc, packsManifestText] = await Promise.all([
    fetchBytes(meta("ap-os-wasm") || "./alien_os.wasm"), fetchBytes(meta("ap-vm-wasm")), fetchBytes(meta("ap-compiler-wasm")),
    fetchBytes(meta("ap-backend-wasm")), fetchBytes(meta("ap-initial-ambc")), fetchText(meta("ap-ui-src")), fetchText(meta("ap-backend-src")),
    fetchText(meta("ap-model-src")).catch(() => ""), fetchText(`${packsBase}manifest.json`).catch(() => "{\"version\":2,\"packs\":{}}"),
  ]);
  const presets = buildPresets(defaultUiSrc, defaultBackendSrc, defaultModelSrc);
  const ctx = {
    doc, win, $, framed, presets, packs: createPackManager({ packsBase, framedReadOnly: framed }),
    files: { ui: presets.default.ui, backend: presets.default.backend, aql: presets.default.aql, wh: presets.default.wh, ml: presets.default.ml },
    tabRev: { ui: 0, backend: 0, aql: 0, wh: 0, ml: 0 }, activeStack: "web", activeTab: "ui",
    currentAmbc: initAmbc, currentSchemaHash: "", lastAppliedUiSrc: presets.default.ui, applyChain: Promise.resolve(), lastSsrPostId: 24,
    whReady: false, whSummary: null, mlRpc: null, mlPendingRpc: null, mlReady: false, mlLastPackB64: "",
    activeCheckpointRev: 0, mlCheckpointLock: Promise.resolve(), mlRankMode: "off", mlLastEval: null, mlTrainHistory: [],
    cachedMlSplit: null, cachedMlSplitCatalogRev: -1, cachedMlSplitMaxTrain: 0, cachedMlSplitMaxVal: 0,
    llmRpc: null, llmLoaded: false, llmGenerating: false, llmGenSeq: 0, uploadComposer: null, osUi: null, host: null,
  };
  ctx.ui = createUiRenderers(ctx); ctx.ml = createMlManager(ctx); ctx.ai = createAiManager(ctx);
  const handleCrashDomain = createDomainCrashHandler(ctx);

  ctx.osHost = await createAlienOsHost({
    osWasmBytes, framedReadOnly: framed,
    initialFiles: { ...pgCoreCall("app_vfs_files", { def: presets.default }).files,
      "/data/packs/manifest.json": packsManifestText },
    onStateChange: (snap) => ctx.osUi?.refresh(snap),
    onBootChange: ({ faulted = false } = {}) => { // live boots only: always invalidate, then reload any checkpoint
      try { ctx.ai.clearPendingConfirmCards(); } catch {}
      ctx.ml.resetMlState(faulted ? "AlienOS kernel faulted (halted fail-closed)."
        : "AlienOS rebooted; reloading ML checkpoint...");
      if (!faulted && ctx.mlLastPackB64) ctx.ml.spawnPublish("Alien-ML reloaded").catch(() => {});
    },
    onDomainCrashRequest: handleCrashDomain,
    isDomainLazyIdle: (dom) => (dom === "alienai" ? !ctx.llmLoaded : dom === "aliendw" ? !ctx.whReady : dom === "alienml" ? !ctx.mlReady : false),
  });

  const WH_WRITE_OPS = new Set(["wh_load_packs", "wh_import", "wh_delta_write", "wh_reset"]);
  ctx.whClient = createWarehouseClient({
    wasmUrl: meta("ap-warehouse-wasm") || "./alienpic_warehouse.wasm", framedReadOnly: framed, onStatus: (m) => ctx.ui.setStatus("busy", m),
    osCheckOp: (op, m = {}) => { const d = m && Object.prototype.hasOwnProperty.call(m, "callerDomain") ? m.callerDomain : "workbench"; return WH_WRITE_OPS.has(op) ? ctx.osHost.checkDwWrite(op, d) : ctx.osHost.checkDwRead(op, d); },
    osTransfer: (o) => osTransfer(ctx.osHost, o),
  });

  ctx.engine = await createPlaygroundEngine({
    compilerWasmBytes: compBytes, backendWasmBytes: backBytes, framedReadOnly: framed,
    onNetwork: ctx.ui.recordNet, onCdc: () => ctx.host?.pushFeedToVm?.(),
    onWarehouseDelta: (t, row) => { if (ctx.whReady) ctx.whClient.appendDeltaEvent(t, row)
      .then(async () => ctx.ui.renderWhSummary(await ctx.whClient.summaryFast())).catch(() => {}); },
    osGate: {
      getDomainGen: (d) => ctx.osHost.getDomainGen(d), probeDbWrite: (d) => ctx.osHost.probeDbWrite(d),
      getBootId: () => ctx.osHost.getBootId(), checkDbRead: (l, d = "workbench") => ctx.osHost.checkDbRead(l, d), checkDbWrite: (l, d = "workbench") => ctx.osHost.checkDbWrite(l, d),
      authorizeConfirmedLike: (rec) => ctx.osHost.authorizeConfirmedLike(rec), authorizeConfirmedDraft: (rec) => ctx.osHost.authorizeConfirmedDraft(rec),
    },
  });
  await ctx.engine.init(defaultBackendSrc);
  ctx.currentSchemaHash = ctx.engine.compileUi(ctx.files.ui).schemaHash || "";
  ctx.refreshSsr = async (pid = ctx.lastSsrPostId) => {
    ctx.lastSsrPostId = pid;
    const r = await ctx.engine.request({ method: "GET", path: `/p/${pid}` }), ssr = pgCoreCall("app_ssr_doc", { pid, status: r.status, contentType: r.contentType || "", body: r.body || "", ms: r.ms }, 131072);
    $("pg-ssr-meta").textContent = ssr.meta; $("pg-ssr-raw").textContent = r.body; $("pg-ssr-frame").setAttribute?.("sandbox", ""); assignTrustedSsrSrcdoc($("pg-ssr-frame"), ssr.html);
  };
  ctx.mountVm = async (ambcBytes) => {
    if (ctx.host) ctx.host.destroy(); $("app").replaceChildren();
    const { instance } = await WebAssembly.instantiate(vmBytes, {});
    ctx.host = createLiveAlienPicHost({
      vmInstance: instance, mount: $("app"), engine: ctx.engine, assetBase: meta("ap-assets"),
      onOpenSsr: (pid) => { ctx.tabs.switchInsp("ssr"); ctx.refreshSsr(pid); }, onRankFeed: ctx.ml.rankFeedCandidates,
      onCheckDbRead: (dom) => ctx.osHost.checkDbRead("feed_commit", dom), onOpenAiPanel: () => ctx.tabs.switchInsp("ai"),
      onPrefillUpload: (api, dead) => { if (api) ctx.uploadComposer = api; else if (!dead || ctx.uploadComposer === dead) ctx.uploadComposer = null; },
    });
    ctx.host.start(ambcBytes); ctx.host.syncThemeToVm(doc.documentElement.dataset.theme === "light");
  };

  await ctx.mountVm(ctx.currentAmbc); ctx.engine.setUiBase?.(defaultUiSrc, ctx.currentAmbc, ctx.currentSchemaHash);
  win.addEventListener("resize", () => ctx.host?.viewport()); await ctx.refreshSsr(24);
  ctx.tabs = createEditorAndTabs(ctx); bindMlAndWhControls(ctx); ctx.ai.bindAiControls();
  const shell = bindShellControlsAndShare(ctx);
  ctx.editor.setValue(ctx.files.ui, "aln");
  ctx.ui.setStatus("ok", "Ready: edit Web, DB, Warehouse, or ML tabs live in WebAssembly!", `${initAmbc.length} B AMBC \u00b7 schema ${ctx.currentSchemaHash.slice(0, 8)}`);

  ctx.osUi = createAlienOsUi({
    doc, osHost: ctx.osHost, framedReadOnly: framed, onWorkspaceMode: () => ctx.host?.viewport(),
    onOpenVfsFile: ctx.tabs.openVfsFile,
    onCrashDomain: handleCrashDomain, onRevokeObj: (oid) => ctx.osHost.revokeObj(oid), onRevokeSlot: (cid) => ctx.osHost.revokeSlot(cid),
    onRestoreDefaults: () => ctx.osHost.restoreDefaults(), onRebootOs: () => ctx.osHost.rebootOs(), onShellCommand: (cmd) => ctx.osHost.execShellCommand(cmd),
  });
  ctx.osUi.appendTerminalLine("", "AlienOS microkernel booted in WebAssembly (10 isolated domains, capability-gated). Type 'help' or click a proof scenario.");
  ctx.osUi.refresh();

  (async function bootAnalyticsAndMl() {
    try {
      const [usersBytes, accountBytes, engagementBytes, rec] = await Promise.all(["users_dim_200", "account_events_500",
        "engagement_events_1500", "recsys_pretrained"].map((k) => ctx.packs.loadPack(k).then((p) => p.bytes)));
      const sum = await ctx.whClient.init({ usersBytes, accountBytes, engagementBytes });
      ctx.whReady = true; ctx.ui.renderWhSummary(sum); ctx.mlLastPackB64 = bytesToBase64(rec);
      await ctx.ml.spawnPublish("Alien-ML ready", { fresh: true });
    } catch (e) { $("pg-wh-stats").textContent = `Warehouse/ML init note: ${e?.message || e}`; }
  })();

  if (["#pg1=", "#pg1z="].some((p) => win.location?.hash?.startsWith(p))) { // O(1) gate before "share_restore"
    const ed = ctx.editor, root = $("pg-root"), e = await flowErr("share_restore", {}, {
      decode: () => decodeShareHash(win.location.hash), status: ctx.ui.setStatus,
      files: (f) => { Object.assign(ctx.files, f); ed.clearDrafts(); ed.setValue(ctx.files[ctx.activeTab], "aln"); },
      ws: (ws) => { if (root) root.dataset.osMode = ws;
        ctx.ui.syncBtns(".pg-ws-mode-btn", "wsMode", ws, "pg-ws-active", "aria-pressed"); ctx.host?.viewport(); },
      tab: (t) => ctx.tabs.switchTab(t), insp: (n) => ctx.tabs.switchInsp(n),
      syn: () => ed.setSyntax("al", true).catch(() => false) });
    if (e) ctx.ui.setStatus("err", `Ignored invalid shared link: ${e}`);
  }
  win.__alienPicPlayground = { engine: ctx.engine, whClient: ctx.whClient, packs: ctx.packs, osHost: ctx.osHost, osUi: ctx.osUi, crashDomain: handleCrashDomain, getHost: () => ctx.host, applyActiveTab: ctx.tabs.applyActiveTab, switchTab: ctx.tabs.switchTab, switchInsp: ctx.tabs.switchInsp, setTheme: shell.setTheme, setPlatform: shell.setPlatform, createSharePermalink: shell.createSharePermalink, encodeShareHash, decodeShareHash };
}

if (typeof document !== "undefined" && meta("ap-vm-wasm")) bootPlayground().catch((e) => console.error("playground boot failed", e));
