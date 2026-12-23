#!/usr/bin/env node
// bench/alien_os/rivals/desktop_js_ref.mjs -- Exact V8 JavaScript comparison twin + Wasm32 benchmark runner
// for AlienOS Desktop Shell Section 11.1 targets (Node v24).

import fs from 'node:fs';
import { performance } from 'node:perf_hooks';

function percentile(arr, p) {
  const s = [...arr].sort((a, b) => a - b);
  return s[Math.min(s.length - 1, Math.floor((s.length - 1) * p))];
}

// Exact 95-entry 5x8->8x16 glyph bitmap table from lib/os/ui_font.aln (ASCII 0x20..0x7e).
const FONT_RAW = [
  0, 141872464000, 354334801920, 377229770048, 154231044224,
  887049440352, 432068479392, 141733920768, 73291534400, 279242150144,
  5014982656, 4461826048, 4232, 32505856, 128,
  36578796032, 499950339520, 150462403008, 499325740000, 1031914162112,
  75517364288, 1083339490752, 215317267904, 1066297204992, 499875628480,
  499876137344, 134221824, 134221960, 73299923008, 1041203200,
  279241101568, 499325730944, 500084490720, 499893454368, 1049648220096,
  499844138432, 981988854656, 1082900628448, 1082900627968, 499851511264,
  602972669472, 485469852096, 242734942592, 604139833888, 567489872864,
  613833819680, 611684238880, 499878774208, 1049648185856, 499878906272,
  1049648319008, 533127530432, 1069585404032, 602957989312, 602957981824,
  602962318656, 602709247520, 602709037184, 1066297213920, 489903366592,
  558618445856, 483253094848, 148746797056, 992, 279172874240,
  471320032, 567960717248, 520634848, 35955197408, 488620512,
  216120172800, 521714734, 567960716832, 137845936576, 68922968652,
  567561441856, 416750375360, 895145632, 1025033760, 488162752,
  1025047056, 521714721, 764953088, 520554432, 284416025792,
  588828064, 588818560, 588961088, 581052960, 588823598,
  1042424800, 107533701216, 141872468096, 829066187520, 324599808,
];

// Split 40-bit glyphs into high 20 bits (rows 0..3) and low 20 bits (rows 4..7) for fast 32-bit JS bitops.
const FONT_HI = new Uint32Array(95);
const FONT_LO = new Uint32Array(95);
for (let i = 0; i < 95; i++) {
  const v = FONT_RAW[i];
  FONT_HI[i] = Math.floor(v / 1048576) & 0xfffff;
  FONT_LO[i] = v & 0xfffff;
}

function osUiFontRow(ch, y) {
  if (y < 0 || y >= 16) return 0;
  const idx = (ch >= 32 && ch <= 126) ? (ch - 32) : 31;
  const r = y >> 1;
  if (r < 4) {
    return ((FONT_HI[idx] >>> (5 * (3 - r))) & 31) << 2;
  }
  return ((FONT_LO[idx] >>> (5 * (7 - r))) & 31) << 2;
}

function packRgba(r, g, b) {
  return (((r & 255) << 24) | ((g & 255) << 16) | ((b & 255) << 8) | 255) >>> 0;
}

// Exact 52-bit FNV-1a digest matching paint/os-paint-fb-digest-fnv.
function fnvDigest52(buf) {
  let h = 2166136261n;
  for (let i = 0; i < buf.length; i++) {
    h = ((h ^ BigInt(buf[i])) * 16777619n) & 0x000fffffffffffffn;
  }
  return Number(h);
}

// Exact 29-argument Root 6 predicate matching lib/os/ui_access.aln (os-ui-commit-allowed-core).
// Note: Alien and C11 fold 52-bit IDs/timestamps via 64-bit bitwise OR/XOR, whereas JS bitwise ops
// truncate to 32-bit signed integers (which would corrupt 52-bit values) and BigInt folding adds
// heap/boxing overhead. So JS uses fast early-exit 53-bit IEEE-754 range checks with the same
// quarantine/capSinks fast-reject order as Alien and C11.
const UI_MAX_ID = 4503599627370495;
function checkRoot6(
  capActive, tgtDead, ancAlive,
  capBoot, liveBoot, capOwner, callerDom,
  capGen, callerGen, capTgtEp, liveTgtEp,
  capSlotEp, liveSlotEp,
  capKind, rights, kind, layer, holder,
  frameSeq, lastSeq, frameBytes, maxFrameBytes,
  capSinks, domHwm, domFhwm, domSinksCeil,
  quarantined, nowMs, leaseExp
) {
  if (quarantined !== 0) return 0;
  if (capSinks < 0 || capSinks > 63 || (capSinks & 2) !== 2) return 0;
  if (capKind !== 1 || rights < 0 || rights > 15 || (rights & 1) !== 1) return 0;
  if (domSinksCeil < 0 || domSinksCeil > 63 || (domSinksCeil & 2) !== 2) return 0;
  if (domHwm < 0 || domHwm > 4 || domFhwm < 0 || domFhwm > 4) return 0;
  if (capActive !== 1 || tgtDead !== 0 || ancAlive !== 1) return 0;
  if (capBoot < 1 || capBoot > UI_MAX_ID || capBoot !== liveBoot) return 0;
  if (capOwner < 1 || capOwner > UI_MAX_ID || capOwner !== callerDom) return 0;
  if (capGen < 1 || capGen > UI_MAX_ID || capGen !== callerGen) return 0;
  if (capTgtEp < 1 || capTgtEp > UI_MAX_ID || capTgtEp !== liveTgtEp) return 0;
  if (capSlotEp < 1 || capSlotEp > UI_MAX_ID || capSlotEp !== liveSlotEp) return 0;
  if (lastSeq < 0 || frameSeq <= lastSeq || frameSeq > UI_MAX_ID) return 0;
  if (frameBytes < 1 || frameBytes > maxFrameBytes || maxFrameBytes > 33177600) return 0;
  if (nowMs < 0 || nowMs > UI_MAX_ID || leaseExp < 0 || leaseExp > UI_MAX_ID) return 0;
  if (leaseExp !== 0 && (nowMs < 1 || nowMs > leaseExp)) return 0;
  if (layer === 1) {
    return ((holder === 3 && (kind === 0 || kind === 1)) ||
            (kind === 1 && holder === 4) ||
            (kind === 3 && holder === 2)) ? 1 : 0;
  }
  return (holder === 0 && ((kind === 4 && layer === 3) || (kind === 5 && (layer === 0 || layer === 2)))) ? 1 : 0;
}

function benchJsTwin() {
  const W = 1280, H = 800, SH = 40, SURF100_H = H - SH - 4, ITERS = 60;
  const fb = new Uint8Array(W * H * 4);
  const surf10 = new Uint8Array(400 * 256 * 4).fill(0x55);
  const surf100 = new Uint8Array(W * SURF100_H * 4).fill(0x66);
  const stripRef = new Uint8Array(W * SH * 4);
  let sink = 0;

  const fillRectJs = (buf, bw, bh, x, y, w, h, rgba, cx0, cy0, cx1, cy1) => {
    if (w <= 0 || h <= 0) return;
    if (cx0 < 0) cx0 = 0;
    if (cy0 < 0) cy0 = 0;
    if (cx1 > bw) cx1 = bw;
    if (cy1 > bh) cy1 = bh;
    const x0 = x > cx0 ? x : cx0;
    const y0 = y > cy0 ? y : cy0;
    const x1 = x + w < cx1 ? x + w : cx1;
    const y1 = y + h < cy1 ? y + h : cy1;
    if (x1 <= x0 || y1 <= y0) return;
    const rw = x1 - x0;
    const r = (rgba >>> 24) & 255, g = (rgba >>> 16) & 255, b = (rgba >>> 8) & 255;
    const row0 = (y0 * bw + x0) * 4;
    for (let i = 0; i < rw; i++) {
      const o = row0 + i * 4;
      buf[o] = r; buf[o + 1] = g; buf[o + 2] = b; buf[o + 3] = 255;
    }
    const span = buf.subarray(row0, row0 + rw * 4);
    for (let ry = y0 + 1; ry < y1; ry++) buf.set(span, (ry * bw + x0) * 4);
  };
  const drawTextJs = (buf, bw, bh, x, y, s, rgba, cx0, cy0, cx1, cy1) => {
    if (cx0 < 0) cx0 = 0;
    if (cy0 < 0) cy0 = 0;
    if (cx1 > bw) cx1 = bw;
    if (cy1 > bh) cy1 = bh;
    const r = (rgba >>> 24) & 255, g = (rgba >>> 16) & 255, b = (rgba >>> 8) & 255;
    for (let ci = 0; ci < s.length; ci++) {
      const gx = x + ci * 8;
      if (gx >= cx1) break;
      if (gx + 8 <= cx0) continue;
      const ch = s.charCodeAt(ci);
      for (let row = 0; row < 16; row++) {
        const py = y + row;
        if (py < cy0 || py >= cy1) continue;
        const bits = osUiFontRow(ch, row);
        if (bits === 0) continue;
        for (let col = 0; col < 8; col++) {
          if ((bits & (1 << (7 - col))) && gx + col >= cx0 && gx + col < cx1) {
            const o = (py * bw + gx + col) * 4;
            buf[o] = r; buf[o + 1] = g; buf[o + 2] = b; buf[o + 3] = 255;
          }
        }
      }
    }
  };
  const renderStripJs = (buf) => {
    const btnW = 40, slotW = 136, clockW = 64;
    const lx = btnW, lw = W - (btnW + 3 * slotW + clockW), cx = W - clockW;
    fillRectJs(buf, W, SH, 0, 0, W, SH, packRgba(10, 26, 35), 0, 0, W, SH);
    fillRectJs(buf, W, SH, 0, 0, btnW, SH, packRgba(15, 118, 110), 0, 0, W, SH);
    drawTextJs(buf, W, SH, 16, 12, 'A', packRgba(255, 255, 255), 0, 0, W, SH);
    drawTextJs(buf, W, SH, lx + 8, 3, 'Keys: AlienPic', packRgba(240, 253, 250), lx, 0, lx + lw, SH);
    drawTextJs(buf, W, SH, lx + 8, 21, 'app', packRgba(94, 234, 212), lx, 0, lx + lw, SH);
    const sx0 = btnW + lw;
    fillRectJs(buf, W, SH, sx0, 2, slotW - 2, SH - 4, packRgba(185, 28, 28), sx0, 0, sx0 + slotW, SH);
    drawTextJs(buf, W, SH, sx0 + 4, 3, 'C camera', packRgba(255, 255, 255), sx0, 0, sx0 + slotW, SH);
    drawTextJs(buf, W, SH, sx0 + 4, 21, 'AlienPic', packRgba(232, 250, 246), sx0, 0, sx0 + slotW, SH);
    const sx1 = sx0 + slotW;
    fillRectJs(buf, W, SH, sx1, 2, slotW - 2, SH - 4, packRgba(16, 36, 46), sx1, 0, sx1 + slotW, SH);
    const sx2 = sx1 + slotW;
    fillRectJs(buf, W, SH, sx2, 2, slotW - 2, SH - 4, packRgba(16, 36, 46), sx2, 0, sx2 + slotW, SH);
    drawTextJs(buf, W, SH, cx + 4, 12, '12:00', packRgba(153, 246, 228), cx, 0, W, SH);
  };
  renderStripJs(stripRef);
  const stripFnv = fnvDigest52(stripRef);

  // 1. Root 6 commit check (exact 29-arg predicate, mixed runtime-dependent accept/reject, 50% accept)
  const r6 = [];
  for (let i = 0; i < ITERS; i++) {
    const t0 = performance.now();
    let acc = 0;
    const b = 7 + (i & 1);
    for (let k = 0; k < 50000; k++) {
      const m = k & 3;
      const quar = (m === 1) ? 1 : 0;
      const sinks = (m === 2) ? 25 : 2;
      acc += checkRoot6(
        1, 0, 1, b, b, 6, 6, 1, 1, 1, 1, 1, 1,
        1, 5, 0, 1, 3, k + 1, k, 4096, 4096000,
        sinks, 0, 0, 63, quar, 1000, 0
      );
    }
    r6.push(((performance.now() - t0) * 1e6) / 50000);
    if (acc !== 25000) throw new Error(`js root6=${acc}`);
    sink ^= acc;
  }

  // 2. Composite 1280x800 @ 10% clustered damage (400x256)
  const blitOpaque = (dst, dw, dx, dy, src, sw, w, h) => {
    const rowBytes = w * 4;
    for (let row = 0; row < h; row++) {
      const doff = ((dy + row) * dw + dx) * 4;
      const soff = row * sw * 4;
      dst.set(src.subarray(soff, soff + rowBytes), doff);
    }
  };
  for (let i = 0; i < 5; i++) blitOpaque(fb, W, 80, 120, surf10, 400, 400, 256);
  const c10 = [];
  for (let i = 0; i < ITERS; i++) {
    const t0 = performance.now();
    blitOpaque(fb, W, 80, 120, surf10, 400, 400, 256);
    c10.push((performance.now() - t0) * 1000);
    // Anti-DCE: sample inside the damaged rect (x=80..479, y=120..375).
    sink ^= fb[((120 + (i & 255)) * W + (80 + (i & 255))) * 4];
  }

  // 3. Composite 1280x800 @ 100% full damage (bg fill + 1280x756 surf + 1280x40 strip, 4 bg rows visible)
  const c100 = [];
  for (let i = 0; i < 5; i++) {
    fb.fill(0x11);
    fb.set(surf100, SH * W * 4);
    fb.set(stripRef, 0);
  }
  for (let i = 0; i < ITERS; i++) {
    const t0 = performance.now();
    fb.fill(0x11);
    fb.set(surf100, SH * W * 4);
    fb.set(stripRef, 0);
    c100.push((performance.now() - t0) * 1000);
    const bStrip = fb[0];
    const bSurf = fb[SH * W * 4];
    const bBg = fb[W * H * 4 - 1];
    if (bStrip !== stripRef[0] || bSurf !== 0x66 || bBg !== 0x11) {
      throw new Error(`js comp100 mismatch: strip=${bStrip} surf=${bSurf} bg=${bBg}`);
    }
    sink ^= bStrip ^ (bSurf << 8) ^ (bBg << 16);
  }

  // 4. Exact matched strip render (paint/os-paint-strip-scratch) into fresh scratch buffer + full 204,800-byte self-check
  fb.set(stripRef, 0);
  const st = [];
  for (let i = 0; i < 5; i++) {
    const sc = new Uint8Array(W * SH * 4);
    renderStripJs(sc);
    if (Buffer.compare(Buffer.from(fb.buffer, 0, sc.length), Buffer.from(sc.buffer)) !== 0) throw new Error('js strip mismatch');
  }
  for (let i = 0; i < ITERS; i++) {
    const t0 = performance.now();
    const sc = new Uint8Array(W * SH * 4);
    renderStripJs(sc);
    const eq = Buffer.compare(Buffer.from(fb.buffer, 0, sc.length), Buffer.from(sc.buffer)) === 0 ? 1 : 0;
    st.push((performance.now() - t0) * 1000);
    if (eq !== 1) throw new Error('js strip verify failed');
    sink ^= eq;
  }

  return {
    sink,
    strip_fnv: stripFnv,
    root6_ns: { p50: Number(percentile(r6, 0.5).toFixed(2)), p99: Number(percentile(r6, 0.99).toFixed(2)) },
    comp10_us: { p50: Number(percentile(c10, 0.5).toFixed(2)), p99: Number(percentile(c10, 0.99).toFixed(2)) },
    comp100_us: { p50: Number(percentile(c100, 0.5).toFixed(2)), p99: Number(percentile(c100, 0.99).toFixed(2)) },
    strip_us: { p50: Number(percentile(st, 0.5).toFixed(2)), p99: Number(percentile(st, 0.99).toFixed(2)) },
  };
}

async function benchWasmModule(wasmPath, expectedStripFnv) {
  if (!wasmPath || !fs.existsSync(wasmPath)) return null;
  const bytes = fs.readFileSync(wasmPath);
  const inst = new WebAssembly.Instance(new WebAssembly.Module(bytes), {});
  const e = inst.exports;
  e.alien_lib_init();
  e.bench_init();
  let wasmStripFnv = null;
  if (typeof e.bench_strip_fnv === 'function') {
    wasmStripFnv = Number(e.bench_strip_fnv());
    if (wasmStripFnv !== expectedStripFnv) {
      throw new Error(`strip digest mismatch: wasm=${wasmStripFnv} js=${expectedStripFnv}`);
    }
  }
  const sample = (fn, iters, div = 1, check = null) => {
    for (let i = 0; i < 3; i++) {
      const rv = fn();
      if (check) check(rv);
    }
    const out = [];
    for (let i = 0; i < iters; i++) {
      const t0 = performance.now();
      const rv = fn();
      out.push(((performance.now() - t0) * 1000) / div);
      if (check) check(rv);
    }
    return { p50: Number(percentile(out, 0.5).toFixed(2)), p99: Number(percentile(out, 0.99).toFixed(2)) };
  };
  // Measure pure kernel loops amortized over reps (<0.5 us/rep dst alloc) and validate every Wasm result outside timing.
  const r6 = sample(() => e.bench_root6(50000n), 40, 50, (v) => { if (v !== 25000n) throw new Error(`root6=${v}`); });
  const compact48 = sample(() => e.bench_compact48(20n), 30, 20, (v) => { if (v !== 20n) throw new Error(`compact48=${v}`); });
  const route = sample(() => e.bench_route(200n), 40, 200, (v) => { if (v <= 0n) throw new Error(`route=${v}`); });
  const comp10 = sample(() => e.bench_comp10(500n), 25, 500, (v) => { if (v !== 85n) throw new Error(`comp10=${v}`); });
  const comp100 = sample(() => e.bench_comp100(500n), 15, 500, (v) => {
    const want = 34n + (102n << 8n) + (17n << 16n);
    if (v !== want) throw new Error(`comp100=${v} want=${want}`);
  });
  const strip = sample(() => e.bench_strip(25n), 25, 25, (v) => { if (v !== 25n) throw new Error(`strip=${v}`); });
  const still = sample(() => e.bench_still_png(1n), 10, 1, (v) => { if (v <= 0n) throw new Error(`still=${v}`); });
  return {
    strip_fnv: wasmStripFnv,
    root6_ns: { p50: Number(r6.p50.toFixed(2)), p99: Number(r6.p99.toFixed(2)) },
    compact48_us: compact48,
    route_us: route,
    comp10_us: comp10,
    comp100_us: comp100,
    strip_us: strip,
    still_ms: { p50: Number((still.p50 / 1000).toFixed(2)), p99: Number((still.p99 / 1000).toFixed(2)) },
  };
}

const wasmArg = process.argv[2] || '';
const jsRes = benchJsTwin();
const wasmRes = await benchWasmModule(wasmArg, jsRes.strip_fnv);
console.log(JSON.stringify({ js_v8: jsRes, alien_wasm32: wasmRes }));
