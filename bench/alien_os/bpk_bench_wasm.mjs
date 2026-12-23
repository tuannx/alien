#!/usr/bin/env node
// bench/alien_os/bpk_bench_wasm.mjs -- Node Wasm32 benchmark runner for AlienOS Boot, Packages & Keystore (bpk-6)
// Uses a shared steady-state V8 warmup and interleaved round-robin sampling via process.hrtime.bigint() so
// all ops run at identical TurboFan tiering/GC conditions.

import crypto from 'node:crypto';
import fs from 'node:fs';
import zlib from 'node:zlib';

function percentile(arr, num, den) {
  const s = [...arr].sort((a, b) => a - b);
  const idx = s.length <= 1 ? 0 : Math.floor(((s.length - 1) * num) / den);
  return s[Math.min(s.length - 1, idx)];
}

function round2(v) {
  return Number(v.toFixed(2));
}

function summarize(spec) {
  const p50Ns = round2(percentile(spec.nsPerOp, 50, 100));
  const p99Ns = round2(percentile(spec.nsPerOp, 99, 100));
  return {
    p50_ns: p50Ns,
    p99_ns: p99Ns,
    p50_us: round2(p50Ns / 1000),
    p99_us: round2(p99Ns / 1000),
    p50_ms: round2(p50Ns / 1e6),
    p99_ms: round2(p99Ns / 1e6),
    samples: spec.samples,
    batch: spec.batch,
    sink: spec.sink.toString(),
  };
}

function main() {
  const wasmPath = process.argv[2];
  if (!wasmPath || !fs.existsSync(wasmPath)) {
    console.error('usage: node bench/alien_os/bpk_bench_wasm.mjs <bpk_wasm.wasm>');
    process.exit(2);
  }
  const bytes = fs.readFileSync(wasmPath);
  const gzBytes = zlib.gzipSync(bytes, { level: 9 }).length;
  const inst = new WebAssembly.Instance(new WebAssembly.Module(bytes), {});
  const e = inst.exports;

  e.alien_lib_init();
  for (const pre of [
    e.bpk_wasm_boot_init(),
    e.bpk_wasm_neg_checks(),
    e.bpk_wasm_verify_sig(1n),
    e.bpk_wasm_verify_blob(1n),
    e.bpk_wasm_verify_aosa1(1n),
  ]) {
    if (pre !== 0n) {
      throw new Error(`pre-init export returned ${pre}, expected 0`);
    }
  }
  if (e.bpk_wasm_init() !== 1n) {
    throw new Error('bpk_wasm_init failed');
  }
  if (e.bpk_wasm_neg_checks() !== 1n) {
    throw new Error('bpk_wasm_neg_checks (36 independent negative regression checks) failed');
  }

  const exact = (label, mult) => (v, n) => {
    if (v !== n * mult) throw new Error(`${label} returned ${v}, expected ${n * mult}`);
  };
  const bootLoop = (n) => {
    let acc = 0n;
    for (let i = 0n; i < n; i++) acc += e.bpk_wasm_boot_init();
    return acc;
  };

  const specs = {
    roots_5: { fn: e.bpk_wasm_run_roots, batch: 5000, samples: 40, check: exact('run_roots', 1n), nsPerOp: [], sink: 0n },
    aosa1_decode_sha256: { fn: e.bpk_wasm_verify_aosa1, batch: 50, samples: 40, check: exact('verify_aosa1', 1n), nsPerOp: [], sink: 0n },
    blob_256k_stream: { fn: e.bpk_wasm_verify_blob, batch: 1, samples: 25, check: exact('verify_blob', 262144n), nsPerOp: [], sink: 0n },
    sig_hybrid_verify: { fn: e.bpk_wasm_verify_sig, batch: 1, samples: 25, check: exact('verify_sig', 1n), nsPerOp: [], sink: 0n },
    boot_init_e2e: { fn: bootLoop, batch: 1, samples: 25, check: exact('boot_init', 1n), nsPerOp: [], sink: 0n },
  };
  const order = Object.values(specs);

  // Shared steady-state warmup across all operations before any timed measurement.
  for (let w = 0; w < 10; w++) {
    for (const sp of order) {
      const rv = sp.fn(BigInt(sp.batch));
      sp.check(rv, BigInt(sp.batch));
      sp.sink += rv;
    }
  }

  // Symmetric alternating round-robin sampling so all ops share identical JIT/GC round positions.
  const maxRounds = Math.max(...order.map((s) => s.samples));
  for (let r = 0; r < maxRounds; r++) {
    const seq = r % 2 === 0 ? order : [...order].reverse();
    for (const sp of seq) {
      if (r >= sp.samples) continue;
      const t0 = process.hrtime.bigint();
      const rv = sp.fn(BigInt(sp.batch));
      const dt = Number(process.hrtime.bigint() - t0);
      sp.check(rv, BigInt(sp.batch));
      sp.sink += rv;
      sp.nsPerOp.push(dt / sp.batch);
    }
  }

  const roots = summarize(specs.roots_5);
  const aosa1 = summarize(specs.aosa1_decode_sha256);
  const blob256 = summarize(specs.blob_256k_stream);
  const sig = summarize(specs.sig_hybrid_verify);
  const bootE2e = summarize(specs.boot_init_e2e);

  // Matched Node.js native OpenSSL (node:crypto) reference for BlobRef 256 KiB Merkle & Ed25519 verify.
  const pay256 = Buffer.alloc(262144, 65);
  const leafHdr = Buffer.alloc(14);
  leafHdr.write('AOSB1', 0, 'ascii');
  leafHdr[5] = 0;
  leafHdr.writeBigUInt64LE(65536n, 6);
  const nodeHdr = Buffer.alloc(10);
  nodeHdr.write('AOSB1', 0, 'ascii');
  nodeHdr[5] = 1;
  nodeHdr.writeUInt32LE(4, 6);
  const nodeBlobMerkle = () => {
    const h = crypto.createHash('sha256');
    h.update(nodeHdr);
    for (let off = 0; off < 262144; off += 65536) {
      const lh = crypto.createHash('sha256');
      lh.update(leafHdr);
      lh.update(pay256.subarray(off, off + 65536));
      h.update(lh.digest());
    }
    return h.digest();
  };
  // Independent golden Alien BlobRef CID for 256 KiB of 0x41 (64 KiB chunks, from os.boot_blob/bpk-blob-cid).
  const expCid = Buffer.from('3969be51955ee0a87df8fd263a77e3dc53372e2239059d6bac108b650ec3e803', 'hex');
  const ncBlobNs = [];
  for (let w = 0; w < 5; w++) {
    if (!nodeBlobMerkle().equals(expCid)) throw new Error('node:crypto blob ref mismatch vs golden Alien CID');
  }
  for (let i = 0; i < 25; i++) {
    const t0 = process.hrtime.bigint();
    const ok = nodeBlobMerkle().equals(expCid);
    const dt = Number(process.hrtime.bigint() - t0);
    if (!ok) throw new Error('node:crypto blob ref mismatch');
    ncBlobNs.push(dt);
  }
  const { publicKey: edPub, privateKey: edPriv } = crypto.generateKeyPairSync('ed25519');
  const stmt40 = Buffer.alloc(40, 0x42);
  const edSig = crypto.sign(null, stmt40, edPriv);
  const ncEdNs = [];
  for (let w = 0; w < 5; w++) {
    if (!crypto.verify(null, stmt40, edPub, edSig)) throw new Error('node:crypto ed25519 verify failed');
  }
  for (let i = 0; i < 40; i++) {
    const t0 = process.hrtime.bigint();
    let ok = 0;
    for (let j = 0; j < 20; j++) if (crypto.verify(null, stmt40, edPub, edSig)) ok++;
    const dt = Number(process.hrtime.bigint() - t0);
    if (ok !== 20) throw new Error('node:crypto ed25519 batch failed');
    ncEdNs.push(dt / 20);
  }
  const ncBlobP50Ns = round2(percentile(ncBlobNs, 50, 100));
  const ncBlobP99Ns = round2(percentile(ncBlobNs, 99, 100));
  const ncEdP50Ns = round2(percentile(ncEdNs, 50, 100));
  const ncEdP99Ns = round2(percentile(ncEdNs, 99, 100));

  const out = {
    runtime: `node ${process.version}`,
    timing_scope: 'post_init_warm_interleaved_cpu',
    wasm_raw_bytes: bytes.length,
    wasm_gzip_bytes: gzBytes,
    pre_init_guards_passed: true,
    neg_checks_passed: true,
    node_crypto_ref: {
      timing_scope: 'separate_post_wasm_cpu',
      blob_per_mib_ms: {
        p50: round2((ncBlobP50Ns * 4) / 1e6),
        p99: round2((ncBlobP99Ns * 4) / 1e6),
        p50_ns: round2(ncBlobP50Ns * 4),
        p99_ns: round2(ncBlobP99Ns * 4),
        samples: 25,
        batch: 1,
      },
      ed25519_only_verify_us: {
        p50: round2(ncEdP50Ns / 1000),
        p99: round2(ncEdP99Ns / 1000),
        p50_ns: ncEdP50Ns,
        p99_ns: ncEdP99Ns,
        samples: 40,
        batch: 20,
      },
    },
    ops: {
      roots_5: roots,
      aosa1_decode_sha256: aosa1,
      blob_256k_stream: blob256,
      blob_per_mib_ms: {
        p50: round2((blob256.p50_ns * 4) / 1e6),
        p99: round2((blob256.p99_ns * 4) / 1e6),
        p50_ns: round2(blob256.p50_ns * 4),
        p99_ns: round2(blob256.p99_ns * 4),
      },
      sig_hybrid_verify: sig,
      boot_init_e2e: bootE2e,
    },
  };
  console.log(JSON.stringify(out, null, 2));
}

main();
