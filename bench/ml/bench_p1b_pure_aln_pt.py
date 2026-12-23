#!/usr/bin/env python3
"""External PyTorch CUDA-Graph rival comparator, live float64 parity oracle, and
scorecard generator for Pure-Alien Tier P1-B Batch 1 (all 5 suites, 54 cells).

Uses unweakened PyTorch baselines:
  - PR1 Ops: strict non-TF32 FP32, CUDA-Graph eager (all 24 canonical shapes).
  - RecSys HSTU: CUDA-Graph eager HSTU fwd & train with live float64 parity on out/dq/dk/dv.
  - RecSys FusedLN: CUDA-Graph Residual+Bias+LN/RMS+SiLU with live parity on out/dx/dgamma/dbeta.
  - RecSys AdamW Fused: PyTorch fused capturable AdamW with step-1 reset & parity on p/m/v/w_bf16/w_fp8.
  - RecSys SparseEmb: single-call packed F.embedding_bag on identical packed tables & global indices.
"""
from __future__ import annotations

import argparse
import datetime
import hashlib
import json
import math
import os
import pathlib
import random
import re
import subprocess
import sys
from typing import Any, Dict, List, Optional, Tuple

import numpy as np
import torch
import torch.nn.functional as F


CANONICAL_PR1_IDS = [
    "lt_acc_mlp_bf16", "lt_acc_mlp_f16", "lt_acc_lora_bf16", "lt_acc_grad_f32",
    "conv1d_whisper1_bf16", "conv1d_whisper2_bf16", "conv1d_dw_f32", "conv1d_std_f32",
    "conv2d_1x1_bf16", "conv2d_3x3_bf16", "conv2d_patch_bf16", "conv2d_3x3_f32",
    "convT2d_3x3_bf16", "convT2d_3x5_f32",
    "sdpa_causal_bf16", "sdpa_full_bf16", "sdpa_bias_bf16", "sdpa_causal_f32",
    "rope_il_bf16", "rope_il_f32",
    "pad1d_const_bf16", "pad1d_reflect_f32", "pad2d_const_bf16", "pad2d_reflect_f32",
]

CANONICAL_PURE_ALN_SRCS = [
    "lib/cuda_a100_p1b_opt_ptx.aln",
    "lib/ml/cuda_hstu_sm90a.aln",
    "lib/ml/cuda_pr1_ops.aln",
    "lib/ml/cuda_pr1_ptx_elem.aln",
    "lib/ml/cuda_pr1_ptx_f32.aln",
    "lib/ml/cuda_pr1_ptx_sm90a.aln",
    "lib/ml/cuda_pr1_ptx_tc.aln",
    "lib/ml/cuda_recsys_adamw_fused.aln",
    "lib/ml/cuda_recsys_fused_ln.aln",
    "lib/ml/cuda_recsys_hstu.aln",
    "lib/ml/cuda_recsys_sparse_emb.aln",
]


def compute_pure_aln_manifest(repo_root: pathlib.Path) -> Dict[str, Any]:
    def _hs(rels):
        out, h = {}, hashlib.sha256()
        for r in sorted(rels):
            fh = hashlib.sha256((repo_root / r).read_bytes()).hexdigest()
            out[r] = fh
            h.update(f"{r}:{fh}\n".encode())
        return out, h.hexdigest()
    files, hs = _hs(CANONICAL_SOURCE_FILES)
    cfiles, hc = _hs(CANONICAL_CLOSURE_FILES)
    return {
        "source_count": len(files), "closure_count": len(cfiles),
        "runner_sha256": cfiles["bench/ml/bench_p1b_pure_aln_pt.py"],
        "source_manifest_sha256": hs, "closure_manifest_sha256": hc,
        "files": files, "closure_files": cfiles,
    }


def _clean_pt_version() -> Tuple[str, str]:
    raw = str(torch.__version__)
    m = re.match(r"^([0-9]+\.[0-9]+\.[0-9]+(?:a0|b0|rc[0-9]+)?)", raw)
    clean = m.group(1) if m else raw.split("+")[0]
    note = (
        "Measured against the preinstalled offline host PyTorch runtime; "
        "rerun against a pinned public PyPI wheel on an internet-connected GPU host "
        "before removing provisional benchmark status."
    )
    return clean, note


def _pci_bus_id(dev: int = 0) -> str:
    try:
        props = torch.cuda.get_device_properties(dev)
        if hasattr(props, "pci_bus_id"):
            return f"0000:{props.pci_bus_id:02x}:{getattr(props, 'pci_device_id', 0):02x}"
    except Exception:
        pass
    return "0000:00:00"


def _save_tensor(path: pathlib.Path, t: torch.Tensor) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    tc = t.detach().cpu().contiguous()
    if tc.dtype == torch.bfloat16:
        path.write_bytes(tc.view(torch.uint16).numpy().tobytes())
    else:
        path.write_bytes(tc.numpy().tobytes())


def _load_tensor(path: pathlib.Path, shape: Tuple[int, ...], dt: torch.dtype) -> torch.Tensor:
    raw = path.read_bytes()
    if dt == torch.bfloat16:
        arr = np.frombuffer(raw, dtype=np.uint16).copy().reshape(shape)
        return torch.from_numpy(arr).view(torch.bfloat16)
    np_dt = {
        torch.float32: np.float32,
        torch.float16: np.float16,
        torch.float64: np.float64,
        torch.int32: np.int32,
        torch.uint8: np.uint8,
    }[dt]
    arr = np.frombuffer(raw, dtype=np_dt).copy().reshape(shape)
    return torch.from_numpy(arr)


def _rel_l2_max(a: torch.Tensor, b: torch.Tensor) -> Tuple[float, float]:
    af = a.detach().to(torch.float64).reshape(-1)
    bf = b.detach().to(torch.float64).reshape(-1)
    if not (torch.isfinite(af).all() and torch.isfinite(bf).all()):
        return float("inf"), float("inf")
    diff = (af - bf).abs()
    denom = float(torch.linalg.vector_norm(bf).item())
    num = float(torch.linalg.vector_norm(diff).item())
    return (num / max(denom, 1e-12), float(diff.max().item()))


def _bootstrap_ci(pt_trials: List[float], aln_trials: List[float], seed: int = 42) -> Tuple[float, float, float]:
    rng = random.Random(seed)
    n_p, n_a = len(pt_trials), len(aln_trials)
    med_p = float(np.median(pt_trials))
    med_a = float(np.median(aln_trials))
    sp = med_p / max(med_a, 1e-9)
    boots: List[float] = []
    for _ in range(1000):
        sp_b = float(np.median([pt_trials[rng.randrange(n_p)] for _ in range(n_p)]))
        sa_b = float(np.median([aln_trials[rng.randrange(n_a)] for _ in range(n_a)]))
        boots.append(sp_b / max(sa_b, 1e-9))
    boots.sort()
    return sp, boots[25], boots[975]


def _classify(ci_lo: float, ci_hi: float) -> str:
    if ci_lo > 1.0:
        return "WIN"
    if ci_hi < 1.0:
        return "ACTIVE_WIP"
    return "TIE"


def _time_cg_trials(fn, cap_stream: torch.cuda.Stream, warmup: int, reps: int, trials: int) -> List[float]:
    torch.cuda.synchronize()
    with torch.cuda.stream(cap_stream):
        for _ in range(5):
            fn()
        cap_stream.synchronize()
        g = torch.cuda.CUDAGraph()
        with torch.cuda.graph(g, stream=cap_stream):
            fn()
        cap_stream.synchronize()
        for _ in range(warmup):
            g.replay()
        cap_stream.synchronize()
        e0 = torch.cuda.Event(enable_timing=True)
        e1 = torch.cuda.Event(enable_timing=True)
        out: List[float] = []
        for _ in range(trials):
            e0.record(cap_stream)
            for _ in range(reps):
                g.replay()
            e1.record(cap_stream)
            cap_stream.synchronize()
            out.append(e0.elapsed_time(e1) * 1000.0 / float(reps))
    return out


HSTU_CELLS = [
    ("hstu_bf16_b64_h4_l128_d64_causal_fwd",          False, 64, 4, 128,  64, False, "none"),
    ("hstu_bf16_b64_h4_l256_d64_causal_fwd",          False, 64, 4, 256,  64, False, "none"),
    ("hstu_bf16_b32_h4_l512_d64_causal_jagged_fwd",   False, 32, 4, 512,  64, True,  "shared"),
    ("hstu_bf16_b16_h4_l1024_d64_causal_fwd",         False, 16, 4, 1024, 64, False, "none"),
    ("hstu_bf16_b64_h4_l128_d64_causal_train",        True,  64, 4, 128,  64, False, "none"),
    ("hstu_bf16_b32_h4_l256_d64_causal_jagged_train", True,  32, 4, 256,  64, True,  "shared"),
    ("hstu_bf16_b32_h4_l512_d64_causal_train",        True,  32, 4, 512,  64, False, "none"),
    ("hstu_bf16_b16_h4_l512_d128_causal_train",       True,  16, 4, 512, 128, False, "none"),
]

FLN_CELLS = [
    ("fln_ln_silu_bf16_65536x128_fwd",    False, "ln",  65536, 128),
    ("fln_ln_silu_bf16_65536x128_train",  True,  "ln",  65536, 128),
    ("fln_ln_silu_bf16_32768x256_train",  True,  "ln",  32768, 256),
    ("fln_ln_silu_bf16_16384x512_train",  True,  "ln",  16384, 512),
    ("fln_ln_silu_bf16_8192x1024_train",  True,  "ln",   8192, 1024),
    ("fln_ln_silu_bf16_4096x2048_train",  True,  "ln",   4096, 2048),
    ("fln_rms_silu_bf16_16384x512_train", True,  "rms", 16384, 512),
]

ADAMW_CELLS = [
    ("adamw_bf16_clip_bf16sh_4m",       "bf16", True,  False, True,   4194304),
    ("adamw_bf16_clip_bf16sh_16m",      "bf16", True,  False, True,  16777216),
    ("adamw_bf16_clip_bf16sh_40m",      "bf16", True,  False, True,  41943040),
    ("adamw_bf16_clip_bf16_fp8_16m",    "bf16", True,  True,  True,  16777216),
    ("adamw_bf16_clip_bf16_fp8_40m",    "bf16", True,  True,  True,  41943040),
    ("adamw_bf16_noclip_bf16sh_16m",    "bf16", True,  False, False, 16777216),
    ("adamw_f32_clip_bf16sh_16m",       "f32",  True,  False, True,  16777216),
    ("adamw_bf16_clip_bf16_fp8_64m",    "bf16", True,  True,  True,  67108864),
]

EMB_CELLS = [
    ("dlrm_t26_b512_d64_bf16_fwd",    "bf16", "sum",  False, 512,  26, 4096, 8, 64),
    ("dlrm_t26_b4096_d64_bf16_fwd",   "bf16", "sum",  False, 4096, 26, 4096, 8, 64),
    ("dlrm_t26_b4096_d64_bf16_train", "bf16", "sum",  True,  4096, 26, 4096, 8, 64),
    ("dlrm_t64_b1024_d64_bf16_fwd",   "bf16", "mean", False, 1024, 64, 2048, 8, 64),
    ("dlrm_t64_b1024_d64_bf16_train", "bf16", "mean", True,  1024, 64, 2048, 8, 64),
    ("dlrm_t26_b2048_d128_f32_fwd",   "f32",  "mean", False, 2048, 26, 4096, 8, 128),
    ("dlrm_t26_b2048_d128_f32_train", "f32",  "mean", True,  2048, 26, 4096, 8, 128),
]


def _hstu_ref(q, k, v, seq_lens, rab, has_sl: bool, rm: str, scale: float, alpha: float):
    B, H, L, D = q.shape
    qf, kf, vf = q.float(), k.float(), v.float()
    s = torch.matmul(qf, kf.transpose(-1, -2)) * scale
    if rm == "shared":
        s = s + rab.view(1, 1, L, L)
    idx = torch.arange(L, device=q.device)
    causal_m = idx.view(1, 1, L, 1) >= idx.view(1, 1, 1, L)
    if has_sl:
        sl = seq_lens.view(B, 1, 1, 1)
        valid_q = idx.view(1, 1, L, 1) < sl
        valid_k = idx.view(1, 1, 1, L) < sl
        mask = causal_m & valid_q & valid_k
    else:
        mask = causal_m
    p = F.silu(s) * alpha
    p = p.masked_fill(~mask, 0.0)
    out = torch.matmul(p, vf).to(q.dtype)
    if has_sl:
        out = out.masked_fill(~(idx.view(1, 1, L, 1) < seq_lens.view(B, 1, 1, 1)), 0.0)
    return out


def _fln_ref(x, resid, bias, gamma, beta, norm: str):
    # Matches cuda_recsys_fused_ln.aln: h = x + resid + bias remains FP32 through native PyTorch normalization.
    hf = x.float() + resid.float() + bias.float().view(1, -1)
    d = hf.shape[-1]
    if norm == "ln":
        y = F.layer_norm(hf, (d,), gamma.float(), beta.float(), 1e-5)
    else:
        y = F.rms_norm(hf, (d,), gamma.float(), 1e-5)
    return F.silu(y).to(torch.bfloat16)


def run_recsys_pt_and_gen(data_dir: pathlib.Path, warmup: int, reps: int, trials: int) -> Dict[str, Any]:
    if hasattr(torch.autograd.graph, "set_override_stale_capture_stream"):
        torch.autograd.graph.set_override_stale_capture_stream(True)
    cap_stream = torch.cuda.Stream()
    pt_results: Dict[str, Any] = {}

    # 1. HSTU (8 cells)
    for idx_c, (cell, train, B, H, L, D, has_sl, rm) in enumerate(HSTU_CELLS):
        g = torch.Generator(device="cpu").manual_seed(1000 + idx_c)
        cdir = data_dir / cell
        q = (torch.randn((B, H, L, D), generator=g) * 0.25).to(torch.bfloat16).cuda()
        k = (torch.randn((B, H, L, D), generator=g) * 0.25).to(torch.bfloat16).cuda()
        v = (torch.randn((B, H, L, D), generator=g) * 0.25).to(torch.bfloat16).cuda()
        if has_sl:
            sl = torch.tensor([min(L, L // 4 + ((i + 1) * 73) % (3 * L // 4 + 1)) for i in range(B)], dtype=torch.int32, device="cuda")
        else:
            sl = torch.full((B,), L, dtype=torch.int32, device="cuda")
        rab = (torch.randn((L * L if rm == "shared" else 1,), generator=g) * 0.05).to(torch.float32).cuda()
        _save_tensor(cdir / "q.bin", q); _save_tensor(cdir / "k.bin", k); _save_tensor(cdir / "v.bin", v)
        _save_tensor(cdir / "seq_lens.bin", sl); _save_tensor(cdir / "rab.bin", rab)
        # Also save packed [T,H,D] ([B,L,H,D]) layout for Hopper sm_90a WGMMA dense rab=none forward verification
        if (not train) and (not has_sl) and rm == "none" and D == 64:
            _save_tensor(cdir / "q_thd.bin", q.permute(0, 2, 1, 3).contiguous())
            _save_tensor(cdir / "k_thd.bin", k.permute(0, 2, 1, 3).contiguous())
            _save_tensor(cdir / "v_thd.bin", v.permute(0, 2, 1, 3).contiguous())
        scale = 1.0 / math.sqrt(D); alpha = 1.0 / float(L)
        if train:
            dout = (torch.randn((B, H, L, D), generator=g) * 0.1).to(torch.bfloat16).cuda()
            _save_tensor(cdir / "dout.bin", dout)
            q.requires_grad_(True); k.requires_grad_(True); v.requires_grad_(True)
            def step():
                o = _hstu_ref(q, k, v, sl, rab, has_sl, rm, scale, alpha)
                dq, dk, dv = torch.autograd.grad(o, (q, k, v), dout)
                return o, dq, dk, dv
            ref_o, ref_dq, ref_dk, ref_dv = step()
            _save_tensor(cdir / "ref_out.bin", ref_o)
            _save_tensor(cdir / "ref_dq.bin", ref_dq)
            _save_tensor(cdir / "ref_dk.bin", ref_dk)
            _save_tensor(cdir / "ref_dv.bin", ref_dv)
            ts = _time_cg_trials(step, cap_stream, warmup, reps, trials)
        else:
            def step():
                return _hstu_ref(q, k, v, sl, rab, has_sl, rm, scale, alpha)
            _save_tensor(cdir / "ref_out.bin", step())
            ts = _time_cg_trials(step, cap_stream, warmup, reps, trials)
        pt_results[cell] = {"pt_us": float(np.median(ts)), "pt_p95_us": float(np.percentile(ts, 95)), "pt_trials_us": ts}

    # 2. FusedLN (7 cells)
    for idx_c, (cell, train, norm, M, D) in enumerate(FLN_CELLS):
        g = torch.Generator(device="cpu").manual_seed(2000 + idx_c)
        cdir = data_dir / cell
        x = (torch.randn((M, D), generator=g) * 0.3).to(torch.bfloat16).cuda()
        resid = (torch.randn((M, D), generator=g) * 0.3).to(torch.bfloat16).cuda()
        bias = (torch.randn((D,), generator=g) * 0.05).to(torch.bfloat16).cuda()
        gamma = (torch.ones((D,)) + torch.randn((D,), generator=g) * 0.05).to(torch.bfloat16).cuda()
        beta = (torch.randn((D,), generator=g) * 0.05).to(torch.bfloat16).cuda() if norm == "ln" else None
        _save_tensor(cdir / "x.bin", x); _save_tensor(cdir / "resid.bin", resid)
        _save_tensor(cdir / "bias.bin", bias); _save_tensor(cdir / "gamma.bin", gamma)
        if beta is not None:
            _save_tensor(cdir / "beta.bin", beta)
        if train:
            dout = (torch.randn((M, D), generator=g) * 0.1).to(torch.bfloat16).cuda()
            dh_skip = (torch.randn((M, D), generator=g) * 0.05).to(torch.bfloat16).cuda()
            _save_tensor(cdir / "dout.bin", dout); _save_tensor(cdir / "dh_skip.bin", dh_skip)
            x.requires_grad_(True); gamma.requires_grad_(True)
            if beta is not None:
                beta.requires_grad_(True)
            def step():
                h = (x.float() + resid.float() + bias.float().view(1, -1)).requires_grad_(True)
                if norm == "ln":
                    y = F.silu(F.layer_norm(h, (D,), gamma.float(), beta.float(), 1e-5)).to(torch.bfloat16)
                    dh, dg, db = torch.autograd.grad(y, (h, gamma, beta), dout)
                    dx = (dh + dh_skip.float()).to(torch.bfloat16)
                    return y, dx, dg, db
                else:
                    y = F.silu(F.rms_norm(h, (D,), gamma.float(), 1e-5)).to(torch.bfloat16)
                    dh, dg = torch.autograd.grad(y, (h, gamma), dout)
                    dx = (dh + dh_skip.float()).to(torch.bfloat16)
                    return y, dx, dg
            outs = step()
            _save_tensor(cdir / "ref_out.bin", outs[0])
            _save_tensor(cdir / "ref_dx.bin", outs[1])
            _save_tensor(cdir / "ref_dgamma.bin", outs[2])
            if norm == "ln":
                _save_tensor(cdir / "ref_dbeta.bin", outs[3])
            ts = _time_cg_trials(step, cap_stream, warmup, reps, trials)
        else:
            def step():
                return _fln_ref(x, resid, bias, gamma, beta, norm)
            _save_tensor(cdir / "ref_out.bin", step())
            ts = _time_cg_trials(step, cap_stream, warmup, reps, trials)
        pt_results[cell] = {"pt_us": float(np.median(ts)), "pt_p95_us": float(np.percentile(ts, 95)), "pt_trials_us": ts}

    # 3. AdamW Fused (8 cells; matched step-1 reset & exact float64 reference!)
    for idx_c, (cell, gdt_s, has_bf16, has_fp8, has_clip, N) in enumerate(ADAMW_CELLS):
        g = torch.Generator(device="cpu").manual_seed(3000 + idx_c)
        cdir = data_dir / cell
        gdt = torch.bfloat16 if gdt_s == "bf16" else torch.float32
        p0 = (torch.randn((N,), generator=g) * 0.5).to(torch.float32).cuda()
        gr = (torch.randn((N,), generator=g) * 0.02).to(gdt).cuda()
        m0 = torch.zeros((N,), dtype=torch.float32, device="cuda")
        v0 = torch.full((N,), 1e-4, dtype=torch.float32, device="cuda")
        _save_tensor(cdir / "p.bin", p0); _save_tensor(cdir / "g.bin", gr)
        _save_tensor(cdir / "m.bin", m0); _save_tensor(cdir / "v.bin", v0)

        # Exact FP64 step-1 reference matching faw-ctrl-vec(lr=1e-3, b1=0.9, b2=0.999, eps=1e-8, wd=0.01, clip=1.0)
        gf64 = gr.to(torch.float64)
        if has_clip:
            gn = float(torch.linalg.vector_norm(gf64).item())
            sc = min(1.0, 1.0 / (gn + 1e-12)) if gn > 1.0 else 1.0
            gf64 = gf64 * sc
        m1 = 0.9 * m0.to(torch.float64) + 0.1 * gf64
        v1 = 0.999 * v0.to(torch.float64) + 0.001 * gf64 * gf64
        p1 = p0.to(torch.float64) * (1.0 - 1e-3 * 0.01) - 1e-3 * (m1 / 0.1) / (torch.sqrt(v1 / 0.001) + 1e-8)
        _save_tensor(cdir / "ref_p.bin", p1.to(torch.float32))
        _save_tensor(cdir / "ref_m.bin", m1.to(torch.float32))
        _save_tensor(cdir / "ref_v.bin", v1.to(torch.float32))
        if has_bf16:
            _save_tensor(cdir / "ref_w_bf16.bin", p1.to(torch.float32).to(torch.bfloat16))
        if has_fp8:
            # Delayed FP8 cast on step 1 uses ctrl.fp8_inv_scale = 1.0 (while computing amax for step 2)
            fp8_ref = torch.clamp(p1.to(torch.float32), -448.0, 448.0).to(torch.float8_e4m3fn)
            _save_tensor(cdir / "ref_w_fp8.bin", fp8_ref.view(torch.uint8))

        # PyTorch fused capturable AdamW comparator: matched initial state (p0, m0, v0, step=0) and
        # matched delayed-scaling FP8 semantics (apply fixed inv_scale from previous step + record next amax).
        p = p0.clone().requires_grad_(True)
        g_f32 = torch.empty((N,), device="cuda", dtype=torch.float32)
        w_bf16 = torch.empty((N,), device="cuda", dtype=torch.bfloat16) if has_bf16 else None
        w_fp8 = torch.empty((N,), device="cuda", dtype=torch.uint8) if has_fp8 else None
        inv_scale_buf = torch.ones((1,), device="cuda", dtype=torch.float32)
        amax_buf = torch.empty((1,), device="cuda", dtype=torch.float32)
        opt = torch.optim.AdamW([p], lr=1e-3, betas=(0.9, 0.999), eps=1e-8, weight_decay=0.01, fused=True, capturable=True)
        # Initialize state tensors once, then reset p/m/v/step to exact (p0, m0, v0, 0) matching Alien
        p.grad = gr.float()
        opt.step()
        with torch.no_grad():
            p.copy_(p0)
            opt.state[p]["exp_avg"].copy_(m0)
            opt.state[p]["exp_avg_sq"].copy_(v0)
            opt.state[p]["step"].zero_()
        def step():
            g_f32.copy_(gr)
            p.grad = g_f32
            if has_clip:
                gn_t = torch.linalg.vector_norm(g_f32)
                s_t = torch.clamp(1.0 / (gn_t + 1e-12), max=1.0)
                g_f32.mul_(s_t)
            opt.step()
            if has_bf16:
                w_bf16.copy_(p)
            if has_fp8:
                # Delayed-scaling FP8 matching Alien: quantize with prior inv_scale and track next-step amax
                w_fp8.copy_(torch.clamp(p * inv_scale_buf, -448.0, 448.0).to(torch.float8_e4m3fn).view(torch.uint8))
                amax_buf[0] = p.abs().amax()
        c_reps = 5 if N >= 60_000_000 else reps
        ts = _time_cg_trials(step, cap_stream, warmup, c_reps, trials)
        pt_results[cell] = {"pt_us": float(np.median(ts)), "pt_p95_us": float(np.percentile(ts, 95)), "pt_trials_us": ts}

    # 4. SparseEmb (7 cells; UNWEAKENED single-call packed F.embedding_bag comparator!)
    for idx_c, (cell, dt_s, mode, is_train, B, ntab, rpt, K, D) in enumerate(EMB_CELLS):
        g = torch.Generator(device="cpu").manual_seed(4000 + idx_c)
        cdir = data_dir / cell
        dt = torch.bfloat16 if dt_s == "bf16" else torch.float32
        nb = B * ntab
        nr = ntab * rpt
        nnz = nb * K
        w = (torch.randn((nr, D), generator=g) * 0.1).to(dt).cuda()
        offs32 = torch.arange(0, (nb + 1) * K, K, dtype=torch.int32, device="cuda")
        # Table-partitioned global indices matching Alien's packed table layout
        bag_ids = torch.arange(nb, dtype=torch.int64).repeat_interleave(K)
        t_ids = bag_ids % ntab
        local_r = torch.randint(0, rpt, (nnz,), generator=g, dtype=torch.int64)
        idxs32 = (t_ids * rpt + local_r).to(torch.int32).cuda()
        offs64_pt = offs32[:-1].to(torch.int64)
        idxs64_pt = idxs32.to(torch.int64)
        _save_tensor(cdir / "w.bin", w)
        _save_tensor(cdir / "idxs.bin", idxs32)
        _save_tensor(cdir / "offs.bin", offs32)
        if is_train:
            dout = (torch.randn((nb, D), generator=g) * 0.05).to(dt).cuda()
            _save_tensor(cdir / "dout.bin", dout)
            w.requires_grad_(True)
            def step():
                y = F.embedding_bag(idxs64_pt, w, offs64_pt, mode=mode)
                (dw,) = torch.autograd.grad(y, (w,), dout)
                return y, dw
            ref_y, ref_dw = step()
            _save_tensor(cdir / "ref_out.bin", ref_y)
            _save_tensor(cdir / "ref_dw.bin", ref_dw.to(torch.float32))
            ts = _time_cg_trials(step, cap_stream, warmup, reps, trials)
        else:
            def step():
                return F.embedding_bag(idxs64_pt, w, offs64_pt, mode=mode)
            _save_tensor(cdir / "ref_out.bin", step())
            ts = _time_cg_trials(step, cap_stream, warmup, reps, trials)
        pt_results[cell] = {"pt_us": float(np.median(ts)), "pt_p95_us": float(np.percentile(ts, 95)), "pt_trials_us": ts}

    return pt_results


def verify_recsys_parity(data_dir: pathlib.Path) -> Dict[str, Dict[str, float]]:
    parity: Dict[str, Dict[str, float]] = {}

    for cell, train, B, H, L, D, has_sl, rm in HSTU_CELLS:
        cdir = data_dir / cell
        shp = (B, H, L, D)
        ro = _load_tensor(cdir / "ref_out.bin", shp, torch.bfloat16)
        ao = _load_tensor(cdir / "alien_out.bin", shp, torch.bfloat16)
        rl, ma = _rel_l2_max(ao, ro)
        if rl > 0.03:
            raise AssertionError(f"PARITY FAIL HSTU {cell} out: rel_l2={rl:.5f} max_abs={ma:.5f}")
        max_rl = rl; max_ma = ma
        if train:
            for k in ("dq", "dk", "dv"):
                r = _load_tensor(cdir / f"ref_{k}.bin", shp, torch.bfloat16)
                a = _load_tensor(cdir / f"alien_{k}.bin", shp, torch.bfloat16)
                rlk, mak = _rel_l2_max(a, r)
                if rlk > 0.06:
                    raise AssertionError(f"PARITY FAIL HSTU {cell} {k}: rel_l2={rlk:.5f} max_abs={mak:.5f}")
                max_rl = max(max_rl, rlk); max_ma = max(max_ma, mak)
        entry = {"rel_l2": max_rl, "max_abs": max_ma}
        # On Hopper, verify packed [T,H,D] sm_90a WGMMA output against the exact same reference!
        wgmma_p = cdir / "alien_wgmma_thd.bin"
        if (not train) and (not has_sl) and rm == "none" and D == 64:
            cc_major = torch.cuda.get_device_properties(0).major
            if cc_major >= 9 and not wgmma_p.exists():
                raise AssertionError(f"PARITY FAIL HSTU {cell}: missing Hopper alien_wgmma_thd.bin")
            if wgmma_p.exists():
                aw = _load_tensor(wgmma_p, (B, L, H, D), torch.float32).permute(0, 2, 1, 3).contiguous()
                rlw, maw = _rel_l2_max(aw, ro)
                if rlw > 0.03:
                    raise AssertionError(f"PARITY FAIL HSTU {cell} sm90a_wgmma: rel_l2={rlw:.5f} max_abs={maw:.5f}")
                entry["wgmma_rel_l2"] = rlw
                entry["wgmma_max_abs"] = maw
        parity[cell] = entry

    for cell, train, norm, M, D in FLN_CELLS:
        cdir = data_dir / cell
        ro = _load_tensor(cdir / "ref_out.bin", (M, D), torch.bfloat16)
        ao = _load_tensor(cdir / "alien_out.bin", (M, D), torch.bfloat16)
        rl, ma = _rel_l2_max(ao, ro)
        if rl > 0.02:
            raise AssertionError(f"PARITY FAIL FLN {cell} out: rel_l2={rl:.5f} max_abs={ma:.5f}")
        max_rl = rl; max_ma = ma
        if train:
            for k, shp in [("dx", (M, D)), ("dgamma", (D,))] + ([("dbeta", (D,))] if norm == "ln" else []):
                r = _load_tensor(cdir / f"ref_{k}.bin", shp, torch.bfloat16)
                a = _load_tensor(cdir / f"alien_{k}.bin", shp, torch.bfloat16)
                rlk, mak = _rel_l2_max(a, r)
                if rlk > 0.04:
                    raise AssertionError(f"PARITY FAIL FLN {cell} {k}: rel_l2={rlk:.5f} max_abs={mak:.5f}")
                max_rl = max(max_rl, rlk); max_ma = max(max_ma, mak)
        parity[cell] = {"rel_l2": max_rl, "max_abs": max_ma}

    for cell, gdt_s, has_bf16, has_fp8, has_clip, N in ADAMW_CELLS:
        cdir = data_dir / cell
        max_rl = 0.0; max_ma = 0.0
        p0_ref = _load_tensor(cdir / "p.bin", (N,), torch.float32)
        for k, dt, tol in [("p", torch.float32, 1e-3), ("m", torch.float32, 1e-3), ("v", torch.float32, 2e-3)]:
            r = _load_tensor(cdir / f"ref_{k}.bin", (N,), dt)
            a = _load_tensor(cdir / f"alien_{k}.bin", (N,), dt)
            rlk, mak = _rel_l2_max(a, r)
            if not math.isfinite(rlk) or rlk > tol:
                raise AssertionError(f"PARITY FAIL ADAMW {cell} {k}: rel_l2={rlk:.6f} max_abs={mak:.6f}")
            max_rl = max(max_rl, rlk); max_ma = max(max_ma, mak)
        # Step-1 parameter UPDATE-DELTA check (prevents tiny lr*step from hiding a no-op write)
        ap1 = _load_tensor(cdir / "alien_p.bin", (N,), torch.float32)
        rp1 = _load_tensor(cdir / "ref_p.bin", (N,), torch.float32)
        rl_dp1, _ = _rel_l2_max(ap1 - p0_ref, rp1 - p0_ref)
        if not math.isfinite(rl_dp1) or rl_dp1 > 1e-2:
            raise AssertionError(f"PARITY FAIL ADAMW {cell} step1 delta_p: rel_l2={rl_dp1:.6f}")
        if has_bf16:
            r = _load_tensor(cdir / "ref_w_bf16.bin", (N,), torch.bfloat16)
            a = _load_tensor(cdir / "alien_w_bf16.bin", (N,), torch.bfloat16)
            rlk, mak = _rel_l2_max(a, r)
            if not math.isfinite(rlk) or rlk > 0.01:
                raise AssertionError(f"PARITY FAIL ADAMW {cell} w_bf16: rel_l2={rlk:.6f}")
            max_rl = max(max_rl, rlk); max_ma = max(max_ma, mak)
        if has_fp8:
            r = _load_tensor(cdir / "ref_w_fp8.bin", (N,), torch.uint8).view(torch.float8_e4m3fn).to(torch.float32)
            a = _load_tensor(cdir / "alien_w_fp8.bin", (N,), torch.uint8).view(torch.float8_e4m3fn).to(torch.float32)
            rlk, mak = _rel_l2_max(a, r)
            if not math.isfinite(rlk) or rlk > 0.08:
                raise AssertionError(f"PARITY FAIL ADAMW {cell} w_fp8: rel_l2={rlk:.6f}")
            max_rl = max(max_rl, rlk); max_ma = max(max_ma, mak)
        # Verify multi-step PLAN_CG_PATCH CUDA-Graph replay state propagation:
        # scratch-captured plan -> 1 eager step + 2 async graph replays = exact step 3 (1 step per call),
        # checking ALL 3 finite state_cg fields (raw step == 3.0, float32(beta1)^3, float32(beta2)^3),
        # update delta (p_cg - p0), negative control vs step 2, m_cg/v_cg full state + negative control,
        # and FP32-exact amax + negative control vs step 2 + next_inv_scale!
        st_cg = _load_tensor(cdir / "alien_state_cg.bin", (3,), torch.float64)
        if not bool(torch.isfinite(st_cg).all().item()):
            raise AssertionError(f"PARITY FAIL ADAMW {cell} non-finite state_cg={st_cg.tolist()}")
        raw_step = float(st_cg[0].item())
        if raw_step != 3.0:
            raise AssertionError(f"PARITY FAIL ADAMW {cell} cg_steps={raw_step!r} (expected exact 3.0)")
        k_steps = 3
        b1_ctrl = float(np.float32(0.9))
        b2_ctrl = float(np.float32(0.999))
        exp_b1k = b1_ctrl ** k_steps
        exp_b2k = b2_ctrl ** k_steps
        if abs(float(st_cg[1].item()) - exp_b1k) > 1e-12 or abs(float(st_cg[2].item()) - exp_b2k) > 1e-12:
            raise AssertionError(f"PARITY FAIL ADAMW {cell} state_cg beta powers mismatch: got={st_cg.tolist()} exp=[{k_steps}, {exp_b1k}, {exp_b2k}]")
        p_sim = p0_ref.to(torch.float64)
        g_dt = torch.bfloat16 if gdt_s == "bf16" else torch.float32
        g_sim = _load_tensor(cdir / "g.bin", (N,), g_dt).to(torch.float64)
        m_sim = _load_tensor(cdir / "m.bin", (N,), torch.float32).to(torch.float64)
        v_sim = _load_tensor(cdir / "v.bin", (N,), torch.float32).to(torch.float64)
        if has_clip:
            gn = float(torch.linalg.vector_norm(g_sim).item())
            if gn > 1.0:
                g_sim = g_sim * min(1.0, 1.0 / (gn + 1e-12))
        b1p = 1.0; b2p = 1.0
        p_prev = p_sim; m_prev = m_sim
        for st_i in range(k_steps):
            if st_i == k_steps - 1:
                p_prev = p_sim.clone(); m_prev = m_sim.clone()
            b1p *= 0.9; b2p *= 0.999
            m_sim = 0.9 * m_sim + 0.1 * g_sim
            v_sim = 0.999 * v_sim + 0.001 * g_sim * g_sim
            p_sim = p_sim * (1.0 - 1e-3 * 0.01) - 1e-3 * (m_sim / (1.0 - b1p)) / (torch.sqrt(v_sim / (1.0 - b2p)) + 1e-8)
        ap_cg = _load_tensor(cdir / "alien_p_cg.bin", (N,), torch.float32)
        am_cg = _load_tensor(cdir / "alien_m_cg.bin", (N,), torch.float32)
        av_cg = _load_tensor(cdir / "alien_v_cg.bin", (N,), torch.float32)
        rl_cg, ma_cg = _rel_l2_max(ap_cg, p_sim.to(torch.float32))
        rl_dp_cg, _ = _rel_l2_max(ap_cg - p0_ref, p_sim.to(torch.float32) - p0_ref)
        rl_prev_p, _ = _rel_l2_max(ap_cg, p_prev.to(torch.float32))
        rl_m_cg, _ = _rel_l2_max(am_cg, m_sim.to(torch.float32))
        rl_prev_m, _ = _rel_l2_max(am_cg, m_prev.to(torch.float32))
        rl_v_cg, _ = _rel_l2_max(av_cg, v_sim.to(torch.float32))
        if (not math.isfinite(rl_dp_cg) or rl_dp_cg > 1e-2 or rl_cg >= 0.25 * rl_prev_p
                or not math.isfinite(rl_m_cg) or rl_m_cg > 2e-3 or rl_m_cg >= 0.25 * rl_prev_m
                or not math.isfinite(rl_v_cg) or rl_v_cg > 2e-3):
            raise AssertionError(
                f"PARITY FAIL ADAMW {cell} cg (step {k_steps}): dp={rl_dp_cg:.6f} p={rl_cg:.6e} vs prev={rl_prev_p:.6e} "
                f"m={rl_m_cg:.6e} vs prev={rl_prev_m:.6e} v={rl_v_cg:.6e}"
            )
        max_rl = max(max_rl, rl_cg, rl_m_cg, rl_v_cg); max_ma = max(max_ma, ma_cg)
        if has_fp8:
            amax_prev_f32 = float(p_prev.to(torch.float32).abs().amax().item())
            amax_ref_f32 = float(p_sim.to(torch.float32).abs().amax().item())
            nscale_ref = 448.0 / max(amax_ref_f32, 1e-12)
            amax_got = float(_load_tensor(cdir / "alien_amax_cg.bin", (1,), torch.float32)[0].item())
            nscale_got = float(_load_tensor(cdir / "alien_next_scale_cg.bin", (1,), torch.float32)[0].item())
            err_am = abs(amax_got - amax_ref_f32)
            err_am_prev = abs(amax_got - amax_prev_f32)
            if (not math.isfinite(amax_got)
                    or err_am / max(amax_ref_f32, 1e-12) > 1e-5
                    or err_am >= 0.25 * err_am_prev):
                raise AssertionError(
                    f"PARITY FAIL ADAMW {cell} amax_cg: got={amax_got} ref_f32={amax_ref_f32} "
                    f"prev_f32={amax_prev_f32} err={err_am:.3e} vs prev={err_am_prev:.3e}"
                )
            if not math.isfinite(nscale_got) or abs(nscale_got - nscale_ref) / max(nscale_ref, 1e-12) > 1e-5:
                raise AssertionError(f"PARITY FAIL ADAMW {cell} next_scale_cg: got={nscale_got} ref={nscale_ref}")
        parity[cell] = {"rel_l2": max_rl, "max_abs": max_ma}

    for cell, dt_s, mode, is_train, B, ntab, rpt, K, D in EMB_CELLS:
        cdir = data_dir / cell
        dt = torch.bfloat16 if dt_s == "bf16" else torch.float32
        nb = B * ntab; nr = ntab * rpt
        ro = _load_tensor(cdir / "ref_out.bin", (nb, D), dt)
        ao = _load_tensor(cdir / "alien_out.bin", (nb, D), dt)
        rl, ma = _rel_l2_max(ao, ro)
        if rl > (0.01 if dt == torch.bfloat16 else 1e-4):
            raise AssertionError(f"PARITY FAIL EMB {cell} out: rel_l2={rl:.6f}")
        max_rl = rl; max_ma = ma
        if is_train:
            rdw = _load_tensor(cdir / "ref_dw.bin", (nr, D), torch.float32)
            adw = _load_tensor(cdir / "alien_dw.bin", (nr, D), torch.float32)
            rlk, mak = _rel_l2_max(adw, rdw)
            if rlk > (0.01 if dt == torch.bfloat16 else 1e-4):
                raise AssertionError(f"PARITY FAIL EMB {cell} dw: rel_l2={rlk:.6f}")
            max_rl = max(max_rl, rlk); max_ma = max(max_ma, mak)
        parity[cell] = {"rel_l2": max_rl, "max_abs": max_ma}

    return parity


def build_combined_doc(
    pr1_pt: Dict[str, Any],
    pr1_aln: Dict[str, Any],
    recsys_pt: Dict[str, Any],
    recsys_aln: Dict[str, Any],
    recsys_parity: Dict[str, Dict[str, float]],
    pr1_parity: Dict[str, Dict[str, float]],
    manifest: Dict[str, Any],
    runner_sha: str,
) -> Dict[str, Any]:
    props = torch.cuda.get_device_properties(0)
    pt_ver, pt_note = _clean_pt_version()

    suites: Dict[str, List[Dict[str, Any]]] = {
        "pr1_ops": [],
        "recsys_hstu": [],
        "recsys_fused_ln": [],
        "recsys_adamw_fused": [],
        "recsys_sparse_emb": [],
    }

    # PR1 Ops rows: symmetric fail-closed validation on BOTH Alien and PyTorch before indexing or scoring!
    pt_pr1_ids = [c["id"] for c in pr1_pt["cells"]]
    aln_pr1_ids = [c["id"] for c in pr1_aln["cells"]]
    if (len(pt_pr1_ids) != 24 or len(set(pt_pr1_ids)) != 24 or set(pt_pr1_ids) != set(CANONICAL_PR1_IDS)
            or len(aln_pr1_ids) != 24 or len(set(aln_pr1_ids)) != 24 or set(aln_pr1_ids) != set(CANONICAL_PR1_IDS)):
        raise AssertionError(f"PR1 canonical cell set mismatch: aln={len(aln_pr1_ids)} pt={len(pt_pr1_ids)}")
    pt_pr1_map = {c["id"]: c for c in pr1_pt["cells"]}
    pr1_trials = int(pr1_aln["trials"])
    if pr1_trials < 1 or int(pr1_pt["trials"]) != pr1_trials:
        raise AssertionError(f"PR1 declared trial count mismatch: aln={pr1_trials} pt={pr1_pt['trials']}")
    for c in pr1_aln["cells"]:
        cid = c["id"]
        if cid not in pr1_parity:
            raise AssertionError(f"Missing live parity entry for PR1 cell: {cid}")
        pt_c = pt_pr1_map[cid]
        if c["dtype"] != pt_c["dtype"] or c["dtype"] not in ("bf16", "f16", "f32"):
            raise AssertionError(f"PR1 dtype mismatch for {cid}: aln={c['dtype']} pt={pt_c['dtype']}")
        aln_ts = [float(x) * 1000.0 for x in c["trials_ms"]]
        pt_ts = [float(x) * 1000.0 for x in pt_c["trials_ms"]]
        if (len(aln_ts) != pr1_trials or len(pt_ts) != pr1_trials
                or not all(math.isfinite(x) and x > 0.0 for x in aln_ts)
                or not all(math.isfinite(x) and x > 0.0 for x in pt_ts)):
            raise AssertionError(f"Invalid PR1 timing samples for {cid}: aln={aln_ts} pt={pt_ts}")
        sp, lo, hi = _bootstrap_ci(pt_ts, aln_ts)
        st = _classify(lo, hi)
        par = pr1_parity[cid]
        if not (math.isfinite(par["rel_l2"]) and math.isfinite(par["max_abs"])):
            raise AssertionError(f"Non-finite PR1 parity for {cid}: {par}")
        suites["pr1_ops"].append({
            "cell": cid,
            "op": c["op"],
            "dtype": c["dtype"],
            "kernel_backend": c["kernel_backend"],
            "trials": pr1_trials,
            "reps": int(pr1_aln["reps"]),
            "cg_k": int(pr1_aln["cg_k"]),
            "alien_us": round(float(np.median(aln_ts)), 3),
            "alien_p95_us": round(float(np.percentile(aln_ts, 95)), 3),
            "pt_us": round(float(np.median(pt_ts)), 3),
            "pt_p95_us": round(float(np.percentile(pt_ts, 95)), 3),
            "speedup": round(sp, 3),
            "ci95_lo": round(lo, 3),
            "ci95_hi": round(hi, 3),
            "status": st,
            "rel_l2": round(par["rel_l2"], 6),
            "max_abs": round(par["max_abs"], 6),
            "alien_trials_us": [round(x, 3) for x in aln_ts],
            "pt_trials_us": [round(x, 3) for x in pt_ts],
        })

    # RecSys rows: symmetric fail-closed validation on BOTH Alien and PyTorch before indexing or scoring!
    expected_suite_of: Dict[str, str] = {}
    for c in HSTU_CELLS:
        expected_suite_of[c[0]] = "recsys_hstu"
    for c in FLN_CELLS:
        expected_suite_of[c[0]] = "recsys_fused_ln"
    for c in ADAMW_CELLS:
        expected_suite_of[c[0]] = "recsys_adamw_fused"
    for c in EMB_CELLS:
        expected_suite_of[c[0]] = "recsys_sparse_emb"
    wgmma_cells = {c[0] for c in HSTU_CELLS if (not c[1]) and (not c[6]) and c[7] == "none" and c[5] == 64}
    got_recsys = [r["cell"] for r in recsys_aln["rows"]]
    pt_recsys_ids = list(recsys_pt.keys())
    if (len(got_recsys) != 30 or len(set(got_recsys)) != 30 or set(got_recsys) != set(expected_suite_of.keys())
            or len(pt_recsys_ids) != 30 or set(pt_recsys_ids) != set(expected_suite_of.keys())):
        raise AssertionError(f"RecSys canonical cell set mismatch: aln={len(got_recsys)} pt={len(pt_recsys_ids)} expected=30")
    for r in recsys_aln["rows"]:
        cid = r["cell"]
        sk = r["suite"]
        if expected_suite_of[cid] != sk:
            raise AssertionError(f"Misfiled RecSys row {cid}: got suite={sk} expected={expected_suite_of[cid]}")
        if cid not in recsys_parity:
            raise AssertionError(f"Missing live parity entry for RecSys cell: {cid}")
        pt_r = recsys_pt[cid]
        aln_ts = [float(x) for x in r["trials_us"]]
        pt_ts = [float(x) for x in pt_r["pt_trials_us"]]
        rec_trials = int(r["trials"])
        if (rec_trials < 1 or len(aln_ts) != rec_trials or len(pt_ts) != rec_trials
                or not all(math.isfinite(x) and x > 0.0 for x in aln_ts)
                or not all(math.isfinite(x) and x > 0.0 for x in pt_ts)):
            raise AssertionError(f"Invalid RecSys timing samples for {cid}: aln={aln_ts} pt={pt_ts}")
        sp, lo, hi = _bootstrap_ci(pt_ts, aln_ts)
        st = _classify(lo, hi)
        par = recsys_parity[cid]
        if not (math.isfinite(par["rel_l2"]) and math.isfinite(par["max_abs"])):
            raise AssertionError(f"Non-finite RecSys parity for {cid}: {par}")
        row_out: Dict[str, Any] = {
            "cell": cid,
            "arch": r["arch"],
            "kernel_backend": r["kernel_backend"],
            "trials": rec_trials,
            "reps": int(r["reps"]),
            "alien_us": round(float(np.median(aln_ts)), 3),
            "alien_p95_us": round(float(np.percentile(aln_ts, 95)), 3),
            "pt_us": round(float(np.median(pt_ts)), 3),
            "pt_p95_us": round(float(np.percentile(pt_ts, 95)), 3),
            "speedup": round(sp, 3),
            "ci95_lo": round(lo, 3),
            "ci95_hi": round(hi, 3),
            "status": st,
            "rel_l2": round(par["rel_l2"], 6),
            "max_abs": round(par["max_abs"], 6),
            "alien_trials_us": [round(x, 3) for x in aln_ts],
            "pt_trials_us": [round(x, 3) for x in pt_ts],
        }
        if props.major >= 9 and cid in wgmma_cells:
            wgmma_us = float(r["sm90a_wgmma_us"]) if "sm90a_wgmma_us" in r else float("nan")
            if not (math.isfinite(wgmma_us) and wgmma_us > 0.0 and "wgmma_rel_l2" in par and math.isfinite(par["wgmma_rel_l2"])):
                raise AssertionError(f"Invalid or missing Hopper sm90a_wgmma timing or parity for {cid}: us={wgmma_us!r}")
            row_out["sm90a_wgmma_us"] = round(wgmma_us, 3)
            row_out["sm90a_wgmma_rel_l2"] = round(float(par["wgmma_rel_l2"]), 6)
        elif "sm90a_wgmma_us" in r:
            wgmma_us = float(r["sm90a_wgmma_us"])
            if not math.isfinite(wgmma_us) or wgmma_us < 0.0:
                raise AssertionError(f"Non-finite or negative sm90a_wgmma_us for {cid}: {wgmma_us!r}")
            if wgmma_us > 0.0:
                if "wgmma_rel_l2" not in par or not math.isfinite(par["wgmma_rel_l2"]):
                    raise AssertionError(f"Missing wgmma_rel_l2 for {cid}")
                row_out["sm90a_wgmma_us"] = round(wgmma_us, 3)
                row_out["sm90a_wgmma_rel_l2"] = round(float(par["wgmma_rel_l2"]), 6)
        if "alien_gbps" in r:
            row_out["alien_gbps"] = round(float(r["alien_gbps"]), 2)
        suites[sk].append(row_out)

    all_rows = [row for rows in suites.values() for row in rows]
    wins = sum(1 for r in all_rows if r["status"] == "WIN")
    ties = sum(1 for r in all_rows if r["status"] == "TIE")
    wips = sum(1 for r in all_rows if r["status"] == "ACTIVE_WIP")

    return {
        "schema": "alien_ml_p1b_pure_aln_v1",
        "date_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "benchmark_status": "provisional_offline_host_pytorch",
        "gpu": props.name,
        "compute_capability": f"sm_{props.major}{props.minor}",
        "sm_count": int(props.multi_processor_count),
        "total_memory_gib": round(props.total_memory / (1024.0 ** 3), 2),
        "pci_bus_id": _pci_bus_id(0),
        "pytorch": pt_ver,
        "pytorch_build_note": pt_note,
        "cuda": str(torch.version.cuda),
        "provenance": {
            "implementation": "0 non-.aln LOC growth under ext/ml/; custom kernels in Pure-Alien (.aln -> PTX), non-eligible PR1 GEMM/Conv paths via lib/ml/cuda_cublaslt.aln (tagged per row in kernel_backend)",
            "source_count": manifest["source_count"], "closure_count": manifest["closure_count"],
            "source_manifest_sha256": manifest["source_manifest_sha256"],
            "closure_manifest_sha256": manifest["closure_manifest_sha256"],
            "runner_sha256": runner_sha,
            "files": manifest["files"],
            "closure_files": manifest["closure_files"],
        },
        "summary": {
            "total_cells": len(all_rows),
            "wins": wins,
            "ties": ties,
            "active_wip": wips,
            "win_rate": f"{wins}/{len(all_rows)} ({100.0 * wins / len(all_rows):.1f}%)",
        },
        "suites": suites,
    }


def _shim_env(rt_bin: str, shim_dir: pathlib.Path) -> Dict[str, str]:
    shim_dir.mkdir(parents=True, exist_ok=True)
    wanted = ("libcuda.so", "libcublasLt.so", "libcublas.so", "libnvidia-ptxjitcompiler.so")
    search_dirs: List[str] = []
    try:
        for line in pathlib.Path("/proc/self/maps").read_text().splitlines():
            tok = line.split()[-1]
            if tok.startswith("/") and any(w in tok for w in wanted):
                p = pathlib.Path(tok)
                if p.is_file():
                    dst = shim_dir / p.name
                    if not dst.exists():
                        os.symlink(str(p), str(dst))
                    d = str(p.parent)
                    if d not in search_dirs:
                        search_dirs.append(d)
    except Exception:
        pass
    for d in search_dirs + ["/usr/lib64", "/usr/local/nvidia/lib64", "/usr/lib64/nvidia"]:
        dp = pathlib.Path(d)
        if not dp.is_dir():
            continue
        for w in wanted:
            for p in dp.glob(w + "*"):
                dst = shim_dir / p.name
                if not dst.exists():
                    try:
                        os.symlink(str(p.resolve()), str(dst))
                    except OSError:
                        pass
    env = os.environ.copy()
    env["ALIEN_ML_RT_BIN"] = rt_bin
    env["ALIEN_ML_PLAN_CG_PATCH"] = "1"
    env["ALIEN_ML_LT_TUNE_MIN_HITS"] = "1"
    env["LD_LIBRARY_PATH"] = str(shim_dir)
    return env


CANONICAL_SOURCE_FILES = frozenset(CANONICAL_PURE_ALN_SRCS)

CANONICAL_CLOSURE_FILES = frozenset(CANONICAL_SOURCE_FILES | {
    "bench/ml/bench_a100_pr1_ops.aln",
    "bench/ml/bench_a100_pr1_ops.py",
    "bench/ml/bench_p1b_pure_aln_pt.py",
    "bench/ml/bench_p1b_recsys_pure_aln.aln",
    "bench/ml/test_p1b_pure_aln_cert.aln",
    "tests/ml/m42_pr1_cuda_ops_test.aln",
    "tests/ml/m45_wip_sweeper_pure_aln_test.aln",
})


def _verify_manifest(
    manifest: Dict[str, Any],
    runner_sha: str,
    pr1_py: Optional[pathlib.Path] = None,
    repo_root: Optional[pathlib.Path] = None,
) -> Optional[bytes]:
    """Validate manifest canonical sets, runner + PR1 comparator hashes, recomputed digests, and disk files when in-tree.
    When pr1_py is provided, reads its bytes once, verifies SHA-256, and returns those exact bytes to avoid TOCTOU/.pyc cache bypass."""
    if manifest.get("runner_sha256") != runner_sha:
        raise AssertionError(f"Manifest runner_sha256 mismatch: manifest={manifest.get('runner_sha256')} live={runner_sha}")
    files = manifest.get("files")
    cfiles = manifest.get("closure_files")
    if not isinstance(files, dict) or not isinstance(cfiles, dict):
        raise AssertionError("Manifest missing files / closure_files maps")
    if set(files.keys()) != CANONICAL_SOURCE_FILES:
        raise AssertionError(f"Manifest files set mismatch: got={len(files)} expected={len(CANONICAL_SOURCE_FILES)}")
    if set(cfiles.keys()) != CANONICAL_CLOSURE_FILES:
        raise AssertionError(f"Manifest closure_files set mismatch: got={len(cfiles)} expected={len(CANONICAL_CLOSURE_FILES)}")
    if manifest.get("source_count") != len(files) or manifest.get("closure_count") != len(cfiles):
        raise AssertionError("Manifest source_count / closure_count mismatch")
    if cfiles.get("bench/ml/bench_p1b_pure_aln_pt.py") != runner_sha:
        raise AssertionError("Manifest closure_files runner hash does not match live runner SHA-256")
    for k, v in files.items():
        if cfiles.get(k) != v:
            raise AssertionError(f"Manifest source file {k} missing or mismatched in closure_files")
    pr1_bytes: Optional[bytes] = None
    if pr1_py is not None:
        if not pr1_py.is_file():
            raise AssertionError(f"PR1 comparator missing: {pr1_py}")
        pr1_bytes = pr1_py.read_bytes()
        got_pr1 = hashlib.sha256(pr1_bytes).hexdigest()
        if got_pr1 != cfiles["bench/ml/bench_a100_pr1_ops.py"]:
            raise AssertionError(f"PR1 comparator SHA mismatch: live={got_pr1} manifest={cfiles['bench/ml/bench_a100_pr1_ops.py']}")
    hs = hashlib.sha256()
    for rel in sorted(files.keys()):
        hs.update(f"{rel}:{files[rel]}\n".encode())
    if hs.hexdigest() != manifest.get("source_manifest_sha256"):
        raise AssertionError(
            f"Manifest source_manifest_sha256 mismatch: expected={hs.hexdigest()} got={manifest.get('source_manifest_sha256')}"
        )
    hc = hashlib.sha256()
    for rel in sorted(cfiles.keys()):
        hc.update(f"{rel}:{cfiles[rel]}\n".encode())
    if hc.hexdigest() != manifest.get("closure_manifest_sha256"):
        raise AssertionError(
            f"Manifest closure_manifest_sha256 mismatch: expected={hc.hexdigest()} got={manifest.get('closure_manifest_sha256')}"
        )
    if repo_root is not None and (repo_root / "lib/ml/cuda_pr1_ops.aln").exists():
        for rel, exp in cfiles.items():
            p = repo_root / rel
            if not p.exists():
                raise AssertionError(f"Manifest closure file missing on disk: {p}")
            got = hashlib.sha256(p.read_bytes()).hexdigest()
            if got != exp:
                raise AssertionError(f"Live disk hash mismatch for {rel}: got={got} manifest={exp}")
    return pr1_bytes


def run_full_suite(bins_dir: pathlib.Path, py_dir: pathlib.Path, out_json: Optional[pathlib.Path] = None) -> Dict[str, Any]:
    import sys
    import tempfile
    import types

    if hasattr(torch.cuda, "set_override_stale_capture_stream"):
        torch.cuda.set_override_stale_capture_stream(True)
    rt_bin = str(bins_dir / "alien-ml-rt")
    manifest = json.loads((bins_dir / "pure_aln_manifest.json").read_text())
    runner_sha = hashlib.sha256(pathlib.Path(__file__).read_bytes()).hexdigest()
    pr1_p = py_dir / "bench_a100_pr1_ops.py"
    cand_root = pathlib.Path(__file__).resolve().parents[2] if len(pathlib.Path(__file__).resolve().parents) >= 3 else None
    pr1_bytes = _verify_manifest(manifest, runner_sha, pr1_py=pr1_p, repo_root=cand_root)
    assert pr1_bytes is not None
    pr1_mod = types.ModuleType("bench_a100_pr1_ops")
    pr1_mod.__file__ = str(pr1_p)
    exec(compile(pr1_bytes, str(pr1_p), "exec"), pr1_mod.__dict__)

    # Persistent side stream for CUDA-Graph capture across PyTorch 2.x releases
    cap_stream = torch.cuda.Stream()
    def _safe_time_cg(fn, warmup, reps, trials, cg_k):
        torch.backends.cudnn.benchmark = False
        torch.cuda.synchronize()
        with torch.cuda.stream(cap_stream):
            for _ in range(5):
                y_ref = fn()
            y_ref = y_ref.detach().clone()
            cap_stream.synchronize()
            g = torch.cuda.CUDAGraph()
            with torch.cuda.graph(g, stream=cap_stream):
                for _ in range(cg_k):
                    fn()
            cap_stream.synchronize()
            for _ in range(warmup):
                g.replay()
            cap_stream.synchronize()
            e0 = torch.cuda.Event(enable_timing=True)
            e1 = torch.cuda.Event(enable_timing=True)
            ms_list = []
            denom = float(reps * cg_k)
            for _ in range(trials):
                e0.record(cap_stream)
                for _ in range(reps):
                    g.replay()
                e1.record(cap_stream)
                cap_stream.synchronize()
                ms_list.append(e0.elapsed_time(e1) / denom)
        return pr1_mod.median_linear(ms_list), ms_list, y_ref
    pr1_mod.time_cuda_graph = _safe_time_cg

    with tempfile.TemporaryDirectory() as td_s:
        td = pathlib.Path(td_s)
        aenv = _shim_env(rt_bin, td / "shim_libs")

        # 1. PR1 Ops (24 cells, trials=10, reps=10, cg_k=10)
        pr1_data = td / "pr1_data"
        pr1_pt_p = td / "pr1_pt.json"
        pr1_aln_p = td / "pr1_aln.json"
        old_argv = sys.argv
        try:
            sys.argv = ["bench_a100_pr1_ops.py", "--mode", "pt", "--data", str(pr1_data),
                        "--out-json", str(pr1_pt_p), "--trials", "10", "--reps", "10", "--cg-k", "10"]
            pr1_mod.main()
        finally:
            sys.argv = old_argv

        r1 = subprocess.run(
            [str(bins_dir / "bench_pr1_ops"), "--rt", rt_bin, "--data", str(pr1_data),
             "--out", str(pr1_aln_p), "--warmup", "10", "--reps", "10", "--trials", "10", "--cg-k", "10"],
            env=aenv, capture_output=True, text=True,
        )
        if r1.returncode != 0:
            raise RuntimeError(f"bench_pr1_ops failed: {r1.stdout}\n{r1.stderr}")

        pr1_pt = json.loads(pr1_pt_p.read_text())
        pr1_aln = json.loads(pr1_aln_p.read_text())
        # Validate canonical PR1 sets symmetrically BEFORE opening any parity file or indexing
        pt_pr1_ids = [c["id"] for c in pr1_pt["cells"]]
        aln_pr1_ids = [c["id"] for c in pr1_aln["cells"]]
        if (len(pt_pr1_ids) != 24 or len(set(pt_pr1_ids)) != 24 or set(pt_pr1_ids) != set(CANONICAL_PR1_IDS)
                or len(aln_pr1_ids) != 24 or len(set(aln_pr1_ids)) != 24 or set(aln_pr1_ids) != set(CANONICAL_PR1_IDS)):
            raise AssertionError(f"PR1 canonical cell set mismatch before parity lookup: aln={len(aln_pr1_ids)} pt={len(pt_pr1_ids)}")
        pr1_parity: Dict[str, Dict[str, float]] = {}
        dt_map = {"bf16": torch.bfloat16, "f16": torch.float16, "f32": torch.float32}
        for c in pr1_aln["cells"]:
            cid = c["id"]
            if c["dtype"] not in dt_map:
                raise AssertionError(f"Unsupported PR1 dtype for {cid}: {c['dtype']}")
            dt = dt_map[c["dtype"]]
            ref = _load_tensor(pr1_data / cid / "ref.bin", (-1,), dt)
            got = _load_tensor(pr1_data / cid / "alien.bin", (-1,), dt)
            if ref.numel() == 0 or ref.numel() != got.numel():
                raise AssertionError(f"PR1 PARITY SHAPE MISMATCH {cid}: ref={ref.numel()} got={got.numel()}")
            rl, ma = _rel_l2_max(got, ref)
            tol = 0.025 if dt in (torch.bfloat16, torch.float16) else 0.005
            if not math.isfinite(rl) or rl > tol:
                raise AssertionError(f"PR1 PARITY FAIL {cid}: rel_l2={rl:.6f} > {tol}")
            pr1_parity[cid] = {"rel_l2": rl, "max_abs": ma}

        # 2. RecSys (30 cells across 4 suites, trials=10, reps=10 [5 for 64M AdamW])
        rec_data = td / "rec_data"
        rec_aln_p = td / "rec_aln.json"
        rec_pt = run_recsys_pt_and_gen(rec_data, warmup=15, reps=10, trials=10)
        r2 = subprocess.run(
            [str(bins_dir / "bench_p1b_recsys_pure_aln"), "--data", str(rec_data),
             "--out", str(rec_aln_p), "--warmup", "15", "--reps", "10", "--trials", "10"],
            env=aenv, capture_output=True, text=True,
        )
        if r2.returncode != 0:
            raise RuntimeError(f"bench_recsys_pure_aln failed: {r2.stdout}\n{r2.stderr}")
        rec_aln = json.loads(rec_aln_p.read_text())
        rec_parity = verify_recsys_parity(rec_data)

    doc = build_combined_doc(pr1_pt, pr1_aln, rec_pt, rec_aln, rec_parity, pr1_parity, manifest, runner_sha)
    if out_json is not None:
        out_json.write_text(json.dumps(doc, indent=2, allow_nan=False) + "\n")
    print(f"\n=== PURE-ALIEN P1-B SUMMARY ({doc['gpu']}, {doc['compute_capability']}): {doc['summary']['win_rate']} WIN, {doc['summary']['ties']} TIE, {doc['summary']['active_wip']} ACTIVE_WIP ===")
    for sk, rows in doc["suites"].items():
        w = sum(1 for r in rows if r["status"] == "WIN")
        t_c = sum(1 for r in rows if r["status"] == "TIE")
        wip = sum(1 for r in rows if r["status"] == "ACTIVE_WIP")
        print(f"  {sk:20s}: {w}/{len(rows)} WIN, {t_c} TIE, {wip} WIP")
        for r in rows:
            ex = f" wgmma={r['sm90a_wgmma_us']:.2f}us(l2={r.get('sm90a_wgmma_rel_l2',0.0):.5f})" if "sm90a_wgmma_us" in r else ""
            print(f"    {r['cell']:42s} aln={r['alien_us']:8.2f} pt={r['pt_us']:8.2f} sp={r['speedup']:6.3f}x [{r['ci95_lo']:.3f},{r['ci95_hi']:.3f}] {r['status']:10s} l2={r['rel_l2']:.5f}{ex}")
    print("===VERBATIM_PURE_ALN_JSON_START===")
    print(json.dumps(doc, allow_nan=False))
    print("===VERBATIM_PURE_ALN_JSON_END===")
    return doc


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mode", choices=["gen_recsys", "verify_recsys", "run_full"], required=True)
    ap.add_argument("--data", default="")
    ap.add_argument("--out-pt", default="")
    ap.add_argument("--bins-dir", default="")
    ap.add_argument("--py-dir", default="")
    ap.add_argument("--out", default="")
    ap.add_argument("--warmup", type=int, default=15)
    ap.add_argument("--reps", type=int, default=10)
    ap.add_argument("--trials", type=int, default=10)
    args = ap.parse_args()
    if args.mode == "run_full":
        if not args.bins_dir:
            raise SystemExit("--bins-dir is required for --mode run_full")
        py_dir = pathlib.Path(args.py_dir) if args.py_dir else pathlib.Path(__file__).resolve().parent
        out_p = pathlib.Path(args.out) if args.out else None
        run_full_suite(pathlib.Path(args.bins_dir), py_dir, out_p)
    elif args.mode == "gen_recsys":
        dd = pathlib.Path(args.data)
        res = run_recsys_pt_and_gen(dd, args.warmup, args.reps, args.trials)
        pathlib.Path(args.out_pt).write_text(json.dumps(res, indent=2, allow_nan=False) + "\n")
        print(f"GEN_RECSYS_OK ({len(res)} cells)")
    else:
        dd = pathlib.Path(args.data)
        par = verify_recsys_parity(dd)
        print(f"PARITY_RECSYS_OK ({len(par)}/30 cells)")
        for k, v in par.items():
            print(f"  [PARITY] {k:42s} rel_l2={v['rel_l2']:.6f} max_abs={v['max_abs']:.6f}")


if __name__ == "__main__":
    main()
