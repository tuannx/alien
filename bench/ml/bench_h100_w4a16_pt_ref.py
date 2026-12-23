#!/usr/bin/env python3
"""Wave A PyTorch CUDA Graph reference rival, shared fixture generator, and independent op oracles.

Benchmark-rival exemption only: Alien's own kernels and driver are 100% Pure-Alien
(bench/ml/cuda_h100_w4a16_ptx.aln + bench/ml/bench_h100_w4a16_pure_aln.aln).
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import math
import os
import subprocess
import time
from pathlib import Path

import numpy as np
import torch
import torch.nn.functional as F

torch.backends.cuda.matmul.allow_tf32 = False
torch.backends.cudnn.allow_tf32 = False


def _require(cond: bool, msg: str) -> None:
    """Unconditional fail-closed guard (never stripped under python3 -O)."""
    if not cond:
        raise RuntimeError(msg)


def sha256_bytes(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()


def _hash_one_file(path: Path) -> tuple[int, str]:
    h = hashlib.sha256()
    n = 0
    with path.open("rb") as f:
        while True:
            chunk = f.read(1 << 20)
            if not chunk:
                break
            n += len(chunk)
            h.update(chunk)
    return n, h.hexdigest()


def hash_input_fixture(
    fdir: Path, wdir: Path, cdir: Path, nl: int, is_dec: bool, manifest_out: str = ""
) -> str:
    """Hashes cos, sin, x0, all nl layer weights/scales/norms, and decode KV caches in canonical order."""
    pairs = [
        ("cos.bin", fdir / "cos.bin"),
        ("sin.bin", fdir / "sin.bin"),
        ("x0.bin", cdir / "x0.bin"),
    ]
    for l in range(nl):
        lp = f"{l:02d}"
        wp = wdir / f"l{lp}"
        for suf in ("an", "mn", "qkv_w", "qkv_s", "wo_w", "wo_s", "gu_w", "gu_s", "dn_w", "dn_s"):
            pairs.append((f"l{lp}_{suf}.bin", Path(f"{wp}_{suf}.bin")))
        if is_dec:
            pairs.append((f"kc_l{lp}.bin", cdir / f"kc_l{lp}.bin"))
            pairs.append((f"vc_l{lp}.bin", cdir / f"vc_l{lp}.bin"))
    with ThreadPoolExecutor(max_workers=16) as pool:
        digests = list(pool.map(_hash_one_file, [p for _, p in pairs]))
    lines = [f"{nm} {sz} {hx}" for (nm, _), (sz, hx) in zip(pairs, digests)]
    mtxt = "\n".join(lines) + "\n"
    if manifest_out:
        mp = Path(manifest_out)
        mp.parent.mkdir(parents=True, exist_ok=True)
        mp.write_text(mtxt, encoding="utf-8")
    return sha256_bytes(mtxt.encode("utf-8"))


def gpu_uuid_sha256() -> str:
    uuid = "GPU-" + str(torch.cuda.get_device_properties(0).uuid)
    return sha256_bytes(uuid.encode("utf-8"))


def save_tensor_raw(t: torch.Tensor, path: Path) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    tc = t.detach().cpu().contiguous()
    if tc.dtype == torch.bfloat16:
        raw = tc.view(torch.uint16).numpy().tobytes()
    elif tc.dtype == torch.float32:
        raw = tc.numpy().astype("<f4", copy=False).tobytes()
    elif tc.dtype == torch.int32:
        raw = tc.numpy().astype("<i4", copy=False).tobytes()
    elif tc.dtype == torch.uint32:
        raw = tc.numpy().astype("<u4", copy=False).tobytes()
    else:
        raise ValueError(f"Unsupported dtype {tc.dtype}")
    path.write_bytes(raw)


def load_bf16_raw(path: Path, shape: tuple, device="cuda") -> torch.Tensor:
    arr = np.frombuffer(path.read_bytes(), dtype="<u2").copy()
    return torch.from_numpy(arr).view(torch.bfloat16).reshape(shape).to(device)


def load_f32_raw(path: Path, shape: tuple, device="cuda") -> torch.Tensor:
    arr = np.frombuffer(path.read_bytes(), dtype="<f4").copy()
    return torch.from_numpy(arr).reshape(shape).to(device)


def load_u32_raw(path: Path, shape: tuple, device="cuda") -> torch.Tensor:
    arr = np.frombuffer(path.read_bytes(), dtype="<i4").copy()
    return torch.from_numpy(arr).reshape(shape).to(device)


def pack_w4_canonical(w_bf16: torch.Tensor, group_size: int = 128):
    """Canonical signed INT4 q in [-8, +7], q_u = q + 8 packed 8 nibbles LE per u32, BF16 scales."""
    N, K = w_bf16.shape
    _require(K % group_size == 0, f"K={K} not divisible by group_size={group_size}")
    wf = w_bf16.float().reshape(N, K // group_size, group_size)
    sc = (wf.abs().amax(dim=-1).clamp(min=1e-6) / 7.0).to(torch.bfloat16)
    q = torch.round(wf / sc.float().unsqueeze(-1)).clamp(-8, 7).to(torch.int32)
    qu = (q + 8).reshape(N, K // 8, 8)
    packed = torch.zeros((N, K // 8), dtype=torch.int32, device=w_bf16.device)
    for bit_i in range(8):
        packed |= (qu[:, :, bit_i] & 0xF) << (bit_i * 4)
    return packed, sc.contiguous()


def dequant_w4_canonical_bf16(wq_i32: torch.Tensor, sc_bf16: torch.Tensor, group_size: int = 128) -> torch.Tensor:
    """Independent reference dequantization: bf16((q_u - 8) * sc)."""
    N, K8 = wq_i32.shape
    K = K8 * 8
    shifts = torch.arange(0, 32, 4, device=wq_i32.device, dtype=torch.int32)
    qu = ((wq_i32.unsqueeze(-1) >> shifts) & 0xF).reshape(N, K // group_size, group_size)
    qf = (qu - 8).to(torch.bfloat16)
    return (qf * sc_bf16.unsqueeze(-1)).reshape(N, K).contiguous()


def canonical_to_pt_int4pack(wq_i32: torch.Tensor, sc_bf16: torch.Tensor, group_size: int = 128):
    """Converts canonical (W_q, scales) to PyTorch _weight_int4pack_mm layout (verified per-layout numerically)."""
    N, K8 = wq_i32.shape
    K = K8 * 8
    shifts = torch.arange(0, 32, 4, device=wq_i32.device, dtype=torch.int32)
    qu = ((wq_i32.unsqueeze(-1) >> shifts) & 0xF).reshape(N, K)
    q_u8 = (((qu[:, 0::2] & 0xF) << 4) | (qu[:, 1::2] & 0xF)).to(torch.uint8).contiguous()
    w_int4 = torch._convert_weight_to_int4pack(q_u8, 8)
    sc_t = sc_bf16.transpose(0, 1).contiguous()  # [K/128, N]
    zeros = torch.zeros_like(sc_t)
    sz = torch.stack([sc_t, zeros], dim=-1).contiguous()  # [K/128, N, 2]
    return w_int4, sz


def parity_metrics(a: torch.Tensor, b: torch.Tensor) -> dict:
    af = a.detach().double().reshape(-1)
    bf = b.detach().double().reshape(-1)
    _require(bool(torch.isfinite(af).all()), "Alien output has non-finite values")
    _require(bool(torch.isfinite(bf).all()), "Reference output has non-finite values")
    diff = af - bf
    num = torch.dot(af, bf).item()
    den = (af.norm().item() * bf.norm().item())
    cos = 1.0 if den == 0.0 and diff.abs().max().item() == 0.0 else (num / max(den, 1e-30))
    rel_l2 = diff.norm().item() / max(bf.norm().item(), 1e-30)
    max_abs = diff.abs().max().item()
    return {"cos": cos, "rel_l2": rel_l2, "max_abs": max_abs}


def make_rope_tables(max_pos: int, dh: int, theta: float = 500000.0):
    half = dh // 2
    inv_freq = 1.0 / (theta ** (torch.arange(0, half, dtype=torch.float64) / half))
    pos = torch.arange(0, max_pos, dtype=torch.float64)
    ang = torch.outer(pos, inv_freq)
    return torch.cos(ang).float().contiguous(), torch.sin(ang).float().contiguous()


def ref_rope_half_split(x: torch.Tensor, cos: torch.Tensor, sin: torch.Tensor) -> torch.Tensor:
    """Reference half-split RoPE matching k_qkv_rope_{decode,prefill}_bf16."""
    hd = x.shape[-1] // 2
    x0 = x[..., :hd].float()
    x1 = x[..., hd:].float()
    r0 = x0 * cos - x1 * sin
    r1 = x0 * sin + x1 * cos
    return torch.cat([r0, r1], dim=-1).to(torch.bfloat16)


def ref_rmsnorm_f64(x: torch.Tensor, w: torch.Tensor, eps: float) -> torch.Tensor:
    xf = x.double()
    wf = w.double()
    mean_sq = (xf * xf).mean(dim=-1, keepdim=True) + float(eps)
    out = torch.where(mean_sq == 0.0, torch.zeros_like(xf), (xf / torch.sqrt(mean_sq)) * wf)
    return out.float().to(torch.bfloat16)


def ref_w4_linear(x: torch.Tensor, wq: torch.Tensor, sc: torch.Tensor, res=None) -> torch.Tensor:
    """True float64 reference W4 linear oracle (dequant BF16 -> double matmul -> BF16)."""
    w_bf = dequant_w4_canonical_bf16(wq, sc)
    proj = (x.double() @ w_bf.double().T).to(torch.bfloat16)
    if res is not None:
        return (proj.double() + res.double()).to(torch.bfloat16)
    return proj


def ref_causal_sdpa_f64(q: torch.Tensor, k: torch.Tensor, v: torch.Tensor, scale: float) -> torch.Tensor:
    """Exact independent float64 GQA causal attention oracle: q[S,Hq,Dh], k/v[S,Hkv,Dh]."""
    S, Hq, Dh = q.shape
    Hkv = k.shape[1]
    rep = Hq // Hkv
    qf = q.permute(1, 0, 2).double()  # [Hq, S, Dh]
    kf = k.permute(1, 0, 2).repeat_interleave(rep, dim=0).double()
    vf = v.permute(1, 0, 2).repeat_interleave(rep, dim=0).double()
    scores = torch.bmm(qf, kf.transpose(1, 2)) * scale
    mask = torch.triu(torch.ones((S, S), dtype=torch.bool, device=q.device), diagonal=1)
    scores = scores.masked_fill(mask.unsqueeze(0), float("-inf"))
    probs = torch.softmax(scores, dim=-1)
    out = torch.bmm(probs, vf).permute(1, 0, 2).contiguous()
    return out.float().to(torch.bfloat16)


def ref_decode_sdpa_f64(q: torch.Tensor, kc: torch.Tensor, vc: torch.Tensor, scale: float) -> torch.Tensor:
    """Exact independent float64 GQA decode attention oracle: q[B,Hq,Dh], kc/vc[B,Hkv,S,Dh]."""
    B, Hq, Dh = q.shape
    Hkv = kc.shape[1]
    rep = Hq // Hkv
    kf = kc.repeat_interleave(rep, dim=1).double()  # [B, Hq, S, Dh]
    vf = vc.repeat_interleave(rep, dim=1).double()
    qf = q.double().unsqueeze(2)  # [B, Hq, 1, Dh]
    scores = torch.matmul(qf, kf.transpose(-1, -2)) * scale  # [B, Hq, 1, S]
    probs = torch.softmax(scores, dim=-1)
    out = torch.matmul(probs, vf).squeeze(2).contiguous()
    return out.float().to(torch.bfloat16)


# ---------------------------------------------------------------------------
# Standalone Op-Check Fixture Generation & Independent Oracle Verification
# ---------------------------------------------------------------------------

def gen_op_check_fixtures(fdir: Path) -> None:
    torch.manual_seed(42)
    fdir.mkdir(parents=True, exist_ok=True)
    dev = "cuda"

    def save_w4(tag, M, N, K, has_res=False, extreme=False, cancel=False):
        if extreme:
            # X = 2^126, q = 4 (q_u = 12), scale = 2^-126 -> product = 4.0 per elem, 0 overflow!
            x = torch.full((M, K), float(2.0 ** 126), dtype=torch.bfloat16, device=dev)
            wq = torch.full((N, K // 8), 0xCCCCCCCC, dtype=torch.uint32, device=dev).view(torch.int32)
            sc = torch.full((N, K // 128), float(2.0 ** -126), dtype=torch.bfloat16, device=dev)
            res = None
        elif cancel:
            # Test exact projection-first BF16 rounding: acc = 1 + 2^-8 -> bf16(1.0), res = -1.0 -> 0.0
            x = torch.zeros((M, K), dtype=torch.bfloat16, device=dev)
            x[:, 0] = 1.0
            x[:, 1] = float(2.0 ** -8)
            wq = torch.full((N, K // 8), 0x88888888, dtype=torch.uint32, device=dev)  # all q=0
            wq[:, 0] = (0x88888800 | (9 << 4) | 9)  # q[0]=+1, q[1]=+1
            wq = wq.view(torch.int32)
            sc = torch.ones((N, K // 128), dtype=torch.bfloat16, device=dev)
            res = torch.full((M, N), -1.0, dtype=torch.bfloat16, device=dev)
        else:
            x = (torch.randn((M, K), device=dev) * 0.5).to(torch.bfloat16)
            w = (torch.randn((N, K), device=dev) * (0.5 / math.sqrt(K))).to(torch.bfloat16)
            wq, sc = pack_w4_canonical(w)
            res = (torch.randn((M, N), device=dev) * 0.5).to(torch.bfloat16) if has_res else None
        save_tensor_raw(x, fdir / f"{tag}_x.bin")
        save_tensor_raw(wq, fdir / f"{tag}_wq.bin")
        save_tensor_raw(sc, fdir / f"{tag}_sc.bin")
        if res is not None:
            save_tensor_raw(res, fdir / f"{tag}_res.bin")

    save_w4("w4_m1_k384", 1, 64, 384)
    save_w4("w4_m1_odd_n19", 1, 19, 256)
    save_w4("w4_m1_res_cancel", 1, 32, 128, has_res=True, cancel=True)
    save_w4("w4_m1_extreme", 1, 16, 128, extreme=True)
    save_w4("w4_m1_swiglu", 1, 146, 256)  # 2 * FFN=73
    save_w4("w4_bm4_odd", 3, 19, 256)
    save_w4("w4_m4_k384_res", 4, 73, 384, has_res=True)
    save_w4("w4_bm4_swiglu", 3, 146, 256)  # 2 * FFN=73
    save_w4("w4_bm8_odd", 7, 33, 256)
    save_w4("w4_bm8_res", 8, 73, 384, has_res=True)
    save_w4("w4_bm8_sk4", 8, 64, 4096)
    save_w4("w4_bm8_sk8_res", 6, 33, 8192, has_res=True)
    save_w4("w4_bm1_k128", 9, 33, 128)
    save_w4("w4_bm1_k384_res", 9, 33, 384, has_res=True)
    save_w4("w4_bm2_nores", 19, 33, 256)
    save_w4("w4_bm2_odd", 24, 33, 256, has_res=True)
    save_w4("w4_bm64_odd_n33", 35, 33, 256)
    save_w4("w4_bm64_odd_n33_res", 35, 33, 256, has_res=True)
    save_w4("w4_bm64_m128", 128, 128, 512, has_res=True)
    save_w4("w4_wg128_nores", 130, 144, 256)
    save_w4("w4_wg128_res", 128, 128, 512, has_res=True)
    save_w4("w4_wg128_sk4_nores", 128, 144, 512)
    save_w4("w4_wg128_sk4_res", 128, 128, 512, has_res=True)

    # Standalone W4 dequant (full, nslice, kslice) & disjoint projection-first residual epilogues
    for tag, N, K in [("deq_full", 73, 256), ("deq_nslice", 96, 256), ("deq_kslice", 73, 512)]:
        w = (torch.randn((N, K), device=dev) * 0.5).to(torch.bfloat16)
        wq, sc = pack_w4_canonical(w)
        save_tensor_raw(wq, fdir / f"{tag}_wq.bin")
        save_tensor_raw(sc, fdir / f"{tag}_sc.bin")
    for tag, N in [("ep_add_vec", 1024), ("ep_add_odd", 37)]:
        p = (torch.randn((N,), device=dev) * 0.5).to(torch.bfloat16)
        r = (torch.randn((N,), device=dev) * 0.5).to(torch.bfloat16)
        p[0], r[0] = 1.0, -1.0
        save_tensor_raw(p, fdir / f"{tag}_p.bin")
        save_tensor_raw(r, fdir / f"{tag}_r.bin")
    for tag, N in [("ep_sum4_vec", 1024), ("ep_sum4_odd", 37)]:
        p0 = (torch.randn((N,), device=dev) * 0.5).to(torch.bfloat16)
        p1 = (torch.randn((N,), device=dev) * 0.5).to(torch.bfloat16)
        p2 = (torch.randn((N,), device=dev) * 0.5).to(torch.bfloat16)
        p3 = (torch.randn((N,), device=dev) * 0.5).to(torch.bfloat16)
        r = (torch.randn((N,), device=dev) * 0.5).to(torch.bfloat16)
        p0[0], p1[0], p2[0], p3[0], r[0] = 1.0, float(2.0 ** -8), 0.0, 0.0, -1.0
        save_tensor_raw(p0, fdir / f"{tag}_p0.bin")
        save_tensor_raw(p1, fdir / f"{tag}_p1.bin")
        save_tensor_raw(p2, fdir / f"{tag}_p2.bin")
        save_tensor_raw(p3, fdir / f"{tag}_p3.bin")
        save_tensor_raw(r, fdir / f"{tag}_r.bin")

    # RMSNorm edge cases (including 512T D=4096 hoisted-W path with zero-row & 2^64 row)
    save_tensor_raw((torch.randn((4, 3072), device=dev) * 0.7).to(torch.bfloat16), fdir / "rms_d3072_x.bin")
    save_tensor_raw((torch.randn((3072,), device=dev) * 0.3 + 1.0).to(torch.bfloat16), fdir / "rms_d3072_w.bin")
    r512 = (torch.randn((5, 4096), device=dev) * 0.7).to(torch.bfloat16)
    r512[3, :] = 0.0
    r512[4, :] = float(2.0 ** 64)
    save_tensor_raw(r512, fdir / "rms_d4096_512_x.bin")
    save_tensor_raw((torch.randn((4096,), device=dev) * 0.3 + 1.0).to(torch.bfloat16), fdir / "rms_d4096_512_w.bin")

    rx = torch.zeros((6, 128), dtype=torch.bfloat16, device=dev)
    rx[0, :] = float(2.0 ** 64)       # large row (overflows FP32 sq, exact in FP64)
    rx[1, :] = float(2.0 ** -80)      # tiny row (underflows FP32 sq, exact in FP64)
    rx[2, :] = float(2.0 ** -128)     # subnormal BF16 row with eps=0 -> 1.0 in FP64!
    rx[3, :] = 0.0                    # exact zero row with eps=0 -> 0.0 (no NaN)
    rx[4, :] = torch.randn((128,), device=dev).to(torch.bfloat16)
    rx[5, :] = float(2.0 ** -64)
    rw = torch.ones((128,), dtype=torch.bfloat16, device=dev)
    save_tensor_raw(rx, fdir / "rms_extreme_x.bin")
    save_tensor_raw(rw, fdir / "rms_extreme_w.bin")

    rt_x = torch.full((2, 128), 1e-25, dtype=torch.bfloat16, device=dev)
    rt_x[1, :] = torch.randn((128,), device=dev).to(torch.bfloat16) * 1e-3
    save_tensor_raw(rt_x, fdir / "rms_tiny_eps_x.bin")
    save_tensor_raw(torch.ones((128,), dtype=torch.bfloat16, device=dev), fdir / "rms_tiny_eps_w.bin")

    # RoPE & SwiGLU
    c64, s64 = make_rope_tables(128, 64)
    c128, s128 = make_rope_tables(128, 128)
    save_tensor_raw(c64, fdir / "cos64.bin")
    save_tensor_raw(s64, fdir / "sin64.bin")
    save_tensor_raw(c128, fdir / "cos128.bin")
    save_tensor_raw(s128, fdir / "sin128.bin")
    save_tensor_raw(torch.randn((4, 48 * 64), device=dev).to(torch.bfloat16), fdir / "rope_dec64_qkv.bin")
    save_tensor_raw(torch.randn((4, 48 * 128), device=dev).to(torch.bfloat16), fdir / "rope_dec128_qkv.bin")
    save_tensor_raw(torch.randn((33, 48 * 128), device=dev).to(torch.bfloat16), fdir / "rope_pre128_qkv.bin")
    save_tensor_raw(torch.randn((8, 256), device=dev).to(torch.bfloat16), fdir / "swiglu_al_gu.bin")
    save_tensor_raw(torch.randn((5, 70), device=dev).to(torch.bfloat16), fdir / "swiglu_odd_gu.bin")
    save_tensor_raw(torch.randn((33, 8, 128), device=dev).to(torch.bfloat16), fdir / "rope_inp_x.bin")
    save_tensor_raw((torch.randn((4, 6144), device=dev) * 0.5).to(torch.bfloat16), fdir / "fdec_rope_qkv.bin")
    save_tensor_raw((torch.randn((4, 8, 64, 128), device=dev) * 0.5).to(torch.bfloat16), fdir / "fdec_rope_kc.bin")
    save_tensor_raw((torch.randn((4, 8, 64, 128), device=dev) * 0.5).to(torch.bfloat16), fdir / "fdec_rope_vc.bin")
    for tag, N in [("swp_vec", 1024), ("swp_odd", 37)]:
        save_tensor_raw((torch.randn((N,), device=dev) * 0.5).to(torch.bfloat16), fdir / f"{tag}_g.bin")
        save_tensor_raw((torch.randn((N,), device=dev) * 0.5).to(torch.bfloat16), fdir / f"{tag}_u.bin")

    # FlashDecode
    for tag, B, Hq, Hkv, S, Dh in [("fdec_s1", 2, 8, 2, 1, 128), ("fdec_s3", 2, 8, 2, 3, 64), ("fdec_s64_d128", 4, 32, 8, 64, 128)]:
        save_tensor_raw((torch.randn((B, Hq, Dh), device=dev) * 0.5).to(torch.bfloat16), fdir / f"{tag}_q.bin")
        save_tensor_raw((torch.randn((B, Hkv, S, Dh), device=dev) * 0.5).to(torch.bfloat16), fdir / f"{tag}_kc.bin")
        save_tensor_raw((torch.randn((B, Hkv, S, Dh), device=dev) * 0.5).to(torch.bfloat16), fdir / f"{tag}_vc.bin")

    # Causal FlashAttention-2 (including 2-tile max-raising oracle where tile 2 strictly raises row max!)
    for tag, S, Hq, Hkv, Dh, raise_t2 in [
        ("fpre_s33_d128", 33, 8, 2, 128, False),
        ("fpre_s64_maxraise", 64, 8, 2, 128, True),
        ("fpre_s64_d64", 64, 8, 2, 64, True),
        ("fpre_s512_br64", 512, 8, 2, 128, False),
    ]:
        q = (torch.randn((S, Hq, Dh), device=dev) * 0.5).to(torch.bfloat16)
        k = (torch.randn((S, Hkv, Dh), device=dev) * 0.5).to(torch.bfloat16)
        v = (torch.randn((S, Hkv, Dh), device=dev) * 0.5).to(torch.bfloat16)
        if raise_t2:
            # Make tile 2 (k in 32..63) align strongly with q so m_tile2 >> m_tile1!
            q[32:, :, :] = 1.0
            k[:32, :, :] = -0.2
            k[32:, :, :] = 1.5
        save_tensor_raw(q, fdir / f"{tag}_q.bin")
        save_tensor_raw(k, fdir / f"{tag}_k.bin")
        save_tensor_raw(v, fdir / f"{tag}_v.bin")
    print(f"OP_FIXTURES_GENERATED: {fdir}")


def verify_op_check_outputs(fdir: Path, odir: Path) -> None:
    dev = "cuda"
    results = {}

    def chk(name, got, ref, min_cos=0.9999, max_rel=0.007, bitwise_exact=False):
        m = parity_metrics(got, ref)
        results[name] = m
        ok = m["cos"] >= min_cos and m["rel_l2"] <= max_rel
        if bitwise_exact:
            bit_ok = bool(got.view(torch.uint16).equal(ref.view(torch.uint16)))
            ok = ok and bit_ok
            _require(bit_ok, f"Bitwise BF16 uint16 equality FAILED for {name}")
        print(f"  [{'PASS' if ok else 'FAIL'}] {name:24s} cos={m['cos']:.6f} rel_l2={m['rel_l2']:.6f} max_abs={m['max_abs']:.6e}")
        _require(ok, f"Op oracle FAILED for {name}: {m}")

    w4_cases = [
        ("w4_m1_k384", 1, 64, 384, False),
        ("w4_m1_odd_n19", 1, 19, 256, False),
        ("w4_m1_res_cancel", 1, 32, 128, True),
        ("w4_m1_extreme", 1, 16, 128, False),
        ("w4_bm4_odd", 3, 19, 256, False),
        ("w4_m4_k384_res", 4, 73, 384, True),
        ("w4_bm8_odd", 7, 33, 256, False),
        ("w4_bm8_res", 8, 73, 384, True),
        ("w4_bm8_sk4", 8, 64, 4096, False),
        ("w4_bm8_sk8_res", 6, 33, 8192, True),
        ("w4_bm1_k128", 9, 33, 128, False),
        ("w4_bm1_k384_res", 9, 33, 384, True),
        ("w4_bm2_nores", 19, 33, 256, False),
        ("w4_bm2_odd", 24, 33, 256, True),
        ("w4_bm64_odd_n33", 35, 33, 256, False),
        ("w4_bm64_odd_n33_res", 35, 33, 256, True),
        ("w4_bm64_m128", 128, 128, 512, True),
    ]
    if torch.cuda.get_device_capability(0)[0] >= 9:
        w4_cases.extend([
            ("w4_wg128_nores", 130, 144, 256, False),
            ("w4_wg128_res", 128, 128, 512, True),
            ("w4_wg128_sk4_nores", 128, 144, 512, False),
            ("w4_wg128_sk4_res", 128, 128, 512, True),
        ])
    for tag, M, N, K, hr in w4_cases:
        x = load_bf16_raw(fdir / f"{tag}_x.bin", (M, K), dev)
        wq = load_u32_raw(fdir / f"{tag}_wq.bin", (N, K // 8), dev)
        sc = load_bf16_raw(fdir / f"{tag}_sc.bin", (N, K // 128), dev)
        res = load_bf16_raw(fdir / f"{tag}_res.bin", (M, N), dev) if hr else None
        got = load_bf16_raw(odir / f"{tag}_y.bin", (M, N), dev)
        ref = ref_w4_linear(x, wq, sc, res)
        if tag == "w4_m1_res_cancel":
            _require(bool((got.float() == 0.0).all()), f"Residual BF16 rounding cancellation mismatch: {got}")
        if tag.startswith("w4_m1_"):
            chk(tag, got, ref, min_cos=0.9999, max_rel=0.007)
        else:
            chk(tag, got, ref, min_cos=0.99999, max_rel=0.001)

    # Fused W4 SwiGLU (M=1 16-term bf16x2/K32 -> fp32 & M=3 fp32-accum bm4-w8-sw)
    for tag, M, FFN, K in [("w4_m1_swiglu", 1, 73, 256), ("w4_bm4_swiglu", 3, 73, 256)]:
        x = load_bf16_raw(fdir / f"{tag}_x.bin", (M, K), dev)
        wq = load_u32_raw(fdir / f"{tag}_wq.bin", (2 * FFN, K // 8), dev)
        sc = load_bf16_raw(fdir / f"{tag}_sc.bin", (2 * FFN, K // 128), dev)
        gu = ref_w4_linear(x, wq, sc)
        ref = (F.silu(gu[:, :FFN].float()) * gu[:, FFN:].float()).to(torch.bfloat16)
        if tag == "w4_m1_swiglu":
            chk(tag, load_bf16_raw(odir / f"{tag}_o.bin", (M, FFN), dev), ref, min_cos=0.9999, max_rel=0.007)
        else:
            chk(tag, load_bf16_raw(odir / f"{tag}_o.bin", (M, FFN), dev), ref, min_cos=0.99999, max_rel=0.001)

    # Standalone W4 dequant (bit-exact uint16 BF16 checks) & disjoint projection-first residual epilogues
    dq_w1 = dequant_w4_canonical_bf16(load_u32_raw(fdir / "deq_full_wq.bin", (73, 32), dev),
                                      load_bf16_raw(fdir / "deq_full_sc.bin", (73, 2), dev))
    chk("deq_full", load_bf16_raw(odir / "deq_full_w.bin", (73, 256), dev), dq_w1, 0.9999999999, 0.0, bitwise_exact=True)
    dq_w2 = dequant_w4_canonical_bf16(load_u32_raw(fdir / "deq_nslice_wq.bin", (96, 32), dev),
                                      load_bf16_raw(fdir / "deq_nslice_sc.bin", (96, 2), dev))[17:52, :]
    chk("deq_nslice", load_bf16_raw(odir / "deq_nslice_w.bin", (35, 256), dev), dq_w2, 0.9999999999, 0.0, bitwise_exact=True)
    dq_w3 = dequant_w4_canonical_bf16(load_u32_raw(fdir / "deq_kslice_wq.bin", (73, 64), dev),
                                      load_bf16_raw(fdir / "deq_kslice_sc.bin", (73, 4), dev))[:, 128:384]
    chk("deq_kslice", load_bf16_raw(odir / "deq_kslice_w.bin", (73, 256), dev), dq_w3, 0.9999999999, 0.0, bitwise_exact=True)
    for tag, N in [("ep_add_vec", 1024), ("ep_add_odd", 37)]:
        p = load_bf16_raw(fdir / f"{tag}_p.bin", (N,), dev)
        r = load_bf16_raw(fdir / f"{tag}_r.bin", (N,), dev)
        got = load_bf16_raw(odir / f"{tag}_o.bin", (N,), dev)
        ref = (p.float() + r.float()).to(torch.bfloat16)
        _require(float(got[0].float().item()) == 0.0, f"{tag} cancellation check failed: {got[0]}")
        chk(tag, got, ref, 0.9999999999, 0.0, bitwise_exact=True)
    for tag, N in [("ep_sum4_vec", 1024), ("ep_sum4_odd", 37)]:
        p0 = load_bf16_raw(fdir / f"{tag}_p0.bin", (N,), dev)
        p1 = load_bf16_raw(fdir / f"{tag}_p1.bin", (N,), dev)
        p2 = load_bf16_raw(fdir / f"{tag}_p2.bin", (N,), dev)
        p3 = load_bf16_raw(fdir / f"{tag}_p3.bin", (N,), dev)
        r = load_bf16_raw(fdir / f"{tag}_r.bin", (N,), dev)
        got = load_bf16_raw(odir / f"{tag}_o.bin", (N,), dev)
        proj_bf = (p0.float() + p1.float() + p2.float() + p3.float()).to(torch.bfloat16)
        ref = (proj_bf.float() + r.float()).to(torch.bfloat16)
        _require(float(got[0].float().item()) == 0.0, f"{tag} projection-first cancellation check failed: {got[0]}")
        chk(tag, got, ref, 0.9999999999, 0.0, bitwise_exact=True)

    # RMSNorm (256T general + 512T D=4096)
    for tag, M, D, eps in [
        ("rms_d3072", 4, 3072, 1e-5),
        ("rms_d4096_512", 5, 4096, 1e-5),
        ("rms_extreme", 6, 128, 0.0),
        ("rms_tiny_eps", 2, 128, 1e-5),
    ]:
        x = load_bf16_raw(fdir / f"{tag}_x.bin", (M, D), dev)
        w = load_bf16_raw(fdir / f"{tag}_w.bin", (D,), dev)
        got = load_bf16_raw(odir / f"{tag}_y.bin", (M, D), dev)
        ref = ref_rmsnorm_f64(x, w, eps)
        if tag == "rms_extreme":
            _require(bool((got[2].float() == 1.0).all()), f"Subnormal 2^-128 RMSNorm failed: {got[2][:4]}")
            _require(bool((got[3].float() == 0.0).all()), f"Zero-row RMSNorm failed: {got[3][:4]}")
        if tag == "rms_d4096_512":
            _require(bool((got[3].float() == 0.0).all()), f"512T zero-row RMSNorm failed: {got[3][:4]}")
        chk(tag, got, ref)

    # RoPE
    c64, s64 = load_f32_raw(fdir / "cos64.bin", (128, 32), dev), load_f32_raw(fdir / "sin64.bin", (128, 32), dev)
    c128, s128 = load_f32_raw(fdir / "cos128.bin", (128, 64), dev), load_f32_raw(fdir / "sin128.bin", (128, 64), dev)
    qkv64 = load_bf16_raw(fdir / "rope_dec64_qkv.bin", (4, 48, 64), dev)
    chk("rope_dec64_p37", load_bf16_raw(odir / "rope_dec64_q.bin", (4, 32, 64), dev),
        ref_rope_half_split(qkv64[:, :32, :], c64[37], s64[37]))
    qkv128 = load_bf16_raw(fdir / "rope_dec128_qkv.bin", (4, 48, 128), dev)
    chk("rope_dec128_p63", load_bf16_raw(odir / "rope_dec128_q.bin", (4, 32, 128), dev),
        ref_rope_half_split(qkv128[:, :32, :], c128[63], s128[63]))
    qp = load_bf16_raw(fdir / "rope_pre128_qkv.bin", (33, 48, 128), dev)
    chk("rope_pre_q", load_bf16_raw(odir / "rope_pre128_q.bin", (33, 32, 128), dev),
        ref_rope_half_split(qp[:, :32, :], c128[:33].unsqueeze(1), s128[:33].unsqueeze(1)))
    chk("rope_pre_k", load_bf16_raw(odir / "rope_pre128_k.bin", (33, 8, 128), dev),
        ref_rope_half_split(qp[:, 32:40, :], c128[:33].unsqueeze(1), s128[:33].unsqueeze(1)))
    chk("rope_pre_v", load_bf16_raw(odir / "rope_pre128_v.bin", (33, 8, 128), dev), qp[:, 40:48, :])

    # SwiGLU (full & pair), in-place RoPE, and fused FlashDecode+RoPE
    for tag, M, FF in [("swiglu_al", 8, 128), ("swiglu_odd", 5, 35)]:
        gu = load_bf16_raw(fdir / f"{tag}_gu.bin", (M, 2 * FF), dev)
        ref = (F.silu(gu[:, :FF].float()) * gu[:, FF:].float()).to(torch.bfloat16)
        chk(tag, load_bf16_raw(odir / f"{tag}_o.bin", (M, FF), dev), ref)
    for tag, N in [("swp_vec", 1024), ("swp_odd", 37)]:
        g = load_bf16_raw(fdir / f"{tag}_g.bin", (N,), dev)
        u = load_bf16_raw(fdir / f"{tag}_u.bin", (N,), dev)
        ref = (F.silu(g.float()) * u.float()).to(torch.bfloat16)
        chk(tag, load_bf16_raw(odir / f"{tag}_o.bin", (N,), dev), ref)
    fdr_qkv = load_bf16_raw(fdir / "fdec_rope_qkv.bin", (4, 48, 128), dev)
    fdr_q = ref_rope_half_split(fdr_qkv[:, :32, :], c128[19], s128[19])
    fdr_kc = load_bf16_raw(fdir / "fdec_rope_kc.bin", (4, 8, 64, 128), dev)
    fdr_vc = load_bf16_raw(fdir / "fdec_rope_vc.bin", (4, 8, 64, 128), dev)
    chk("fdec_rope_s64", load_bf16_raw(odir / "fdec_rope_o.bin", (4, 32, 128), dev),
        ref_decode_sdpa_f64(fdr_q, fdr_kc, fdr_vc, 1.0 / math.sqrt(128)))

    # FlashDecode
    for tag, B, Hq, Hkv, S, Dh, sc in [
        ("fdec_s1", 2, 8, 2, 1, 128, 1.0 / math.sqrt(128)),
        ("fdec_s3", 2, 8, 2, 3, 64, 1.0 / math.sqrt(64)),
        ("fdec_s64_d128", 4, 32, 8, 64, 128, 1.0 / math.sqrt(128)),
    ]:
        q = load_bf16_raw(fdir / f"{tag}_q.bin", (B, Hq, Dh), dev)
        kc = load_bf16_raw(fdir / f"{tag}_kc.bin", (B, Hkv, S, Dh), dev)
        vc = load_bf16_raw(fdir / f"{tag}_vc.bin", (B, Hkv, S, Dh), dev)
        chk(tag, load_bf16_raw(odir / f"{tag}_o.bin", (B, Hq, Dh), dev), ref_decode_sdpa_f64(q, kc, vc, sc))

    # Causal FlashAttention-2
    for tag, S, Hq, Hkv, Dh, sc in [
        ("fpre_s33_d128", 33, 8, 2, 128, 1.0 / math.sqrt(128)),
        ("fpre_s64_maxraise", 64, 8, 2, 128, 1.0 / math.sqrt(128)),
        ("fpre_s64_d64", 64, 8, 2, 64, 1.0 / math.sqrt(64)),
        ("fpre_s512_br64", 512, 8, 2, 128, 1.0 / math.sqrt(128)),
    ]:
        q = load_bf16_raw(fdir / f"{tag}_q.bin", (S, Hq, Dh), dev)
        k = load_bf16_raw(fdir / f"{tag}_k.bin", (S, Hkv, Dh), dev)
        v = load_bf16_raw(fdir / f"{tag}_v.bin", (S, Hkv, Dh), dev)
        chk(tag, load_bf16_raw(odir / f"{tag}_o.bin", (S, Hq, Dh), dev), ref_causal_sdpa_f64(q, k, v, sc))

    print(f"ALL_{len(results)}_OP_ORACLES_PASSED")


# ---------------------------------------------------------------------------
# Shared 32-Layer Wave A Fixture Generator & PyTorch CUDA Graph Comparators
# ---------------------------------------------------------------------------

CELL_SPECS = {
    "decode_b1": (True, 1),
    "decode_b4": (True, 4),
    "decode_b8": (True, 8),
    "decode_b16": (True, 16),
    "decode_b32": (True, 32),
    "prefill_s128": (False, 128),
    "prefill_s512": (False, 512),
}


def gen_wave_a_fixtures(fdir: Path, nl: int = 32, cells=None) -> None:
    torch.manual_seed(2026)
    dev = "cuda"
    wdir = fdir / "weights"
    wdir.mkdir(parents=True, exist_ok=True)
    if not (fdir / "cos.bin").exists():
        cs, sn = make_rope_tables(2048, 128)
        save_tensor_raw(cs, fdir / "cos.bin")
        save_tensor_raw(sn, fdir / "sin.bin")
    for l in range(nl):
        lp = wdir / f"l{l:02d}"
        if (wdir / f"l{l:02d}_dn_s.bin").exists():
            continue
        an = (torch.randn((4096,), device=dev) * 0.05 + 1.0).to(torch.bfloat16)
        mn = (torch.randn((4096,), device=dev) * 0.05 + 1.0).to(torch.bfloat16)
        save_tensor_raw(an, Path(f"{lp}_an.bin"))
        save_tensor_raw(mn, Path(f"{lp}_mn.bin"))
        for pname, N, K in [("qkv", 6144, 4096), ("wo", 4096, 4096), ("gu", 28672, 4096), ("dn", 4096, 14336)]:
            w = (torch.randn((N, K), device=dev) * (0.5 / math.sqrt(K))).to(torch.bfloat16)
            wq, sc = pack_w4_canonical(w)
            save_tensor_raw(wq, Path(f"{lp}_{pname}_w.bin"))
            save_tensor_raw(sc, Path(f"{lp}_{pname}_s.bin"))
    target_cells = cells if cells else list(CELL_SPECS.keys())
    for cname in target_cells:
        is_dec, M = CELL_SPECS[cname]
        cdir = fdir / cname
        cdir.mkdir(parents=True, exist_ok=True)
        if not (cdir / "x0.bin").exists():
            x0 = (torch.randn((M, 4096), device=dev) * 0.5).to(torch.bfloat16)
            save_tensor_raw(x0, cdir / "x0.bin")
        if is_dec:
            for l in range(nl):
                if not (cdir / f"vc_l{l:02d}.bin").exists():
                    kc = (torch.randn((M, 8, 64, 128), device=dev) * 0.5).to(torch.bfloat16)
                    vc = (torch.randn((M, 8, 64, 128), device=dev) * 0.5).to(torch.bfloat16)
                    save_tensor_raw(kc, cdir / f"kc_l{l:02d}.bin")
                    save_tensor_raw(vc, cdir / f"vc_l{l:02d}.bin")
    print(f"WAVE_A_FIXTURES_READY: {fdir} nl={nl} cells={target_cells}")


def evict_l2_pt(ev_buf: torch.Tensor, val: float) -> None:
    ev_buf.fill_(val)
    torch.cuda.synchronize()


def run_pt_comparator(
    cell: str, arm: str, fdir: Path, nl: int, pos: int, out_json: Path, out_y: Path, manifest_out: str = ""
) -> None:
    dev = "cuda"
    is_dec, M = CELL_SPECS[cell]
    repeat = 2 if is_dec else 1
    wdir = fdir / "weights"
    cdir = fdir / cell
    cs = load_f32_raw(fdir / "cos.bin", (2048, 64), dev)
    sn = load_f32_raw(fdir / "sin.bin", (2048, 64), dev)
    x0 = load_bf16_raw(cdir / "x0.bin", (M, 4096), dev)

    # Load all nl layers and convert canonical W4 -> PyTorch int4pack (or keep canonical for pure_dequant_mm).
    layers = []
    use_deq_mm = (arm == "pytorch_pure_dequant_mm_cg")
    use_compile = (arm in ("pytorch_int4pack_compile_cg", "pytorch_pure_dequant_mm_cg"))
    conv_rng = torch.Generator(device=dev)
    conv_rng.manual_seed(1337)
    for l in range(nl):
        lp = wdir / f"l{l:02d}"
        an = load_bf16_raw(Path(f"{lp}_an.bin"), (4096,), dev)
        mn = load_bf16_raw(Path(f"{lp}_mn.bin"), (4096,), dev)
        projs = {}
        for pname, N, K in [("qkv", 6144, 4096), ("wo", 4096, 4096), ("gu", 28672, 4096), ("dn", 4096, 14336)]:
            wq = load_u32_raw(Path(f"{lp}_{pname}_w.bin"), (N, K // 8), dev)
            sc = load_bf16_raw(Path(f"{lp}_{pname}_s.bin"), (N, K // 128), dev)
            if use_deq_mm:
                projs[pname] = (wq, sc)
            else:
                projs[pname] = canonical_to_pt_int4pack(wq, sc)
                if l == 0:
                    # Verify numerical equivalence of canonical->int4pack conversion across all 4 projection shapes
                    # (qkv 6144x4096, wo 4096x4096, gu 28672x4096, dn 4096x14336; contract: cos>=0.9999, rel_l2<=0.005).
                    probe_x = (torch.randn((4, K), generator=conv_rng, device=dev) * 0.5).to(torch.bfloat16)
                    r_pt = torch._weight_int4pack_mm(probe_x, projs[pname][0], 128, projs[pname][1])
                    r_ref = ref_w4_linear(probe_x, wq, sc)
                    pm = parity_metrics(r_pt, r_ref)
                    _require(
                        pm["cos"] >= 0.9999 and pm["rel_l2"] <= 0.005,
                        f"W4 int4pack conversion mismatch on {pname} ({N}x{K}): {pm}",
                    )
        kc = load_bf16_raw(cdir / f"kc_l{l:02d}.bin", (M, 8, 64, 128), dev) if is_dec else None
        vc = load_bf16_raw(cdir / f"vc_l{l:02d}.bin", (M, 8, 64, 128), dev) if is_dec else None
        layers.append((an, mn, projs, kc, vc))

    shifts = torch.arange(0, 32, 4, device=dev, dtype=torch.int32)

    def deq_mm(x, wq, sc):
        N, K8 = wq.shape
        K = K8 * 8
        qu = ((wq.unsqueeze(-1) >> shifts) & 0xF).reshape(N, K // 128, 128)
        w = ((qu - 8).to(torch.bfloat16) * sc.unsqueeze(-1)).reshape(N, K)
        return torch.mm(x, w.t())

    def lin_fn(x, p):
        if use_deq_mm:
            return deq_mm(x, p[0], p[1])
        return torch._weight_int4pack_mm(x, p[0], 128, p[1])

    def rope_fn(t, c, s):
        hd = t.shape[-1] // 2
        t0, t1 = t[..., :hd].float(), t[..., hd:].float()
        return torch.cat([t0 * c - t1 * s, t0 * s + t1 * c], dim=-1).to(torch.bfloat16)

    def dec_layer(h, an, mn, qkv_p, wo_p, gu_p, dn_p, kc, vc, cp, sp):
        xn = F.rms_norm(h, (4096,), an, 1e-5)
        qkv = lin_fn(xn, qkv_p)
        q = rope_fn(qkv[:, :4096].reshape(M, 32, 128), cp, sp).unsqueeze(2)  # [B, 32, 1, 128]
        ao = F.scaled_dot_product_attention(q, kc, vc, is_causal=False, enable_gqa=True).reshape(M, 4096)
        h = h + lin_fn(ao, wo_p)
        xn2 = F.rms_norm(h, (4096,), mn, 1e-5)
        gu = lin_fn(xn2, gu_p)
        sw = F.silu(gu[:, :14336]) * gu[:, 14336:]
        return h + lin_fn(sw, dn_p)

    def pre_layer(h, an, mn, qkv_p, wo_p, gu_p, dn_p, cseq, sseq):
        xn = F.rms_norm(h, (4096,), an, 1e-5)
        qkv = lin_fn(xn, qkv_p)
        q = rope_fn(qkv[:, :4096].reshape(M, 32, 128), cseq, sseq).transpose(0, 1).unsqueeze(0)
        k = rope_fn(qkv[:, 4096:5120].reshape(M, 8, 128), cseq, sseq).transpose(0, 1).unsqueeze(0)
        v = qkv[:, 5120:6144].reshape(M, 8, 128).transpose(0, 1).unsqueeze(0)
        ao = F.scaled_dot_product_attention(q, k, v, is_causal=True, enable_gqa=True).squeeze(0).transpose(0, 1).contiguous().reshape(M, 4096)
        h = h + lin_fn(ao, wo_p)
        xn2 = F.rms_norm(h, (4096,), mn, 1e-5)
        gu = lin_fn(xn2, gu_p)
        sw = F.silu(gu[:, :14336]) * gu[:, 14336:]
        return h + lin_fn(sw, dn_p)

    layer_fn = dec_layer if is_dec else pre_layer
    if use_compile:
        layer_fn = torch.compile(layer_fn, mode="default")

    cp = cs[pos]
    sp = sn[pos]
    cseq = cs[:M].unsqueeze(1)
    sseq = sn[:M].unsqueeze(1)

    def full_fwd(inp):
        h = inp
        for an, mn, projs, kc, vc in layers:
            if is_dec:
                h = layer_fn(h, an, mn, projs["qkv"], projs["wo"], projs["gu"], projs["dn"], kc, vc, cp, sp)
            else:
                h = layer_fn(h, an, mn, projs["qkv"], projs["wo"], projs["gu"], projs["dn"], cseq, sseq)
        return h

    y_out = torch.empty_like(x0)
    # Warmup / compile before capture on side stream.
    s_cap = torch.cuda.Stream()
    s_cap.wait_stream(torch.cuda.current_stream())
    with torch.cuda.stream(s_cap):
        for _ in range(3):
            y_out.copy_(full_fwd(x0))
    torch.cuda.current_stream().wait_stream(s_cap)
    torch.cuda.synchronize()

    g = torch.cuda.CUDAGraph()
    with torch.cuda.graph(g, stream=s_cap):
        y_out.copy_(full_fwd(x0))
    torch.cuda.synchronize()

    # Warmup 2 graph replays.
    for _ in range(2):
        g.replay()
    torch.cuda.synchronize()

    ev_buf = torch.empty((67108864,), dtype=torch.float32, device=dev)  # 256 MiB L2 flush
    ev_s = torch.cuda.Event(enable_timing=True)
    ev_e = torch.cuda.Event(enable_timing=True)
    reps_ms = []
    t0 = time.monotonic_ns()
    for i in range(8):
        evict_l2_pt(ev_buf, float(i + 1))
        ev_s.record()
        for _ in range(repeat):
            g.replay()
        ev_e.record()
        torch.cuda.synchronize()
        ms = ev_s.elapsed_time(ev_e) / float(repeat)
        _require(ms > 0.0 and math.isfinite(ms), f"Invalid PyTorch CUDA event elapsed_time: {ms}")
        reps_ms.append(round(ms, 6))
    t1 = time.monotonic_ns()

    # Poisoned-output replay proof (unconditional check, never stripped under python3 -O).
    y_out.fill_(float("nan"))
    torch.cuda.synchronize()
    g.replay()
    torch.cuda.synchronize()
    _require(bool(torch.isfinite(y_out).all()), "PyTorch poisoned replay produced non-finite values")
    save_tensor_raw(y_out, out_y)
    in_sha = hash_input_fixture(fdir, wdir, cdir, nl, is_dec, manifest_out)
    out_sha = hashlib.sha256(out_y.read_bytes()).hexdigest()
    pt_ver = str(torch.__version__)
    cuda_ver = str(torch.version.cuda or "")
    try:
        import triton
        triton_ver = str(triton.__version__)
    except Exception:
        triton_ver = "unknown"
    try:
        import importlib.metadata as _im
        _require(_im.version("torch") == pt_ver,
                 f"torch metadata version {_im.version('torch')} != torch.__version__ {pt_ver}")
        if triton_ver != "unknown":
            _require(_im.version("triton") == triton_ver,
                     f"triton metadata version {_im.version('triton')} != triton.__version__ {triton_ver}")
        cuda_rt_ver = ""
        for _pkg in ("nvidia-cuda-runtime-cu12", "nvidia-cuda-runtime-cu13", "nvidia-cuda-runtime"):
            try:
                cuda_rt_ver = str(_im.version(_pkg))
                break
            except _im.PackageNotFoundError:
                pass
    except Exception as _e:
        _require(False, f"package metadata check failed: {_e}")

    rec = {
        "cell": cell,
        "arm": arm,
        "nl": nl,
        "m": M,
        "pos": pos,
        "repeat": repeat,
        "cuda_runtime_version": cuda_rt_ver,
        "l2_evict_bytes": 268435456,
        "graphed": True,
        "poisoned_replay_verified": True,
        "device_name": torch.cuda.get_device_name(0),
        "pytorch_version": pt_ver,
        "cuda_version": cuda_ver,
        "triton_version": triton_ver,
        "pinned_gpu_uuid_sha256": gpu_uuid_sha256(),
        "input_sha256": in_sha,
        "output_sha256": out_sha,
        "output_bin": out_y.name,
        "tf32_disabled_ack": (not torch.backends.cuda.matmul.allow_tf32) and (not torch.backends.cudnn.allow_tf32),
        "t_start_ns": t0,
        "t_end_ns": t1,
        "reps_ms": reps_ms,
    }
    out_json.parent.mkdir(parents=True, exist_ok=True)
    out_json.write_text(json.dumps(rec, indent=2) + "\n")
    print(f"PT_BENCH_OK cell={cell} arm={arm} median={np.median(reps_ms):.4f}ms reps={reps_ms}")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--mode", required=True, choices=["gen-op", "verify-op", "gen-fixtures", "bench", "parity"])
    ap.add_argument("--fixtures", default="/tmp/wave_a_fix")
    ap.add_argument("--out-dir", default="/tmp/wave_a_out")
    ap.add_argument("--cell", default="decode_b1")
    ap.add_argument("--arm", default="pytorch_int4pack_cg")
    ap.add_argument("--nl", type=int, default=32)
    ap.add_argument("--pos", type=int, default=0)
    ap.add_argument("--cells", default="")
    ap.add_argument("--out-json", default="/tmp/pt_bench.json")
    ap.add_argument("--out-y", default="/tmp/pt_y.bin")
    ap.add_argument("--write-input-manifest", default="")
    ap.add_argument("--aln-y", default="")
    ap.add_argument("--pt-y", default="")
    args = ap.parse_args()

    if args.mode == "gen-op":
        gen_op_check_fixtures(Path(args.fixtures))
    elif args.mode == "verify-op":
        verify_op_check_outputs(Path(args.fixtures), Path(args.out_dir))
    elif args.mode == "gen-fixtures":
        cs = [c for c in args.cells.split(",") if c] if args.cells else None
        gen_wave_a_fixtures(Path(args.fixtures), nl=args.nl, cells=cs)
    elif args.mode == "bench":
        run_pt_comparator(
            args.cell, args.arm, Path(args.fixtures), args.nl, args.pos,
            Path(args.out_json), Path(args.out_y), args.write_input_manifest,
        )
    elif args.mode == "parity":
        _, M = CELL_SPECS[args.cell]
        a = load_bf16_raw(Path(args.aln_y), (M, 4096), "cpu")
        b = load_bf16_raw(Path(args.pt_y), (M, 4096), "cpu")
        pm = parity_metrics(a, b)
        print(f"PARITY cell={args.cell} cos={pm['cos']:.6f} rel_l2={pm['rel_l2']:.6f} max_abs={pm['max_abs']:.6e}")
        _require(pm["cos"] >= 0.995 and pm["rel_l2"] <= 0.10, f"End-to-end parity FAIL: {pm}")


if __name__ == "__main__":
    main()
