#!/usr/bin/env python3
"""Alien-ML Hopper (sm_90a) Batch 2 Hardened Verification & Benchmark Suite.

Covers all 4 Batch 2 suites on NVIDIA H100 (sm_90a) with verified numerical parity
within BF16/FP32 tolerance, adversarial edge-case assertions, fresh NaN sentinels,
post-replay CUDA Graph parity checks on both Alien and PyTorch, and interleaved
256 MiB L2-evicted counterbalanced A-B-B-A timing:
  1. m40_moe_gate_dispatch       -> results_h100_m40_moe_gate_dispatch.json
  2. embed (Zero-KV varlen)      -> embed/results_h100.json
  3. w4a16_llama3_8b_oss         -> results_h100_w4a16_llama3_8b_oss_legacy_batch2.json (canonical writer cut over to Pure-Alien bench_h100_w4a16_collect_pure_aln.aln)
  4. oss_frameworks (1B/3B/8B)   -> results_h100_oss_frameworks.json
"""
import argparse
import ctypes
import gc
import hashlib
import json
import math
import os
import statistics
import torch
import torch.nn.functional as F

TIE_LO = 0.98
TIE_HI = 1.02


def sha256_file(path: str) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION_FAILED: {msg}")


def check_rc(rc: int, label: str) -> None:
    check(rc == 0, f"{label} returned rc={rc}")


def check_parity(got: torch.Tensor, ref: torch.Tensor, label: str,
                 min_cos: float = 0.999, max_rel_l2: float = 0.02) -> dict:
    g = got.detach().float().reshape(-1)
    r = ref.detach().float().reshape(-1)
    check(torch.isfinite(g).all().item(), f"{label}: non-finite values in output")
    check(torch.isfinite(r).all().item(), f"{label}: non-finite values in reference")
    gn = float(torch.linalg.vector_norm(g).item())
    rn = float(torch.linalg.vector_norm(r).item())
    diff = float(torch.linalg.vector_norm(g - r).item())
    rel_l2 = diff / max(rn, 1e-12)
    cos = float(torch.dot(g, r).item() / max(gn * rn, 1e-12)) if (gn > 0 and rn > 0) else (1.0 if diff < 1e-7 else 0.0)
    max_abs = float((g - r).abs().max().item()) if g.numel() > 0 else 0.0
    check(cos >= min_cos and rel_l2 <= max_rel_l2,
          f"{label}: parity fail cos={cos:.6f} (min {min_cos}), rel_l2={rel_l2:.6f} (max {max_rel_l2}), max_abs={max_abs:.6e}")
    return {"cos": round(cos, 6), "rel_l2": round(rel_l2, 6), "max_abs": round(max_abs, 6)}


def classify_ratio(ratio: float) -> str:
    if ratio >= TIE_HI:
        return "win"
    if ratio <= TIE_LO:
        return "loss"
    return "tie"


def make_l2_evict_buf() -> torch.Tensor:
    return torch.empty((256 * 1024 * 1024,), device="cuda", dtype=torch.uint8)


def cur_stream() -> int:
    return int(torch.cuda.current_stream().cuda_stream)


def capture_cg(fn, warmup: int = 3, verify_out=None, verify_ref=None,
               verify_label: str = "cg", min_cos: float = 0.995, max_rel_l2: float = 0.10):
    for _ in range(warmup):
        fn()
    torch.cuda.synchronize()
    g = torch.cuda.CUDAGraph()
    with torch.cuda.graph(g):
        fn()
    torch.cuda.synchronize()
    if verify_out is not None:
        verify_out.fill_(float("nan"))
        g.replay()
        torch.cuda.synchronize()
        check(torch.isfinite(verify_out.float()).all().item(),
              f"{verify_label}: CUDA Graph replay did not write output tensor")
        if verify_ref is not None:
            check_parity(verify_out, verify_ref, f"{verify_label}_post_replay",
                         min_cos=min_cos, max_rel_l2=max_rel_l2)
    return g


def time_interleaved_abba(cg_a, cg_b, l2_buf: torch.Tensor,
                          reps: int = 12, inner: int = 5):
    """Counterbalanced A-B-B-A CUDA-event timing with 256 MiB L2 eviction before each inner-replay group."""
    ta, tb = [], []
    for r in range(reps):
        order = ("A", "B", "B", "A") if (r % 2 == 0) else ("B", "A", "A", "B")
        for tag in order:
            l2_buf.zero_()
            torch.cuda.synchronize()
            s = torch.cuda.Event(enable_timing=True)
            e = torch.cuda.Event(enable_timing=True)
            cg = cg_a if tag == "A" else cg_b
            s.record()
            for _ in range(inner):
                cg.replay()
            e.record()
            e.synchronize()
            ms = s.elapsed_time(e) / inner
            if tag == "A":
                ta.append(ms)
            else:
                tb.append(ms)
    return {
        "a_median_ms": statistics.median(ta),
        "b_median_ms": statistics.median(tb),
        "a_p95_ms": sorted(ta)[int(0.95 * (len(ta) - 1))],
        "b_p95_ms": sorted(tb)[int(0.95 * (len(tb) - 1))],
        "a_min_ms": min(ta),
        "b_min_ms": min(tb),
        "samples": len(ta),
        "inner_replays_per_evict": inner,
    }


def load_libs(lib1_path: str, lib2_path: str):
    c_vp = ctypes.c_void_p
    c_i = ctypes.c_int
    c_i64 = ctypes.c_int64
    c_f = ctypes.c_float
    c_sz = ctypes.c_size_t

    lib1 = ctypes.CDLL(lib1_path)
    lib1.alien_h100_flash_decode_lse_floats.argtypes = [c_i, c_i, c_i]
    lib1.alien_h100_flash_decode_lse_floats.restype = c_i64
    lib1.alien_h100_flash_decode.argtypes = [
        c_vp, c_vp, c_vp, c_vp, c_vp, c_vp, c_vp,
        c_i, c_i, c_i, c_i, c_i, c_i, c_i, c_i, c_f, c_i, c_i, c_vp,
    ]
    lib1.alien_h100_flash_decode.restype = c_i
    lib1.alien_h100_qkv_rope_fwd.argtypes = [
        c_vp, c_vp, c_vp, c_vp, c_vp, c_vp, c_vp, c_vp, c_vp, c_vp,
        c_i, c_i, c_i, c_i, c_i, c_i, c_vp,
    ]
    lib1.alien_h100_qkv_rope_fwd.restype = c_i
    lib1.alien_h100_swiglu_fwd.argtypes = [c_vp, c_vp, c_vp, c_i, c_i, c_i, c_i, c_vp]
    lib1.alien_h100_swiglu_fwd.restype = c_i

    lib2 = ctypes.CDLL(lib2_path)
    lib2.alien_h100_moe_workspace_bytes.argtypes = [c_i, c_i, c_i]
    lib2.alien_h100_moe_workspace_bytes.restype = c_sz
    lib2.alien_h100_moe_gate_dispatch_bf16.argtypes = [
        c_vp, c_i, c_i, c_i, c_vp, c_vp, c_vp, c_vp, c_vp, c_vp, c_vp, c_sz, c_vp,
    ]
    lib2.alien_h100_moe_gate_dispatch_bf16.restype = c_i
    lib2.alien_h100_moe_permute_bf16.argtypes = [c_vp, c_vp, c_vp, c_vp, c_vp, c_i, c_i, c_i, c_vp]
    lib2.alien_h100_moe_permute_bf16.restype = c_i
    lib2.alien_h100_moe_combine_bf16.argtypes = [c_vp, c_vp, c_vp, c_vp, c_i, c_i, c_i, c_vp]
    lib2.alien_h100_moe_combine_bf16.restype = c_i
    lib2.alien_h100_embed_varlen_fa_bf16.argtypes = [
        c_vp, c_vp, c_vp, c_vp, c_vp,
        c_i, c_i, c_i, c_i, c_i, c_i, c_i64, c_i64, c_i64, c_f, c_i, c_vp,
    ]
    lib2.alien_h100_embed_varlen_fa_bf16.restype = c_i
    lib2.alien_h100_embed_pool_l2norm_bf16.argtypes = [c_vp, c_vp, c_vp, c_i, c_i, c_i, c_i, c_f, c_vp]
    lib2.alien_h100_embed_pool_l2norm_bf16.restype = c_i
    lib2.alien_h100_w4a16_gemv_bf16.argtypes = [c_vp, c_vp, c_vp, c_vp, c_i, c_i, c_i, c_vp]
    lib2.alien_h100_w4a16_gemv_bf16.restype = c_i
    lib2.alien_h100_w4a16_dequant_bf16.argtypes = [c_vp, c_vp, c_vp, c_i, c_i, c_vp]
    lib2.alien_h100_w4a16_dequant_bf16.restype = c_i
    lib2.alien_h100_w8a16_gemv_bf16.argtypes = [c_vp, c_vp, c_vp, c_vp, c_i, c_i, c_i, c_vp]
    lib2.alien_h100_w8a16_gemv_bf16.restype = c_i
    lib2.alien_h100_w8a16_dequant_bf16.argtypes = [c_vp, c_vp, c_vp, c_i, c_i, c_vp]
    lib2.alien_h100_w8a16_dequant_bf16.restype = c_i
    lib2.alien_h100_qkv_rope_d64_bf16.argtypes = [c_vp, c_vp, c_vp, c_vp, c_vp, c_vp, c_vp, c_i, c_i, c_i, c_i, c_vp]
    lib2.alien_h100_qkv_rope_d64_bf16.restype = c_i
    lib2.alien_h100_rmsnorm_bf16.argtypes = [c_vp, c_vp, c_vp, c_i, c_i, c_f, c_vp]
    lib2.alien_h100_rmsnorm_bf16.restype = c_i
    lib2.alien_h100_add_rmsnorm_bf16.argtypes = [c_vp, c_vp, c_vp, c_vp, c_i, c_i, c_f, c_vp]
    lib2.alien_h100_add_rmsnorm_bf16.restype = c_i
    return lib1, lib2


def try_compile_verified(fn, ref_out, label: str, min_cos: float = 0.999, max_rel_l2: float = 0.02):
    compiled = torch.compile(fn, fullgraph=False)
    out = compiled()
    torch.cuda.synchronize()
    if isinstance(ref_out, tuple):
        check(isinstance(out, tuple) and len(out) == len(ref_out), f"{label}_compile tuple mismatch")
        for i, (g, r) in enumerate(zip(out, ref_out)):
            if g.dtype in (torch.float16, torch.bfloat16, torch.float32):
                check_parity(g, r, f"{label}_compile_{i}", min_cos=min_cos, max_rel_l2=max_rel_l2)
            elif g.dtype in (torch.int32, torch.int64):
                check(torch.equal(g, r), f"{label}_compile_int_{i}: integer output mismatch")
    else:
        check_parity(out, ref_out, f"{label}_compile", min_cos=min_cos, max_rel_l2=max_rel_l2)
    return compiled


# ==============================================================================
# Suite B2-1: m40_moe_gate_dispatch
# ==============================================================================
def pt_moe_gate_dispatch_det(logits, X, E: int, K: int, ones_nk=None, arange_nk=None):
    """Deterministic PyTorch reference matching full ABI (raw-logit Top-K, stable slot_map, offsets[E+1])."""
    lf = logits.float()
    probs = F.softmax(lf, dim=-1)
    topk_idx = torch.argsort(-lf, dim=-1, stable=True)[:, :K].to(torch.int32)
    topk_w = probs.gather(1, topk_idx.long())
    topk_w = topk_w / topk_w.sum(dim=-1, keepdim=True).clamp(min=1e-20)
    flat_e = topk_idx.reshape(-1)
    flat_w = topk_w.reshape(-1)
    if ones_nk is None:
        ones_nk = torch.ones(flat_e.numel(), device=logits.device, dtype=torch.int32)
    if arange_nk is None:
        arange_nk = torch.arange(flat_e.numel(), device=logits.device, dtype=torch.int32)
    counts = torch.zeros(E, device=logits.device, dtype=torch.int32).scatter_add_(0, flat_e.long(), ones_nk)
    offsets = torch.zeros(E + 1, device=logits.device, dtype=torch.int32)
    offsets[1:] = torch.cumsum(counts, dim=0)
    order = torch.argsort(flat_e, stable=True)
    slot_map = torch.empty_like(order, dtype=torch.int32)
    slot_map[order] = arange_nk
    X_perm = X.index_select(0, order // K)
    W_perm = flat_w.index_select(0, order)
    f_e = counts.float() / float(flat_e.numel())
    aux_loss = float(E) * torch.sum(f_e * probs.mean(dim=0))
    return topk_idx, topk_w, counts, offsets, slot_map.reshape(-1, K), X_perm, W_perm, aux_loss


def pt_moe_unpermute(Y_perm, slot_map, topk_w):
    N, K = slot_map.shape
    D = Y_perm.shape[-1]
    gathered = Y_perm.index_select(0, slot_map.reshape(-1).long()).reshape(N, K, D).float()
    return (gathered * topk_w.unsqueeze(-1)).sum(dim=1).to(torch.bfloat16)


def run_suite_moe(lib2, l2_buf, prov, compile_ok: bool, out_dir: str):
    torch.manual_seed(43); torch.cuda.manual_seed(43)
    print("\n=== Suite B2-1: m40_moe_gate_dispatch (Hopper sm_90a) ===", flush=True)
    # 1) Edge cases: E=256 (terminal offsets[256]!), odd E=37 K=8, raw-logit tie-break [0,-200,-150], +Inf, -Inf, NaN
    for E_e, K_e in [(256, 4), (37, 8)]:
        N_e, D_e = 129, 128
        logits = torch.randn((N_e, E_e), device="cuda", dtype=torch.bfloat16)
        logits[0, :] = 1.0  # exact tie across all E -> lowest indices 0..K-1 must win
        logits[1, :] = -300.0
        logits[1, 0] = 0.0
        logits[1, 1] = -200.0
        logits[1, 2] = -150.0  # raw-logit Top-K must pick 0, 2 (not 0, 1 via underflowed prob!)
        X_e = torch.randn((N_e, D_e), device="cuda", dtype=torch.bfloat16)
        ws_b = lib2.alien_h100_moe_workspace_bytes(N_e, E_e, K_e)
        ws = torch.empty((ws_b,), device="cuda", dtype=torch.uint8)
        tidx = torch.full((N_e, K_e), -1, device="cuda", dtype=torch.int32)
        tw = torch.full((N_e, K_e), float("nan"), device="cuda", dtype=torch.float32)
        cnt = torch.full((E_e,), -1, device="cuda", dtype=torch.int32)
        off = torch.full((E_e + 1,), -1, device="cuda", dtype=torch.int32)
        smap = torch.full((N_e, K_e), -1, device="cuda", dtype=torch.int32)
        Xp = torch.full((N_e * K_e, D_e), float("nan"), device="cuda", dtype=torch.bfloat16)
        Wp = torch.full((N_e * K_e,), float("nan"), device="cuda", dtype=torch.float32)
        aux = torch.full((1,), float("nan"), device="cuda", dtype=torch.float32)
        Yo = torch.full((N_e, D_e), float("nan"), device="cuda", dtype=torch.bfloat16)
        check_rc(lib2.alien_h100_moe_gate_dispatch_bf16(
            logits.data_ptr(), N_e, E_e, K_e, tidx.data_ptr(), tw.data_ptr(),
            cnt.data_ptr(), off.data_ptr(), smap.data_ptr(), aux.data_ptr(), ws.data_ptr(), ws_b, 0), f"moe_edge_E{E_e}")
        check_rc(lib2.alien_h100_moe_permute_bf16(
            X_e.data_ptr(), smap.data_ptr(), tw.data_ptr(), Xp.data_ptr(), Wp.data_ptr(), N_e, D_e, K_e, 0), f"moe_perm_E{E_e}")
        check_rc(lib2.alien_h100_moe_combine_bf16(
            Xp.data_ptr(), smap.data_ptr(), tw.data_ptr(), Yo.data_ptr(), N_e, D_e, K_e, 0), f"moe_comb_E{E_e}")
        torch.cuda.synchronize()
        check(tidx[0].tolist() == list(range(K_e)), f"MoE tie-break failed on E={E_e}: {tidx[0].tolist()}")
        check(tidx[1, 0].item() == 0 and tidx[1, 1].item() == 2, f"MoE raw-logit tie-break failed: {tidx[1].tolist()}")
        check(int(off[E_e].item()) == N_e * K_e, f"MoE terminal offsets[{E_e}]={off[E_e].item()} != {N_e * K_e}")
        r_idx, r_w, r_cnt, r_off, r_smap, r_Xp, r_Wp, r_aux = pt_moe_gate_dispatch_det(logits, X_e, E_e, K_e)
        check(torch.equal(tidx, r_idx), f"MoE topk_idx mismatch on E={E_e}")
        check(torch.equal(cnt, r_cnt), f"MoE counts mismatch on E={E_e}")
        check(torch.equal(off, r_off), f"MoE offsets mismatch on E={E_e}")
        check(torch.equal(smap, r_smap), f"MoE slot_map mismatch on E={E_e}")
        check(torch.equal(Xp, r_Xp), f"MoE X_perm mismatch on E={E_e}")
        check_parity(tw, r_w, f"moe_tw_E{E_e}", min_cos=0.99999, max_rel_l2=1e-3)
        check_parity(Wp, r_Wp, f"moe_Wp_E{E_e}", min_cos=0.99999, max_rel_l2=1e-3)
        check(abs(float(aux[0].item()) - float(r_aux.item())) / max(abs(float(r_aux.item())), 1e-4) < 2e-3,
              f"MoE aux_loss mismatch: {aux[0].item()} vs {r_aux.item()}")
        check_parity(Yo, pt_moe_unpermute(r_Xp, r_smap, r_w), f"moe_Yo_E{E_e}", min_cos=0.9999, max_rel_l2=5e-3)

    # Special values: all -Inf -> uniform 1/K; [0,0,+Inf] K=1 -> raw-logit expert 2 with NaN weight; NaN -> NaN
    lg_sp = torch.zeros((3, 8), device="cuda", dtype=torch.bfloat16)
    lg_sp[0, :] = float("-inf")
    lg_sp[1, 2] = float("inf")
    lg_sp[2, 3] = float("nan")
    ws_b = lib2.alien_h100_moe_workspace_bytes(3, 8, 2)
    ws_sp = torch.empty((ws_b,), device="cuda", dtype=torch.uint8)
    tidx_s = torch.empty((3, 2), device="cuda", dtype=torch.int32)
    tw_s = torch.full((3, 2), 1.0, device="cuda", dtype=torch.float32)
    cnt_s = torch.empty((8,), device="cuda", dtype=torch.int32)
    off_s = torch.empty((9,), device="cuda", dtype=torch.int32)
    smap_s = torch.empty((3, 2), device="cuda", dtype=torch.int32)
    aux_s = torch.empty((1,), device="cuda", dtype=torch.float32)
    check_rc(lib2.alien_h100_moe_gate_dispatch_bf16(
        lg_sp.data_ptr(), 3, 8, 2, tidx_s.data_ptr(), tw_s.data_ptr(),
        cnt_s.data_ptr(), off_s.data_ptr(), smap_s.data_ptr(), aux_s.data_ptr(), ws_sp.data_ptr(), ws_b, 0), "moe_special")
    torch.cuda.synchronize()
    check(abs(float(tw_s[0, 0].item()) - 0.5) < 1e-5, f"MoE all -Inf uniform 1/K failed: {tw_s[0]}")
    check(int(tidx_s[1, 0].item()) == 2 and torch.isnan(tw_s[1]).all().item(), f"MoE +Inf must select expert 2 with NaN w: idx={tidx_s[1]} w={tw_s[1]}")
    check(torch.isnan(tw_s[2]).all().item(), f"MoE NaN row must propagate NaN: {tw_s[2]}")
    # Test K=1 on [0, 0, +Inf] explicitly -> expert 2!
    lg_pi = torch.tensor([[0.0, 0.0, float("inf")]], device="cuda", dtype=torch.bfloat16)
    ws_pi_b = lib2.alien_h100_moe_workspace_bytes(1, 3, 1)
    ws_pi = torch.empty((ws_pi_b,), device="cuda", dtype=torch.uint8)
    ti_pi = torch.empty((1, 1), device="cuda", dtype=torch.int32)
    tw_pi = torch.empty((1, 1), device="cuda", dtype=torch.float32)
    cn_pi = torch.empty((3,), device="cuda", dtype=torch.int32)
    of_pi = torch.empty((4,), device="cuda", dtype=torch.int32)
    sm_pi = torch.empty((1, 1), device="cuda", dtype=torch.int32)
    check_rc(lib2.alien_h100_moe_gate_dispatch_bf16(
        lg_pi.data_ptr(), 1, 3, 1, ti_pi.data_ptr(), tw_pi.data_ptr(),
        cn_pi.data_ptr(), of_pi.data_ptr(), sm_pi.data_ptr(), 0, ws_pi.data_ptr(), ws_pi_b, 0), "moe_pinf_k1")
    torch.cuda.synchronize()
    check(int(ti_pi[0, 0].item()) == 2 and torch.isnan(tw_pi[0, 0]).item(), f"MoE [0,0,+Inf] K=1 failed: idx={ti_pi.item()} w={tw_pi.item()}")

    # G_hist > 256 hierarchical scan parity check (N=10000, E=16, K=8 -> NK=80000, G_hist=313 > 256)!
    Ng, Eg, Kg = 10000, 16, 8
    lg_g = torch.randn((Ng, Eg), device="cuda", dtype=torch.bfloat16)
    xg_g = torch.randn((Ng, 32), device="cuda", dtype=torch.bfloat16)
    ws_gb = lib2.alien_h100_moe_workspace_bytes(Ng, Eg, Kg)
    ws_g = torch.empty((ws_gb,), device="cuda", dtype=torch.uint8)
    ti_g = torch.empty((Ng, Kg), device="cuda", dtype=torch.int32)
    tw_g = torch.empty((Ng, Kg), device="cuda", dtype=torch.float32)
    cn_g = torch.empty((Eg,), device="cuda", dtype=torch.int32)
    of_g = torch.full((Eg + 1,), -1, device="cuda", dtype=torch.int32)
    sm_g = torch.empty((Ng, Kg), device="cuda", dtype=torch.int32)
    au_g = torch.empty((1,), device="cuda", dtype=torch.float32)
    check_rc(lib2.alien_h100_moe_gate_dispatch_bf16(
        lg_g.data_ptr(), Ng, Eg, Kg, ti_g.data_ptr(), tw_g.data_ptr(),
        cn_g.data_ptr(), of_g.data_ptr(), sm_g.data_ptr(), au_g.data_ptr(), ws_g.data_ptr(), ws_gb, 0), "moe_g313")
    torch.cuda.synchronize()
    o_g = torch.ones((Ng * Kg,), device="cuda", dtype=torch.int32)
    a_g = torch.arange(Ng * Kg, device="cuda", dtype=torch.int32)
    rg = pt_moe_gate_dispatch_det(lg_g, xg_g, Eg, Kg, o_g, a_g)
    check(torch.equal(ti_g, rg[0]) and torch.equal(cn_g, rg[2]) and torch.equal(of_g, rg[3]) and torch.equal(sm_g, rg[4]),
          "MoE G_hist>256 hierarchical scan parity failed!")
    check(abs(float(au_g[0].item()) - float(rg[7].item())) / max(abs(float(rg[7].item())), 1e-4) < 2e-3,
          f"MoE G_hist>256 aux_loss mismatch: {au_g[0].item()} vs {rg[7].item()}")
    print("  [PASS] B2-1 MoE edges: E=256 offsets[256], E=37/K=8, G>256 hierarchical scan, [0,0,+Inf] K=1, +Inf/NaN/-Inf", flush=True)

    shapes = [
        ("Mixtral_N4096_D4096_E8_K2",   4096, 4096,   8, 2),
        ("RecSys_N4096_D1024_E16_K2",   4096, 1024,  16, 2),
        ("QwenMoE_N4096_D2048_E64_K4",  4096, 2048,  64, 4),
        ("DeepSeek_N4096_D7168_E128_K8", 4096, 7168, 128, 8),
    ]
    rows = []
    tally_cg = {"win": 0, "tie": 0, "loss": 0}
    tally_comp = {"win": 0, "tie": 0, "loss": 0}

    for name, N, D, E, K in shapes:
        logits = torch.randn((N, E), device="cuda", dtype=torch.bfloat16)
        X = torch.randn((N, D), device="cuda", dtype=torch.bfloat16)
        ws_b = lib2.alien_h100_moe_workspace_bytes(N, E, K)
        ws = torch.empty((ws_b,), device="cuda", dtype=torch.uint8)
        tidx = torch.empty((N, K), device="cuda", dtype=torch.int32)
        tw = torch.empty((N, K), device="cuda", dtype=torch.float32)
        cnt = torch.empty((E,), device="cuda", dtype=torch.int32)
        off = torch.empty((E + 1,), device="cuda", dtype=torch.int32)
        smap = torch.empty((N, K), device="cuda", dtype=torch.int32)
        Xp = torch.empty((N * K, D), device="cuda", dtype=torch.bfloat16)
        Wp = torch.empty((N * K,), device="cuda", dtype=torch.float32)
        aux = torch.empty((1,), device="cuda", dtype=torch.float32)
        Yo = torch.empty((N, D), device="cuda", dtype=torch.bfloat16)

        def alien_fn():
            st = cur_stream()
            check_rc(lib2.alien_h100_moe_gate_dispatch_bf16(
                logits.data_ptr(), N, E, K, tidx.data_ptr(), tw.data_ptr(),
                cnt.data_ptr(), off.data_ptr(), smap.data_ptr(), aux.data_ptr(), ws.data_ptr(), ws_b, st), f"moe_{name}")
            check_rc(lib2.alien_h100_moe_permute_bf16(
                X.data_ptr(), smap.data_ptr(), tw.data_ptr(), Xp.data_ptr(), Wp.data_ptr(), N, D, K, st), f"moe_p_{name}")
            check_rc(lib2.alien_h100_moe_combine_bf16(
                Xp.data_ptr(), smap.data_ptr(), tw.data_ptr(), Yo.data_ptr(), N, D, K, st), f"moe_c_{name}")

        ones_nk = torch.ones((N * K,), device="cuda", dtype=torch.int32)
        arange_nk = torch.arange(N * K, device="cuda", dtype=torch.int32)

        # Zero-copy PyTorch baseline: returns static tensors directly with NO extra 448 MiB .copy_()!
        pt_eager_refs = []
        def pt_step():
            ri, rw, rc_, ro, rs, rx, rwp, ra = pt_moe_gate_dispatch_det(logits, X, E, K, ones_nk, arange_nk)
            ry = pt_moe_unpermute(rx, rs, rw)
            return ri, rw, rc_, ro, rs, rx, rwp, ra, ry

        def pt_fn():
            out = pt_step()
            pt_eager_refs[:] = list(out)
            return out

        alien_fn()
        torch.cuda.synchronize()
        pt_out = [t.clone() for t in pt_step()]
        torch.cuda.synchronize()
        check(torch.equal(tidx, pt_out[0]), f"MoE topk_idx mismatch on {name}")
        check(torch.equal(cnt, pt_out[2]), f"MoE counts mismatch on {name}")
        check(torch.equal(off, pt_out[3]), f"MoE offsets mismatch on {name}")
        check(torch.equal(smap, pt_out[4]), f"MoE slot_map mismatch on {name}")
        check(torch.equal(Xp, pt_out[5]), f"MoE X_perm mismatch on {name}")
        check_parity(tw, pt_out[1], f"moe_tw_{name}", min_cos=0.99999, max_rel_l2=1e-3)
        check_parity(Wp, pt_out[6], f"moe_Wp_{name}", min_cos=0.99999, max_rel_l2=1e-3)
        check(abs(float(aux[0].item()) - float(pt_out[7].item())) / max(abs(float(pt_out[7].item())), 1e-4) < 2e-3,
              f"MoE aux_loss mismatch on {name}: {aux[0].item()} vs {pt_out[7].item()}")
        p_info = check_parity(Yo, pt_out[8], f"moe_Yo_{name}", min_cos=0.9999, max_rel_l2=5e-3)

        # Full post-replay verification: poison ALL routing, permuted, weight, aux, and Yo buffers before CG replay!
        cg_a = capture_cg(alien_fn, warmup=3)
        tidx.fill_(-1); tw.fill_(float("nan")); cnt.fill_(-1); off.fill_(-1); smap.fill_(-1)
        Xp.fill_(float("nan")); Wp.fill_(float("nan")); aux.fill_(float("nan")); Yo.fill_(float("nan"))
        cg_a.replay(); torch.cuda.synchronize()
        check(torch.equal(tidx, pt_out[0]) and torch.equal(cnt, pt_out[2]) and torch.equal(off, pt_out[3]) and
              torch.equal(smap, pt_out[4]) and torch.equal(Xp, pt_out[5]), f"MoE Alien CG replay routing mismatch on {name}")
        check_parity(tw, pt_out[1], f"moe_a_cg_tw_{name}", min_cos=0.99999, max_rel_l2=1e-3)
        check_parity(Wp, pt_out[6], f"moe_a_cg_Wp_{name}", min_cos=0.99999, max_rel_l2=1e-3)
        check(abs(float(aux[0].item()) - float(pt_out[7].item())) / max(abs(float(pt_out[7].item())), 1e-4) < 2e-3,
              f"MoE Alien CG replay aux mismatch on {name}")
        check_parity(Yo, pt_out[8], f"moe_a_cg_Yo_{name}", min_cos=0.9999, max_rel_l2=5e-3)

        cg_p = capture_cg(pt_fn, warmup=3)
        for idx_p, val_p in [(0, -1), (1, float("nan")), (2, -1), (3, -1), (4, -1), (5, float("nan")), (6, float("nan")), (7, float("nan")), (8, float("nan"))]:
            pt_eager_refs[idx_p].fill_(val_p)
        cg_p.replay(); torch.cuda.synchronize()
        check(torch.equal(pt_eager_refs[0], pt_out[0]) and torch.equal(pt_eager_refs[2], pt_out[2]) and
              torch.equal(pt_eager_refs[3], pt_out[3]) and torch.equal(pt_eager_refs[4], pt_out[4]) and
              torch.equal(pt_eager_refs[5], pt_out[5]), f"MoE PT CG replay routing mismatch on {name}")
        check_parity(pt_eager_refs[1], pt_out[1], f"moe_p_cg_tw_{name}", min_cos=0.99999, max_rel_l2=1e-3)
        check_parity(pt_eager_refs[6], pt_out[6], f"moe_p_cg_Wp_{name}", min_cos=0.99999, max_rel_l2=1e-3)
        check(abs(float(pt_eager_refs[7].item()) - float(pt_out[7].item())) / max(abs(float(pt_out[7].item())), 1e-4) < 2e-3,
              f"MoE PT CG replay aux mismatch on {name}")
        check_parity(pt_eager_refs[8], pt_out[8], f"moe_p_cg_Yo_{name}", min_cos=0.9999, max_rel_l2=5e-3)

        tm = time_interleaved_abba(cg_a, cg_p, l2_buf, reps=12, inner=4)
        a_us = tm["a_median_ms"] * 1000.0
        p_us = tm["b_median_ms"] * 1000.0
        spd = p_us / a_us
        cls = classify_ratio(spd)
        tally_cg[cls] += 1

        comp_us = None
        comp_a_us = None
        comp_spd = None
        comp_cls = None
        if compile_ok:
            comp_refs = []
            torch._dynamo.reset()
            comp_step = torch.compile(pt_step, options={"max_autotune": False})
            def comp_fn():
                out = comp_step()
                comp_refs[:] = list(out)
                return out
            comp_fn(); torch.cuda.synchronize()
            comp_cg = capture_cg(comp_fn, warmup=2)
            for idx_p, val_p in [(0, -1), (1, float("nan")), (2, -1), (3, -1), (4, -1), (5, float("nan")), (6, float("nan")), (7, float("nan")), (8, float("nan"))]:
                comp_refs[idx_p].fill_(val_p)
            comp_cg.replay(); torch.cuda.synchronize()
            check(torch.equal(comp_refs[0], pt_out[0]) and torch.equal(comp_refs[2], pt_out[2]) and
                  torch.equal(comp_refs[3], pt_out[3]) and torch.equal(comp_refs[4], pt_out[4]) and
                  torch.equal(comp_refs[5], pt_out[5]), f"MoE Compile CG replay routing mismatch on {name}")
            check_parity(comp_refs[1], pt_out[1], f"moe_c_cg_tw_{name}", min_cos=0.999, max_rel_l2=1e-2)
            check_parity(comp_refs[6], pt_out[6], f"moe_c_cg_Wp_{name}", min_cos=0.999, max_rel_l2=1e-2)
            check(abs(float(comp_refs[7].item()) - float(pt_out[7].item())) / max(abs(float(pt_out[7].item())), 1e-4) < 5e-3,
                  f"MoE Compile CG replay aux mismatch on {name}")
            check_parity(comp_refs[8], pt_out[8], f"moe_c_cg_Yo_{name}", min_cos=0.999, max_rel_l2=1e-2)
            tmc = time_interleaved_abba(cg_a, comp_cg, l2_buf, reps=10, inner=4)
            comp_a_us = tmc["a_median_ms"] * 1000.0
            comp_us = tmc["b_median_ms"] * 1000.0
            comp_spd = comp_us / comp_a_us
            comp_cls = classify_ratio(comp_spd)
            tally_comp[comp_cls] += 1
            del comp_cg

        row = {
            "name": name, "N": N, "D": D, "E": E, "K": K,
            "alien_us": round(a_us, 2),
            "alien_p95_us": round(tm["a_p95_ms"] * 1000.0, 2),
            "pt_cg_us": round(p_us, 2),
            "pt_cg_p95_us": round(tm["b_p95_ms"] * 1000.0, 2),
            "speedup_vs_pt_cg": round(spd, 3),
            "classification_vs_pt_cg": cls,
            "alien_paired_compile_us": round(comp_a_us, 2) if comp_a_us is not None else None,
            "pt_compile_cg_us": round(comp_us, 2) if comp_us is not None else None,
            "speedup_vs_pt_compile_cg": round(comp_spd, 3) if comp_spd is not None else None,
            "classification_vs_pt_compile_cg": comp_cls,
            "inner_replays_per_evict": tm["inner_replays_per_evict"],
            "parity": p_info,
        }
        if cls == "loss" or comp_cls == "loss":
            row["status"] = "Active WIP (optimization in progress)"
        rows.append(row)
        print(f"  {name}: alien={a_us:.1f}us vs pt_cg={p_us:.1f}us ({spd:.2f}x {cls})"
              + (f" | vs compile={comp_us:.1f}us ({comp_spd:.2f}x {comp_cls})" if comp_us else ""), flush=True)
        del cg_a, cg_p
        gc.collect(); torch.cuda.empty_cache()

    out_obj = {
        "schema_version": 1,
        "suite": "h100_m40_moe_gate_dispatch",
        "provenance": prov,
        "summary_vs_pt_cg": tally_cg,
        "summary_vs_pt_compile_cg": tally_comp,
        "shapes": rows,
    }
    p = os.path.join(out_dir, "results_h100_m40_moe_gate_dispatch.json" if compile_ok else "results_h100_m40_moe_gate_dispatch_no_compile_partial.json")
    with open(p, "w") as f:
        json.dump(out_obj, f, indent=2)
    print(f"Wrote {p} (CG={tally_cg}, CompileCG={tally_comp})", flush=True)


# ==============================================================================
# Suite B2-2: bench/ml/embed/results_h100.json (Zero-KV Ragged Varlen Encoder)
# ==============================================================================
def pt_varlen_ref(Q, K, V, cu, scale: float, is_causal: bool):
    B = cu.numel() - 1
    out = torch.empty_like(Q)
    for b in range(B):
        s0, s1 = int(cu[b].item()), int(cu[b + 1].item())
        q = Q[s0:s1].transpose(0, 1).unsqueeze(0)
        k = K[s0:s1].transpose(0, 1).unsqueeze(0)
        v = V[s0:s1].transpose(0, 1).unsqueeze(0)
        o = F.scaled_dot_product_attention(q, k, v, is_causal=is_causal, scale=scale, enable_gqa=True)
        out[s0:s1] = o.squeeze(0).transpose(0, 1)
    return out


def prefix_offsets(lens):
    out = [0]
    acc = 0
    for l in lens:
        acc += l
        out.append(acc)
    return out


def run_suite_embed(lib1, lib2, l2_buf, prov, compile_ok: bool, out_dir: str):
    torch.manual_seed(44); torch.cuda.manual_seed(44)
    print("\n=== Suite B2-2: alien-embed (Hopper sm_90a Zero-KV Varlen) ===", flush=True)
    # 1) Parity + Q/K/V neighbor isolation + adversarial NaN/overflow/subnormal/pool edge cases!
    for is_c, D, Hq, Hkv, lens in [(1, 128, 16, 8, [17, 130, 64, 200]), (0, 64, 16, 16, [65, 196, 33, 128])]:
        cu = torch.tensor(prefix_offsets(lens), device="cuda", dtype=torch.int32)
        tot = sum(lens)
        Q = torch.randn((tot, Hq, D), device="cuda", dtype=torch.bfloat16) * 0.5
        K = torch.randn((tot, Hkv, D), device="cuda", dtype=torch.bfloat16) * 0.5
        V = torch.randn((tot, Hkv, D), device="cuda", dtype=torch.bfloat16) * 0.5
        O = torch.full_like(Q, float("nan"))
        sc = 1.0 / math.sqrt(D)
        check_rc(lib2.alien_h100_embed_varlen_fa_bf16(
            Q.data_ptr(), K.data_ptr(), V.data_ptr(), cu.data_ptr(), O.data_ptr(),
            len(lens), Hq, Hkv, D, tot, max(lens), 0, 0, 0, sc, is_c, 0), f"embed_fa_c{is_c}_D{D}")
        torch.cuda.synchronize()
        ref = pt_varlen_ref(Q, K, V, cu, sc, bool(is_c))
        check_parity(O, ref, f"embed_fa_c{is_c}_D{D}", min_cos=0.9997, max_rel_l2=0.015)

        # Neighbor perturbation of Q, K, AND V in doc 1 -> doc 0 output must have max_diff == 0.0!
        O0_orig = O[:lens[0]].clone()
        Q_mut = Q.clone(); K_mut = K.clone(); V_mut = V.clone()
        s1_a, s1_b = lens[0], lens[0] + lens[1]
        Q_mut[s1_a:s1_b] *= 3.0; K_mut[s1_a:s1_b] = -K_mut[s1_a:s1_b] * 5.0; V_mut[s1_a:s1_b] = float("nan")
        O_mut = torch.full_like(Q, float("nan"))
        check_rc(lib2.alien_h100_embed_varlen_fa_bf16(
            Q_mut.data_ptr(), K_mut.data_ptr(), V_mut.data_ptr(), cu.data_ptr(), O_mut.data_ptr(),
            len(lens), Hq, Hkv, D, tot, max(lens), 0, 0, 0, sc, is_c, 0), "embed_iso_qkv")
        torch.cuda.synchronize()
        check(float((O_mut[:lens[0]] - O0_orig).abs().max().item()) == 0.0, "Cross-doc Q/K/V perturbation leaked!")

        # Pool + L2Norm check (BF16 output, mode 0 = last-token, mode 1 = mean-pool)
        H_flat = O.reshape(tot, Hq * D).contiguous()
        for pm in (0, 1):
            po = torch.full((len(lens), Hq * D), float("nan"), device="cuda", dtype=torch.bfloat16)
            check_rc(lib2.alien_h100_embed_pool_l2norm_bf16(
                H_flat.data_ptr(), cu.data_ptr(), po.data_ptr(), len(lens), Hq * D, tot, pm, 1e-12, 0), f"pool_{pm}")
            torch.cuda.synchronize()
            refs = []
            for b in range(len(lens)):
                s0, s1 = int(cu[b].item()), int(cu[b + 1].item())
                v = H_flat[s1 - 1].float() if pm == 0 else H_flat[s0:s1].float().mean(dim=0)
                refs.append(v / v.norm().clamp(min=1e-12))
            check_parity(po, torch.stack(refs, dim=0), f"embed_pool_m{pm}", min_cos=0.9999, max_rel_l2=0.01)

    # Adversarial attention & pool edge cases:
    # (a) Causal future-V NaN isolation: V[1] = NaN -> query 0 must return V[0] cleanly!
    cu2 = torch.tensor([0, 2], device="cuda", dtype=torch.int32)
    Qz = torch.zeros((2, 1, 64), device="cuda", dtype=torch.bfloat16)
    Kz = torch.zeros((2, 1, 64), device="cuda", dtype=torch.bfloat16)
    Vz = torch.zeros((2, 1, 64), device="cuda", dtype=torch.bfloat16)
    Vz[0] = 1.5; Vz[1] = float("nan")
    Oz = torch.full_like(Qz, float("nan"))
    check_rc(lib2.alien_h100_embed_varlen_fa_bf16(
        Qz.data_ptr(), Kz.data_ptr(), Vz.data_ptr(), cu2.data_ptr(), Oz.data_ptr(),
        1, 1, 1, 64, 2, 2, 0, 0, 0, 0.125, 1, 0), "fa_causal_nan_iso")
    torch.cuda.synchronize()
    check(torch.isfinite(Oz[0]).all().item() and abs(float(Oz[0, 0, 0].float().item()) - 1.5) < 1e-2,
          f"Causal future-V NaN leaked into query 0: {Oz[0,0,0].item()}")
    # (b) V = 2^127 overflow test (2 equal logits -> must return 2^127, not +Inf!)
    Vb = torch.full((2, 1, 64), float(2.0 ** 127), device="cuda", dtype=torch.bfloat16)
    check_rc(lib2.alien_h100_embed_varlen_fa_bf16(
        Qz.data_ptr(), Kz.data_ptr(), Vb.data_ptr(), cu2.data_ptr(), Oz.data_ptr(),
        1, 1, 1, 64, 2, 2, 0, 0, 0, 0.125, 0, 0), "fa_v_max")
    torch.cuda.synchronize()
    check(torch.isfinite(Oz).all().item() and abs(float(Oz[0, 0, 0].float().item()) - float(2.0 ** 127)) / float(2.0 ** 127) < 0.02,
          f"V=2^127 overflowed: {Oz[0,0,0].item()}")
    # (c) Score MMA overflow Q=2^64, K=2^64, scale=2^-126 -> finite & exact!
    Qov = torch.full((2, 1, 64), float(2.0 ** 64), device="cuda", dtype=torch.bfloat16)
    Kov = torch.full((2, 1, 64), float(2.0 ** 64), device="cuda", dtype=torch.bfloat16)
    Vov = torch.full((2, 1, 64), 3.0, device="cuda", dtype=torch.bfloat16)
    check_rc(lib2.alien_h100_embed_varlen_fa_bf16(
        Qov.data_ptr(), Kov.data_ptr(), Vov.data_ptr(), cu2.data_ptr(), Oz.data_ptr(),
        1, 1, 1, 64, 2, 2, 0, 0, 0, float(2.0 ** -126), 0, 0), "fa_score_ovf")
    torch.cuda.synchronize()
    check(torch.isfinite(Oz).all().item() and abs(float(Oz[0, 0, 0].float().item()) - 3.0) < 0.05,
          f"Score overflow fallback failed: {Oz[0,0,0].item()}")
    # (d) Subnormal prob x huge V: logits=[0, -94], V=[0, 2^127] -> ~0.00255!
    Qs = torch.zeros((2, 1, 64), device="cuda", dtype=torch.bfloat16); Qs[:, :, 0] = 1.0
    Ks = torch.zeros((2, 1, 64), device="cuda", dtype=torch.bfloat16); Ks[0, :, 0] = 0.0; Ks[1, :, 0] = -94.0
    Vs = torch.zeros((2, 1, 64), device="cuda", dtype=torch.bfloat16); Vs[1, :, :] = float(2.0 ** 127)
    check_rc(lib2.alien_h100_embed_varlen_fa_bf16(
        Qs.data_ptr(), Ks.data_ptr(), Vs.data_ptr(), cu2.data_ptr(), Oz.data_ptr(),
        1, 1, 1, 64, 2, 2, 0, 0, 0, 1.0, 0, 0), "fa_subnorm_p")
    torch.cuda.synchronize()
    ref_sp = math.exp(-94.0) * (2.0 ** 127)
    check(abs(float(Oz[0, 0, 0].float().item()) - ref_sp) / ref_sp < 0.05,
          f"Subnormal-P x huge-V failed: got {Oz[0,0,0].item()} vs {ref_sp}")
    # (e) FP64 mean-pool underflow test: 2^-133 and 2^18-1 zeros, eps=0 -> 1.0! Plus zero-row eps=0 -> 0.0!
    n_u = 1 << 18
    Hu = torch.zeros((n_u, 1), device="cuda", dtype=torch.bfloat16)
    Hu[0, 0] = float(2.0 ** -133)
    cu_u = torch.tensor([0, n_u], device="cuda", dtype=torch.int32)
    Yu = torch.full((1, 1), float("nan"), device="cuda", dtype=torch.bfloat16)
    check_rc(lib2.alien_h100_embed_pool_l2norm_bf16(Hu.data_ptr(), cu_u.data_ptr(), Yu.data_ptr(), 1, 1, n_u, 1, 0.0, 0), "pool_underflow")
    torch.cuda.synchronize()
    check(abs(float(Yu[0, 0].float().item()) - 1.0) < 1e-2, f"Pool FP64 underflow failed: {Yu[0,0].item()}")
    Hu[0, 0] = 0.0
    check_rc(lib2.alien_h100_embed_pool_l2norm_bf16(Hu.data_ptr(), cu_u.data_ptr(), Yu.data_ptr(), 1, 1, n_u, 1, 0.0, 0), "pool_zero")
    torch.cuda.synchronize()
    check(float(Yu[0, 0].float().item()) == 0.0, f"Pool zero-row eps=0 failed: {Yu[0,0].item()}")
    # (f) Negative Q*K^T MMA overflow: Q=[2^64,0..], K0=K1=[-2^64,0..], V=1.0, scale=2^-126 -> 1.0 (NOT 0.0!)
    Qn = torch.zeros((2, 1, 64), device="cuda", dtype=torch.bfloat16); Qn[:, :, 0] = float(2.0 ** 64)
    Kn = torch.zeros((2, 1, 64), device="cuda", dtype=torch.bfloat16); Kn[:, :, 0] = -float(2.0 ** 64)
    Vn = torch.ones((2, 1, 64), device="cuda", dtype=torch.bfloat16)
    check_rc(lib2.alien_h100_embed_varlen_fa_bf16(
        Qn.data_ptr(), Kn.data_ptr(), Vn.data_ptr(), cu2.data_ptr(), Oz.data_ptr(),
        1, 1, 1, 64, 2, 2, 0, 0, 0, float(2.0 ** -126), 0, 0), "fa_neg_score_ovf")
    torch.cuda.synchronize()
    check(abs(float(Oz[0, 0, 0].float().item()) - 1.0) < 0.05, f"Negative score overflow failed: {Oz[0,0,0].item()}")
    # (g) Cross-tile alpha underflow: D=64, 64 keys at score -104 with V=2^127 + 1 key at score 0 with V=0 -> ~7.42e-6!
    cu65 = torch.tensor([0, 65], device="cuda", dtype=torch.int32)
    Q65 = torch.zeros((65, 1, 64), device="cuda", dtype=torch.bfloat16); Q65[:, :, 0] = 1.0
    K65 = torch.zeros((65, 1, 64), device="cuda", dtype=torch.bfloat16); K65[:64, :, 0] = -104.0; K65[64, :, 0] = 0.0
    V65 = torch.zeros((65, 1, 64), device="cuda", dtype=torch.bfloat16); V65[:64, :, :] = float(2.0 ** 127)
    O65 = torch.full_like(Q65, float("nan"))
    check_rc(lib2.alien_h100_embed_varlen_fa_bf16(
        Q65.data_ptr(), K65.data_ptr(), V65.data_ptr(), cu65.data_ptr(), O65.data_ptr(),
        1, 1, 1, 64, 65, 65, 0, 0, 0, 1.0, 0, 0), "fa_cross_tile_ufl")
    torch.cuda.synchronize()
    ref_ct = 64.0 * math.exp(-104.0) * (2.0 ** 127)
    check(abs(float(O65[0, 0, 0].float().item()) - ref_ct) / ref_ct < 0.05, f"Cross-tile alpha underflow failed: {O65[0,0,0].item()} vs {ref_ct}")
    # (h) BF16 rounding overflow on 15 uniform V = BF16_MAX tokens -> finite BF16_MAX (NOT +Inf!)
    cu15 = torch.tensor([0, 15], device="cuda", dtype=torch.int32)
    Q15 = torch.zeros((15, 1, 64), device="cuda", dtype=torch.bfloat16)
    K15 = torch.zeros((15, 1, 64), device="cuda", dtype=torch.bfloat16)
    bf16_max = torch.tensor(0x7F7F, dtype=torch.uint16).view(torch.bfloat16).item()
    V15 = torch.full((15, 1, 64), bf16_max, device="cuda", dtype=torch.bfloat16)
    O15 = torch.full_like(Q15, float("nan"))
    check_rc(lib2.alien_h100_embed_varlen_fa_bf16(
        Q15.data_ptr(), K15.data_ptr(), V15.data_ptr(), cu15.data_ptr(), O15.data_ptr(),
        1, 1, 1, 64, 15, 15, 0, 0, 0, 0.125, 0, 0), "fa_15_bf16max")
    torch.cuda.synchronize()
    check(torch.isfinite(O15).all().item() and float(O15[0, 0, 0].float().item()) == bf16_max, f"15x BF16_MAX overflowed: {O15[0,0,0].item()}")
    # (i) Strict causal prefix bit-isolation including adversarial QK cancellation [2^30, 1, -2^30] at dims (0, 17, 32)!
    cu3 = torch.tensor([0, 3], device="cuda", dtype=torch.int32)
    Q3 = torch.zeros((3, 1, 64), device="cuda", dtype=torch.bfloat16)
    K3 = torch.zeros((3, 1, 64), device="cuda", dtype=torch.bfloat16)
    Q3[1, 0, 0] = 2.0 ** 15; Q3[1, 0, 17] = 1.0; Q3[1, 0, 32] = -(2.0 ** 15)
    K3[0, 0, 0] = 2.0 ** 15; K3[0, 0, 17] = 1.0; K3[0, 0, 32] = 2.0 ** 15
    V3a = torch.zeros((3, 1, 64), device="cuda", dtype=torch.bfloat16); V3a[0] = 1.0
    V3b = V3a.clone(); V3b[2] = float("nan")
    O3a = torch.empty_like(Q3); O3b = torch.empty_like(Q3)
    check_rc(lib2.alien_h100_embed_varlen_fa_bf16(Q3.data_ptr(), K3.data_ptr(), V3a.data_ptr(), cu3.data_ptr(), O3a.data_ptr(), 1, 1, 1, 64, 3, 3, 0, 0, 0, 1.0, 1, 0), "fa_iso_a")
    check_rc(lib2.alien_h100_embed_varlen_fa_bf16(Q3.data_ptr(), K3.data_ptr(), V3b.data_ptr(), cu3.data_ptr(), O3b.data_ptr(), 1, 1, 1, 64, 3, 3, 0, 0, 0, 1.0, 1, 0), "fa_iso_b")
    torch.cuda.synchronize()
    check(torch.equal(O3a[:2].view(torch.uint16), O3b[:2].view(torch.uint16)) and torch.isnan(O3b[2]).all().item(),
          f"Strict causal prefix bit-isolation failed on [2^30,1,-2^30]: row1 {O3a[1,0,0].item()} vs {O3b[1,0,0].item()}")
    # (i2) Subnormal-P [0,-96] with V=[0,1024], post-norm underflow (512x 0 + 1x -87, V[512]=1024), AND reachable NaN at [0,-1024] with V=[1,NaN]!
    Qs = torch.zeros((2, 1, 64), device="cuda", dtype=torch.bfloat16); Qs[:, :, 0] = 1.0
    Ks96 = torch.zeros((2, 1, 64), device="cuda", dtype=torch.bfloat16); Ks96[1, :, 0] = -96.0
    Vs96 = torch.zeros((2, 1, 64), device="cuda", dtype=torch.bfloat16); Vs96[1, :, :] = 1024.0
    Os96 = torch.zeros_like(Qs)
    check_rc(lib2.alien_h100_embed_varlen_fa_bf16(Qs.data_ptr(), Ks96.data_ptr(), Vs96.data_ptr(), cu2.data_ptr(), Os96.data_ptr(), 1, 1, 1, 64, 2, 2, 0, 0, 0, 1.0, 0, 0), "fa_subp96")
    cu513 = torch.tensor([0, 513], device="cuda", dtype=torch.int32)
    Q513 = torch.zeros((513, 1, 64), device="cuda", dtype=torch.bfloat16); Q513[:, :, 0] = 1.0
    K513 = torch.zeros((513, 1, 64), device="cuda", dtype=torch.bfloat16); K513[512, :, 0] = -87.0
    V513 = torch.zeros((513, 1, 64), device="cuda", dtype=torch.bfloat16); V513[512, :, :] = 1024.0
    O513 = torch.zeros_like(Q513)
    check_rc(lib2.alien_h100_embed_varlen_fa_bf16(Q513.data_ptr(), K513.data_ptr(), V513.data_ptr(), cu513.data_ptr(), O513.data_ptr(), 1, 1, 1, 64, 513, 513, 0, 0, 0, 1.0, 0, 0), "fa_postnorm513")
    Ks1k = torch.zeros((2, 1, 64), device="cuda", dtype=torch.bfloat16); Ks1k[1, :, 0] = -1024.0
    Vs1k = torch.zeros((2, 1, 64), device="cuda", dtype=torch.bfloat16); Vs1k[0, :, :] = 1.0; Vs1k[1, :, :] = float("nan")
    Os1k = torch.zeros_like(Qs)
    check_rc(lib2.alien_h100_embed_varlen_fa_bf16(Qs.data_ptr(), Ks1k.data_ptr(), Vs1k.data_ptr(), cu2.data_ptr(), Os1k.data_ptr(), 1, 1, 1, 64, 2, 2, 0, 0, 0, 1.0, 0, 0), "fa_nan1024")
    torch.cuda.synchronize()
    ref96 = 1024.0 * math.exp(-96.0)
    ref513 = (1024.0 * math.exp(-87.0)) / 512.0
    check(float(Os96[0, 0, 0].float().item()) > 0.0 and abs(float(Os96[0, 0, 0].float().item()) - ref96) / ref96 < 0.05,
          f"[0,-96] V=1024 lost representable BF16 output: {Os96[0,0,0].item()} vs {ref96}")
    check(float(O513[0, 0, 0].float().item()) > 0.0 and abs(float(O513[0, 0, 0].float().item()) - ref513) / ref513 < 0.05,
          f"512x0 + -87 V=1024 post-norm underflow failed: {O513[0,0,0].item()} vs {ref513}")
    check(torch.isnan(Os1k).all().item(), f"[0,-1024] V=[1,NaN] suppressed reachable NaN: {Os1k[0,0,0].item()}")
    # (j) Malformed cu_seqlens fail-closed: non-monotonic [0,4,2,7], over-max_seqlen [0,65], AND partial [1,2,3] (T=4) -> ALL rows NaN!
    Q6 = torch.zeros((6, 1, 64), device="cuda", dtype=torch.bfloat16); O6 = torch.zeros_like(Q6)
    cu_nm = torch.tensor([0, 4, 2, 7], device="cuda", dtype=torch.int32)
    check_rc(lib2.alien_h100_embed_varlen_fa_bf16(Q6.data_ptr(), Q6.data_ptr(), Q6.data_ptr(), cu_nm.data_ptr(), O6.data_ptr(), 3, 1, 1, 64, 6, 6, 0, 0, 0, 0.125, 1, 0), "fa_bad_nm")
    O65.zero_()
    check_rc(lib2.alien_h100_embed_varlen_fa_bf16(Q65.data_ptr(), K65.data_ptr(), V65.data_ptr(), cu65.data_ptr(), O65.data_ptr(), 1, 1, 1, 64, 65, 64, 0, 0, 0, 0.125, 0, 0), "fa_bad_ms")
    Q4p = torch.zeros((4, 1, 64), device="cuda", dtype=torch.bfloat16); O4p = torch.zeros_like(Q4p)
    cu_part = torch.tensor([1, 2, 3], device="cuda", dtype=torch.int32)
    check_rc(lib2.alien_h100_embed_varlen_fa_bf16(Q4p.data_ptr(), Q4p.data_ptr(), Q4p.data_ptr(), cu_part.data_ptr(), O4p.data_ptr(), 2, 1, 1, 64, 4, 4, 0, 0, 0, 0.125, 0, 0), "fa_bad_part")
    # Overlap (-3) and stride extent overflow (-1) checks on FA & Pool
    check(lib2.alien_h100_embed_varlen_fa_bf16(Q3.data_ptr(), K3.data_ptr(), V3a.data_ptr(), cu3.data_ptr(), Q3.data_ptr(), 1, 1, 1, 64, 3, 3, 0, 0, 0, 1.0, 1, 0) == -3, "FA O==Q overlap not rejected")
    check(lib2.alien_h100_embed_varlen_fa_bf16(Q3.data_ptr(), K3.data_ptr(), V3a.data_ptr(), cu3.data_ptr(), O3a.data_ptr(), 1, 1, 1, 64, 3, 3, (1 << 63) - 1, 0, 0, 1.0, 1, 0) == -1, "FA INT64_MAX stride not rejected")
    torch.cuda.synchronize()
    check(torch.isnan(O6).all().item() and torch.isnan(O65).all().item() and torch.isnan(O4p).all().item(), "Malformed cu_seqlens did not fail-closed on all rows!")
    # (k) FP64 fallback -Inf at token 0 + finite token 1 -> V[1] (NOT NaN!), and Pool F.normalize small-norm + NaN norm propagation (eps=1e-6 and eps=0.0)!
    Km = torch.zeros((2, 1, 64), device="cuda", dtype=torch.bfloat16); Km[0, :, 0] = float("-inf"); Km[1, :, 0] = 0.0
    Qm = torch.zeros((2, 1, 64), device="cuda", dtype=torch.bfloat16); Qm[:, :, 0] = 1.0
    Vm = torch.zeros((2, 1, 64), device="cuda", dtype=torch.bfloat16); Vm[1, :, :] = 2.5
    check_rc(lib2.alien_h100_embed_varlen_fa_bf16(Qm.data_ptr(), Km.data_ptr(), Vm.data_ptr(), cu2.data_ptr(), Oz.data_ptr(), 1, 1, 1, 64, 2, 2, 0, 0, 0, 1.0, 0, 0), "fa_neginf0")
    Hsm = torch.zeros((1, 8), device="cuda", dtype=torch.bfloat16); Hsm[0, 0] = 1e-4
    Ysm = torch.empty((1, 8), device="cuda", dtype=torch.bfloat16)
    cu1 = torch.tensor([0, 1], device="cuda", dtype=torch.int32)
    check_rc(lib2.alien_h100_embed_pool_l2norm_bf16(Hsm.data_ptr(), cu1.data_ptr(), Ysm.data_ptr(), 1, 8, 1, 0, 1e-6, 0), "pool_fnorm_small")
    Hnan = torch.zeros((1, 8), device="cuda", dtype=torch.bfloat16); Hnan[0, 0] = float("nan"); Hnan[0, 1] = 1.0
    Ynan1 = torch.zeros((1, 8), device="cuda", dtype=torch.bfloat16)
    Ynan0 = torch.zeros((1, 8), device="cuda", dtype=torch.bfloat16)
    check_rc(lib2.alien_h100_embed_pool_l2norm_bf16(Hnan.data_ptr(), cu1.data_ptr(), Ynan1.data_ptr(), 1, 8, 1, 0, 1e-6, 0), "pool_nan_eps")
    check_rc(lib2.alien_h100_embed_pool_l2norm_bf16(Hnan.data_ptr(), cu1.data_ptr(), Ynan0.data_ptr(), 1, 8, 1, 0, 0.0, 0), "pool_nan_eps0")
    check(lib2.alien_h100_embed_pool_l2norm_bf16(Hsm.data_ptr(), cu1.data_ptr(), Hsm.data_ptr(), 1, 8, 1, 0, 1e-6, 0) == -3, "Pool Y==H overlap not rejected")
    torch.cuda.synchronize()
    check(abs(float(Oz[0, 0, 0].float().item()) - 2.5) < 0.05, f"-Inf token0 fallback failed: {Oz[0,0,0].item()}")
    check(abs(float(Ysm[0, 0].float().item()) - 1.0) < 0.02, f"Pool F.normalize max(||v||, eps) failed: {Ysm[0,0].item()}")
    check(torch.isnan(Ynan1).all().item() and torch.isnan(Ynan0).all().item(), f"Pool [NaN,1] did not propagate NaN: eps=1e-6->{Ynan1[0,:2]}, eps=0->{Ynan0[0,:2]}")
    # (i3) Causal prefix bit-exactness across D=128 BC=32 tile boundary (32 tokens vs 33 tokens:
    #      logits [0, ..., 0, -0.00555419921875], V[0,0]=16.125, V[1,0]=16.25; appending token 33 must not perturb O[:32]!)
    #      PLUS B=1025 (>1024 O(B) d_bad validator path) sanity check!
    cu32 = torch.tensor([0, 32], device="cuda", dtype=torch.int32)
    cu33 = torch.tensor([0, 33], device="cuda", dtype=torch.int32)
    Q33 = torch.zeros((33, 1, 128), device="cuda", dtype=torch.bfloat16); Q33[31, :, 0] = 1.0
    K33 = torch.zeros((33, 1, 128), device="cuda", dtype=torch.bfloat16); K33[31, :, 0] = -0.00555419921875
    V33 = torch.zeros((33, 1, 128), device="cuda", dtype=torch.bfloat16); V33[0, :, 0] = 16.125; V33[1, :, 0] = 16.25
    O32 = torch.empty((32, 1, 128), device="cuda", dtype=torch.bfloat16)
    O33 = torch.empty((33, 1, 128), device="cuda", dtype=torch.bfloat16)
    check_rc(lib2.alien_h100_embed_varlen_fa_bf16(Q33[:32].contiguous().data_ptr(), K33[:32].contiguous().data_ptr(), V33[:32].contiguous().data_ptr(), cu32.data_ptr(), O32.data_ptr(), 1, 1, 1, 128, 32, 32, 0, 0, 0, 1.0, 1, 0), "fa_tile_b32")
    check_rc(lib2.alien_h100_embed_varlen_fa_bf16(Q33.data_ptr(), K33.data_ptr(), V33.data_ptr(), cu33.data_ptr(), O33.data_ptr(), 1, 1, 1, 128, 33, 33, 0, 0, 0, 1.0, 1, 0), "fa_tile_b33")
    cu1025 = torch.arange(0, 1026, device="cuda", dtype=torch.int32)
    Q1025 = torch.ones((1025, 1, 64), device="cuda", dtype=torch.bfloat16)
    O1025 = torch.empty_like(Q1025)
    check_rc(lib2.alien_h100_embed_varlen_fa_bf16(Q1025.data_ptr(), Q1025.data_ptr(), Q1025.data_ptr(), cu1025.data_ptr(), O1025.data_ptr(), 1025, 1, 1, 64, 1025, 1, 0, 0, 0, 0.125, 1, 0), "fa_b1025_valid")
    cu1025_bad = cu1025.clone(); cu1025_bad[1025] = 1024
    O1025_bad = torch.zeros_like(Q1025)
    check_rc(lib2.alien_h100_embed_varlen_fa_bf16(Q1025.data_ptr(), Q1025.data_ptr(), Q1025.data_ptr(), cu1025_bad.data_ptr(), O1025_bad.data_ptr(), 1025, 1, 1, 64, 1025, 1, 0, 0, 0, 0.125, 1, 0), "fa_b1025_bad")
    cu1024 = torch.zeros((1025,), device="cuda", dtype=torch.int32)
    cu1024[1:] = torch.arange(256, 256 + 1024, device="cuda", dtype=torch.int32)
    Q1024 = torch.ones((256 + 1023, 1, 64), device="cuda", dtype=torch.bfloat16)
    O1024 = torch.empty_like(Q1024)
    check_rc(lib2.alien_h100_embed_varlen_fa_bf16(Q1024.data_ptr(), Q1024.data_ptr(), Q1024.data_ptr(), cu1024.data_ptr(), O1024.data_ptr(), 1024, 1, 1, 64, 256 + 1023, 256, 0, 0, 0, 0.125, 1, 0), "fa_b1024_skew")
    torch.cuda.synchronize()
    check(torch.equal(O32.view(torch.uint16), O33[:32].view(torch.uint16)), f"D=128 BC=32 causal suffix perturbed O[31,0]: len32={O32[31,0,0].item()} vs len33={O33[31,0,0].item()}")
    check(torch.allclose(O1024.float(), torch.ones_like(O1024, dtype=torch.float32), atol=1e-2), "B=1024 skewed O(B) prepass path failed")
    check(torch.allclose(O1025.float(), torch.ones_like(O1025, dtype=torch.float32), atol=1e-2), "B=1025 valid O(B) d_bad path failed")
    check(torch.isnan(O1025_bad).all().item(), "B=1025 malformed cu_seqlens did not fail-closed to NaN")
    print("  [PASS] B2-2 Embed parity + all adversarial gates (neg-QK ovf, [0,-96], 512x0+-87, [0,-1024]+NaN, [2^30,1,-2^30] & 32vs33 causal bit-iso, B=1025 O(B) cu, overlap -3, Pool NaN)", flush=True)

    workloads = [
        ("Text-200",               "Qwen/Qwen3-Embedding-0.6B",                  28, 1024, 16,  8, 128, 3072, 1, 0, [200] * 512),
        ("Text-Mixed",             "Qwen/Qwen3-Embedding-0.6B",                  28, 1024, 16,  8, 128, 3072, 1, 0, [16 + ((i * 37) % 497) for i in range(512)]),
        ("Text-450",               "Qwen/Qwen3-Embedding-0.6B",                  28, 1024, 16,  8, 128, 3072, 1, 0, [450] * 256),
        ("Long-Stress",            "Qwen/Qwen3-Embedding-0.6B",                  28, 1024, 16,  8, 128, 3072, 1, 0, [128 + ((i * 197) % 1921) for i in range(128)]),
        ("Vision-SigLIP2",         "google/siglip2-so400m-synthetic-proxy-dh64", 27, 1152, 16, 16,  64, 4304, 0, 1, [729] * 64),
        ("Multimodal-Qwen3-VL-8B", "Qwen/Qwen3-VL-8B-Instruct",                  36, 4096, 32,  8, 128, 12288, 1, 0, [340 + ((i * 173) % 700) for i in range(64)]),
    ]
    results = []
    tally_pad = {"win": 0, "tie": 0, "loss": 0}
    tally_srt = {"win": 0, "tie": 0, "loss": 0}
    tally_comp = {"win": 0, "tie": 0, "loss": 0}

    for wname, model, L, d_m, Hq, Hkv, Dh, ffn, is_c, pmode, lens in workloads:
        B = len(lens)
        offs = prefix_offsets(lens)
        tot = offs[-1]
        max_s = max(lens)
        cu = torch.tensor(offs, device="cuda", dtype=torch.int32)
        sc = 1.0 / math.sqrt(Dh)

        X_rag = torch.randn((tot, d_m), device="cuda", dtype=torch.bfloat16) * 0.1
        w_ln1 = torch.ones((d_m,), device="cuda", dtype=torch.bfloat16)
        w_ln2 = torch.ones((d_m,), device="cuda", dtype=torch.bfloat16)
        w_qkv = torch.randn((d_m, (Hq + 2 * Hkv) * Dh), device="cuda", dtype=torch.bfloat16) * (1.0 / math.sqrt(d_m))
        w_o   = torch.randn((Hq * Dh, d_m), device="cuda", dtype=torch.bfloat16) * (1.0 / math.sqrt(Hq * Dh))
        w_gu  = torch.randn((d_m, 2 * ffn), device="cuda", dtype=torch.bfloat16) * (1.0 / math.sqrt(d_m))
        w_dn  = torch.randn((ffn, d_m), device="cuda", dtype=torch.bfloat16) * (1.0 / math.sqrt(ffn))

        h_a = torch.empty_like(X_rag)
        xn_a = torch.empty_like(X_rag)
        qkv_a = torch.empty((tot, (Hq + 2 * Hkv) * Dh), device="cuda", dtype=torch.bfloat16)
        ao_a = torch.empty((tot, Hq, Dh), device="cuda", dtype=torch.bfloat16)
        proj_a = torch.empty_like(X_rag)
        gu_a = torch.empty((tot, 2 * ffn), device="cuda", dtype=torch.bfloat16)
        sw_a = torch.empty((tot, ffn), device="cuda", dtype=torch.bfloat16)
        dn_a = torch.empty_like(X_rag)
        pool_a = torch.empty((B, d_m), device="cuda", dtype=torch.bfloat16)

        q_sz = Hq * Dh
        kv_sz = Hkv * Dh
        qkv_stride = q_sz + 2 * kv_sz
        q_ptr = qkv_a.data_ptr()
        k_ptr = q_ptr + q_sz * 2
        v_ptr = q_ptr + (q_sz + kv_sz) * 2

        def alien_pass():
            st = cur_stream()
            h_a.copy_(X_rag)
            for _ in range(L):
                check_rc(lib2.alien_h100_rmsnorm_bf16(h_a.data_ptr(), w_ln1.data_ptr(), xn_a.data_ptr(), tot, d_m, 1e-6, st), "em_ln1")
                torch.mm(xn_a, w_qkv, out=qkv_a)
                check_rc(lib2.alien_h100_embed_varlen_fa_bf16(
                    q_ptr, k_ptr, v_ptr, cu.data_ptr(), ao_a.data_ptr(),
                    B, Hq, Hkv, Dh, tot, max_s, qkv_stride, qkv_stride, qkv_stride, sc, is_c, st), "em_fa")
                torch.mm(ao_a.view(tot, Hq * Dh), w_o, out=proj_a)
                check_rc(lib2.alien_h100_add_rmsnorm_bf16(h_a.data_ptr(), proj_a.data_ptr(), w_ln2.data_ptr(), xn_a.data_ptr(), tot, d_m, 1e-6, st), "em_ln2")
                torch.mm(xn_a, w_gu, out=gu_a)
                check_rc(lib1.alien_h100_swiglu_fwd(gu_a.data_ptr(), 0, sw_a.data_ptr(), tot, ffn, 0, 0, st), "em_sw")
                torch.mm(sw_a, w_dn, out=dn_a)
                h_a.add_(dn_a)
            check_rc(lib2.alien_h100_embed_pool_l2norm_bf16(h_a.data_ptr(), cu.data_ptr(), pool_a.data_ptr(), B, d_m, tot, pmode, 1e-12, st), "em_pool")

        def make_pt_padded_pass(doc_order, chunk_bs: int):
            """Repacks exact original documents by doc_order (O(N) prefix), masks mean-pool by exact l_i!"""
            chunks = []
            out_buf = torch.empty((B, d_m), device="cuda", dtype=torch.bfloat16)
            for st in range(0, B, chunk_bs):
                sub_ids = doc_order[st:st + chunk_bs]
                sub_lens = [lens[di] for di in sub_ids]
                ms = max(sub_lens)
                cb = len(sub_ids)
                xp = torch.zeros((cb, ms, d_m), device="cuda", dtype=torch.bfloat16)
                for j, di in enumerate(sub_ids):
                    s0, s1 = offs[di], offs[di + 1]
                    xp[j, :s1 - s0] = X_rag[s0:s1]
                need_mask = (min(sub_lens) != max(sub_lens))
                mask = None
                idx = torch.arange(ms, device="cuda")
                sub_t = torch.tensor(sub_lens, device="cuda")
                valid_tok = (idx.unsqueeze(0) < sub_t.unsqueeze(1))  # [cb, ms]
                # For right-padded causal attention, valid queries q < seq_len can NEVER attend to
                # padding keys k >= seq_len (k > q), so pass mask=None & is_causal=True to unlock FA2/cuDNN SDPA!
                if need_mask and not is_c:
                    mask = valid_tok[:, None, None, :].expand(cb, 1, ms, ms)
                idx_last = (sub_t - 1).to(torch.long)
                row_idx = torch.arange(cb, device="cuda", dtype=torch.long)
                v_mask_f = valid_tok.unsqueeze(-1).to(torch.float32)
                inv_len = (1.0 / sub_t.to(torch.float32)).unsqueeze(-1)
                chunks.append((xp, mask, idx_last, row_idx, v_mask_f, inv_len, st, cb))

            def layer_step(h, mask):
                cb_s, ms, _ = h.shape
                xn = F.rms_norm(h, (d_m,), w_ln1, 1e-6)
                qkv = torch.matmul(xn, w_qkv)
                q = qkv[..., :q_sz].view(cb_s, ms, Hq, Dh).transpose(1, 2)
                k = qkv[..., q_sz:q_sz + kv_sz].view(cb_s, ms, Hkv, Dh).transpose(1, 2)
                v = qkv[..., q_sz + kv_sz:].view(cb_s, ms, Hkv, Dh).transpose(1, 2)
                ao = F.scaled_dot_product_attention(q, k, v, attn_mask=mask, is_causal=(bool(is_c) and mask is None), scale=sc, enable_gqa=True)
                ao = ao.transpose(1, 2).reshape(cb_s, ms, Hq * Dh)
                h = h + torch.matmul(ao, w_o)
                xn2 = F.rms_norm(h, (d_m,), w_ln2, 1e-6)
                gu = torch.matmul(xn2, w_gu)
                g, u = gu.chunk(2, dim=-1)
                return h + torch.matmul(F.silu(g) * u, w_dn)

            def run_fn(lfn=layer_step):
                for xp, mask, idx_last, row_idx, v_mask_f, inv_len, st, cb in chunks:
                    h = xp.clone()
                    for _ in range(L):
                        h = lfn(h, mask)
                    if pmode == 0:
                        pv = h[row_idx, idx_last].float()
                    else:
                        pv = (h.float() * v_mask_f).sum(dim=1) * inv_len
                    out_buf[st:st + cb] = F.normalize(pv, p=2, dim=-1, eps=1e-12).to(torch.bfloat16)
                return out_buf
            return run_fn, layer_step, out_buf

        chunk_bs = 64 if d_m < 2048 else 16
        orig_order = list(range(B))
        order_srt = sorted(orig_order, key=lambda i: lens[i])
        inv_srt = torch.empty((B,), device="cuda", dtype=torch.long)
        inv_srt[torch.tensor(order_srt, device="cuda", dtype=torch.long)] = torch.arange(B, device="cuda", dtype=torch.long)

        pt_pad_fn, _, pt_pad_out = make_pt_padded_pass(orig_order, chunk_bs)
        # For ragged workloads, also check smaller sorted bucket size (chunk_bs//2) and pick the faster sorted baseline!
        srt_bs = chunk_bs
        pt_srt_fn, pt_srt_layer, pt_srt_out = make_pt_padded_pass(order_srt, srt_bs)
        if min(lens) != max(lens) and chunk_bs >= 32:
            alt_fn, alt_layer, alt_out = make_pt_padded_pass(order_srt, chunk_bs // 2)
            cg_s1 = capture_cg(pt_srt_fn, warmup=1)
            cg_s2 = capture_cg(alt_fn, warmup=1)
            t_pick = time_interleaved_abba(cg_s1, cg_s2, l2_buf, reps=3, inner=1)
            if t_pick["b_median_ms"] < t_pick["a_median_ms"]:
                srt_bs = chunk_bs // 2
                pt_srt_fn, pt_srt_layer, pt_srt_out = alt_fn, alt_layer, alt_out
            del cg_s1, cg_s2

        alien_pass()
        torch.cuda.synchronize()
        ref_pad = pt_pad_fn().clone()
        ref_srt = pt_srt_fn().clone()
        torch.cuda.synchronize()
        p_info = check_parity(pool_a, ref_pad, f"embed_e2e_pad_{wname}", min_cos=0.995, max_rel_l2=0.10)
        p_srt_info = check_parity(pool_a, ref_srt[inv_srt], f"embed_e2e_srt_{wname}", min_cos=0.995, max_rel_l2=0.10)

        cg_a = capture_cg(alien_pass, warmup=2, verify_out=pool_a, verify_ref=ref_pad, verify_label=f"em_a_{wname}")
        cg_p = capture_cg(pt_pad_fn, warmup=2, verify_out=pt_pad_out, verify_ref=ref_pad, verify_label=f"em_p_{wname}")
        cg_s = capture_cg(pt_srt_fn, warmup=2, verify_out=pt_srt_out, verify_ref=ref_srt, verify_label=f"em_s_{wname}")
        t_pad = time_interleaved_abba(cg_a, cg_p, l2_buf, reps=6, inner=1)
        t_srt = time_interleaved_abba(cg_a, cg_s, l2_buf, reps=6, inner=1)

        comp_ms = None
        comp_a_ms = None
        comp_spd = None
        comp_cls = None
        if compile_ok:
            torch._dynamo.reset()
            comp_layer = torch.compile(pt_srt_layer, options={"max_autotune": False})
            comp_run = lambda: pt_srt_fn(comp_layer)
            y_c = comp_run().clone()
            torch.cuda.synchronize()
            check_parity(y_c, ref_srt, f"embed_comp_{wname}", min_cos=0.995, max_rel_l2=0.10)
            cg_sc = capture_cg(comp_run, warmup=2, verify_out=pt_srt_out, verify_ref=ref_srt, verify_label=f"em_sc_{wname}")
            t_sc = time_interleaved_abba(cg_a, cg_sc, l2_buf, reps=5, inner=1)
            comp_a_ms = t_sc["a_median_ms"]
            comp_ms = t_sc["b_median_ms"]
            comp_spd = comp_ms / comp_a_ms
            comp_cls = classify_ratio(comp_spd)
            tally_comp[comp_cls] += 1
            del cg_sc

        a_ms = t_pad["a_median_ms"]
        a_srt_ms = t_srt["a_median_ms"]
        p_ms = t_pad["b_median_ms"]
        s_ms = t_srt["b_median_ms"]
        spd_pad = p_ms / a_ms
        spd_srt = s_ms / a_srt_ms
        c_pad = classify_ratio(spd_pad)
        c_srt = classify_ratio(spd_srt)
        tally_pad[c_pad] += 1
        tally_srt[c_srt] += 1

        rec = {
            "workload": wname, "model_architecture_template": model, "docs_per_pass": B, "tokens_per_pass": tot,
            "sorted_chunk_bs": srt_bs,
            "alien_embed": {"ms": round(a_ms, 3), "qps": round(B * 1000.0 / a_ms, 1), "tok_per_sec": round(tot * 1000.0 / a_ms, 0), "kv_cache_bytes": 0},
            "alien_paired_sorted_ms": round(a_srt_ms, 3),
            "pytorch_hf_padded_cg": {"ms": round(p_ms, 3), "qps": round(B * 1000.0 / p_ms, 1), "tok_per_sec": round(tot * 1000.0 / p_ms, 0)},
            "pytorch_sorted_cg": {"ms": round(s_ms, 3), "qps": round(B * 1000.0 / s_ms, 1), "tok_per_sec": round(tot * 1000.0 / s_ms, 0)},
            "pytorch_sorted_compile_cg": ({"ms": round(comp_ms, 3), "alien_paired_ms": round(comp_a_ms, 3), "speedup_x": round(comp_spd, 3), "classification": comp_cls} if comp_ms is not None else None),
            "speedup_vs_pytorch_padded_cg": round(spd_pad, 3),
            "speedup_vs_pytorch_sorted_cg": round(spd_srt, 3),
            "classification_vs_padded": c_pad,
            "classification_vs_sorted": c_srt,
            "inner_replays_per_evict": 1,
            "parity_vs_padded": p_info,
            "parity_vs_sorted": p_srt_info,
        }
        if wname == "Vision-SigLIP2":
            rec["proxy_note"] = "Synthetic Dh=64 proxy (true SigLIP2-SO400M uses Dh=72)."
        if c_pad == "loss" or c_srt == "loss" or comp_cls == "loss":
            rec["status"] = "Active WIP (optimization in progress)"
        results.append(rec)
        print(f"  {wname}: alien={a_ms:.2f}ms ({rec['alien_embed']['qps']:.0f} QPS) vs pt_pad={p_ms:.2f}ms ({spd_pad:.2f}x {c_pad}) | vs pt_sorted(bs={srt_bs})={s_ms:.2f}ms ({spd_srt:.2f}x {c_srt})"
              + (f" | vs compile={comp_ms:.2f}ms ({comp_spd:.2f}x {comp_cls})" if comp_ms else ""), flush=True)
        del cg_a, cg_p, cg_s, X_rag, h_a, xn_a, qkv_a, ao_a, proj_a, gu_a, sw_a, dn_a
        gc.collect(); torch.cuda.empty_cache()

    os.makedirs(os.path.join(out_dir, "embed"), exist_ok=True)
    out_obj = {
        "benchmark": "alien-embed-h100",
        "benchmark_scope": "synthetic_block_stack_matched_seq_dist",
        "provenance": prov,
        "precision": "bfloat16",
        "baselines_note": (
            "Synthetic shared-weight RMSNorm/SwiGLU block-stack matching layer count, dimensions (Vision-SigLIP2 uses synthetic Dh=64 proxy vs model Dh=72), and ragged length distribution. Causal right-padded baselines pass is_causal=True with attn_mask=None to unlock native FA2/cuDNN SDPA. vLLM is not installed in this H100 environment; comparisons are live interleaved A-B-B-A vs PyTorch HF-padded CG, tuned-bucket exact-repacked length-sorted CG, and torch.compile sorted CG."
            if compile_ok else
            "PARTIAL NO-COMPILE MODE (--allow-no-compile): torch.compile sorted CG comparator omitted; only PyTorch HF-padded CG and length-sorted CG ran."
        ),
        "summary_vs_padded_cg": tally_pad,
        "summary_vs_sorted_cg": tally_srt,
        "summary_vs_sorted_compile_cg": tally_comp,
        "offline_workloads": results,
    }
    p = os.path.join(out_dir, "embed", "results_h100.json" if compile_ok else "results_h100_no_compile_partial.json")
    with open(p, "w") as f:
        json.dump(out_obj, f, indent=2)
    print(f"Wrote {p} (vs_pad={tally_pad}, vs_sorted={tally_srt})", flush=True)


# ==============================================================================
# W4A16 / W8A16 Quant Helpers & Full Llama-3 Block Runners (Suites B2-3 & B2-4)
# ==============================================================================
def make_w4_pair(in_f: int, out_f: int, seed: int = 42):
    g = torch.Generator(device="cuda").manual_seed(seed)
    w_fp = torch.randn((out_f, in_f), generator=g, device="cuda", dtype=torch.float32) * (0.5 / math.sqrt(in_f))
    w_g = w_fp.reshape(out_f, in_f // 128, 128)
    sc = (w_g.abs().amax(dim=-1, keepdim=True).clamp(min=1e-8) / 7.0).to(torch.bfloat16)
    q_s = (w_g / sc.float()).round().clamp(-8, 7).to(torch.int32)
    q_u = (q_s + 8).to(torch.int32)
    q8 = q_u.reshape(out_f, in_f // 8, 8)
    w_u32 = torch.zeros((out_f, in_f // 8), device="cuda", dtype=torch.int32)
    for j in range(8):
        w_u32 |= (q8[:, :, j] << (4 * j))
    w_alien = w_u32.contiguous()
    sc_alien = sc.squeeze(-1).contiguous()
    q_u8 = (((q_u[:, :, 0::2] & 0xF) << 4) | (q_u[:, :, 1::2] & 0xF)).to(torch.uint8).reshape(out_f, in_f // 2).contiguous()
    w_pt = torch._convert_weight_to_int4pack(q_u8, 8)
    sz_pt = torch.zeros((in_f // 128, out_f, 2), device="cuda", dtype=torch.bfloat16)
    sz_pt[..., 0] = sc_alien.T
    return w_alien, sc_alien, w_pt, sz_pt


def make_w8_pair(in_f: int, out_f: int, seed: int = 42):
    g = torch.Generator(device="cuda").manual_seed(seed)
    w_fp = torch.randn((out_f, in_f), generator=g, device="cuda", dtype=torch.float32) * (0.5 / math.sqrt(in_f))
    sc = (w_fp.abs().amax(dim=-1, keepdim=True).clamp(min=1e-8) / 127.0).to(torch.bfloat16)
    q = (w_fp / sc.float()).round().clamp(-127, 127).to(torch.int8).contiguous()
    return q, sc.squeeze(-1).contiguous()


_W4_SHIFTS = None


def pt_dequant_w4_bf16(wq_i32: torch.Tensor, sc_bf16: torch.Tensor) -> torch.Tensor:
    """Pure-PyTorch streaming W4A16 -> BF16 dequant (matches make_w4_pair bit-for-bit, zero Alien kernels)."""
    global _W4_SHIFTS
    if _W4_SHIFTS is None:
        _W4_SHIFTS = torch.arange(0, 32, 4, device="cuda", dtype=torch.int32)
    N, K8 = wq_i32.shape
    q = ((wq_i32.unsqueeze(-1) >> _W4_SHIFTS) & 0xF).to(torch.bfloat16) - 8.0
    return (q.reshape(N, K8 // 16, 128) * sc_bf16.unsqueeze(-1)).reshape(N, K8 * 8)


def run_suite_w4a16_llama3_8b(lib1, lib2, l2_buf, prov, compile_ok: bool, out_dir: str):
    torch.manual_seed(45); torch.cuda.manual_seed(45)
    print("\n=== Suite B2-3: w4a16_llama3_8b_oss (32L Llama-3 8B W4A16 on H100) ===", flush=True)
    # 1) Comprehensive W4A16 parity: M=1,2,3,4,9,16,24,33,128 + ODD N=33 + 2B-aligned X/Y + M=35 direct TC + M=1==M=3 + overflow + RMSNorm/AddRMSNorm edges!
    w_a, sc_a, w_pt, sz_pt = make_w4_pair(4096, 4096, seed=7)
    for m_chk in (1, 2, 3, 4, 9, 16, 24, 35, 128):
        x_chk = torch.randn((m_chk, 4096), device="cuda", dtype=torch.bfloat16)
        y_a = torch.full((m_chk, 4096), float("nan"), device="cuda", dtype=torch.bfloat16)
        if m_chk <= 35:
            check_rc(lib2.alien_h100_w4a16_gemv_bf16(x_chk.data_ptr(), w_a.data_ptr(), sc_a.data_ptr(), y_a.data_ptr(), m_chk, 4096, 4096, 0), f"w4_m{m_chk}")
        else:
            w_tmp = torch.empty((4096, 4096), device="cuda", dtype=torch.bfloat16)
            check_rc(lib2.alien_h100_w4a16_dequant_bf16(w_a.data_ptr(), sc_a.data_ptr(), w_tmp.data_ptr(), 4096, 4096, 0), "w4_deq")
            torch.mm(x_chk, w_tmp.t(), out=y_a)
        torch.cuda.synchronize()
        check_parity(y_a, torch._weight_int4pack_mm(x_chk, w_pt, 128, sz_pt), f"w4a16_m{m_chk}", min_cos=0.9998, max_rel_l2=0.01)

    # Odd N=33 + deliberately 2-byte-only aligned X and Y bases + M=35 > 32 fused TC GEMM!
    N_odd, K_odd = 33, 384
    q_s_o = torch.randint(-8, 8, (N_odd, K_odd), device="cuda", dtype=torch.int32)
    sc_o = (torch.rand((N_odd, K_odd // 128), device="cuda", dtype=torch.bfloat16) + 0.5)
    q_u_o = (q_s_o + 8).reshape(N_odd, K_odd // 8, 8)
    w_o32 = torch.zeros((N_odd, K_odd // 8), device="cuda", dtype=torch.int32)
    for j in range(8):
        w_o32 |= (q_u_o[:, :, j] << (4 * j))
    w_ref_o = (q_s_o.float().reshape(N_odd, K_odd // 128, 128) * sc_o.float().unsqueeze(-1)).to(torch.bfloat16).reshape(N_odd, K_odd)
    for m_o in (1, 2, 3, 9, 35):
        x_pad = torch.randn((m_o * K_odd + 1,), device="cuda", dtype=torch.bfloat16)
        y_pad = torch.full((m_o * N_odd + 1,), float("nan"), device="cuda", dtype=torch.bfloat16)
        x_o = x_pad[1:].view(m_o, K_odd)  # deliberately 2B-only aligned!
        y_o = y_pad[1:].view(m_o, N_odd)  # deliberately 2B-only aligned!
        check((x_o.data_ptr() % 4) == 2 and (y_o.data_ptr() % 4) == 2, "Expected 2B-only alignment")
        check_rc(lib2.alien_h100_w4a16_gemv_bf16(x_o.data_ptr(), w_o32.data_ptr(), sc_o.data_ptr(), y_o.data_ptr(), m_o, N_odd, K_odd, 0), f"w4_odd_m{m_o}")
        torch.cuda.synchronize()
        check_parity(y_o, x_o @ w_ref_o.t(), f"w4_odd_N33_2B_m{m_o}", min_cos=0.9998, max_rel_l2=0.01)

    # Exact M=1 vs M=3 cancellation parity ([7,-1] * [1,7], scale=1+1/128) + extreme X=2^126, q=4, scale=2^-126 overflow check!
    q_c = torch.full((1, 128), 8, device="cuda", dtype=torch.int32)  # q=0
    q_c[0, 0] = 15; q_c[0, 1] = 7  # q = +7, -1
    w_c32 = torch.zeros((1, 16), device="cuda", dtype=torch.int32)
    for j in range(8):
        w_c32 |= (q_c.reshape(1, 16, 8)[:, :, j] << (4 * j))
    sc_c = torch.tensor([[1.0 + 1.0 / 128.0]], device="cuda", dtype=torch.bfloat16)
    x_c3 = torch.zeros((3, 128), device="cuda", dtype=torch.bfloat16)
    x_c3[:, 0] = 1.0; x_c3[:, 1] = 7.0
    y_c1 = torch.empty((1, 1), device="cuda", dtype=torch.bfloat16)
    y_c3 = torch.empty((3, 1), device="cuda", dtype=torch.bfloat16)
    check_rc(lib2.alien_h100_w4a16_gemv_bf16(x_c3[:1].data_ptr(), w_c32.data_ptr(), sc_c.data_ptr(), y_c1.data_ptr(), 1, 1, 128, 0), "w4_c1")
    check_rc(lib2.alien_h100_w4a16_gemv_bf16(x_c3.data_ptr(), w_c32.data_ptr(), sc_c.data_ptr(), y_c3.data_ptr(), 3, 1, 128, 0), "w4_c3")
    torch.cuda.synchronize()
    check(torch.equal(y_c1[0], y_c3[0]), f"W4 M=1 vs M=3 contract mismatch: {y_c1.item()} vs {y_c3[0].item()}")
    q_ov = torch.full((1, 128), 8, device="cuda", dtype=torch.int32); q_ov[0, 0] = 12  # q = +4
    w_ov32 = torch.zeros((1, 16), device="cuda", dtype=torch.int32)
    for j in range(8):
        w_ov32 |= (q_ov.reshape(1, 16, 8)[:, :, j] << (4 * j))
    sc_ov = torch.tensor([[float(2.0 ** -126)]], device="cuda", dtype=torch.bfloat16)
    x_ov = torch.zeros((1, 128), device="cuda", dtype=torch.bfloat16); x_ov[0, 0] = float(2.0 ** 126)
    check_rc(lib2.alien_h100_w4a16_gemv_bf16(x_ov.data_ptr(), w_ov32.data_ptr(), sc_ov.data_ptr(), y_c1.data_ptr(), 1, 1, 128, 0), "w4_ov")
    torch.cuda.synchronize()
    check(abs(float(y_c1[0, 0].float().item()) - 4.0) < 1e-2, f"W4 pre-scale overflow failed: {y_c1.item()}")

    # RMSNorm & Fused Add+RMSNorm edges: 2^64, +Inf, eps=0 zero-row with W=+Inf -> 0.0, updated X_inout, overlap rejection (-3)!
    x_big = torch.full((4, 4096), float(2.0 ** 64), device="cuda", dtype=torch.bfloat16)
    w_one = torch.ones((4096,), device="cuda", dtype=torch.bfloat16)
    y_big = torch.full_like(x_big, float("nan"))
    check_rc(lib2.alien_h100_rmsnorm_bf16(x_big.data_ptr(), w_one.data_ptr(), y_big.data_ptr(), 4, 4096, 1e-5, 0), "rms_big")
    torch.cuda.synchronize()
    check(torch.isfinite(y_big).all().item() and abs(float(y_big[0, 0].float().item()) - 1.0) < 0.02, f"RMSNorm 2^64 failed: {y_big[0,0].item()}")
    x_sp = torch.zeros((2, 64), device="cuda", dtype=torch.bfloat16)
    x_sp[0, 0] = float("inf"); x_sp[0, 1] = 2.0
    w_inf = torch.ones((64,), device="cuda", dtype=torch.bfloat16); w_inf[3] = float("inf")
    y_sp = torch.full_like(x_sp, float("nan"))
    check_rc(lib2.alien_h100_rmsnorm_bf16(x_sp.data_ptr(), w_inf.data_ptr(), y_sp.data_ptr(), 2, 64, 0.0, 0), "rms_sp")
    torch.cuda.synchronize()
    check(torch.isnan(y_sp[0, 0]).item() and float(y_sp[0, 1].float().item()) == 0.0, f"RMSNorm +Inf parity failed: {y_sp[0, :2]}")
    check((y_sp[1] == 0).all().item(), f"RMSNorm zero-row eps=0 with W=+Inf failed: {y_sp[1, :4]}")
    # Separate fused Add+RMSNorm parity: updated residual X_inout, Y parity, and overlap rejection (-3)!
    x_ar = torch.randn((4, 128), device="cuda", dtype=torch.bfloat16)
    r_ar = torch.randn((4, 128), device="cuda", dtype=torch.bfloat16)
    w_ar = torch.randn((128,), device="cuda", dtype=torch.bfloat16)
    y_ar = torch.full_like(x_ar, float("nan"))
    x_ar_ref = (x_ar.float() + r_ar.float()).to(torch.bfloat16)
    y_ar_ref = F.rms_norm(x_ar_ref, (128,), w_ar, 1e-5)
    check_rc(lib2.alien_h100_add_rmsnorm_bf16(x_ar.data_ptr(), r_ar.data_ptr(), w_ar.data_ptr(), y_ar.data_ptr(), 4, 128, 1e-5, 0), "add_rms_ok")
    torch.cuda.synchronize()
    check_parity(x_ar, x_ar_ref, "add_rms_residual", min_cos=0.99999, max_rel_l2=1e-3)
    check_parity(y_ar, y_ar_ref, "add_rms_y", min_cos=0.9999, max_rel_l2=5e-3)
    check(lib2.alien_h100_add_rmsnorm_bf16(x_ar.data_ptr(), x_ar.data_ptr() + 16, w_ar.data_ptr(), y_ar.data_ptr(), 4, 128, 1e-5, 0) == -3, "add_rms partial overlap not rejected")
    check(lib2.alien_h100_rmsnorm_bf16(x_ar.data_ptr(), w_ar.data_ptr(), w_ar.data_ptr(), 4, 128, 1e-5, 0) == -3, "rms Y==W overlap not rejected")
    # Non-zero decode RoPE positions check (pos = [0, 17, 127, 511] on Dh=64 RoPE!)
    qkv_r = torch.randn((4, (4 + 4) * 64), device="cuda", dtype=torch.bfloat16)
    inv_r = 1.0 / (500000.0 ** (torch.arange(0, 64, 2, device="cuda", dtype=torch.float32) / 64.0))
    ang_r = torch.outer(torch.arange(512, device="cuda", dtype=torch.float32), inv_r)
    ct_r, st_r = torch.cos(ang_r).contiguous(), torch.sin(ang_r).contiguous()
    pids_r = torch.tensor([0, 17, 127, 511], device="cuda", dtype=torch.int32)
    qo_r = torch.empty((4, 4, 64), device="cuda", dtype=torch.bfloat16)
    ko_r = torch.empty((4, 2, 64), device="cuda", dtype=torch.bfloat16)
    vo_r = torch.empty((4, 2, 64), device="cuda", dtype=torch.bfloat16)
    check_rc(lib2.alien_h100_qkv_rope_d64_bf16(qkv_r.data_ptr(), ct_r.data_ptr(), st_r.data_ptr(), pids_r.data_ptr(), qo_r.data_ptr(), ko_r.data_ptr(), vo_r.data_ptr(), 4, 4, 2, 512, 0), "rope64_nz")
    check(lib2.alien_h100_qkv_rope_d64_bf16(qkv_r.data_ptr(), ct_r.data_ptr(), st_r.data_ptr(), pids_r.data_ptr(), qo_r.data_ptr(), qo_r.data_ptr(), vo_r.data_ptr(), 4, 4, 2, 512, 0) == -3, "RoPE Q_out==K_out overlap not rejected")
    check(lib2.alien_h100_qkv_rope_d64_bf16(qkv_r.data_ptr(), ct_r.data_ptr(), st_r.data_ptr(), pids_r.data_ptr(), qo_r.data_ptr(), ko_r.data_ptr(), vo_r.data_ptr(), 1 << 30, 1 << 27, 1 << 27, 512, 0) == -1, "RoPE extent overflow not rejected")
    check(lib2.alien_h100_embed_pool_l2norm_bf16(qkv_r.data_ptr(), pids_r.data_ptr(), qo_r.data_ptr(), (1 << 31) - 1, 1, 1, 0, 1e-6, 0) == -1, "Pool B=INT32_MAX not rejected")
    torch.cuda.synchronize()
    q_ref_r = qkv_r[:, :256].view(4, 4, 64).float()
    k_ref_r = qkv_r[:, 256:384].view(4, 2, 64).float()
    c_sel = ct_r[pids_r.long()].unsqueeze(1); s_sel = st_r[pids_r.long()].unsqueeze(1)
    q_rot_ref = torch.cat([q_ref_r[..., :32] * c_sel - q_ref_r[..., 32:] * s_sel, q_ref_r[..., 32:] * c_sel + q_ref_r[..., :32] * s_sel], dim=-1).to(torch.bfloat16)
    k_rot_ref = torch.cat([k_ref_r[..., :32] * c_sel - k_ref_r[..., 32:] * s_sel, k_ref_r[..., 32:] * c_sel + k_ref_r[..., :32] * s_sel], dim=-1).to(torch.bfloat16)
    check_parity(qo_r, q_rot_ref, "rope64_nonzero_pos_Q", min_cos=0.9999, max_rel_l2=5e-3)
    check_parity(ko_r, k_rot_ref, "rope64_nonzero_pos_K", min_cos=0.9999, max_rel_l2=5e-3)
    print("  [PASS] B2-3 W4A16 parity (M=1..128, odd N=33 2B-aligned, M=35, M=1==M=3, ovf) + AddRMSNorm + non-zero RoPE Q&K + overlap -3", flush=True)

    L, D, Hq, Hkv, Dh, FFN = 32, 4096, 32, 8, 128, 14336
    qkv_out = (Hq + 2 * Hkv) * Dh
    gu_out = 2 * FFN

    layers_a, layers_p = [], []
    for li in range(L):
        ln1 = torch.ones((D,), device="cuda", dtype=torch.bfloat16)
        ln2 = torch.ones((D,), device="cuda", dtype=torch.bfloat16)
        wqkv_a, sqkv_a, wqkv_p, szqkv_p = make_w4_pair(D, qkv_out, seed=100 + li * 4 + 0)
        wo_a, so_a, wo_p, szo_p         = make_w4_pair(D, D,       seed=100 + li * 4 + 1)
        wgu_a, sgu_a, wgu_p, szgu_p     = make_w4_pair(D, gu_out,  seed=100 + li * 4 + 2)
        wdn_a, sdn_a, wdn_p, szdn_p     = make_w4_pair(FFN, D,     seed=100 + li * 4 + 3)
        layers_a.append((ln1, ln2, wqkv_a, sqkv_a, wo_a, so_a, wgu_a, sgu_a, wdn_a, sdn_a))
        layers_p.append((ln1, ln2, wqkv_p, szqkv_p, wo_p, szo_p, wgu_p, szgu_p, wdn_p, szdn_p))

    w_deq_buf = torch.empty((gu_out * D,), device="cuda", dtype=torch.bfloat16)
    cases = [
        ("decode_b1",    "decode",   1,  64),
        ("decode_b4",    "decode",   4,  64),
        ("decode_b8",    "decode",   8,  64),
        ("decode_b16",   "decode",  16,  64),
        ("decode_b32",   "decode",  32,  64),
        ("prefill_s128", "prefill",  1, 128),
        ("prefill_s512", "prefill",  1, 512),
    ]
    comps = {}
    tally = {"win": 0, "tie": 0, "loss": 0}
    tally_strong = {"win": 0, "tie": 0, "loss": 0}
    sc_attn = 1.0 / math.sqrt(Dh)

    for cname, phase, B, S in cases:
        M = B if phase == "decode" else B * S
        x0 = torch.randn((M, D), device="cuda", dtype=torch.bfloat16) * 0.1
        pos = torch.arange(S if phase == "prefill" else 1, device="cuda", dtype=torch.float32)
        inv_f = 1.0 / (500000.0 ** (torch.arange(0, Dh, 2, device="cuda", dtype=torch.float32) / Dh))
        ang = torch.outer(pos, inv_f)
        cs_m = torch.cos(ang).expand(B, -1).contiguous() if phase == "decode" else torch.cos(ang).contiguous()
        sn_m = torch.sin(ang).expand(B, -1).contiguous() if phase == "decode" else torch.sin(ang).contiguous()
        cs_pt, sn_pt = cs_m.to(torch.bfloat16), sn_m.to(torch.bfloat16)

        k_cache = [torch.randn((B, Hkv, S, Dh), device="cuda", dtype=torch.bfloat16) * 0.1 for _ in range(L)] if phase == "decode" else None
        v_cache = [torch.randn((B, Hkv, S, Dh), device="cuda", dtype=torch.bfloat16) * 0.1 for _ in range(L)] if phase == "decode" else None

        h_a = torch.empty((M, D), device="cuda", dtype=torch.bfloat16)
        xn_a = torch.empty((M, D), device="cuda", dtype=torch.bfloat16)
        qkv_a = torch.empty((M, qkv_out), device="cuda", dtype=torch.bfloat16)
        qo_a = torch.empty((Hq, M, Dh), device="cuda", dtype=torch.bfloat16)
        ko_a = torch.empty((Hkv, M, Dh), device="cuda", dtype=torch.bfloat16)
        vo_a = torch.empty((Hkv, M, Dh), device="cuda", dtype=torch.bfloat16)
        ao_a = torch.empty((M, D), device="cuda", dtype=torch.bfloat16)
        proj_a = torch.empty((M, D), device="cuda", dtype=torch.bfloat16)
        gu_a = torch.empty((M, gu_out), device="cuda", dtype=torch.bfloat16)
        sw_a = torch.empty((M, FFN), device="cuda", dtype=torch.bfloat16)
        dn_a = torch.empty((M, D), device="cuda", dtype=torch.bfloat16)
        pt_out_buf = torch.empty((M, D), device="cuda", dtype=torch.bfloat16)

        if phase == "decode":
            n_sp = 4
            po_fd = torch.empty((B, Hq, n_sp, Dh), device="cuda", dtype=torch.float32)
            pl_fd = torch.empty((lib1.alien_h100_flash_decode_lse_floats(B, Hq, n_sp),), device="cuda", dtype=torch.float32)
        else:
            cu_s = torch.tensor([0, S], device="cuda", dtype=torch.int32)
            q_fa = torch.empty((S, Hq, Dh), device="cuda", dtype=torch.bfloat16)
            k_fa = torch.empty((S, Hkv, Dh), device="cuda", dtype=torch.bfloat16)
            v_fa = torch.empty((S, Hkv, Dh), device="cuda", dtype=torch.bfloat16)
            o_fa = torch.empty((S, Hq, Dh), device="cuda", dtype=torch.bfloat16)

        def alien_w4_lin(xin, wq, sc, out, out_f, in_f, st):
            if M <= 32:
                check_rc(lib2.alien_h100_w4a16_gemv_bf16(xin.data_ptr(), wq.data_ptr(), sc.data_ptr(), out.data_ptr(), M, out_f, in_f, st), "w4_g")
            else:
                wb = w_deq_buf[:out_f * in_f].view(out_f, in_f)
                check_rc(lib2.alien_h100_w4a16_dequant_bf16(wq.data_ptr(), sc.data_ptr(), wb.data_ptr(), out_f, in_f, st), "w4_d")
                torch.mm(xin, wb.t(), out=out)

        def alien_step():
            st = cur_stream()
            h_a.copy_(x0)
            for li in range(L):
                ln1, ln2, wqkv, sqkv, wo, so, wgu, sgu, wdn, sdn = layers_a[li]
                check_rc(lib2.alien_h100_rmsnorm_bf16(h_a.data_ptr(), ln1.data_ptr(), xn_a.data_ptr(), M, D, 1e-5, st), "l8_ln1")
                alien_w4_lin(xn_a, wqkv, sqkv, qkv_a, qkv_out, D, st)
                check_rc(lib1.alien_h100_qkv_rope_fwd(
                    qkv_a.data_ptr(), cs_m.data_ptr(), sn_m.data_ptr(), 0, 0,
                    qo_a.data_ptr(), ko_a.data_ptr(), vo_a.data_ptr(), 0, 0,
                    M, Hq, Hkv, Dh, 0, 0, st), "l8_rope")
                if phase == "decode":
                    q_dec = qo_a.transpose(0, 1).contiguous()
                    check_rc(lib1.alien_h100_flash_decode(
                        q_dec.data_ptr(), k_cache[li].data_ptr(), v_cache[li].data_ptr(), 0,
                        ao_a.data_ptr(), po_fd.data_ptr(), pl_fd.data_ptr(),
                        B, Hq, Hkv, S, n_sp, 0, 0, 0, sc_attn, 0, 0, st), "l8_fd")
                else:
                    q_fa.copy_(qo_a.transpose(0, 1)); k_fa.copy_(ko_a.transpose(0, 1)); v_fa.copy_(vo_a.transpose(0, 1))
                    check_rc(lib2.alien_h100_embed_varlen_fa_bf16(
                        q_fa.data_ptr(), k_fa.data_ptr(), v_fa.data_ptr(), cu_s.data_ptr(), o_fa.data_ptr(),
                        1, Hq, Hkv, Dh, S, S, 0, 0, 0, sc_attn, 1, st), "l8_pfa")
                    ao_a.copy_(o_fa.view(S, D))
                alien_w4_lin(ao_a, wo, so, proj_a, D, D, st)
                check_rc(lib2.alien_h100_add_rmsnorm_bf16(h_a.data_ptr(), proj_a.data_ptr(), ln2.data_ptr(), xn_a.data_ptr(), M, D, 1e-5, st), "l8_ln2")
                alien_w4_lin(xn_a, wgu, sgu, gu_a, gu_out, D, st)
                check_rc(lib1.alien_h100_swiglu_fwd(gu_a.data_ptr(), 0, sw_a.data_ptr(), M, FFN, 0, 0, st), "l8_sw")
                alien_w4_lin(sw_a, wdn, sdn, dn_a, D, FFN, st)
                h_a.add_(dn_a)

        def pt_step():
            h = x0.clone()
            for li in range(L):
                ln1, ln2, wqkv, szqkv, wo, szo, wgu, szgu, wdn, szdn = layers_p[li]
                xn = F.rms_norm(h, (D,), ln1, 1e-5)
                qkv = torch._weight_int4pack_mm(xn, wqkv, 128, szqkv)
                q = qkv[:, :Hq * Dh].view(M, Hq, Dh)
                k = qkv[:, Hq * Dh:(Hq + Hkv) * Dh].view(M, Hkv, Dh)
                v = qkv[:, (Hq + Hkv) * Dh:].view(M, Hkv, Dh)
                q1, q2 = q[..., :Dh // 2], q[..., Dh // 2:]
                q = torch.cat([q1 * cs_pt.unsqueeze(1) - q2 * sn_pt.unsqueeze(1), q2 * cs_pt.unsqueeze(1) + q1 * sn_pt.unsqueeze(1)], dim=-1)
                k1, k2 = k[..., :Dh // 2], k[..., Dh // 2:]
                k = torch.cat([k1 * cs_pt.unsqueeze(1) - k2 * sn_pt.unsqueeze(1), k2 * cs_pt.unsqueeze(1) + k1 * sn_pt.unsqueeze(1)], dim=-1)
                if phase == "decode":
                    ao = F.scaled_dot_product_attention(q.unsqueeze(2), k_cache[li], v_cache[li], scale=sc_attn, enable_gqa=True).squeeze(2).reshape(B, D)
                else:
                    ao = F.scaled_dot_product_attention(q.transpose(0, 1).unsqueeze(0), k.transpose(0, 1).unsqueeze(0), v.transpose(0, 1).unsqueeze(0), is_causal=True, scale=sc_attn, enable_gqa=True).squeeze(0).transpose(0, 1).reshape(S, D)
                h = h + torch._weight_int4pack_mm(ao, wo, 128, szo)
                xn2 = F.rms_norm(h, (D,), ln2, 1e-5)
                gu = torch._weight_int4pack_mm(xn2, wgu, 128, szgu)
                g, u = gu.chunk(2, dim=-1)
                h = h + torch._weight_int4pack_mm(F.silu(g) * u, wdn, 128, szdn)
            pt_out_buf.copy_(h)
            return pt_out_buf

        alien_step()
        torch.cuda.synchronize()
        y_pt = pt_step().clone()
        torch.cuda.synchronize()
        p_info = check_parity(h_a, y_pt, f"w4_llama3_8b_{cname}", min_cos=0.995, max_rel_l2=0.10)

        inner_n = 2 if phase == "decode" else 1
        cg_a = capture_cg(alien_step, warmup=2, verify_out=h_a, verify_ref=y_pt, verify_label=f"w4_a_{cname}")
        cg_p = capture_cg(pt_step, warmup=2, verify_out=pt_out_buf, verify_ref=y_pt, verify_label=f"w4_p_{cname}")
        tm = time_interleaved_abba(cg_a, cg_p, l2_buf, reps=8, inner=inner_n)
        spd = tm["b_median_ms"] / tm["a_median_ms"]
        cls = classify_ratio(spd)
        tally[cls] += 1
        toks_per_step = B if phase == "decode" else S
        entry = {
            "phase": phase, "batch": B, "seq_len": S,
            "alien_ml": {"median_ms": round(tm["a_median_ms"], 4), "tokens_per_second": round(toks_per_step * 1000.0 / tm["a_median_ms"], 1)},
            "pytorch_int4pack_cg": {"median_ms": round(tm["b_median_ms"], 4), "tokens_per_second": round(toks_per_step * 1000.0 / tm["b_median_ms"], 1)},
            "speedup_x": round(spd, 3),
            "classification": cls,
            "inner_replays_per_evict": inner_n,
            "parity": p_info,
        }
        # For prefill, also record pure-PyTorch streaming dequant+BF16 cuBLAS baseline (zero Alien kernels!) and torch.compile baseline!
        if phase == "prefill":
            pt_deq_out = torch.empty((M, D), device="cuda", dtype=torch.bfloat16)
            def pt_deq_layer(h, ln1, ln2, wqkv, sqkv, wo, so, wgu, sgu, wdn, sdn):
                xn = F.rms_norm(h, (D,), ln1, 1e-5)
                qkv = torch.mm(xn, pt_dequant_w4_bf16(wqkv, sqkv).t())
                q = qkv[:, :Hq * Dh].view(M, Hq, Dh)
                k = qkv[:, Hq * Dh:(Hq + Hkv) * Dh].view(M, Hkv, Dh)
                v = qkv[:, (Hq + Hkv) * Dh:].view(M, Hkv, Dh)
                q1, q2 = q[..., :Dh // 2], q[..., Dh // 2:]
                q = torch.cat([q1 * cs_pt.unsqueeze(1) - q2 * sn_pt.unsqueeze(1), q2 * cs_pt.unsqueeze(1) + q1 * sn_pt.unsqueeze(1)], dim=-1)
                k1, k2 = k[..., :Dh // 2], k[..., Dh // 2:]
                k = torch.cat([k1 * cs_pt.unsqueeze(1) - k2 * sn_pt.unsqueeze(1), k2 * cs_pt.unsqueeze(1) + k1 * sn_pt.unsqueeze(1)], dim=-1)
                ao = F.scaled_dot_product_attention(q.transpose(0, 1).unsqueeze(0), k.transpose(0, 1).unsqueeze(0), v.transpose(0, 1).unsqueeze(0), is_causal=True, scale=sc_attn, enable_gqa=True).squeeze(0).transpose(0, 1).reshape(S, D)
                h = h + torch.mm(ao, pt_dequant_w4_bf16(wo, so).t())
                xn2 = F.rms_norm(h, (D,), ln2, 1e-5)
                gu = torch.mm(xn2, pt_dequant_w4_bf16(wgu, sgu).t())
                g, u = gu.chunk(2, dim=-1)
                return h + torch.mm(F.silu(g) * u, pt_dequant_w4_bf16(wdn, sdn).t())
            if compile_ok:
                torch._dynamo.reset()
            lfn_deq = torch.compile(pt_deq_layer, options={"max_autotune": False}) if compile_ok else pt_deq_layer
            def pt_deq_step():
                h = x0.clone()
                for li in range(L):
                    ln1, ln2, wqkv, sqkv, wo, so, wgu, sgu, wdn, sdn = layers_a[li]
                    h = lfn_deq(h, ln1, ln2, wqkv, sqkv, wo, so, wgu, sgu, wdn, sdn)
                pt_deq_out.copy_(h)
                return pt_deq_out
            pt_deq_step(); torch.cuda.synchronize()
            cg_pd = capture_cg(pt_deq_step, warmup=2, verify_out=pt_deq_out, verify_ref=y_pt, verify_label=f"w4_pd_{cname}")
            tmd = time_interleaved_abba(cg_a, cg_pd, l2_buf, reps=8, inner=1)
            spd_d = tmd["b_median_ms"] / tmd["a_median_ms"]
            entry["pytorch_pure_dequant_mm_cg"] = {
                "dequant_backend": "torch.compile(pure_pytorch_w4_dequant) + torch.mm" if compile_ok else "eager pure_pytorch_w4_dequant + torch.mm",
                "median_ms": round(tmd["b_median_ms"], 4),
                "alien_paired_ms": round(tmd["a_median_ms"], 4),
                "speedup_x": round(spd_d, 3),
                "classification": classify_ratio(spd_d),
            }
            del cg_pd
        elif compile_ok:
            pt_c_out = torch.empty((M, D), device="cuda", dtype=torch.bfloat16)
            def pt_dec_layer(h, ln1, ln2, wqkv, szqkv, wo, szo, wgu, szgu, wdn, szdn, kc, vc):
                xn = F.rms_norm(h, (D,), ln1, 1e-5)
                qkv = torch._weight_int4pack_mm(xn, wqkv, 128, szqkv)
                q = qkv[:, :Hq * Dh].view(M, Hq, Dh)
                q1, q2 = q[..., :Dh // 2], q[..., Dh // 2:]
                q = torch.cat([q1 * cs_pt.unsqueeze(1) - q2 * sn_pt.unsqueeze(1), q2 * cs_pt.unsqueeze(1) + q1 * sn_pt.unsqueeze(1)], dim=-1)
                ao = F.scaled_dot_product_attention(q.unsqueeze(2), kc, vc, scale=sc_attn, enable_gqa=True).squeeze(2).reshape(B, D)
                h = h + torch._weight_int4pack_mm(ao, wo, 128, szo)
                xn2 = F.rms_norm(h, (D,), ln2, 1e-5)
                gu = torch._weight_int4pack_mm(xn2, wgu, 128, szgu)
                g, u = gu.chunk(2, dim=-1)
                return h + torch._weight_int4pack_mm(F.silu(g) * u, wdn, 128, szdn)
            torch._dynamo.reset()
            lfn_c = torch.compile(pt_dec_layer, options={"max_autotune": False})
            def pt_c_step():
                h = x0.clone()
                for li in range(L):
                    ln1, ln2, wqkv, szqkv, wo, szo, wgu, szgu, wdn, szdn = layers_p[li]
                    h = lfn_c(h, ln1, ln2, wqkv, szqkv, wo, szo, wgu, szgu, wdn, szdn, k_cache[li], v_cache[li])
                pt_c_out.copy_(h)
                return pt_c_out
            pt_c_step(); torch.cuda.synchronize()
            cg_pc = capture_cg(pt_c_step, warmup=2, verify_out=pt_c_out, verify_ref=y_pt, verify_label=f"w4_pc_{cname}")
            tmc = time_interleaved_abba(cg_a, cg_pc, l2_buf, reps=6, inner=inner_n)
            spd_c = tmc["b_median_ms"] / tmc["a_median_ms"]
            entry["pytorch_int4pack_compile_cg"] = {
                "median_ms": round(tmc["b_median_ms"], 4),
                "alien_paired_ms": round(tmc["a_median_ms"], 4),
                "speedup_x": round(spd_c, 3),
                "classification": classify_ratio(spd_c),
            }
            del cg_pc

        strong_name = "pytorch_int4pack_cg"
        strong_ms = entry["pytorch_int4pack_cg"]["median_ms"]
        strong_spd = spd
        strong_cls = cls
        for alt_k in ("pytorch_pure_dequant_mm_cg", "pytorch_int4pack_compile_cg"):
            if alt_k in entry and entry[alt_k]["median_ms"] < strong_ms:
                strong_name = alt_k
                strong_ms = entry[alt_k]["median_ms"]
                strong_spd = entry[alt_k]["speedup_x"]
                strong_cls = entry[alt_k]["classification"]
        entry["strongest_baseline"] = strong_name
        entry["speedup_vs_strongest"] = round(strong_spd, 3)
        entry["classification_vs_strongest"] = strong_cls
        tally_strong[strong_cls] += 1

        if strong_cls == "loss" or cls == "loss":
            entry["status"] = "Active WIP (optimization in progress)"
        comps[cname] = entry
        print(f"  {cname}: alien={tm['a_median_ms']:.2f}ms ({entry['alien_ml']['tokens_per_second']:.0f} tok/s) vs pt_int4_cg={tm['b_median_ms']:.2f}ms ({spd:.2f}x {cls})"
              + (f" | vs pt_deq_mm={entry['pytorch_pure_dequant_mm_cg']['median_ms']:.2f}ms ({entry['pytorch_pure_dequant_mm_cg']['speedup_x']:.2f}x)" if "pytorch_pure_dequant_mm_cg" in entry else "")
              + (f" | vs compile={entry['pytorch_int4pack_compile_cg']['median_ms']:.2f}ms ({entry['pytorch_int4pack_compile_cg']['speedup_x']:.2f}x)" if "pytorch_int4pack_compile_cg" in entry else ""), flush=True)
        del cg_a, cg_p, k_cache, v_cache
        gc.collect(); torch.cuda.empty_cache()

    out_obj = {
        "schema_version": 1,
        "suite": "h100_w4a16_llama3_8b_oss",
        "benchmark_scope": "synthetic_fixed_kv_forward_pass",
        "provenance": prov,
        "model": {"name": "llama3_8b", "layers": 32, "d_model": 4096, "n_heads": 32, "n_kv_heads": 8, "head_dim": 128, "ffn_dim": 14336},
        "quantization": {"format": "W4A16", "weight_bits": 4, "activation_dtype": "bf16", "group_size": 128},
        "baselines_note": (
            "32 distinct-weight Llama-3 8B W4A16 layers timed as a fixed-KV forward pass (excluding KV append and LM-head sampling). Decode compares against both eager torch._weight_int4pack_mm CG and torch.compile(int4pack_layer) CG; prefill compares against both torch._weight_int4pack_mm CG and compiled pure-PyTorch streaming dequant+BF16 cuBLAS CG."
            if compile_ok else
            "PARTIAL NO-COMPILE MODE (--allow-no-compile): torch.compile comparators omitted; decode compares against eager torch._weight_int4pack_mm CG only, and prefill compares against eager pure-PyTorch streaming dequant+BF16 cuBLAS CG."
        ),
        "summary_vs_pytorch_int4pack_cg": tally,
        "summary_vs_pytorch_strongest_cg": tally_strong,
        "comparisons": comps,
    }
    p = os.path.join(out_dir, "results_h100_w4a16_llama3_8b_oss_legacy_batch2.json" if compile_ok else "results_h100_w4a16_llama3_8b_oss_no_compile_partial.json")
    with open(p, "w") as f:
        json.dump(out_obj, f, indent=2)
    print(f"Wrote {p} (int4pack={tally}, strongest={tally_strong})", flush=True)


# ==============================================================================
# Suite B2-4: results_h100_oss_frameworks.json (Llama-3 1B/3B/8B x BF16/W8A16/W4A16)
# ==============================================================================
def run_suite_oss_frameworks(lib1, lib2, l2_buf, prov, compile_ok: bool, out_dir: str):
    torch.manual_seed(46); torch.cuda.manual_seed(46)
    print("\n=== Suite B2-4: oss_frameworks (Llama-3 1B/3B/8B x BF16/W8A16/W4A16 on H100) ===", flush=True)
    # 1) Standalone W8A16 parity gate (M=1..128 + odd N=33 2B-aligned + M=35 direct TC + K=16 scale=+Inf/-Inf + 2^120 overflow!)
    w8_q, w8_s = make_w8_pair(4096, 4096, seed=11)
    for m_chk in (1, 2, 3, 4, 9, 16, 24, 35, 128):
        x_chk = torch.randn((m_chk, 4096), device="cuda", dtype=torch.bfloat16)
        y_a = torch.full((m_chk, 4096), float("nan"), device="cuda", dtype=torch.bfloat16)
        if m_chk <= 35:
            check_rc(lib2.alien_h100_w8a16_gemv_bf16(x_chk.data_ptr(), w8_q.data_ptr(), w8_s.data_ptr(), y_a.data_ptr(), m_chk, 4096, 4096, 0), f"w8_m{m_chk}")
        else:
            w_tmp = torch.empty((4096, 4096), device="cuda", dtype=torch.bfloat16)
            check_rc(lib2.alien_h100_w8a16_dequant_bf16(w8_q.data_ptr(), w8_s.data_ptr(), w_tmp.data_ptr(), 4096, 4096, 0), "w8_deq")
            torch.mm(x_chk, w_tmp.t(), out=y_a)
        torch.cuda.synchronize()
        y_ref = torch._weight_int8pack_mm(x_chk, w8_q, w8_s)
        check_parity(y_a, y_ref, f"w8a16_m{m_chk}", min_cos=0.9998, max_rel_l2=0.01)

    for N_o, K_o in [(33, 16), (33, 384)]:
        wq_o, sc_o = make_w8_pair(K_o, N_o, seed=13)
        w_ref_o = (wq_o.float() * sc_o.float().unsqueeze(1)).to(torch.bfloat16)
        for m_o in (1, 2, 3, 9, 35):
            x_pad = torch.randn((m_o * K_o + 1,), device="cuda", dtype=torch.bfloat16)
            y_pad = torch.full((m_o * N_o + 1,), float("nan"), device="cuda", dtype=torch.bfloat16)
            x_o = x_pad[1:].view(m_o, K_o)  # deliberately 2B-only aligned!
            y_o = y_pad[1:].view(m_o, N_o)  # deliberately 2B-only aligned!
            check_rc(lib2.alien_h100_w8a16_gemv_bf16(x_o.data_ptr(), wq_o.data_ptr(), sc_o.data_ptr(), y_o.data_ptr(), m_o, N_o, K_o, 0), f"w8_o_{N_o}_{K_o}_{m_o}")
            torch.cuda.synchronize()
            check_parity(y_o, x_o @ w_ref_o.t(), f"w8_odd_2B_{N_o}_{K_o}_m{m_o}", min_cos=0.9998, max_rel_l2=0.01)

    # W8A16 K=16, N=1, M=3 with scale = +Inf and -Inf (verifies zero-padded K fragments never evaluate 0 * Inf = NaN!)
    for sgn in (1.0, -1.0):
        x_i = torch.ones((3, 16), device="cuda", dtype=torch.bfloat16)
        w_i = torch.ones((1, 16), device="cuda", dtype=torch.int8)
        s_i = torch.tensor([sgn * float("inf")], device="cuda", dtype=torch.bfloat16)
        y_i = torch.full((3, 1), float("nan"), device="cuda", dtype=torch.bfloat16)
        check_rc(lib2.alien_h100_w8a16_gemv_bf16(x_i.data_ptr(), w_i.data_ptr(), s_i.data_ptr(), y_i.data_ptr(), 3, 1, 16, 0), "w8_inf_pad")
        torch.cuda.synchronize()
        check((y_i == (sgn * float("inf"))).all().item(), f"W8A16 K=16 scale={sgn}*Inf injected NaN: {y_i.flatten().tolist()}")

    # Extreme pre-scale overflow check: X = 2^120, W_q = 127, K = 4096, scales = 2^-120 -> finite!
    x_ov = torch.full((4, 4096), float(2.0 ** 120), device="cuda", dtype=torch.bfloat16)
    w_ov = torch.full((16, 4096), 127, device="cuda", dtype=torch.int8)
    s_ov = torch.full((16,), float(2.0 ** -120), device="cuda", dtype=torch.bfloat16)
    y_ov = torch.full((4, 16), float("nan"), device="cuda", dtype=torch.bfloat16)
    check_rc(lib2.alien_h100_w8a16_gemv_bf16(x_ov.data_ptr(), w_ov.data_ptr(), s_ov.data_ptr(), y_ov.data_ptr(), 4, 16, 4096, 0), "w8_ov")
    torch.cuda.synchronize()
    check(torch.isfinite(y_ov).all().item() and abs(float(y_ov[0, 0].float().item()) - 127.0 * 4096.0) / (127.0 * 4096.0) < 0.02,
          f"W8 extreme overflow failed: {y_ov[0,0].item()}")
    print("  [PASS] B2-4 Standalone W8A16 parity (M=1..128, odd N=33 2B-aligned, M=35, K=16 scale=+/-Inf, 2^120 ovf)", flush=True)

    models = {
        "llama3_1b": {"L": 16, "d": 2048, "H": 32, "KV": 8, "Dh":  64, "FFN":  8192},
        "llama3_3b": {"L": 28, "d": 3072, "H": 24, "KV": 8, "Dh": 128, "FFN":  8192},
        "llama3_8b": {"L": 32, "d": 4096, "H": 32, "KV": 8, "Dh": 128, "FFN": 14336},
    }
    cells_spec = [
        ("s128", "prefill",  1, 128),
        ("s512", "prefill",  1, 512),
        ("b1",   "decode",   1,  64),
        ("b8",   "decode",   8,  64),
        ("b32",  "decode",  32,  64),
    ]
    all_cells = []
    tally_pt = {"win": 0, "tie": 0, "loss": 0}
    tally_strong = {"win": 0, "tie": 0, "loss": 0}

    for mname, cfg in models.items():
        L, D, Hq, Hkv, Dh, FFN = cfg["L"], cfg["d"], cfg["H"], cfg["KV"], cfg["Dh"], cfg["FFN"]
        qkv_out = (Hq + 2 * Hkv) * Dh
        gu_out = 2 * FFN
        sc_attn = 1.0 / math.sqrt(Dh)

        for prec in ("bf16", "w8a16", "w4a16"):
            ln1 = torch.ones((D,), device="cuda", dtype=torch.bfloat16)
            ln2 = torch.ones((D,), device="cuda", dtype=torch.bfloat16)
            if prec == "bf16":
                wqkv = torch.randn((qkv_out, D), device="cuda", dtype=torch.bfloat16) * (0.5 / math.sqrt(D))
                wo   = torch.randn((D, D),       device="cuda", dtype=torch.bfloat16) * (0.5 / math.sqrt(D))
                wgu  = torch.randn((gu_out, D),  device="cuda", dtype=torch.bfloat16) * (0.5 / math.sqrt(D))
                wdn  = torch.randn((D, FFN),     device="cuda", dtype=torch.bfloat16) * (0.5 / math.sqrt(FFN))
            elif prec == "w8a16":
                wqkv, sqkv = make_w8_pair(D, qkv_out, 201)
                wo, so     = make_w8_pair(D, D,       202)
                wgu, sgu   = make_w8_pair(D, gu_out,  203)
                wdn, sdn   = make_w8_pair(FFN, D,     204)
            else:
                wqkv_a, sqkv_a, wqkv_p, szqkv_p = make_w4_pair(D, qkv_out, 301)
                wo_a, so_a, wo_p, szo_p         = make_w4_pair(D, D,       302)
                wgu_a, sgu_a, wgu_p, szgu_p     = make_w4_pair(D, gu_out,  303)
                wdn_a, sdn_a, wdn_p, szdn_p     = make_w4_pair(FFN, D,     304)

            w_deq = torch.empty((gu_out * D,), device="cuda", dtype=torch.bfloat16) if prec != "bf16" else None

            for cname, phase, B, S in cells_spec:
                M = B if phase == "decode" else B * S
                x0 = torch.randn((M, D), device="cuda", dtype=torch.bfloat16) * 0.1
                pos = torch.arange(S if phase == "prefill" else 1, device="cuda", dtype=torch.float32)
                inv_f = 1.0 / (500000.0 ** (torch.arange(0, Dh, 2, device="cuda", dtype=torch.float32) / Dh))
                ang = torch.outer(pos, inv_f)
                cs_m = torch.cos(ang).expand(M, -1).contiguous() if phase == "decode" else torch.cos(ang).contiguous()
                sn_m = torch.sin(ang).expand(M, -1).contiguous() if phase == "decode" else torch.sin(ang).contiguous()
                pos_ids = torch.zeros((M,), device="cuda", dtype=torch.int32) if phase == "decode" else torch.arange(S, device="cuda", dtype=torch.int32)
                cs_pt, sn_pt = cs_m.to(torch.bfloat16), sn_m.to(torch.bfloat16)

                k_c = torch.randn((B, Hkv, S, Dh), device="cuda", dtype=torch.bfloat16) * 0.1 if phase == "decode" else None
                v_c = torch.randn((B, Hkv, S, Dh), device="cuda", dtype=torch.bfloat16) * 0.1 if phase == "decode" else None

                h_a = torch.empty((M, D), device="cuda", dtype=torch.bfloat16)
                xn_a = torch.empty((M, D), device="cuda", dtype=torch.bfloat16)
                qkv_a = torch.empty((M, qkv_out), device="cuda", dtype=torch.bfloat16)
                ao_a = torch.empty((M, D), device="cuda", dtype=torch.bfloat16)
                proj_a = torch.empty((M, D), device="cuda", dtype=torch.bfloat16)
                gu_a = torch.empty((M, gu_out), device="cuda", dtype=torch.bfloat16)
                sw_a = torch.empty((M, FFN), device="cuda", dtype=torch.bfloat16)
                dn_a = torch.empty((M, D), device="cuda", dtype=torch.bfloat16)
                qo_a = torch.empty((Hq, M, Dh), device="cuda", dtype=torch.bfloat16)
                ko_a = torch.empty((Hkv, M, Dh), device="cuda", dtype=torch.bfloat16)
                vo_a = torch.empty((Hkv, M, Dh), device="cuda", dtype=torch.bfloat16)
                pt_out_buf = torch.empty((M, D), device="cuda", dtype=torch.bfloat16)

                use_fd = (phase == "decode" and Dh == 128)
                if use_fd:
                    n_sp = 4
                    po_fd = torch.empty((B, Hq, n_sp, Dh), device="cuda", dtype=torch.float32)
                    pl_fd = torch.empty((lib1.alien_h100_flash_decode_lse_floats(B, Hq, n_sp),), device="cuda", dtype=torch.float32)
                if phase == "prefill":
                    cu_s = torch.tensor([0, S], device="cuda", dtype=torch.int32)
                    q_fa = torch.empty((S, Hq, Dh), device="cuda", dtype=torch.bfloat16)
                    k_fa = torch.empty((S, Hkv, Dh), device="cuda", dtype=torch.bfloat16)
                    v_fa = torch.empty((S, Hkv, Dh), device="cuda", dtype=torch.bfloat16)
                    o_fa = torch.empty((S, Hq, Dh), device="cuda", dtype=torch.bfloat16)

                def a_lin(xin, tag, out, out_f, in_f, st):
                    if prec == "bf16":
                        w = {"qkv": wqkv, "o": wo, "gu": wgu, "dn": wdn}[tag]
                        torch.mm(xin, w.t(), out=out)
                    elif prec == "w8a16":
                        w, s = {"qkv": (wqkv, sqkv), "o": (wo, so), "gu": (wgu, sgu), "dn": (wdn, sdn)}[tag]
                        if M <= 32:
                            check_rc(lib2.alien_h100_w8a16_gemv_bf16(xin.data_ptr(), w.data_ptr(), s.data_ptr(), out.data_ptr(), M, out_f, in_f, st), "w8g")
                        else:
                            wb = w_deq[:out_f * in_f].view(out_f, in_f)
                            check_rc(lib2.alien_h100_w8a16_dequant_bf16(w.data_ptr(), s.data_ptr(), wb.data_ptr(), out_f, in_f, st), "w8d")
                            torch.mm(xin, wb.t(), out=out)
                    else:
                        w, s = {"qkv": (wqkv_a, sqkv_a), "o": (wo_a, so_a), "gu": (wgu_a, sgu_a), "dn": (wdn_a, sdn_a)}[tag]
                        if M <= 32:
                            check_rc(lib2.alien_h100_w4a16_gemv_bf16(xin.data_ptr(), w.data_ptr(), s.data_ptr(), out.data_ptr(), M, out_f, in_f, st), "w4g")
                        else:
                            wb = w_deq[:out_f * in_f].view(out_f, in_f)
                            check_rc(lib2.alien_h100_w4a16_dequant_bf16(w.data_ptr(), s.data_ptr(), wb.data_ptr(), out_f, in_f, st), "w4d")
                            torch.mm(xin, wb.t(), out=out)

                def p_lin(xin, tag):
                    if prec == "bf16":
                        w = {"qkv": wqkv, "o": wo, "gu": wgu, "dn": wdn}[tag]
                        return torch.mm(xin, w.t())
                    elif prec == "w8a16":
                        w, s = {"qkv": (wqkv, sqkv), "o": (wo, so), "gu": (wgu, sgu), "dn": (wdn, sdn)}[tag]
                        return torch._weight_int8pack_mm(xin, w, s)
                    else:
                        w, sz = {"qkv": (wqkv_p, szqkv_p), "o": (wo_p, szo_p), "gu": (wgu_p, szgu_p), "dn": (wdn_p, szdn_p)}[tag]
                        return torch._weight_int4pack_mm(xin, w, 128, sz)

                def alien_fn():
                    st = cur_stream()
                    h_a.copy_(x0)
                    for _ in range(L):
                        check_rc(lib2.alien_h100_rmsnorm_bf16(h_a.data_ptr(), ln1.data_ptr(), xn_a.data_ptr(), M, D, 1e-5, st), "of_ln1")
                        a_lin(xn_a, "qkv", qkv_a, qkv_out, D, st)
                        if Dh == 128:
                            check_rc(lib1.alien_h100_qkv_rope_fwd(
                                qkv_a.data_ptr(), cs_m.data_ptr(), sn_m.data_ptr(), 0, 0,
                                qo_a.data_ptr(), ko_a.data_ptr(), vo_a.data_ptr(), 0, 0,
                                M, Hq, Hkv, Dh, 0, 0, st), "of_rope")
                        else:
                            check_rc(lib2.alien_h100_qkv_rope_d64_bf16(
                                qkv_a.data_ptr(), cs_m.data_ptr(), sn_m.data_ptr(), pos_ids.data_ptr(),
                                q_fa.data_ptr() if phase == "prefill" else qo_a.data_ptr(),
                                k_fa.data_ptr() if phase == "prefill" else ko_a.data_ptr(),
                                v_fa.data_ptr() if phase == "prefill" else vo_a.data_ptr(),
                                M, Hq, Hkv, S if phase == "prefill" else 1, st), "of_rope64")
                        if use_fd:
                            q_dec = qo_a.transpose(0, 1).contiguous()
                            check_rc(lib1.alien_h100_flash_decode(
                                q_dec.data_ptr(), k_c.data_ptr(), v_c.data_ptr(), 0,
                                ao_a.data_ptr(), po_fd.data_ptr(), pl_fd.data_ptr(),
                                B, Hq, Hkv, S, n_sp, 0, 0, 0, sc_attn, 0, 0, st), "of_fd")
                        elif phase == "decode":
                            q_dec = qo_a.view(B, Hq, 1, Dh)
                            ao_a.copy_(F.scaled_dot_product_attention(q_dec, k_c, v_c, scale=sc_attn, enable_gqa=True).squeeze(2).reshape(B, D))
                        else:
                            if Dh == 128:
                                q_fa.copy_(qo_a.transpose(0, 1)); k_fa.copy_(ko_a.transpose(0, 1)); v_fa.copy_(vo_a.transpose(0, 1))
                            check_rc(lib2.alien_h100_embed_varlen_fa_bf16(
                                q_fa.data_ptr(), k_fa.data_ptr(), v_fa.data_ptr(), cu_s.data_ptr(), o_fa.data_ptr(),
                                1, Hq, Hkv, Dh, S, S, 0, 0, 0, sc_attn, 1, st), "of_pfa")
                            ao_a.copy_(o_fa.view(S, D))
                        a_lin(ao_a, "o", proj_a, D, D, st)
                        check_rc(lib2.alien_h100_add_rmsnorm_bf16(h_a.data_ptr(), proj_a.data_ptr(), ln2.data_ptr(), xn_a.data_ptr(), M, D, 1e-5, st), "of_ln2")
                        a_lin(xn_a, "gu", gu_a, gu_out, D, st)
                        check_rc(lib1.alien_h100_swiglu_fwd(gu_a.data_ptr(), 0, sw_a.data_ptr(), M, FFN, 0, 0, st), "of_sw")
                        a_lin(sw_a, "dn", dn_a, D, FFN, st)
                        h_a.add_(dn_a)

                def pt_fn():
                    h = x0.clone()
                    for _ in range(L):
                        xn = F.rms_norm(h, (D,), ln1, 1e-5)
                        qkv = p_lin(xn, "qkv")
                        q = qkv[:, :Hq * Dh].view(M, Hq, Dh)
                        k = qkv[:, Hq * Dh:(Hq + Hkv) * Dh].view(M, Hkv, Dh)
                        v = qkv[:, (Hq + Hkv) * Dh:].view(M, Hkv, Dh)
                        q1, q2 = q[..., :Dh // 2], q[..., Dh // 2:]
                        q = torch.cat([q1 * cs_pt.unsqueeze(1) - q2 * sn_pt.unsqueeze(1), q2 * cs_pt.unsqueeze(1) + q1 * sn_pt.unsqueeze(1)], dim=-1)
                        k1, k2 = k[..., :Dh // 2], k[..., Dh // 2:]
                        k = torch.cat([k1 * cs_pt.unsqueeze(1) - k2 * sn_pt.unsqueeze(1), k2 * cs_pt.unsqueeze(1) + k1 * sn_pt.unsqueeze(1)], dim=-1)
                        if phase == "decode":
                            ao = F.scaled_dot_product_attention(q.unsqueeze(2), k_c, v_c, scale=sc_attn, enable_gqa=True).squeeze(2).reshape(B, D)
                        else:
                            ao = F.scaled_dot_product_attention(q.transpose(0, 1).unsqueeze(0), k.transpose(0, 1).unsqueeze(0), v.transpose(0, 1).unsqueeze(0), is_causal=True, scale=sc_attn, enable_gqa=True).squeeze(0).transpose(0, 1).reshape(S, D)
                        h = h + p_lin(ao, "o")
                        xn2 = F.rms_norm(h, (D,), ln2, 1e-5)
                        gu = p_lin(xn2, "gu")
                        g, u = gu.chunk(2, dim=-1)
                        h = h + p_lin(F.silu(g) * u, "dn")
                    pt_out_buf.copy_(h)
                    return pt_out_buf

                alien_fn()
                torch.cuda.synchronize()
                ref_y = pt_fn().clone()
                torch.cuda.synchronize()
                p_info = check_parity(h_a, ref_y, f"oss_{mname}_{prec}_{cname}", min_cos=0.995, max_rel_l2=0.10)

                inner_n = 2 if phase == "decode" else 1
                cg_a = capture_cg(alien_fn, warmup=2, verify_out=h_a, verify_ref=ref_y, verify_label=f"of_a_{mname}_{prec}_{cname}")
                cg_p = capture_cg(pt_fn, warmup=2, verify_out=pt_out_buf, verify_ref=ref_y, verify_label=f"of_p_{mname}_{prec}_{cname}")
                tm = time_interleaved_abba(cg_a, cg_p, l2_buf, reps=6, inner=inner_n)
                spd = tm["b_median_ms"] / tm["a_median_ms"]
                cls = classify_ratio(spd)
                tally_pt[cls] += 1
                tok_step = B if phase == "decode" else S
                # Secondary strong PyTorch baselines:
                # - BF16: torch.compile CG
                # - W8A16: BOTH exact contract-matched pre-dequantized (w.to(bf16)*s) + torch.mm CG
                #          AND separately labeled gpt-fast post-scale (x @ w.to(bf16).T) * s CG!
                # - W4A16: compiled pure-PyTorch streaming dequant + torch.mm cuBLAS CG
                pt_strong_out = torch.empty((M, D), device="cuda", dtype=torch.bfloat16)

                def make_pt_alt_layer(w8_postscale: bool = False):
                    def _layer(h):
                        xn = F.rms_norm(h, (D,), ln1, 1e-5)
                        if prec == "bf16":
                            qkv = torch.mm(xn, wqkv.t())
                        elif prec == "w8a16":
                            qkv = (torch.mm(xn, wqkv.to(torch.bfloat16).t()) * sqkv) if w8_postscale else torch.mm(xn, (wqkv.to(torch.bfloat16) * sqkv.unsqueeze(1)).t())
                        else:
                            qkv = torch.mm(xn, pt_dequant_w4_bf16(wqkv_a, sqkv_a).t())
                        q = qkv[:, :Hq * Dh].view(M, Hq, Dh)
                        k = qkv[:, Hq * Dh:(Hq + Hkv) * Dh].view(M, Hkv, Dh)
                        v = qkv[:, (Hq + Hkv) * Dh:].view(M, Hkv, Dh)
                        q1, q2 = q[..., :Dh // 2], q[..., Dh // 2:]
                        q = torch.cat([q1 * cs_pt.unsqueeze(1) - q2 * sn_pt.unsqueeze(1), q2 * cs_pt.unsqueeze(1) + q1 * sn_pt.unsqueeze(1)], dim=-1)
                        k1, k2 = k[..., :Dh // 2], k[..., Dh // 2:]
                        k = torch.cat([k1 * cs_pt.unsqueeze(1) - k2 * sn_pt.unsqueeze(1), k2 * cs_pt.unsqueeze(1) + k1 * sn_pt.unsqueeze(1)], dim=-1)
                        if phase == "decode":
                            ao = F.scaled_dot_product_attention(q.unsqueeze(2), k_c, v_c, scale=sc_attn, enable_gqa=True).squeeze(2).reshape(B, D)
                        else:
                            ao = F.scaled_dot_product_attention(q.transpose(0, 1).unsqueeze(0), k.transpose(0, 1).unsqueeze(0), v.transpose(0, 1).unsqueeze(0), is_causal=True, scale=sc_attn, enable_gqa=True).squeeze(0).transpose(0, 1).reshape(S, D)
                        if prec == "bf16":
                            h = h + torch.mm(ao, wo.t())
                            xn2 = F.rms_norm(h, (D,), ln2, 1e-5)
                            gu = torch.mm(xn2, wgu.t())
                            g, u = gu.chunk(2, dim=-1)
                            return h + torch.mm(F.silu(g) * u, wdn.t())
                        elif prec == "w8a16":
                            h = h + ((torch.mm(ao, wo.to(torch.bfloat16).t()) * so) if w8_postscale else torch.mm(ao, (wo.to(torch.bfloat16) * so.unsqueeze(1)).t()))
                            xn2 = F.rms_norm(h, (D,), ln2, 1e-5)
                            gu = (torch.mm(xn2, wgu.to(torch.bfloat16).t()) * sgu) if w8_postscale else torch.mm(xn2, (wgu.to(torch.bfloat16) * sgu.unsqueeze(1)).t())
                            g, u = gu.chunk(2, dim=-1)
                            return h + ((torch.mm(F.silu(g) * u, wdn.to(torch.bfloat16).t()) * sdn) if w8_postscale else torch.mm(F.silu(g) * u, (wdn.to(torch.bfloat16) * sdn.unsqueeze(1)).t()))
                        else:
                            h = h + torch.mm(ao, pt_dequant_w4_bf16(wo_a, so_a).t())
                            xn2 = F.rms_norm(h, (D,), ln2, 1e-5)
                            gu = torch.mm(xn2, pt_dequant_w4_bf16(wgu_a, sgu_a).t())
                            g, u = gu.chunk(2, dim=-1)
                            return h + torch.mm(F.silu(g) * u, pt_dequant_w4_bf16(wdn_a, sdn_a).t())
                    return _layer

                def time_alt_baseline(layer_fn, label_tag: str, op_desc: str):
                    if compile_ok:
                        torch._dynamo.reset()
                        fn_exec = torch.compile(layer_fn, options={"max_autotune": False})
                    else:
                        fn_exec = layer_fn
                    def pt_alt_fn():
                        h = x0.clone()
                        for _ in range(L):
                            h = fn_exec(h)
                        pt_strong_out.copy_(h)
                        return pt_strong_out
                    pt_alt_fn(); torch.cuda.synchronize()
                    cg_alt = capture_cg(pt_alt_fn, warmup=2, verify_out=pt_strong_out, verify_ref=ref_y, verify_label=label_tag)
                    tma = time_interleaved_abba(cg_a, cg_alt, l2_buf, reps=6, inner=inner_n)
                    spd_a = tma["b_median_ms"] / tma["a_median_ms"]
                    cls_a = classify_ratio(spd_a)
                    del cg_alt
                    return {
                        "op_backend": op_desc,
                        "median_ms": round(tma["b_median_ms"], 4),
                        "alien_paired_ms": round(tma["a_median_ms"], 4),
                        "tok_s": round(tok_step * 1000.0 / tma["b_median_ms"], 1),
                        "alien_speedup": round(spd_a, 3),
                        "classification": cls_a,
                    }

                fw_dict = {
                    "pytorch_native_cg": {
                        "op_backend": "torch.mm" if prec == "bf16" else ("torch._weight_int8pack_mm" if prec == "w8a16" else "torch._weight_int4pack_mm"),
                        "median_ms": round(tm["b_median_ms"], 4),
                        "tok_s": round(tok_step * 1000.0 / tm["b_median_ms"], 1),
                        "alien_speedup": round(spd, 3),
                        "classification": cls,
                    }
                }
                if prec == "w8a16":
                    fw_dict["pytorch_native_cg"]["backend_note"] = "Pathological/slow native torch._weight_int8pack_mm kernel on this PyTorch build; see pytorch_dequant_mm_cg, pytorch_gptfast_postscale_cg, and strongest_baseline for fair comparison."
                if prec == "bf16":
                    if compile_ok:
                        fw_dict["pytorch_compile_cg"] = time_alt_baseline(
                            make_pt_alt_layer(False), f"of_bf16c_{mname}_{cname}", "torch.compile(bf16_layer)")
                elif prec == "w8a16":
                    fw_dict["pytorch_dequant_mm_cg"] = time_alt_baseline(
                        make_pt_alt_layer(False), f"of_w8pre_{mname}_{cname}",
                        f"{'torch.compile(' if compile_ok else ''}pure_pytorch_w8a16_pre_dequant + torch.mm{')' if compile_ok else ''}")
                    fw_dict["pytorch_gptfast_postscale_cg"] = time_alt_baseline(
                        make_pt_alt_layer(True), f"of_w8post_{mname}_{cname}",
                        f"{'torch.compile(' if compile_ok else ''}pure_pytorch_w8a16_gptfast_postscale_mm{')' if compile_ok else ''}")
                    fw_dict["pytorch_gptfast_postscale_cg"]["contract_note"] = "Post-scales GEMM output (x @ w.to(bf16).T) * s for Inductor GEMV fusion; differs in extreme-input overflow/rounding contract from pre-dequantized w*s."
                else:
                    fw_dict["pytorch_dequant_mm_cg"] = time_alt_baseline(
                        make_pt_alt_layer(False), f"of_w4deq_{mname}_{cname}",
                        f"{'torch.compile(' if compile_ok else ''}pure_pytorch_w4a16_dequant + torch.mm{')' if compile_ok else ''}")

                # Primary honest classification: against the STRONGEST (fastest) recorded PyTorch baseline on this cell!
                strong_name = min(fw_dict.keys(), key=lambda k: fw_dict[k]["median_ms"])
                strong_spd = fw_dict[strong_name]["alien_speedup"]
                strong_cls = fw_dict[strong_name]["classification"]
                tally_strong[strong_cls] += 1

                cell = {
                    "model": mname, "precision": prec, "cell": cname, "phase": phase,
                    "alien_decode_attention": ("h100_flash_decode" if use_fd else ("pytorch_sdpa_dh64" if phase == "decode" else "h100_embed_varlen_fa")),
                    "alien": {"median_ms": round(tm["a_median_ms"], 4), "tok_s": round(tok_step * 1000.0 / tm["a_median_ms"], 1)},
                    "frameworks": fw_dict,
                    "strongest_baseline": strong_name,
                    "speedup_vs_strongest": round(strong_spd, 3),
                    "classification_vs_strongest": strong_cls,
                    "inner_replays_per_evict": inner_n,
                    "parity": p_info,
                }
                if strong_cls == "loss":
                    cell["status"] = "Active WIP (optimization in progress)"
                all_cells.append(cell)
                del cg_a, cg_p, k_c, v_c
                gc.collect(); torch.cuda.empty_cache()
            print(f"  {mname}/{prec}: done (5 cells)", flush=True)

    out_obj = {
        "schema_version": 1,
        "suite": "h100_oss_frameworks",
        "benchmark_scope": "synthetic_shared_layer_fixed_kv_forward_pass",
        "provenance": prov,
        "models": models,
        "baselines_note": (
            "Shared-layer fixed-KV forward pass across 45 cells (3 models x 3 precisions x 5 cells). Note: llama3_1b (Dh=64) decode cells use PyTorch SDPA on the Alien side (disclosed per cell). Every cell compares against both PyTorch native CUDA Graph ops AND compiled/streaming PyTorch baselines (torch.compile for BF16; compiled pure-PyTorch pre-dequant+torch.mm and gpt-fast post-scale for W8A16; compiled pure-PyTorch dequant+torch.mm for W4A16). torch._weight_int8pack_mm is flagged as a pathological native backend on this build; summary_vs_pytorch_strongest_cg classifies every cell against its fastest PyTorch baseline."
            if compile_ok else
            "PARTIAL NO-COMPILE MODE (--allow-no-compile): torch.compile comparators omitted; BF16 cells record pytorch_native_cg only, and W8A16/W4A16 alternate baselines run eager pure-PyTorch."
        ),
        "summary_vs_pytorch_native_cg": tally_pt,
        "summary_vs_pytorch_strongest_cg": tally_strong,
        "cells": all_cells,
    }
    p = os.path.join(out_dir, "results_h100_oss_frameworks.json" if compile_ok else "results_h100_oss_frameworks_no_compile_partial.json")
    with open(p, "w") as f:
        json.dump(out_obj, f, indent=2)
    print(f"Wrote {p} (native={tally_pt}, strongest={tally_strong})", flush=True)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--lib1", required=True)
    ap.add_argument("--lib2", required=True)
    ap.add_argument("--out-dir", required=True)
    ap.add_argument("--git-sha", required=True)
    ap.add_argument("--base-commit", default="")
    ap.add_argument("--dirty-tree", type=int, required=True)
    ap.add_argument("--source-sha256", required=True)
    ap.add_argument("--sanity-sha256", required=True)
    ap.add_argument("--build-flags", required=True)
    ap.add_argument("--nvcc-version", default="pure-aln")
    ap.add_argument("--lib1-compiler", default="nvcc 12.8 (Batch 1)")
    ap.add_argument("--lib1-build-flags", default="-O3 -std=c++17 -arch=sm_90a")
    ap.add_argument("--lib2-compiler", default="Pure-Alien .aln -> PTX 8.5 sm_90a")
    ap.add_argument("--lib2-build-flags", default="")
    ap.add_argument("--suites", default="1,2,3,4")
    ap.add_argument("--allow-no-compile", action="store_true", help="Allow partial run without torch.compile comparators (never emits ALL_BATCH2_SUITES_PASS)")
    args = ap.parse_args()

    import re
    check(bool(re.fullmatch(r"[0-9a-f]{64}", args.sanity_sha256)), "--sanity-sha256 must be an exact 64-char lowercase hex sha256")
    check(bool(re.fullmatch(r"[0-9a-f]{64}", args.source_sha256)), "--source-sha256 must be an exact 64-char lowercase hex sha256")
    raw_tokens = [s.strip() for s in args.suites.split(",")]
    check(all(t in {"1", "2", "3", "4"} for t in raw_tokens) and len(raw_tokens) == len(set(raw_tokens)) and len(raw_tokens) > 0,
          f"Invalid or duplicate --suites: {args.suites}")
    sel = set(raw_tokens)

    os.makedirs(args.out_dir, exist_ok=True)
    torch.manual_seed(42)
    torch.cuda.manual_seed(42)

    lib1, lib2 = load_libs(args.lib1, args.lib2)
    l2_buf = make_l2_evict_buf()

    compile_ok = False
    x_p = torch.randn((32,), device="cuda", dtype=torch.bfloat16)
    try:
        f_p = torch.compile(lambda a: a * 2.0, fullgraph=True)
        probe_y = f_p(x_p)
        torch.cuda.synchronize()
        check_parity(probe_y, x_p * 2.0, "compile_probe", min_cos=0.9999, max_rel_l2=1e-4)
        compile_ok = True
    except Exception as ex:
        if not args.allow_no_compile:
            raise RuntimeError(f"VERIFICATION_FAILED: required torch.compile comparator probe failed: {type(ex).__name__}: {ex}") from ex
        print(f"[warn] --allow-no-compile active; torch.compile probe failed ({type(ex).__name__}: {str(ex)[:80]})", flush=True)

    try:
        import triton as _triton
        triton_ver = getattr(_triton, "__version__", "unknown").split("+")[0]
    except Exception:
        triton_ver = "unavailable"
    import platform
    cap = torch.cuda.get_device_capability(0)
    prov = {
        "base_commit": args.base_commit or args.git_sha,
        "code_commit": args.git_sha,
        "dirty_tree": bool(args.dirty_tree),
        "source_tree_sha256": args.source_sha256,
        "script_sha256": sha256_file(__file__),
        "lib1_sha256": sha256_file(args.lib1),
        "lib2_sha256": sha256_file(args.lib2),
        "sanity_bin_sha256": args.sanity_sha256,
        "build_flags": args.build_flags,
        "nvcc_version": args.nvcc_version,
        "lib1_compiler": args.lib1_compiler,
        "lib1_build_flags": args.lib1_build_flags,
        "lib2_compiler": args.lib2_compiler,
        "lib2_build_flags": args.lib2_build_flags or args.build_flags,
        "gpu": torch.cuda.get_device_name(0),
        "compute_capability": f"{cap[0]}.{cap[1]}",
        "python_version": platform.python_version().split("+")[0],
        "torch_version": torch.__version__.split("+")[0],
        "torch_cuda_version": getattr(torch.version, "cuda", "unknown"),
        "triton_version": triton_ver,
        "version_note": "stripped internal build suffix after '+' for Pure-OSS hygiene",
        "selected_suites": sorted(sel),
        "torch_compile_enabled": bool(compile_ok),
        "rng_policy": "per-suite deterministic seed (42 + suite_id), invariant to --suites split",
        "source_tree_hash_recipe": "sha256 over sorted(ext/ml/hopper/* + lib/common_util.aln + lib/ml/cuda_ptx_util.aln + lib/ml/cuda_hopper_sm90a_isa.aln) encoded as path\\0bytes\\0",
        "classification_statistic": "median_ms",
        "tie_band": [TIE_LO, TIE_HI],
        "timing_protocol": "interleaved counterbalanced A-B-B-A CUDA Graph with 256 MiB L2 eviction once per inner-replay sample group (per-suite inner_replays_per_evict recorded in each entry)",
    }

    if "1" in sel:
        run_suite_moe(lib2, l2_buf, prov, compile_ok, args.out_dir)
    if "2" in sel:
        run_suite_embed(lib1, lib2, l2_buf, prov, compile_ok, args.out_dir)
    if "3" in sel:
        run_suite_w4a16_llama3_8b(lib1, lib2, l2_buf, prov, compile_ok, args.out_dir)
    if "4" in sel:
        run_suite_oss_frameworks(lib1, lib2, l2_buf, prov, compile_ok, args.out_dir)
    if not compile_ok:
        print(f"\nPARTIAL_NO_COMPILE_SUITES_PASS: {','.join(sorted(sel))}", flush=True)
    elif sel == {"1", "2", "3", "4"}:
        print("\nALL_BATCH2_SUITES_PASS", flush=True)
    else:
        print(f"\nSELECTED_BATCH2_SUITES_PASS: {','.join(sorted(sel))}", flush=True)


if __name__ == "__main__":
    main()
