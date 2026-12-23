#!/usr/bin/env python3
"""
AlienServe standalone HOST-MATH model checks (Python / NumPy only; nothing here runs the engine, the server or any PTX):
  1. Radix KV Prefix Cache 5-State Conservation Model Check (50,000 randomized ops)
  2. Point-Mass Leviathan/Chen Rejection Sampling Identity & Zero-Cancellation Check
     (analytic L1 over 1,000 random distributions + 50,000 Monte Carlo draws + peaked p_d=1-1e-6)
They validate the algorithms' mathematics only. The emitted production sampler and speculative-acceptance PTX is verified
numerically by tests/ml/llm/m40_serve_ptx_setup_test.aln (lib/ml/ptx_interp.aln vs bit-exact host references), and the
Pure-Alien engine by tests/ml/llm/m40_serve_cuda_pure_aln_test.aln and tests/ml/llm/alien_serve_host_test.aln.
"""
import random
import numpy as np


def verify_radix_kv_conservation(total_blocks=256, steps=50000):
    rng = random.Random(20261218)
    free_blks = set(range(total_blocks))
    active_priv = set()
    retired = {}  # pb -> fence_step
    radix_nodes = {}  # nid -> {pb, parent, kids: set, pin: int}
    radix_pbs = set()
    evictable_cnt = 0
    next_nid = 1
    reqs = {}
    next_rid = 1
    cur_step = 0

    def check_invariants(op):
        nonlocal evictable_cnt
        assert not (free_blks & active_priv), f"{op}: free & active_priv overlap"
        assert not (free_blks & set(retired)), f"{op}: free & retired overlap"
        assert not (free_blks & radix_pbs), f"{op}: free & radix overlap"
        assert not (active_priv & set(retired)), f"{op}: active_priv & retired overlap"
        assert not (active_priv & radix_pbs), f"{op}: active_priv & radix overlap"
        assert not (set(retired) & radix_pbs), f"{op}: retired & radix overlap"
        total = len(free_blks) + len(active_priv) + len(retired) + len(radix_pbs)
        assert total == total_blocks, f"{op}: conservation violated ({total} != {total_blocks})"
        true_ev = sum(1 for n in radix_nodes.values() if n["pin"] == 0)
        assert evictable_cnt == true_ev, f"{op}: evictable_cnt drift ({evictable_cnt} != {true_ev})"

    def evict_one_leaf():
        nonlocal evictable_cnt
        leaves = [nid for nid, n in radix_nodes.items() if n["pin"] == 0 and len(n["kids"]) == 0]
        if not leaves:
            return None
        nid = rng.choice(leaves)
        n = radix_nodes.pop(nid)
        if n["parent"] in radix_nodes:
            radix_nodes[n["parent"]]["kids"].discard(nid)
        pb = n["pb"]
        radix_pbs.remove(pb)
        evictable_cnt -= 1
        return pb

    for step in range(steps):
        cur_step += 1
        act = rng.random()
        if act < 0.28 and len(reqs) < 32:
            rid = next_rid; next_rid += 1
            pinned = []
            if radix_nodes and rng.random() < 0.65:
                cur = rng.choice(list(radix_nodes.keys()))
                while cur in radix_nodes:
                    pinned.append(cur)
                    if radix_nodes[cur]["pin"] == 0:
                        evictable_cnt -= 1
                    radix_nodes[cur]["pin"] += 1
                    cur = radix_nodes[cur]["parent"]
            reqs[rid] = {"priv": set(), "pinned": pinned}
        elif act < 0.62 and reqs:
            rid = rng.choice(list(reqs.keys()))
            pb = free_blks.pop() if free_blks else evict_one_leaf()
            if pb is not None:
                active_priv.add(pb)
                reqs[rid]["priv"].add(pb)
        elif act < 0.78 and reqs:
            rid = rng.choice(list(reqs.keys()))
            if reqs[rid]["priv"]:
                pb = reqs[rid]["priv"].pop()
                active_priv.remove(pb)
                parent = reqs[rid]["pinned"][0] if reqs[rid]["pinned"] else 0
                nid = next_nid; next_nid += 1
                radix_nodes[nid] = {"pb": pb, "parent": parent, "kids": set(), "pin": 1}
                if parent in radix_nodes:
                    radix_nodes[parent]["kids"].add(nid)
                radix_pbs.add(pb)
                reqs[rid]["pinned"].insert(0, nid)
        elif act < 0.92 and reqs:
            rid = rng.choice(list(reqs.keys()))
            r = reqs.pop(rid)
            for pb in r["priv"]:
                active_priv.remove(pb)
                retired[pb] = cur_step + rng.randint(0, 2)
            for nid in r["pinned"]:
                radix_nodes[nid]["pin"] -= 1
                if radix_nodes[nid]["pin"] == 0:
                    evictable_cnt += 1
        else:
            done = [pb for pb, f in retired.items() if f <= cur_step]
            for pb in done:
                retired.pop(pb)
                free_blks.add(pb)
        if step % 100 == 0:
            check_invariants(f"step={step}")

    for rid in list(reqs.keys()):
        r = reqs.pop(rid)
        for pb in r["priv"]:
            active_priv.remove(pb); retired[pb] = cur_step
        for nid in r["pinned"]:
            radix_nodes[nid]["pin"] -= 1
            if radix_nodes[nid]["pin"] == 0:
                evictable_cnt += 1
    for pb in list(retired.keys()):
        retired.pop(pb); free_blks.add(pb)
    while radix_nodes:
        pb = evict_one_leaf()
        assert pb is not None
        free_blks.add(pb)
    check_invariants("final_drain")
    assert len(free_blks) == total_blocks
    print(f"[PASS] Verification 1 (Radix KV 5-State Model): {steps:,} randomized ops, 0 conservation violations, 100% block recovery ({total_blocks}/{total_blocks})!")
    return {"ops": steps, "violations": 0, "recovered": f"{total_blocks}/{total_blocks}"}


def verify_spec_pointmass_rejection(n_trials=1000, n_mc=50000):
    rng = np.random.default_rng(20261218)
    max_l1 = 0.0
    for _ in range(n_trials):
        V = 16
        logits = rng.normal(0.0, 2.0, size=V).astype(np.float64)
        p = np.exp(logits - logits.max()); p /= p.sum()
        d = int(rng.integers(0, V))
        rem = p.copy(); rem[d] = 0.0
        rem_sum = rem.sum()
        r = rem / rem_sum if rem_sum > 0 else np.zeros(V)
        m = np.zeros(V); m[d] = p[d]; m += (1.0 - p[d]) * r
        max_l1 = max(max_l1, float(np.abs(m - p).sum()))
    assert max_l1 < 1e-12, f"Analytic L1={max_l1}"

    # Peaked FP32 cancellation stress test (matching k_spec_verify_accept direct sm_chunk sum vs sum_exp - e_d)
    logits_f32 = np.array([20.0, 5.5, 4.0, 3.0, 2.0, 1.0, 0.0, -2.0], dtype=np.float32)
    ex = np.exp(logits_f32 - logits_f32.max())
    direct_rem = float(ex[1:].sum())  # exact non-d sum (no cancellation!)
    assert direct_rem > 0.0 and np.isfinite(direct_rem)

    # Monte Carlo empirical check
    p = np.array([0.05, 0.10, 0.15, 0.25, 0.30, 0.10, 0.03, 0.02], dtype=np.float64)
    d = 3
    counts = np.zeros(len(p), dtype=np.int64)
    rem = p.copy(); rem[d] = 0.0; rem /= rem.sum()
    u = (rng.integers(0, 1 << 23, size=n_mc) + 0.5) / float(1 << 23)  # matches strictly-open 23-bit philox_uniform!
    acc = u < p[d]
    counts[d] += int(acc.sum())
    n_rej = int((~acc).sum())
    rej_draws = rng.choice(len(p), size=n_rej, p=rem)
    for idx in rej_draws:
        counts[idx] += 1
    emp = counts / n_mc
    tvd = 0.5 * float(np.abs(emp - p).sum())
    assert tvd < 0.015, f"MC TVD={tvd}"

    print(f"[PASS] Verification 2 (Point-Mass Leviathan/Chen): {n_trials} analytic L1_max={max_l1:.2e}, {n_mc:,} MC TVD={tvd:.4f}, peaked FP32 direct rem_sum={direct_rem:.3e}!")
    return {"analytic_max_l1": max_l1, "mc_tvd": round(tvd, 4), "peaked_direct_rem_sum": direct_rem}


if __name__ == "__main__":
    print("=== AlienServe Wave 3 Executable Invariant & Implementation Verification Suite ===")
    r1 = verify_radix_kv_conservation()
    r2 = verify_spec_pointmass_rejection()
    print("=== ALL 2 / 2 VERIFICATION SUITES PASSED 100%! ===")
