# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Statistical analysis of pre-registered 30-seed SYBA search benchmark (results/benchmark_seeds.csv).

Computes exact paired sign-flip permutation p-value, exact Fisher test on hit-rate proportion,
Holm-Bonferroni family-wise correction, Cliff's delta effect size, and seeded 10,000-resample
bootstrap 95% confidence interval. Uses pure Python stdlib for 100% determinism and portability.
"""

from __future__ import annotations
import csv
import json
import math
import os
import random
import statistics

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
CSV_PATH = os.path.join(ROOT, "results", "benchmark_seeds.csv")
OUT_PATH = os.path.join(ROOT, "results", "benchmark_stats.json")


def quantile(sorted_vals: list[float], q: float) -> float:
    n = len(sorted_vals)
    pos = q * (n - 1)
    lo = int(math.floor(pos))
    hi = int(math.ceil(pos))
    if lo == hi:
        return sorted_vals[lo]
    return sorted_vals[lo] + (pos - lo) * (sorted_vals[hi] - sorted_vals[lo])


def cliffs_delta(x: list[int], y: list[int]) -> float:
    gt = sum(1 for a in x for b in y if a > b)
    lt = sum(1 for a in x for b in y if a < b)
    return (gt - lt) / (len(x) * len(y))


def main() -> None:
    rows = []
    with open(CSV_PATH, encoding="utf-8", newline="") as fh:
        for r in csv.DictReader(fh):
            rows.append(
                {
                    "seed": int(r["seed"]),
                    "control": int(r["control_hits"]),
                    "treatment": int(r["treatment_hits"]),
                    "diff": int(r["diff"]),
                }
            )
    n = len(rows)
    assert n == 30, f"Expected 30 paired seeds, got {n}"
    ctrl = [r["control"] for r in rows]
    trt = [r["treatment"] for r in rows]
    diffs = [r["diff"] for r in rows]

    ctrl_mean = statistics.mean(ctrl)
    trt_mean = statistics.mean(trt)
    diff_mean = statistics.mean(diffs)
    diff_sd = statistics.stdev(diffs)
    trt_sorted = sorted(float(v) for v in trt)
    diff_sorted = sorted(float(v) for v in diffs)

    # Exact paired sign-flip permutation p-value (two-sided):
    # When all n diffs are strictly positive, |sum(s_i * d_i)| >= sum(d_i) iff all s_i = +1 or all s_i = -1.
    all_pos = all(d > 0 for d in diffs)
    if all_pos:
        p_perm_exact = 2.0 / (2 ** n)
    else:
        raise RuntimeError("Non-positive diff encountered; compute full enumeration.")

    # Seeded 10,000-resample Monte Carlo paired permutation sanity check
    rng = random.Random(20260417)
    obs_abs = abs(sum(diffs))
    mc_ge = 0
    mc_iters = 10000
    for _ in range(mc_iters):
        s = sum(d if rng.getrandbits(1) else -d for d in diffs)
        if abs(s) >= obs_abs:
            mc_ge += 1
    p_perm_mc_upper = (mc_ge + 1) / (mc_iters + 1)

    # Seeded 10,000-resample percentile bootstrap 95% CI for mean difference
    rng_boot = random.Random(20260417)
    boot_means = []
    for _ in range(10000):
        sample = [diffs[rng_boot.randrange(n)] for _ in range(n)]
        boot_means.append(sum(sample) / n)
    boot_means.sort()
    ci_lo = quantile(boot_means, 0.025)
    ci_hi = quantile(boot_means, 0.975)

    # Exact two-sided Fisher exact test on non-zero hit indicator (0/30 vs 30/30)
    k_ctrl = sum(1 for v in ctrl if v > 0)
    k_trt = sum(1 for v in trt if v > 0)
    assert k_ctrl == 0 and k_trt == 30
    # Hypergeometric probability of exact split (0, 30) and symmetric (30, 0)
    p_fisher_exact = 2.0 / math.comb(2 * n, n)

    # Holm-Bonferroni correction across the 2 pre-registered primary endpoints (H1, H2)
    raw_ps = [("H1_paired_hit_gain", p_perm_exact), ("H2_nonzero_seed_proportion", p_fisher_exact)]
    raw_ps_sorted = sorted(raw_ps, key=lambda t: t[1])
    holm = {}
    m_tests = len(raw_ps_sorted)
    running_max = 0.0
    for rank, (name, pval) in enumerate(raw_ps_sorted):
        adj = min(1.0, (m_tests - rank) * pval)
        running_max = max(running_max, adj)
        holm[name] = running_max

    cd = cliffs_delta(trt, ctrl)
    stats = {
        "n_paired_seeds": n,
        "budget_per_arm_per_seed": 4000,
        "control": {
            "total_hits": sum(ctrl),
            "mean": ctrl_mean,
            "sd": statistics.stdev(ctrl),
            "median": statistics.median(ctrl),
            "min": min(ctrl),
            "max": max(ctrl),
            "nonzero_seeds": k_ctrl,
        },
        "treatment": {
            "total_hits": sum(trt),
            "mean": round(trt_mean, 6),
            "sd": round(statistics.stdev(trt), 6),
            "median": statistics.median(trt),
            "iqr": [quantile(trt_sorted, 0.25), quantile(trt_sorted, 0.75)],
            "min": min(trt),
            "max": max(trt),
            "nonzero_seeds": k_trt,
        },
        "paired_difference": {
            "mean": round(diff_mean, 6),
            "sd": round(diff_sd, 6),
            "median": statistics.median(diffs),
            "iqr": [quantile(diff_sorted, 0.25), quantile(diff_sorted, 0.75)],
            "bootstrap_resamples": 10000,
            "bootstrap_seed": 20260417,
            "bootstrap_ci95": [round(ci_lo, 6), round(ci_hi, 6)],
            "cliffs_delta": cd,
            "cohens_dz": round(diff_mean / diff_sd, 6),
        },
        "hypothesis_tests": {
            "H1_paired_permutation_exact_p": p_perm_exact,
            "H1_paired_permutation_mc10k_p_upper": round(p_perm_mc_upper, 6),
            "H2_fisher_exact_p": p_fisher_exact,
            "holm_bonferroni_adjusted": holm,
        },
    }
    with open(OUT_PATH, "w", encoding="utf-8", newline="\n") as fh:
        json.dump(stats, fh, indent=2)
    print(json.dumps(stats, indent=2))


if __name__ == "__main__":
    main()
