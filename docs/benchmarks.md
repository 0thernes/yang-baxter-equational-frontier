<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->

# Benchmarks & Performance Telemetry (`B26`, `B27`)

All measurements below were recorded verbatim on the author's workstation (Windows x86-64, ReFS Dev Drive `Z:\`, Lean 4.35.0, Rust `release`, C++20 `-O3`, Zig `ReleaseSafe`). No synthetic or interpolated timings are reported.

## 1. Pre-Registered 30-Seed SYBA Discovery Benchmark (`n = 3`)
Protocol frozen in [`PREREGISTRATION.md`](../PREREGISTRATION.md), raw 30-seed paired counts in [`results/benchmark_seeds.csv`](../results/benchmark_seeds.csv), full analysis in [`results/benchmark_stats.json`](../results/benchmark_stats.json).

| Arm | Seeds | Budget / Seed | Total Draws | Verified Hits | Non-Zero Seeds | Mean (SD) | Median [IQR] |
|---|---|---|---|---|---|---|---|
| **Control** (Uniform random magmas) | 30 | 4,000 | 120,000 | **0** | 0 / 30 | 0.000 (0.000) | 0.0 [0.0, 0.0] |
| **Treatment** (Bijective non-degenerate manifold) | 30 | 4,000 | 120,000 | **139** | 30 / 30 | 4.633 (1.790) | 5.0 [3.0, 6.0] |

- **Paired difference ($\Delta$):** mean `+4.633`, 10,000-resample seeded bootstrap 95% CI `[4.033, 5.267]` (`seed = 20260417`).
- **Effect sizes:** Cliff's $\delta = +1.000$ (complete stochastic dominance), paired Cohen's $d_z = 2.588$.
- **Exact hypothesis tests (Holm–Bonferroni adjusted across $H_1, H_2$):**
  - $H_1$ exact two-sided paired sign-flip permutation: $p = 2 / 2^{30} = 1.8626 \times 10^{-9}$ (Holm $p = 1.8626 \times 10^{-9}$).
  - $H_2$ exact two-sided Fisher's exact test: $p = 1.6911 \times 10^{-17}$ (Holm $p = 3.3822 \times 10^{-17}$).

## 2. Lean 4.35.0 Six-Kernel Verification & Polyglot Runtime Budgets

| Workload | Artifact / Command | Observed Wall Time | Budget Target | Status |
|---|---|---|---|---|
| Full Lean build (`--wfail`) + 26,059-theorem axiom sweep | `cd lean && lake build --wfail && lake env lean VerifyAxioms.lean` | 3.25 s (incremental) / ~28 s (cold) | < 60 s cold | PASS |
| `leanchecker --fresh Solution` | `scripts/verify_lean_six_kernels.py` | 51.60 s | < 120 s | PASS |
| `leanchecker-paranoid --fresh Solution` | `scripts/verify_lean_six_kernels.py` | 61.99 s | < 120 s | PASS |
| `con-leche --verified --jobs=8` (84,801 decls) | `scripts/verify_lean_six_kernels.py` | 12.41 s | < 30 s | PASS |
| `con-ron --verified --jobs=8` (84,801 decls) | `scripts/verify_lean_six_kernels.py` | 8.30 s | < 30 s | PASS |
| `nanoda_bin 0.4.19` (86,238 decls) | `scripts/verify_lean_six_kernels.py` | 46.37 s | < 90 s | PASS |
| Live negative tamper test | `scripts/verify_lean_six_kernels.py` | 1.03 s | < 5 s | PASS |
| Safe Rust `yb-forge endless 2 180` (312 depth-2 laws) | `yb-forge endless 2 180` | ~0.01 s | < 1 s | PASS |
| Full 10-suite Build Standard test suite (`tests/test_all.py`) | `python tests/test_all.py` | ~3.1 s | < 15 s | PASS |

## 3. Regression Tracking Over Time (`B27`)
Report-only timing telemetry is persisted in `results/six_kernels_receipt.json` and `docs/run-log.md` on each verification run; CI workflows log elapsed times without brittle wall-clock failure gates.
