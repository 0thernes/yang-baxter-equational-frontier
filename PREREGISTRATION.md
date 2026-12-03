<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->

# PREREGISTRATION.md — Pre-Registered 30-Seed SYBA Search Benchmark

**Registered prior to executing the 30-seed benchmark run** (`rust/yb-forge`, `results/benchmark_seeds.csv`, `results/benchmark_stats.json`).

## 1. Research Question & Primary Hypotheses
Does sampling candidate order-$n = 3$ pairs $(L, R)$ directly on the bijective non-degenerate manifold (uniform random row-permutations for $L$ and column-permutations for $R$, **Treatment**) significantly increase the discovery rate of verified non-degenerate Set-Theoretic Yang–Baxter Algebras (SYBAs) compared to uniform random magma sampling over $[0, n)^{n \times n} \times [0, n)^{n \times n}$ (**Control**), at a fixed evaluation budget?

- **H1 (Primary — Paired Count Difference):** Mean paired difference $\Delta = \text{Treatment} - \text{Control} > 0$ tested via exact two-sided paired sign-flip permutation test ($2^{30}$ exact reference distribution, supplemented by 10,000-draw seeded Monte Carlo check).
- **H2 (Secondary — Non-Zero Seed Discovery Proportion):** Proportion of seeds with $\ge 1$ verified non-degenerate SYBA differs between Treatment and Control, tested via exact two-sided Fisher's exact test.

## 2. Fixed Experimental Parameters
- **Order:** $n = 3$ ($d = 3$).
- **Paired seeds:** $K = 30$ consecutive deterministic seeds `1..30` driving a deterministic `SplitMix64` PRNG inside `rust/yb-forge/src/main.rs`.
- **Budget:** Exactly `4,000` candidate $(L, R)$ draws per arm per seed (`120,000` draws per arm total).
- **Exact verifier:** Every hit is checked by exact QYBE (`check_qybe`) plus exact non-degeneracy (`check_non_degenerate`).
- **Effect sizes & CIs:** Seeded 10,000-resample percentile bootstrap 95% CI (`seed = 20260417`), Cliff's $\delta$, and paired Cohen's $d_z$.
- **Multiple-comparison control:** Holm–Bonferroni step-down adjustment across $\{H_1, H_2\}$ at family-wise $\alpha = 0.05$.

## 3. Stopping & Exclusion Rules
- Zero seeds excluded; zero post-hoc budget adjustments; all 30 paired rows written verbatim to `results/benchmark_seeds.csv`.
- Any deviation from this specification must be logged in `DEVIATIONS.md`.
