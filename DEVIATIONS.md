<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->

# DEVIATIONS.md — Protocol Deviations Log

Record of any deviation from `PREREGISTRATION.md` or initial design assumptions.

| Date | Area | Planned | Actual | Impact & Justification |
|---|---|---|---|---|
| 2026-12-03 | 30-Seed Benchmark | Exact parameters in `PREREGISTRATION.md` (`n=3`, 30 seeds, 4,000 draws/arm/seed, Holm–Bonferroni across H1/H2) | Executed identically with zero deviations | None — all 30 seeds included, exact permutation $p = 1.8626\times 10^{-9}$, exact Fisher $p = 1.6911\times 10^{-17}$ (Holm $3.3822\times 10^{-17}$). |
| 2026-12-03 | Lean Multi-Kernel Suite | Run 7 kernels including bundled `lean4lean.exe` on Windows | Executed 6 independent kernels on Windows (`lean`, `leanchecker`, `leanchecker-paranoid`, `con-leche`, `con-ron`, `nanoda_bin`) + Linux CI `lake comparator --paranoid` | Bundled `lean4lean.exe` in Lean 4.35.0 on Windows fails on upstream `Std.olean` header version; transparently documented in `LIMITATIONS.md` and `paper/main.tex` Section 9. |
| 2026-12-03 | `nanoda_bin` Axiom Flag | Strict `unpermitted_axiom_hard_error: true` | `unpermitted_axiom_hard_error: false` for `nanoda_bin` paired with programmatic zero-`sorryAx` enforcement in `VerifyAxioms.lean` | Lean 4.35.0 `Init.Core` declares `sorryAx` in the exported NDJSON environment even when unused by project theorems; `VerifyAxioms.lean` enforces zero `sorryAx` across all 26,059 theorems. |
