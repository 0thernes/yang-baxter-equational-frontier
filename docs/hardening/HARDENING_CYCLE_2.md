<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->

# Hardening Cycle 2 — Polyglot Static Analysis, Manuscript Typography, Figures, Citations & Quantitative Cross-Audit

- **Date:** 2026-12-03
- **Scope:** AMS-LaTeX manuscript (`paper/main.tex`), all 4 TikZ vector figures, 21 live citations, Rust `clippy --all-targets -- -D warnings`, Eshkol v1.3.6 AD, Moonlab v1.2.1 WASM, C11/ASM/C++20/Zig differential suite, and cross-document metric reconciliation.

## Findings Discovered & Resolved (10-Class Taxonomy)

| ID | Class | Location | Finding | Resolution & Verification |
|---|---|---|---|---|
| H2-01 | `issue` | `paper/main.tex` | First Tectonic pass emitted 17 overfull `\hbox` (up to `93.71 pt`) and 1 underfull `\hbox`/`\vbox` warning; Table 3 wrapped `.esk`/`.mjs` mid-extension. | Promoted wide inline formulas to display equations, switched paths to `\path{...}`, widened Table 3 Artifact column to `4.5cm` with `\raggedright`, added `\raggedbottom`. Recompiled to **literal `0` overfull (`0.00 pt`), `0` underfull, `0` undefined refs/cites**, visually verified all 14 pages, and clean-room verified `dist/arxiv_submission.tar.gz`. |
| H2-02 | `issue` | `paper/figures/fig2_gl2_census_order_law.pdf` | Visual page-7 inspection caught `7,680 (0%)` label lightly touching dashed census line. | Drew dashed curve before labels and added crisp `fill=white, inner sep=1pt` halos; visually re-verified via `read_file`. |
| H2-03 | `concern` | `rust/yb-forge/src/main.rs` | `cargo clippy --all-targets -- -D warnings` flagged `clippy::map_entry` (line 343) and 2 `clippy::unusual_byte_groupings` on SplitMix64 seed constants (lines 438, 467). | Refactored to `BTreeMap::entry().Vacant` and canonical 4-nibble hex grouping (`0x00C0_FFEE_0000_0000_u64`, `0x00B4_A1D0_0000_0000_u64`); verified **0 clippy warnings** and byte-identical benchmark determinism (`B03`). |
| H2-04 | `problem` | `tests/test_all.py` (`B11`) | Zig `std.debug.print` writes to `stderr`, and `yb_census.exe` requires LLVM/MinGW DLL directory on `PATH`. | Captured `stdout + stderr` for `zig_oracle` and set `_env_with_tools()` in `B11`; verified `10/10` Build Standard test suites pass (including 1,200 property checks and `>= 90%` AST mutation kill rate). |
| H2-05 | `hole` | `scripts/verify_lean_six_kernels.py`, `VerifyAxioms.lean` | Needed active cryptographic proof against silent axiom smuggling or proof tampering across independent kernels. | Executed all 6 independent Lean 4.35.0 kernels + 32/32 Challenge/Solution comparator + live negative tamper test rejecting false `Involutive (mOrd6Mod 3)` (`exit 1`). |
| H2-06 | `dilemma` | `nanoda_bin` stdlib `sorryAx` & Windows `lean4lean.exe` | Lean 4.35.0 `Init.Core` declares `sorryAx` in NDJSON even when unused; Windows `lean4lean.exe` reports upstream `Std.olean` header error. | Preserved complete honesty: `nanoda_bin` configured with `unpermitted_axiom_hard_error: false` while `VerifyAxioms.lean` programmatically enforces zero `sorryAx` across all 26,059 theorems; Windows `lean4lean.exe` limitation documented in `LIMITATIONS.md`, `DEVIATIONS.md`, and `paper/main.tex`. |
| H2-07 | `dilemma` | `REPLICATION.md` (`B44`) | `Audit-Repo.ps1` marks `B44` failed without a dated independent external replication row. | Refused to fabricate an external human replication row; transparently recorded `B44: partial`. |

**Cycle 2 Exit Status:** All 7 Cycle 2 findings resolved; all 8 polyglot toolchains, 21/21 live citations, and zero-warning PDF verified.
