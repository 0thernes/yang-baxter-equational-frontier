<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->

# AGENTS.md — Canonical Agent Instructions for `yang-baxter-equational-frontier`

This file is the single canonical guide for coding and research agents working in `yang-baxter-equational-frontier` (BRAID-LATTICE). `CLAUDE.md`, `GEMINI.md`, and `.cursor/rules/build-standard.mdc` point here.

## Mission & Architecture
- **Goal:** Machine-checked Lean 4.35.0 formalization of Set-Theoretic Yang–Baxter Algebras (SYBA), Characteristic-2 Rigidity in $\mathrm{GL}_4(R)$, all-square $\mathrm{SL}_4(\mathbb{Z})$ 2-unitary gates, birack 2-cocycle quantum geometry, and a $144 \times 144$ equational implication atlas, backed by an 8-toolchain polyglot verification stack and an AMS-LaTeX preprint.
- **Zero-Mathlib Lean 4.35.0:** All Lean files live under `lean/` (`lean-toolchain` pinned to `leanprover/lean4:v4.35.0`, `autoImplicit = false`, Palomar `module` headers). Never add `sorry`, `admit`, `native_decide`, or custom `axiom` declarations to `lean/YBLattice/` or `lean/Solution.lean`. (`lean/Challenge.lean` is the isolated Palomar target specification excluded from `defaultTargets`.)

## Hard Rules (Non-Negotiable)
1. **Identity & Legal Hygiene:** Author and copyright holder is `Alexander Stephen Donahue` (ORCID `0009-0006-8168-9648`, `Independent Researcher, Spokane, WA, USA`, `0_0@0thernes.art`). NEVER assert `0thernes LLC` as an affiliation, institution, or copyright holder.
2. **Epistemic Honesty:** Never claim peer review, fabricated DOIs, or external grand-atlas retirements. Separate `kernel-checked`, `certificate-checked`, `numerical_approximation`, and `open` strictly (`CLAIMS.md`, `LIMITATIONS.md`).
3. **Git & Repo Standards (Build Standard v1.2.0 R1–R8):** Commit directly to `main`, unsigned commits/tags only, no git hooks, no branch protection, no PR templates, no Copilot files, no Dependabot. CI workflows are strictly informational.
4. **Windows Bracket-Path Safety:** If working under `Z:\[Vibe Coded (AI)]\ANTIGRAVITY\...`, always use `-LiteralPath` in PowerShell file cmdlets.
5. **Verbatim Axiom Consistency:** Whenever Lean theorems change, regenerate `results/axioms_report.txt` and synchronize `README.md`, then run `python scripts/check_readme_axioms.py`.

## Primary Verification Commands
- Lean build + axiom sweep: `cd lean && lake build --wfail && lake env lean VerifyAxioms.lean`
- Six-kernel Lean audit + live tamper test: `python scripts/verify_lean_six_kernels.py`
- Full Build Standard test suite: `python tests/test_all.py`
- README verbatim axiom check: `python scripts/check_readme_axioms.py`
- Live citation check: `python scripts/check_citations.py`
- Zero-warning AMS-LaTeX PDF + clean-room arXiv tarball: `python scripts/build_paper.py`
- Build Standard audit: `pwsh scripts/Audit-Repo.ps1 -Path .`

## Finding Classes (10-Class Hardening Taxonomy)
Use the exact 10 classes in `HARDENING_LOG.md` and `.github/labels.tsv`:
`bug`, `error`, `issue`, `problem`, `concern`, `dilemma`, `conflict`, `gap`, `hole`, `blindspot`.
