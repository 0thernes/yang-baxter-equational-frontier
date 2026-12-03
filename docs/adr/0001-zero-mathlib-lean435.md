<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->

# ADR 0001: Zero-Mathlib Lean 4.35.0 Formalization Architecture

- **Status:** Accepted (2026-12-03)
- **Deciders:** Alexander Stephen Donahue

## Context
Large formal-mathematics projects built on Mathlib inherit millions of lines of transitive dependencies, heavy `.olean` downloads, frequent toolchain breakage, and slower independent multi-kernel export (`lean4export` / `con-leche` / `con-ron` / `nanoda_bin`).

## Decision
Build the entire BRAID-LATTICE formalization (`lean/YBLattice/`, `Challenge.lean`, `Solution.lean`) directly on Lean 4.35.0 core (`Init`) with **zero Mathlib dependencies**, `autoImplicit = false`, and Palomar `module` headers, defining minimal self-contained `SYBA`, `FinSYBA`, and `CRing` structures.

## Consequences
- **Positive:** Complete cold builds take seconds, incremental builds take ~3.25 s, exported NDJSON (`84,801` declarations) checks in 8–62 s across 6 independent Lean kernels, and 4,403 theorems (including all 1,845 universal atlas implications) require literally **zero** axioms.
- **Trade-off:** We prove our own small constructive finite pigeonhole (`fin_pair_surjective_of_injective`) and $2\times 2$ ring matrix determinant/trace lemmas (~120 lines total) instead of importing Mathlib's `Matrix` library.
