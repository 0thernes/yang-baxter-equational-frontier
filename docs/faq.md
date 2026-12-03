<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->

# Frequently Asked Questions (FAQ)

## Why zero Mathlib in Lean 4.35.0?
Zero external dependencies keeps our trusted computing base minimal, eliminates Mathlib version churn, enables ~3-second full rebuilds of 26,059 theorems, and makes independent multi-kernel verification (`leanchecker`, `con-leche`, `con-ron`, `nanoda_bin`) fast and completely self-contained. See [ADR 0001](adr/0001-zero-mathlib-lean435.md).

## Are all 26,059 theorems completely axiom-free?
No—and we report the exact verified breakdown transparently (`results/axioms_report.txt`). Exactly **4,403** theorems depend on literally **zero** axioms (including all 1,845 universal atlas implications, T04–T11, T18, and T20). T12 uses `[propext]`, T13–T17 and T22 use `[propext, Quot.sound]`, and finite `FinSYBA` witness theorems use Lean's three standard axioms `[propext, Classical.choice, Quot.sound]`. Zero theorems use `sorryAx`, `native_decide`, or custom axioms.

## Does this paper claim to solve any of the 1,900 open problems from external magma mega-atlases?
No. Exactly `0 / 1,900` external magma problems are claimed retired. Our $144 \times 144$ atlas targets coupled two-operation Set-Theoretic Yang–Baxter Algebras (SYBA), closing $20{,}258 / 20{,}592$ ($98.38\%$) ordered pairs with 334 open pairs explicitly indexed in `data/atlas_manifest.json`.

## Why are Eshkol and Moonlab labeled `numerical_approximation` instead of `kernel-checked`?
Because Eshkol v1.3.6 dual-number AD and Moonlab v1.2.1 WASM statevector simulations use IEEE-754 float64 arithmetic. All exact mathematical claims (including the flat Fubini–Study QGT metric $\det g = 1/32$ and the 2-unitary property of $M_{\mathrm{ord6}} \bmod m$) are proved algebraically in Lean 4 (`CocycleQGT.lean`, `UnimodularSL4.lean`) without floating-point arithmetic.

## Why does `Challenge.lean` contain `sorry`?
`lean/Challenge.lean` is the isolated Palomar target specification (32 theorem signatures, 154 lines) intentionally excluded from `defaultTargets` in `lean/lakefile.toml`. Its sole purpose is to let independent comparators verify that `lean/Solution.lean` proves the exact target signatures without altering statements. Zero `sorry` appears anywhere in `lean/YBLattice/` or `lean/Solution.lean`.

## Why did you use 8 programming languages?
To eliminate single-implementation bias via differential verification (`B11`) and leverage domain strengths: Lean 4 for kernel proof, x86-64 NASM + C11 for high-throughput finite enumeration/fuzzing, C++20 for exhaustive $\mathrm{GL}_4(\mathbb{F}_q)$ census, Safe Rust for unbounded depth-$k$ shard generation and seeded benchmarking, Zig `ReleaseSafe` for bounds-checked independent cross-checking, Eshkol for live dual-number AD, Moonlab WASM for 6-qubit quantum circuit verification, and Python/CaDiCaL for SAT witness synthesis and orchestration.
