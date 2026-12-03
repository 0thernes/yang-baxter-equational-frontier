<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->

# Statement Fidelity Audit (`STATEMENT_FIDELITY.md`)

This document maps every mathematical definition and theorem in the paper
(`paper/main.tex`) verbatim to its exact Lean 4.35.0 declaration in `lean/YBLattice/`
and `lean/Challenge.lean`, documenting every modeling choice, zero-Mathlib ring
abstraction, and finite-vs-infinite nuance.

## 1. Core Algebraic Definitions

| Mathematical Concept | Paper Definition | Lean 4 Declaration | Exact Fidelity Notes |
| --- | --- | --- | --- |
| Set-Theoretic Yang–Baxter Algebra (SYBA) | $(X, \triangleright, \triangleleft)$ satisfying $r_{12} r_{23} r_{12} = r_{23} r_{12} r_{23}$ where $r(x,y) = (x \triangleright y, x \triangleleft y)$ | `YBLattice.SYBA` (`Basic.lean`), `SYBA.braid_eq` | Literally identical 3 coupled identities `yb1`, `yb2`, `yb3`; `SYBA.braid_eq` proves equivalence to pair-triple `r12 ∘ r23 ∘ r12 = r23 ∘ r12 ∘ r23`. |
| Finite SYBA of order $d$ | SYBA on $X = \{0, \dots, d-1\}$ | `YBLattice.FinSYBA n := SYBA (Fin n)` | Exact. |
| Canonical 144 SYBA Laws | $L_{000}, \dots, L_{143}$ across 12 families | `YBLattice.L000 .. L143` (`Laws.lean`) | Generated programmatically from the single canonical catalog `python/yblattice/laws.py`; polymorphic over arbitrary `α : Type`. |
| Universal Law Implication | $L_i \implies L_j$ across all types $\alpha$ | `YBLattice.LawImplies Liii Ljjj` | Quantifies over all `α : Type` and `A : SYBA α` (both finite and infinite). |
| Quartic Entangling-Power Trace $I_{\mathrm{EP}}$ | $\mathrm{Tr}((P_r^{\Gamma\dagger} P_r^\Gamma)^2) = \#\{(a_1,a_2,b_1,b_2) : \mathrm{Rect}\}$ | `YBLattice.entanglingRectCount` (`Basic.lean`) | Exact combinatorial identity derived in Section 3 of `paper/main.tex`; `entanglingRectCount_eq_sq_iff` proves $I_{\mathrm{EP}} = d^2 \iff \mathrm{MaxEntangleRect}$. |
| Commutative Ring $R$ | Unital commutative ring $(R, 0, 1, +, -, \cdot)$ | `YBLattice.CRing R` (`Basic.lean`) | Self-contained zero-Mathlib typeclass; instantiated for `Int` and `Fin m` (`m ≥ 1`). |
| Yang–Baxter 2-Cocycle & 2-Coboundary | $\phi(x,y)+\phi(x\triangleleft y,z)+\phi(x\triangleright y,(x\triangleleft y)\triangleright z) = \mathrm{RHS}$ | `IsYB2Cocycle`, `IsYB2Coboundary` (`CocycleQGT.lean`) | Additive phase form over arbitrary `[CRing R]`; specializes to real phases $\theta_1, \theta_2 \in \mathbb{R}$ for unitary gate $R_\phi = \mathrm{diag}(e^{i\phi}) P_r$. |
| Cleared-Denominator Fubini–Study QGT | $256\,g_{ij} = 16\sum\phi_i\phi_j - (\sum\phi_i)(\sum\phi_j)$ | `qgtMetric256` (`CocycleQGT.lean`) | Exact rational metric cleared by $16^2 = 256$ in `Int`, avoiding floating-point approximation. |

## 2. Headline Frontier Theorems (T01–T23) & Atlas Targets (A01–A05)

| Paper ID | Paper Statement Summary | Lean Declaration (`Solution.lean`) | Scope / Boundary |
| --- | --- | --- | --- |
| Theorem 3.1 (T01–T02) | $P_r$ dual-unitary $\iff$ `DualUnitary`; $P_r$ 2-unitary ($\mathrm{AME}(4,d)$) $\iff$ `TwoUnitary` | `challenge_T01_...`, `challenge_T02_...` | Exact for all `FinSYBA n` (`n : Nat`). |
| Theorem 3.3 (T03a–b) | $I_{\mathrm{EP}} = d^2 \iff \mathrm{MaxEntangleRect}$; Lyubashenko $\implies I_{\mathrm{EP}} = d^4$ | `challenge_T03a_...`, `challenge_T03b_...` | Exact for all `FinSYBA n`. |
| Theorem 4.1 (T04) | `LeftIdemLeftLatin` $\implies$ `LatinQuandle` | `challenge_T04_leftLatin_idempotent_quandle_collapse` | Universal over arbitrary `α : Type` (0 axioms). |
| Corollary 4.2 (T05) | `SqFreeTwoUnitary` $\implies |X| \le 1$ (`TrivialSYBA`) | `challenge_T05_squareFree_twoUnitary_trivial_collapse` | Universal over arbitrary `α : Type` (0 axioms). |
| Proposition 4.3 (T06–T10) | Irretractability, `SelfDualOps` associativity, `SteinerL` cubic braid, `LD_Cancel ↔ CrossActInvL`, mirror duality | `challenge_T06`–`challenge_T10` | Universal over arbitrary `α : Type` (0 axioms). |
| Theorem 5.1 (T11) | No scalar $2\times 2$ linear 2-unitary SYBA over any nontrivial `CRing R` | `challenge_T11_scalar_commRing_no_twoUnitary` | Universal over arbitrary `[CRing R]` (0 axioms). |
| Theorem 5.2 (T12) | **Characteristic-2 Rigidity in $\mathrm{GL}_4(R)$:** involutive block-linear 2-unitary SYBA $\implies 1+1=0$ in $R$ | `challenge_T12_char2_rigidity_involutive_gl4` | Universal over arbitrary `[CRing R]` (`[propext]`). |
| Theorem 5.3 (T13–T14, T17) | Unimodular $M_{\mathrm{ord6}}, M_{\mathrm{fib}} \in \mathrm{SL}_4(\mathbb{Z})$ are 2-unitary over every `CRing R` with $M_{\mathrm{ord6}}^{2k} = I_4 + 2k J$ | `challenge_T13`, `challenge_T14`, `challenge_T17` | Universal over arbitrary `[CRing R]` and `k : Nat` (`[propext, Quot.sound]`). |
| Theorem 5.4 (T15a–c, T16, T18) | All-square closure $d = m^2$ ($\forall m \ge 2$) with exact braid order $\mathrm{lcm}(2,m)$, involutive $\iff m = 2$, infinite order over $\mathbb{Z}$, product closure | `challenge_T15a`–`challenge_T16`, `challenge_T18` | Universal for all `m ≥ 2`, `Int`, and direct products. |
| Theorem 6.1 (T19–T20) | Continuous rank-2 Yang–Baxter 2-cocycle torus on $M_{\mathrm{ord6}} \bmod 2$ + exact flat QGT metric ($g_{11}=g_{22}=3/16, g_{12}=-1/16, \det g = 1/32$) | `challenge_T19a`, `challenge_T19b`, `challenge_T20` | Cohomological independence proved over arbitrary `[CRing R]`; QGT exact in `Int` (T20: 0 axioms). |
| Section 7.1 (T21–T23) | Vendramin order-8 (`InvolSqFreeIrret`, $I_{\mathrm{EP}}=400$), Laver tables $A_0\dots A_4$ embedding & periods `1,1,2,4,4`, order-9 non-involutive 2-unitary spectra | `challenge_T21`, `challenge_T22`, `challenge_T23` | Exact finite kernel checks; Laver periods $A_5\dots A_{11}$ verified in C11/Zig (`certificate-checked`). |
| Section 7.2 (20,258 Atlas) | 1,845 universal implications (0 axioms) + 18,413 witness separations across 144 SYBA laws (98.38% closure, 334 open frontier pairs) | `YBLattice.Shards.Shard00`–`Shard35` (`AtlasSummary`) | Every universal implication holds over arbitrary `α : Type`; finite-only rules such as `AssocLNonDegen → LeftProjL` are deliberately excluded from universal claims. |

## 3. Verification Boundaries & Honest Non-Claims

- **Zero-Mathlib Ring Scope:** `CRing R` is defined natively without Mathlib. Any theorem proved over `[CRing R]` applies identically to every unital commutative ring in standard algebra.
- **Computational Certificates vs. Kernel Proofs:** SAT UNSAT proofs (non-existence of 2-unitary SYBAs at $d \in \{2,3,5,6\}$, Vendramin minimality $d \le 7$), `GL_2(F_q)` exhaustive C++20 census counts ($q = 2, 3, 5, 7$), and Laver periods $A_5 \dots A_{11}$ are tagged `certificate-checked`, NOT kernel-checked in Lean.
- **Floating-Point Simulations:** Moonlab v1.2.1 WebAssembly 6-qubit statevector simulations and Eshkol v1.3.6 IEEE-754 dual-number AD checks are tagged `numerical_approximation`.
