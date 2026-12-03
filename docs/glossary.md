<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->

# Glossary

- **$\mathrm{AME}(4, d)$ (Absolutely Maximally Entangled State):** A 4-qudit pure quantum state of local dimension $d$ whose every 2-qudit reduced density matrix is maximally mixed ($\frac{1}{d^2} I_{d^2}$), equivalent to a 2-unitary $d^2 \times d^2$ gate.
- **Bi-Latin SYBA:** A SYBA $(X, \triangleright, \triangleleft)$ in which both multiplication tables $\triangleright$ and $\triangleleft$ are Latin squares (left- and right-cancellative in both coordinates).
- **Birack 2-Cocycle:** A map $\phi \colon X \times X \to R$ solving the additive 6-term Yang–Baxter cocycle identity so that diagonal phase dressing $R_\phi |x,y\rangle = e^{i\phi(x,y)} |x\triangleright y, x\triangleleft y\rangle$ preserves the full QYBE.
- **Characteristic-2 Rigidity (Theorem T12):** Our theorem proving that every involutive block-linear 2-unitary SYBA in $\mathrm{GL}_4(R)$ over a commutative ring $R$ forces $1 + 1 = 0$ in $R$.
- **Dual-Unitary Gate:** A bipartite unitary operator $U$ whose realignment $U^R$ is also unitary; for SYBA permutation gates, equivalent to unitary + non-degenerate (`DualUnitary`).
- **Entangling Obstruction Rectangle ($I_{\mathrm{EP}}$):** A quadruple $(a_1, a_2, b_1, b_2) \in X^4$ satisfying $a_1 \triangleright b_1 = a_2 \triangleright b_1$, $a_1 \triangleright b_2 = a_2 \triangleright b_2$, $a_1 \triangleleft b_1 = a_1 \triangleleft b_2$, and $a_2 \triangleleft b_1 = a_2 \triangleleft b_2$; its exact count equals $\mathrm{Tr}((P_r^{\Gamma\dagger} P_r^\Gamma)^2)$.
- **Laver Table ($A_k$):** The unique left self-distributive algebra on $\{1, \dots, 2^k\}$ satisfying $a \triangleright 1 = a + 1 \pmod{2^k}$; embedded faithfully into SYBA via $x \triangleleft y = x$.
- **Lyubashenko Solution:** A SYBA where $x \triangleright y = \sigma(y)$ and $x \triangleleft y = \tau(x)$ depend on a single coordinate; achieves minimal entangling power $e_p = 0$ ($I_{\mathrm{EP}} = d^4$).
- **Palomar Protocol:** A Lean 4 verification discipline separating a compact human-auditable `Challenge.lean` specification from `Solution.lean`, enforced via signature comparison and multi-kernel checking.
- **Quantum Geometric Tensor (QGT):** The Provost–Vallee Hermitian metric $Q_{ij} = g_{ij} + \frac{i}{2}\Omega_{ij}$ on a parameterized family of quantum states, combining the Fubini–Study Riemannian metric $g_{ij}$ and Berry curvature $\Omega_{ij}$.
- **SYBA (Set-Theoretic Yang–Baxter Algebra):** A two-operation algebra $(X, \triangleright, \triangleleft)$ whose map $r(x,y) = (x\triangleright y, x\triangleleft y)$ solves $r_{12} r_{23} r_{12} = r_{23} r_{12} r_{23}$.
- **2-Unitary Gate (Perfect Tensor):** A bipartite unitary operator $U$ such that $U$, its realignment $U^R$, and its partial transpose $U^\Gamma$ are all unitary; for SYBA permutation gates, equivalent to unitary + bi-Latin (`TwoUnitary`).
