<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->

# Falsifiability Protocol (`FALSIFIABILITY.md` — Build Standard B42)

Every claim in [CLAIMS.md](CLAIMS.md) carries an explicit, concrete condition that would prove it false and trigger an immediate erratum in [ERRATA.md](ERRATA.md):

1. **Lean 4.35.0 Formal Theorems (`C1`–`C10`):**
   - **Would falsify:** Any non-zero exit code from `lake build --wfail`, `lake env lean VerifyAxioms.lean`, `leanchecker --fresh Solution`, `leanchecker-paranoid --fresh Solution`, `con-leche --verified`, `con-ron --verified`, or `nanoda_bin`; any appearance of `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, or a custom `axiom` in `results/axioms_report.txt`; any signature mismatch between `lean/Challenge.lean` and `lean/Solution.lean`; any statement-fidelity discrepancy documented against `lean/STATEMENT_FIDELITY.md`; or acceptance of our live negative tamper test (`Involutive (mOrd6Mod 3)`).
2. **Characteristic-2 Rigidity in $\mathrm{GL}_4(R)$ (`C6`):**
   - **Would falsify:** Exhibiting four invertible $2\times 2$ matrices $A, B, C, E \in \mathrm{GL}_2(F)$ over any field $F$ of characteristic $\neq 2$ (or over $\mathbb{Z}$ or $\mathbb{Z}/m\mathbb{Z}$ with $m$ odd) whose block map $r(u,v) = (Au+Bv, Cu+Ev)$ satisfies the QYBE and $r^2 = \mathrm{id}$.
3. **All-Square $\mathrm{SL}_4(\mathbb{Z})$ Perfect-Tensor Family (`C7`–`C8`):**
   - **Would falsify:** Exhibiting any integer $m \ge 2$ where $M_{\mathrm{ord6}} \bmod m$ or $M_{\mathrm{fib}} \bmod m$ fails QYBE or bi-Latin unitarity, or where $M_{\mathrm{ord6}} \bmod m$ has braid order $\neq \mathrm{lcm}(2, m)$, or where $M_{\mathrm{ord6}}^k = I_4$ over $\mathbb{Z}$ for any $k \ge 1$.
4. **Birack 2-Cocycle Torus & Exact Flat QGT (`C9`, `C12`):**
   - **Would falsify:** Finding a triple $(x,y,z) \in (\mathrm{Fin}\,4)^3$ violating the additive 2-cocycle equation for $\theta_1\phi_5 + \theta_2\phi_2$ on $M_{\mathrm{ord6}} \bmod 2$; exhibiting a gauge coboundary $(f,g)$ reproducing a non-zero $(\theta_1,\theta_2)$; or obtaining a Fubini–Study QGT departing from $g_{11}=g_{22}=3/16, g_{12}=-1/16, \det g = 1/32, \Omega_{12}=0$ by $> 10^{-12}$ in independent float64 AD (`eshkol/yb_cocycle_qgt_ad.esk`) or exact diagonalization.
5. **Exact Computational Certificates (`C11`):**
   - **Would falsify:** Exhibiting any finite 2-unitary SYBA of order $d \in \{2, 3, 5, 6\}$ (refuting CaDiCaL 2.1.2 UNSAT certificates); finding a discrepancy in the exhaustive C++20 $\mathrm{GL}_4(\mathbb{F}_q)$ 2-unitary census $N(q)=q(q-1)^4(q+1)$ for $q \in \{2,3,5,7\}$; finding any disagreement across our C11, x86-64 NASM ASM, C++20, Safe Rust, Zig, and Python reference oracles; or finding a Laver table $A_0\text{--}A_{11}$ first-row period deviating from $(1,1,2,4,4,8,8,8,8,16,16,16)$.
6. **Pre-Registered 30-Seed Discovery Benchmark (`C11`):**
   - **Would falsify:** Re-running `yb-forge benchmark 30 4000` with the frozen SplitMix64 PRNG and obtaining counts differing from `results/benchmark_seeds.csv`, or obtaining Holm-corrected $p \ge 0.05$ on an independent 30-seed paired draw under `PREREGISTRATION.md`.
7. **Moonlab 6-Qubit WebAssembly Circuit Replay (`C12`):**
   - **Would falsify:** Re-running `node scripts/replay_moonlab_yb.mjs` (or an independent 6-qubit statevector simulator on the 14-CNOT decomposition of $M_{\mathrm{ord6}} \bmod 2$) and observing a QYBE amplitude error $> 10^{-12}$, bipartite linear entropy departing from $S_L = 3/4$ ($S_{\mathrm{vN}} = 2.000$ bits) on the 8 product states, or non-zero entangling linear entropy on the SWAP negative control.
