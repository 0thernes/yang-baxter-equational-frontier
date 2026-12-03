<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->

# Audit & Verification Run Log (`B40`)

Chronological log of verified build, kernel, oracle, citation, and publication runs.

| Timestamp (UTC) | Stage / Command | Outcome | Key Measured Result |
|---|---|---|---|
| 2026-12-03 | `cd lean && lake build --wfail && lake env lean VerifyAxioms.lean` | **PASS** | `checkedTotal=26059`, `atlasImp=1845`, `atlasSep=18413`, `challenge=32`, `zeroAxiomTheorems=4403`, axioms `<= [propext, Classical.choice, Quot.sound]` |
| 2026-12-03 | `python scripts/verify_lean_six_kernels.py` | **PASS (10/10)** | `lean` (3.25s), `leanchecker` (51.60s), `leanchecker-paranoid` (61.99s), `con-leche` (12.41s, 84,801 decls), `con-ron` (8.30s, 84,801 decls), `nanoda_bin 0.4.19` (46.37s, 86,238 decls), Challenge/Solution match (32/32), live tamper test (rejected, exit 1) |
| 2026-12-03 | `native/build/yb_engine.exe` (C11 + x86-64 NASM ASM) | **PASS** | `M_ord6 mod m` (`m=2..7`), `n=2` count = `43`, Laver `A_0..A_11` periods `1,1,2,4,4,8,8,8,8,16,16,16`, 2,000/2,000 C11-vs-ASM differential fuzz cases (0 mismatches) |
| 2026-12-03 | `native/build/yb_census.exe` (C++20 `-O3`) | **PASS** | Exact $\mathrm{GL}_4(\mathbb{F}_q)$ 2-unitary census: $q=2: 6$ (6 invol), $q=3: 192$ (0 invol), $q=5: 7680$ (0 invol), $q=7: 72576$ (0 invol) |
| 2026-12-03 | `rust/yb-forge` (`verify`, `endless 2 180`, `benchmark 30 4000`) | **PASS** | 0 warnings; 312 depth-2 laws -> 180 distinct theories; 30-seed paired benchmark: Control `0/30` (0 hits) vs Treatment `30/30` (139 hits, Holm $p = 1.86\times 10^{-9}$) |
| 2026-12-03 | `zig_oracle/zig_oracle.exe` (Zig 0.17.0 `ReleaseSafe`) | **PASS** | $M_{\mathrm{ord6}}, M_{\mathrm{fib}}$ (`m=2..7`), Vendramin $d=8$ ($I_{\mathrm{EP}}=400$) + 1-entry tamper rejection, Laver $A_0\text{--}A_9$ |
| 2026-12-03 | `eshkol/yb_cocycle_qgt_ad.esk` (Eshkol v1.3.6 AD) | **PASS** | Fidelity AD residuals `0` & `2.78e-17`; QGT `g_11=g_22=0.1875`, `g_12=-0.0625`, `det=0.03125`; YB cocycle derivative `0.0` |
| 2026-12-03 | `node scripts/replay_moonlab_yb.mjs` (Moonlab v1.2.1 WASM) | **PASS** | 14-CNOT `M_ord6 mod 2`, 6-qubit QYBE max error `0.000e+0`, 8/8 product states maximal entanglement ($S_L=3/4, S_{\mathrm{vN}}=2.000$ bits), SWAP control $S_L=-8.88\times 10^{-16}$ |
| 2026-12-03 | `python scripts/check_citations.py` | **PASS (21/21)** | Crossref + arXiv live audit: 21/21 PASS, title overlap `1.00` on every entry, 0 retractions |
| 2026-12-03 | `python scripts/build_paper.py` | **PASS** | 14-page PDF (`374,360 B`) & clean-room `arxiv_submission.tar.gz` (`167,355 B`), 0 overfull (max `0.00 pt`), 0 underfull, 0 undefined refs/cites |
| 2026-12-03 | `python tests/test_all.py` + `scripts/check_readme_axioms.py` | **PASS (10/10)** | All 10 Build Standard test suites (incl. 1,200 property checks, polyglot diff, AST mutation >= 90% kill, metamorphic) + README verbatim axiom match |
