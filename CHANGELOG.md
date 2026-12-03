# Changelog

All notable changes to `yang-baxter-equational-frontier` (BRAID-LATTICE) are documented in this file.
Format follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/) and Semantic Versioning (`VERSION`).

## [1.0.0] - 2026-12-03

### Added
- **Zero-Mathlib Lean 4.35.0 Formalization (26,059 swept theorems):**
  - `YBLattice/Basic.lean`, `Laws.lean`, `UnitarityEntangling.lean` (T01–T10: dual-unitary & 2-unitary equivalences, quartic partial-transpose trace extremality $I_{\mathrm{EP}}$, universal square-free 2-unitary impossibility collapse, irretractability, Steiner cubic braid, mirror duality).
  - `YBLattice/UnimodularSL4.lean` (T11–T18: scalar ring obstruction, Characteristic-2 Rigidity in $\mathrm{GL}_4(R)$, unimodular $M_{\mathrm{ord6}}, M_{\mathrm{fib}} \in \mathrm{SL}_4(\mathbb{Z})$, nilpotent square law $M_{\mathrm{ord6}}^{2k} = I_4 + 2kJ$, all-square $d = m^2$ closure with exact braid order $\mathrm{lcm}(2, m)$, infinite order over $\mathbb{Z}$, product closure).
  - `YBLattice/CocycleQGT.lean` (T19–T20: rank-2 birack 2-cocycle torus over any `CRing R`, cohomological non-triviality, exact flat Fubini–Study QGT metric $\det g = 1/32$).
  - `YBLattice/VendraminLaver.lean` (T21–T23: Vendramin order-8 square-free irretractable witness with $I_{\mathrm{EP}} = 400$, Laver tables $A_0\text{--}A_4$, order-9 sextic/quartic 2-unitary spectra).
  - `YBLattice/Shards/Shard00.lean`..`Shard35.lean`: 20,258 individually named theorems across the $144 \times 144$ SYBA Equational Implication Atlas (1,845 zero-axiom universal implications, 18,413 finite witness separations across 77 minimal witnesses, 0 overlap, 334 transparently indexed open frontier pairs).
  - Palomar `Challenge.lean` (32 targets, 154 lines) and `Solution.lean` independently verified across 6 Lean 4.35.0 kernels (`lean`, `leanchecker`, `leanchecker-paranoid`, `con-leche`, `con-ron`, `nanoda_bin`) plus live tamper rejection.
- **Polyglot Differential & Simulation Stack:** x86-64 NASM ASM + ISO C11 (`yb_engine`), Modern C++20 (`yb_census`), Safe Rust `#![forbid(unsafe_code)]` (`yb-forge`), Zig 0.17.0 `ReleaseSafe` (`zig_oracle`), Eshkol v1.3.6 live dual-number AD (`yb_cocycle_qgt_ad.esk`), Moonlab v1.2.1 WASM 6-qubit circuit verifier, and Python + CaDiCaL 2.1.2 SAT search.
- **AMS-LaTeX Preprint & Visuals:** 14-page zero-warning manuscript (`dist/Donahue_2026_yang_baxter_equational_frontier.pdf`), clean-room `dist/arxiv_submission.tar.gz`, 4 vector TikZ figures, 21/21 live Crossref/arXiv audited references.
- **Interactive WCAG 2.2 AA Site & Blueprint:** `site/index.html` (144×144 matrix explorer), `site/blueprint.html`, and `blueprint/src/content.tex`.
- **Verification & Governance Infrastructure:** Naive reference oracle (`reference/syba_reference.py`), 10-suite Build Standard test harness (`tests/test_all.py`), TLA+ protocol model (`formal/SYBAProtocol.tla`), CBMC harness (`formal/yb_cbmc_harness.c`), libFuzzer harness (`native/c/yb_fuzz.c`), cryptographic SHA-256 manifest, RFC 3161 TSA & Bitcoin OpenTimestamps receipts, and 3-cycle `HARDENING_LOG.md`.
