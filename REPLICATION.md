<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->

# REPLICATION.md — Clean-Room Replication Protocol

This document specifies the exact step-by-step protocol to replicate every theorem, oracle check, benchmark statistic, figure, and manuscript artifact from a clean clone of `yang-baxter-equational-frontier`.

## Prerequisites
- **Required for core formal verification:** Lean 4 (`elan`, toolchain auto-pinned via `lean/lean-toolchain` to `leanprover/lean4:v4.35.0`) and Python `>= 3.9` (stdlib only for core tests & figure scripting).
- **Optional for full polyglot & paper rebuild:**
  - `nasm` + `clang`/`gcc` (ISO C11 + x86-64 ASM)
  - `g++`/`clang++` with `-std=c++20`
  - Rust toolchain (`cargo` / `rustc`)
  - Zig `0.17.0`
  - Eshkol `v1.3.6` (with LLVM-21 runtime)
  - Node.js `>= 18` (for vendored Moonlab v1.2.1 WASM)
  - Tectonic TeX engine (for AMS-LaTeX PDF & TikZ vector figures)
  - Independent Lean checkers (`leanchecker`, `leanchecker-paranoid`, `con-leche`, `con-ron`, `nanoda_bin`)

## Step-by-Step Verification Protocol

```bash
# 1. Verify cryptographic hashes of frozen release artifacts
sha256sum -c MANIFEST.sha256
sha256sum -c data/MANIFEST.sha256

# 2. Build all 26,059 Lean 4.35.0 theorems with zero warnings and run programmatic axiom sweep (~3s)
cd lean
lake build --wfail
lake env lean VerifyAxioms.lean
cd ..

# 3. Verify README.md verbatim axioms match results/axioms_report.txt
python scripts/check_readme_axioms.py

# 4. Run full 6-kernel Lean verification + Challenge/Solution match + live tamper rejection (~3 min)
python scripts/verify_lean_six_kernels.py

# 5. Rebuild native polyglot oracles (or verify prebuilt binaries) and run all 10 test suites
python tests/test_all.py

# 6. Replay Moonlab v1.2.1 6-qubit WASM circuit & Eshkol v1.3.6 dual-number AD
node scripts/replay_moonlab_yb.mjs

# 7. Regenerate benchmark statistics, vector figures, interactive site, and zero-warning PDF + arXiv tarball
python scripts/analyze_benchmark.py
python scripts/generate_figures.py
python scripts/generate_site.py
python scripts/build_paper.py

# 8. Live Crossref/arXiv citation audit (21/21 entries)
python scripts/check_citations.py

# 9. Run Build Standard v1.2.0 repository audit
pwsh scripts/Audit-Repo.ps1 -Path .
```

## Expected Checkpoints
- `VerifyAxioms.lean`: `AXIOM_SWEEP_PASS: checkedTotal=26059 atlasImp=1845 atlasSep=18413 challenge=32 zeroAxiomTheorems=4403 axioms=[Quot.sound, Classical.choice, propext]`
- `verify_lean_six_kernels.py`: `all_pass: true` across all 10 checks (6 kernels + comparator + tamper test).
- `tests/test_all.py`: `ALL 10/10 BUILD STANDARD TEST SUITES PASSED.`
- `build_paper.py`: `0 overfull, 0 underfull, 0 undefined refs/cites, clean-room arXiv compile PASS.`
- `check_citations.py`: `21/21 PASS, 0 failures, 0 retractions.`

## Independent External Replication Log (`B44`)

> **Status: `partial` (awaiting first external operator).** Clean-room internal replications were executed by the author on 2026-12-03, but Build Standard `B44` requires an independent human operator on a separate machine. External replicators are invited to open an issue or submit a log entry below:

| Date (UTC) | Operator / Handle | OS & Architecture | Scope Verified | Outcome & Notes |
|---|---|---|---|---|
| *(pending)* | *(awaiting independent external replicator)* | — | — | See `LIMITATIONS.md` (`B44: partial`) |
