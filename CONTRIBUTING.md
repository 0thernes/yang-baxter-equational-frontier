<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->

# Contributing to `yang-baxter-equational-frontier`

Thank you for your interest in extending BRAID-LATTICE, closing open frontier edges among the 334 remaining pairs of the $144\times 144$ SYBA Equational Implication Atlas, or replicating our verification pipeline.

## Ground Rules
1. **Zero `sorry`, zero custom axioms:** Every contributed Lean 4 proof in `lean/YBLattice/` must compile cleanly under `lake build --wfail` and pass `lake env lean VerifyAxioms.lean` strictly within `[propext, Classical.choice, Quot.sound]`.
2. **Exact witness soundness:** Any newly discovered finite separation witness must pass `tests/test_all.py` and be verified in Lean without `native_decide`.
3. **Finding classification:** When opening an issue, classify it using one of the 10 finding labels in `.github/labels.tsv` (`bug`, `error`, `issue`, `problem`, `concern`, `dilemma`, `conflict`, `gap`, `hole`, `blindspot`).
4. **Licensing:** Code contributions are licensed under Apache-2.0 (`LICENSE`); prose and documentation contributions under CC-BY-4.0 (`LICENSE-DOCS`). Include an SPDX header on new source files.
5. **Independent replications:** If you run `REPLICATION.md` on a separate machine, please open an issue with your OS, toolchain versions, and command outputs so we can log your replication in `REPLICATION.md`.
