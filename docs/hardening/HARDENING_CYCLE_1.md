<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->

# Hardening Cycle 1 — Full-Tree Structural, Formal-Kernel, Syntax, Token & Legal Hygiene Sweep

- **Date:** 2026-12-03
- **Scope:** Full directory/file traversal following [`INDEX.md`](../../INDEX.md) (`184+` files, `138,820+` lines).
- **Auditor Script:** `scripts/forensic_audit.py` + `lake build --wfail` + `lake env lean VerifyAxioms.lean`.

## Findings Discovered & Resolved (10-Class Taxonomy)

| ID | Class | Location | Finding | Resolution & Verification |
|---|---|---|---|---|
| H1-01 | `error` | `lean/YBLattice/Covers.lean` | Candidate cover rules `SelfDualOps => DiagCommuteR` and `GI_StrongL1 => CrossMedial` proved false during Lean formalization. | Removed false rules; harvested explicit order-4 CaDiCaL SAT counterexamples (`data/probe_hits.json`); locked regressions in `tests/test_all.py` (`B07`). |
| H1-02 | `blindspot` | `lean/YBLattice/Covers.lean`, `LIMITATIONS.md` | `AssocLNonDegen => LeftProjL` holds on all finite SYBAs via pigeonhole surjectivity but fails unconditionally over arbitrary infinite types. | Excluded from universal arbitrary-type claims; explicitly documented in `LIMITATIONS.md`, `STATEMENT_FIDELITY.md`, and `paper/main.tex` Section 9. |
| H1-03 | `conflict` | 47 Lean files (`Solution.lean`, `YBLattice/*.lean`, `Shard00..35.lean`) & generators | Legacy header docstrings claimed `"zero Classical.choice"`, contradicting `VerifyAxioms.lean` (`4,403` zero-axiom theorems; finite witness theorems use `[propext, Classical.choice, Quot.sound]`). | Synchronized all 47 Lean headers and both generators (`generate_lean_atlas.py`, `generate_vendramin_laver.py`); rebuilt all 59 Lean jobs (`--wfail`); added automated check in `forensic_audit.py`. |
| H1-04 | `bug` | `lean/YBLattice/Laws.lean`, `rust/yb-forge/src/main.rs` | Unused variable warnings (`A` in `L000`/`L143`; dead field `FinSyba.name`). | Replaced unused `A` with `_` in Lean; printed `a.name` in `cmd_verify`; verified 0 warnings. |
| H1-05 | `bug` | `scripts/generate_site.py`, `tests/test_all.py` | Assumed open frontier pairs in `matrix_rows` used `'?'` instead of `'O'`, causing open cells in `site/index.html` to render white instead of amber. | Caught by golden snapshot `B08`; fixed `'O'` encoding in both files and regenerated `site/index.html`. |
| H1-06 | `bug` | `scripts/generate_site.py`, `scripts/build_paper.py` | Used Python 3.10+/3.12+ idioms (`Path.write_text(..., newline=...)`, `tarfile.extractall(..., filter=...)`) incompatible with Python 3.9.13. | Replaced with portable Python 3.9+ stdlib calls; declared `requires-python = ">=3.9"` in `pyproject.toml`. |
| H1-07 | `conflict` | `paper/main.tex`, `lean/STATEMENT_FIDELITY.md`, `lean/formalization.yaml` | Stale draft date (`April 17, 2026`), `Python 3.13` label, unsectioned theorem numbering in `STATEMENT_FIDELITY.md`, and unseparated `lean4lean` kernel listing. | Synchronized date to `2026-12-03`, updated Table 3 to `Python 3.9+`, aligned section-numbered theorem IDs (`3.1..6.1`), separated `ci_optional_kernels`. |
| H1-08 | `conflict` | `.cursor/rules/build-standard.mdc` | Contained literal forbidden LLC string in reminder prose. | Reworded cleanly to canonical natural-person identity `Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)`. |
| H1-09 | `gap` | `justfile` (`B23`) | `formal/SYBAProtocol.tla` existed but had no runnable `tlc`/`cbmc` invocation target in `justfile`. | Added `model-check:` target to `justfile`. |
| H1-10 | `problem` | `scripts/Audit-Repo.ps1` | Windows bracketed root path `Z:\[Vibe Coded (AI)]\...` broke wildcard expansion and relative path reads. | Patched `Resolve-Abs`, `Get-Matches`, and `Test-TextFile` with bracket-safe `-LiteralPath` / .NET directory APIs. |

**Cycle 1 Exit Status:** All 10 Cycle 1 findings resolved and verified.
