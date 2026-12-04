<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->

# Repository Index & Table of Contents (INDEX.md)

Complete canonical index of all **198** tracked source, formal proof, data, figure, site, documentation, and verification files in yang-baxter-equational-frontier (BRAID-LATTICE v1.0.0), used as the systematic traversal TOC for Hardening Cycles 1–3 (HARDENING_LOG.md).

## Directory Table of Contents

- [(root)](#root) (40 files)
- [lean](#lean) (62 files)
- [native](#native) (4 files)
- [rust](#rust) (3 files)
- [zig_oracle](#zig-oracle) (1 files)
- [eshkol](#eshkol) (1 files)
- [third_party](#third-party) (4 files)
- [reference](#reference) (1 files)
- [python](#python) (2 files)
- [formal](#formal) (3 files)
- [data](#data) (6 files)
- [results](#results) (8 files)
- [paper](#paper) (6 files)
- [dist](#dist) (2 files)
- [blueprint](#blueprint) (1 files)
- [site](#site) (2 files)
- [scripts](#scripts) (23 files)
- [tests](#tests) (1 files)
- [examples](#examples) (2 files)
- [docs](#docs) (16 files)
- [.github](#github) (9 files)
- [.cursor](#cursor) (1 files)

## (root)

| File | Size (B) |
|---|---:|
| .editorconfig | 329 |
| .env.example | 616 |
| .gitattributes | 475 |
| .gitignore | 842 |
| AGENTS.md | 3,080 |
| CHANGELOG.md | 3,100 |
| CITATION.cff | 1,395 |
| CLAIMS.md | 6,996 |
| CLAUDE.md | 11 |
| CODE_OF_CONDUCT.md | 1,084 |
| CONTRIBUTING.md | 1,416 |
| DEVIATIONS.md | 1,511 |
| ERRATA.md | 817 |
| FALSIFIABILITY.md | 3,646 |
| GEMINI.md | 13 |
| HARDENING_LOG.md | 11,618 |
| INDEX.md | 9,450 |
| LICENSE | 8,487 |
| LICENSE-DOCS | 1,078 |
| LIMITATIONS.md | 4,637 |
| MANIFEST.sha256 | 1,924 |
| MANIFEST.sha256.ots | 775 |
| MANIFEST.sha256.tsr | 6,006 |
| PREREGISTRATION.md | 2,243 |
| README.md | 11,752 |
| REPLICATION.md | 3,430 |
| REUSE.toml | 1,322 |
| ROADMAP.md | 1,770 |
| SECURITY.md | 1,612 |
| SUPPORT.md | 645 |
| THIRD_PARTY_NOTICES.md | 1,559 |
| UPGRADING.md | 1,034 |
| VERSION | 6 |
| justfile | 2,517 |
| llms-full.txt | 3,675 |
| llms.txt | 2,152 |
| pyproject.toml | 1,348 |
| repo-standard.schema.json | 5,417 |
| repo.yaml | 7,846 |
| requirements.txt | 322 |

## lean

| File | Size (B) |
|---|---:|
| lean/Challenge.lean | 7,632 |
| lean/STATEMENT_FIDELITY.md | 6,863 |
| lean/Solution.lean | 8,512 |
| lean/VerifyAxioms.lean | 5,277 |
| lean/YBLattice.lean | 1,275 |
| lean/comparator.json | 2,568 |
| lean/formalization.yaml | 1,245 |
| lean/lake-manifest.json | 146 |
| lean/lakefile.toml | 295 |
| lean/lean-toolchain | 25 |
| lean/YBLattice/AdversarialTests.lean | 5,163 |
| lean/YBLattice/AtlasSummary.lean | 2,597 |
| lean/YBLattice/Basic.lean | 11,612 |
| lean/YBLattice/BoolCheckers.lean | 6,774 |
| lean/YBLattice/CocycleQGT.lean | 12,289 |
| lean/YBLattice/Covers.lean | 39,386 |
| lean/YBLattice/ImplicationCore.lean | 184,829 |
| lean/YBLattice/Laws.lean | 48,178 |
| lean/YBLattice/NonVacuity.lean | 5,889 |
| lean/YBLattice/TrivialAndDecomp.lean | 35,507 |
| lean/YBLattice/UnimodularSL4.lean | 52,896 |
| lean/YBLattice/UnitarityEntangling.lean | 40,275 |
| lean/YBLattice/VendraminLaver.lean | 39,380 |
| lean/YBLattice/WitnessDefs.lean | 89,859 |
| lean/YBLattice/WitnessNeg.lean | 248,644 |
| lean/YBLattice/WitnessPos.lean | 137,488 |
| lean/YBLattice/Shards/Shard00.lean | 51,035 |
| lean/YBLattice/Shards/Shard01.lean | 65,589 |
| lean/YBLattice/Shards/Shard02.lean | 64,506 |
| lean/YBLattice/Shards/Shard03.lean | 65,819 |
| lean/YBLattice/Shards/Shard04.lean | 64,380 |
| lean/YBLattice/Shards/Shard05.lean | 63,995 |
| lean/YBLattice/Shards/Shard06.lean | 65,195 |
| lean/YBLattice/Shards/Shard07.lean | 66,011 |
| lean/YBLattice/Shards/Shard08.lean | 66,011 |
| lean/YBLattice/Shards/Shard09.lean | 66,011 |
| lean/YBLattice/Shards/Shard10.lean | 58,456 |
| lean/YBLattice/Shards/Shard11.lean | 55,577 |
| lean/YBLattice/Shards/Shard12.lean | 61,125 |
| lean/YBLattice/Shards/Shard13.lean | 65,963 |
| lean/YBLattice/Shards/Shard14.lean | 65,263 |
| lean/YBLattice/Shards/Shard15.lean | 64,401 |
| lean/YBLattice/Shards/Shard16.lean | 65,915 |
| lean/YBLattice/Shards/Shard17.lean | 65,867 |
| lean/YBLattice/Shards/Shard18.lean | 65,627 |
| lean/YBLattice/Shards/Shard19.lean | 66,011 |
| lean/YBLattice/Shards/Shard20.lean | 65,675 |
| lean/YBLattice/Shards/Shard21.lean | 63,711 |
| lean/YBLattice/Shards/Shard22.lean | 66,011 |
| lean/YBLattice/Shards/Shard23.lean | 65,963 |
| lean/YBLattice/Shards/Shard24.lean | 61,595 |
| lean/YBLattice/Shards/Shard25.lean | 65,915 |
| lean/YBLattice/Shards/Shard26.lean | 66,011 |
| lean/YBLattice/Shards/Shard27.lean | 65,656 |
| lean/YBLattice/Shards/Shard28.lean | 63,641 |
| lean/YBLattice/Shards/Shard29.lean | 61,070 |
| lean/YBLattice/Shards/Shard30.lean | 51,997 |
| lean/YBLattice/Shards/Shard31.lean | 56,664 |
| lean/YBLattice/Shards/Shard32.lean | 47,814 |
| lean/YBLattice/Shards/Shard33.lean | 63,189 |
| lean/YBLattice/Shards/Shard34.lean | 64,506 |
| lean/YBLattice/Shards/Shard35.lean | 57,619 |

## native

| File | Size (B) |
|---|---:|
| native/asm/yb_kernel.asm | 7,548 |
| native/c/yb_engine.c | 12,023 |
| native/c/yb_fuzz.c | 2,566 |
| native/cpp/yb_census.cpp | 5,631 |

## rust

| File | Size (B) |
|---|---:|
| rust/yb-forge/Cargo.lock | 152 |
| rust/yb-forge/Cargo.toml | 402 |
| rust/yb-forge/src/main.rs | 18,319 |

## zig_oracle

| File | Size (B) |
|---|---:|
| zig_oracle/src/main.zig | 10,006 |

## eshkol

| File | Size (B) |
|---|---:|
| eshkol/yb_cocycle_qgt_ad.esk | 5,003 |

## third_party

| File | Size (B) |
|---|---:|
| third_party/moonlab/LICENSE | 1,070 |
| third_party/moonlab/PROVENANCE.md | 1,683 |
| third_party/moonlab/moonlab.js | 279,431 |
| third_party/moonlab/moonlab.wasm | 1,484,413 |

## reference

| File | Size (B) |
|---|---:|
| reference/syba_reference.py | 7,481 |

## python

| File | Size (B) |
|---|---:|
| python/yblattice/__init__.py | 184 |
| python/yblattice/laws.py | 52,238 |

## formal

| File | Size (B) |
|---|---:|
| formal/SYBAProtocol.cfg | 217 |
| formal/SYBAProtocol.tla | 1,887 |
| formal/yb_cbmc_harness.c | 2,822 |

## data

| File | Size (B) |
|---|---:|
| data/MANIFEST.sha256 | 427 |
| data/atlas_manifest.json | 128,619 |
| data/laws_catalog.json | 49,337 |
| data/probe_hits.json | 2,795 |
| data/refined_witnesses.json | 66,024 |
| data/seed_witnesses.json | 978,932 |

## results

| File | Size (B) |
|---|---:|
| results/axioms_report.txt | 3,709 |
| results/benchmark_seeds.csv | 299 |
| results/benchmark_stats.json | 1,048 |
| results/citation_audit.json | 8,530 |
| results/moonlab_yb_receipt.json | 729 |
| results/repo_audit.json | 21,375 |
| results/repo_audit.md | 7,214 |
| results/six_kernels_receipt.json | 5,214 |

## paper

| File | Size (B) |
|---|---:|
| paper/main.tex | 50,774 |
| paper/refs.bib | 9,583 |
| paper/figures/fig1_atlas_heatmap.pdf | 54,643 |
| paper/figures/fig2_gl2_census_order_law.pdf | 37,806 |
| paper/figures/fig3_cocycle_qgt_moonlab.pdf | 34,981 |
| paper/figures/fig4_benchmark_seeds.pdf | 25,717 |

## dist

| File | Size (B) |
|---|---:|
| dist/Donahue_2026_yang_baxter_equational_frontier.pdf | 374,360 |
| dist/arxiv_submission.tar.gz | 167,345 |

## blueprint

| File | Size (B) |
|---|---:|
| blueprint/src/content.tex | 5,087 |

## site

| File | Size (B) |
|---|---:|
| site/blueprint.html | 9,204 |
| site/index.html | 58,837 |

## scripts

| File | Size (B) |
|---|---:|
| scripts/Audit-Repo.ps1 | 17,883 |
| scripts/analyze_benchmark.py | 5,795 |
| scripts/audit-checks.tsv | 8,384 |
| scripts/audit_covers.py | 5,043 |
| scripts/build_paper.py | 3,120 |
| scripts/check_citations.py | 5,045 |
| scripts/check_readme_axioms.py | 1,443 |
| scripts/close_lattice_gaps.py | 14,838 |
| scripts/discover_witnesses.py | 13,522 |
| scripts/export_i_drive_bundles.py | 25,236 |
| scripts/forensic_audit.py | 9,090 |
| scripts/generate_figures.py | 21,723 |
| scripts/generate_lean_atlas.py | 45,086 |
| scripts/generate_manifest_and_stamps.py | 7,903 |
| scripts/generate_site.py | 23,328 |
| scripts/generate_vendramin_laver.py | 15,423 |
| scripts/harvest_high_order_witnesses.py | 18,280 |
| scripts/probe_frontier_covers.py | 6,465 |
| scripts/probe_gaps_n5.py | 1,793 |
| scripts/replay_moonlab_yb.mjs | 10,205 |
| scripts/sat_refine_lattice.py | 38,525 |
| scripts/verify_lean_six_kernels.py | 9,570 |
| scripts/verify_lean_six_kernels.sh | 1,962 |

## tests

| File | Size (B) |
|---|---:|
| tests/test_all.py | 22,750 |

## examples

| File | Size (B) |
|---|---:|
| examples/query_atlas_example.py | 1,534 |
| examples/verify_mord6_example.py | 1,352 |

## docs

| File | Size (B) |
|---|---:|
| docs/architecture.md | 2,912 |
| docs/benchmarks.md | 3,108 |
| docs/faq.md | 2,956 |
| docs/glossary.md | 2,945 |
| docs/operations.md | 1,686 |
| docs/run-log.md | 2,944 |
| docs/threat-model.md | 2,635 |
| docs/adr/0001-zero-mathlib-lean435.md | 1,360 |
| docs/adr/0002-polyglot-differential-oracles.md | 1,559 |
| docs/adr/0003-shard-architecture-20k-theorems.md | 1,432 |
| docs/hardening/HARDENING_CYCLE_1.md | 3,884 |
| docs/hardening/HARDENING_CYCLE_2.md | 3,541 |
| docs/hardening/HARDENING_CYCLE_3.md | 3,046 |
| docs/media/social-preview.png | 15,074 |
| docs/reviews/2026-12-03-redteam-audit.md | 2,771 |
| docs/reviews/TEN_PASS_REVIEW.md | 5,551 |

## .github

| File | Size (B) |
|---|---:|
| .github/labels.tsv | 675 |
| .github/ISSUE_TEMPLATE/bug.yml | 929 |
| .github/ISSUE_TEMPLATE/config.yml | 462 |
| .github/ISSUE_TEMPLATE/feature.yml | 609 |
| .github/ISSUE_TEMPLATE/question.yml | 458 |
| .github/workflows/ci.yml | 2,803 |
| .github/workflows/lean-six-kernels.yml | 880 |
| .github/workflows/pages.yml | 870 |
| .github/workflows/release.yml | 1,442 |

## .cursor

| File | Size (B) |
|---|---:|
| .cursor/rules/build-standard.mdc | 365 |
