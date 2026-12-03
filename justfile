# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
# One-word task runner for BRAID-LATTICE (yang-baxter-equational-frontier)

set shell := ["bash", "-euo", "pipefail", "-c"]
set windows-shell := ["pwsh", "-NoLogo", "-NoProfile", "-Command"]

# List all available tasks
default:
    @just --list

# Build Lean 4.35.0 formalization (zero warnings) and run programmatic axiom sweep (~3s)
lean:
    cd lean && lake build --wfail && lake env lean VerifyAxioms.lean

# Run all 6 independent Lean 4.35.0 kernels + Challenge/Solution check + live tamper rejection
six-kernels:
    python scripts/verify_lean_six_kernels.py

# Run all 10 Build Standard test suites (determinism, claims, negative, property, differential, mutation, metamorphic)
test:
    python tests/test_all.py
    python scripts/check_readme_axioms.py

# Build native C11/ASM/C++20 oracles with AddressSanitizer + UBSan (Linux/Clang)
sanitize:
    clang -std=c11 -O1 -g -Wall -Wextra -Werror -fsanitize=address,undefined native/c/yb_engine.c -DNO_ASM_FALLBACK -o native/build/yb_engine_asan
    clang++ -std=c++20 -O1 -g -Wall -Wextra -Werror -fsanitize=address,undefined native/cpp/yb_census.cpp -o native/build/yb_census_asan

# Run static analysis and strict type checks (report-only)
lint:
    cd rust/yb-forge && cargo check --all-targets && cargo clippy --all-targets -- -D warnings
    python -m py_compile reference/syba_reference.py python/yblattice/laws.py tests/test_all.py scripts/build_paper.py

# Run TLA+ design model checker & CBMC bounded model checker (optional external tools)
model-check:
    tlc formal/SYBAProtocol.tla -config formal/SYBAProtocol.cfg
    cbmc formal/yb_cbmc_harness.c --bounds-check --pointer-check --signed-overflow-check

# Run live Crossref/arXiv citation audit (21/21 entries)
citations:
    python scripts/check_citations.py

# Regenerate figures, interactive WCAG 2.2 AA site, zero-warning PDF, and clean-room arXiv tarball
paper:
    python scripts/generate_figures.py
    python scripts/generate_site.py
    python scripts/build_paper.py

# Run fast local verification (Lean + axioms + README check + all 10 test suites)
verify: lean test

# Full clean-room reproduction pipeline (Build Standard B01)
reproduce: lean test citations paper
    node scripts/replay_moonlab_yb.mjs
    python scripts/analyze_benchmark.py
    python scripts/generate_manifest_and_stamps.py --verify-only

# Run Build Standard v1.2.0 repository audit
audit:
    pwsh scripts/Audit-Repo.ps1 -Path .
