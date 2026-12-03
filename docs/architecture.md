<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->

# Architecture of BRAID-LATTICE (`yang-baxter-equational-frontier`)

BRAID-LATTICE separates **mathematical truth** (zero-Mathlib Lean 4.35.0 kernel proofs), **independent computation** (polyglot oracles & SAT search), and **presentation/archival** (AMS-LaTeX preprint, interactive WCAG 2.2 AA site, cryptographic manifests) into cleanly isolated layers with zero circular dependencies.

```mermaid
flowchart TD
    A["Canonical 144-Law Catalog (python/yblattice/laws.py)"] --> B["SAT & Algebraic Witness Bank (data/atlas_manifest.json)"]
    B --> C["Lean 4.35.0 Atlas Generator (scripts/generate_lean_atlas.py)"]
    C --> D["36 Palomar Shards (Shard00..35.lean, 20,258 thms)"]
    E["Deep Frontier Theorems (T01..T23: Basic, Unitarity, SL4, CocycleQGT, VendraminLaver)"] --> F["Solution.lean + VerifyAxioms.lean (26,059 swept thms)"]
    D --> F
    G["Challenge.lean (32 isolated target signatures)"] -. "Signature Comparator" .-> F
    F --> H["6 Independent Lean 4.35.0 Kernels + Live Tamper Test"]
    B --> I["Polyglot Differential Oracles (ASM/C11, C++20, Safe Rust, Zig, Eshkol, Moonlab WASM, Reference)"]
    H --> J["Frozen Preprint & arXiv Tarball (dist/) + Interactive Site (site/)"]
    I --> J
    J --> K["MANIFEST.sha256 + RFC 3161 TSA (.tsr) + Bitcoin OTS (.ots)"]
```

## Layer Summary
1. **Formal Kernel Core (`lean/`):** Zero external dependencies (no Mathlib), `autoImplicit = false`, Palomar `module` headers. Compiles all 26,059 theorems in ~3.2 s and exports clean NDJSON for independent checking by `leanchecker`, `leanchecker-paranoid`, `con-leche`, `con-ron`, and `nanoda_bin`.
2. **Polyglot Differential & Synthesis Layer (`native/`, `rust/`, `zig_oracle/`, `eshkol/`, `third_party/moonlab/`, `reference/`):** Eight distinct language toolchains independently verify QYBE, 2-unitarity, $\mathrm{GL}_4(\mathbb{F}_q)$ census, Laver periods, birack 2-cocycle QGT derivatives, and 6-qubit circuit entanglement, plus Safe Rust `yb-forge` provides unbounded depth-$k$ Lean shard emission and deterministic 30-seed benchmarking.
3. **Formal Model & Safety Harnesses (`formal/`, `native/c/yb_fuzz.c`, `tests/`):** TLA+ protocol model (`SYBAProtocol.tla`), CBMC bounded model-checking harness (`yb_cbmc_harness.c`), libFuzzer harness (`yb_fuzz.c`), and a 10-suite Python test harness covering determinism, claim falsification, negative tests, regressions, golden snapshots, schemas, 1,200 property checks, cross-language differential checks, AST source mutation testing, and metamorphic invariances.
4. **Publication & Archival Layer (`paper/`, `dist/`, `blueprint/`, `site/`, `MANIFEST.sha256`):** Zero-warning 14-page AMS-LaTeX preprint, clean-room verified arXiv tarball, live Crossref/arXiv citation audit, static WCAG 2.2 AA explorer, and cryptographically timestamped SHA-256 manifests.
