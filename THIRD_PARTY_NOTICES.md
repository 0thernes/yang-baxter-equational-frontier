<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->

# Third-Party Notices and Attribution

This repository vendors one unmodified third-party WebAssembly quantum circuit simulator under permissive MIT licensing and depends optionally on standard open-source toolchains during build/verification.

## Vendored Third-Party Software

### Moonlab Quantum Simulator (`third_party/moonlab/`)
- **Upstream Repository:** `https://github.com/tsotchke/moonlab`
- **Version:** `v1.2.1` (unmodified `moonlab.js`, `moonlab.wasm`, `LICENSE`)
- **License:** MIT License
- **SHA-256 Verification:** Recorded in `results/moonlab_yb_receipt.json` and `MANIFEST.sha256`
- **Role:** Independent float64 WebAssembly 6-qubit statevector verification of the 14-CNOT $M_{\mathrm{ord6}} \bmod 2$ gate (`numerical_approximation` tier).

## External Build & Verification Toolchains (Not Vendored)
- **Lean 4 (`v4.35.0`)** & **leanchecker** — Apache-2.0 (Lean FRO / Microsoft Research)
- **con-leche**, **con-ron**, **nanoda_bin (`0.4.19`)** — Open-source independent Lean 4 kernel verifiers
- **CaDiCaL (`2.1.2`, via `python-sat`)** — MIT License (optional SAT search dependency)
- **NASM**, **LLVM/Clang**, **GCC**, **Rust/Cargo**, **Zig (`0.17.0`)**, **Eshkol (`v1.3.6`)**, **Tectonic** — Respective upstream open-source licenses
- **Build Standard audit script base (`scripts/Audit-Repo.ps1`, `scripts/audit-checks.tsv`, `repo-standard.schema.json`)** — Adapted from Build Standard for LLMs v1.2.0 (`CC0-1.0` / `Apache-2.0`).
