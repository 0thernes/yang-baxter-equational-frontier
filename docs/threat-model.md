<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->

# Threat Model (`B36`)

## Assets to Protect
1. **Mathematical Soundness:** Validity of all 26,059 Lean 4.35.0 theorems (no hidden `sorry`, `native_decide`, custom axioms, or statement-fidelity drift between `paper/main.tex`, `Challenge.lean`, and `Solution.lean`).
2. **Computational & Artifact Integrity:** Integrity of witness banks (`data/atlas_manifest.json`), verification receipts (`results/*.json`), frozen PDF/arXiv tarball (`dist/`), and vendored Moonlab WASM (`third_party/moonlab/`).
3. **Host Safety During Local Build/Replay:** Prevention of memory corruption, credential leakage, or unsafe execution when running native C11/ASM/C++20/Rust/Zig/WASM tools.

## Threats & Mitigations

| Threat | Attack / Failure Vector | Mitigation Implemented |
|---|---|---|
| **T1: Silent Proof Cheating** | Accidental `sorry`, `admit`, `native_decide`, custom `axiom`, or altered target statement | `VerifyAxioms.lean` sweeps all 26,059 theorems; `Challenge.lean` vs `Solution.lean` signature comparator; 6 independent Lean kernels (`lean`, `leanchecker`, `leanchecker-paranoid`, `con-leche`, `con-ron`, `nanoda_bin`) + live negative tamper test. |
| **T2: Single-Oracle Implementation Bug** | Bug in one verifier hiding a bad witness or wrong count | 8 independent language implementations cross-checked by `tests/test_all.py` (`B11` differential suite, 2,000/2,000 ASM-vs-C11 fuzzing, `B13` AST source mutation testing >= 90% kill rate). |
| **T3: Native Memory Corruption** | Out-of-bounds table access in C11/C++20/ASM | Safe Rust `#![forbid(unsafe_code)]`; Zig `ReleaseSafe` runtime bounds checks; `native/c/yb_fuzz.c` libFuzzer harness; `formal/yb_cbmc_harness.c` CBMC harness; ASan+UBSan CI builds. |
| **T4: Supply-Chain / WASM Tampering** | Modified vendored `moonlab.wasm` or frozen PDF | SHA-256 hashes recorded in `results/moonlab_yb_receipt.json`, `data/MANIFEST.sha256`, and `MANIFEST.sha256` with RFC 3161 TSA + Bitcoin OpenTimestamps receipts + SLSA release attestations. |
| **T5: Secret Exposure / CI Abuse** | Leaked tokens or over-privileged GitHub Actions | Zero secrets required (`.env.example`); read-only `permissions: contents: read`; `persist-credentials: false`; report-only `gitleaks` check in CI; `Audit-Repo.ps1` hygiene scan. |
| **T6: Hallucinated Citations or Numbers** | Fabricated bibliography or stale README axiom block | Live Crossref/arXiv audit (`scripts/check_citations.py`: 21/21 overlap = 1.0, 0 retractions); automated `scripts/check_readme_axioms.py` and `B08` golden snapshot assertions. |
