<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->

# Security Policy

## Scope
This repository contains formal Lean 4 proofs, mathematical verification oracles (x86-64 ASM, C11, C++20, Safe Rust `#![forbid(unsafe_code)]`, Zig `ReleaseSafe`, Eshkol, Python), vendored Moonlab v1.2.1 WebAssembly, and static HTML/LaTeX artifacts. It processes no personal data, exposes no network services, and requires no secrets or credentials.

## Reporting a Vulnerability or Integrity Issue
If you discover:
- A soundness vulnerability or axiom bypass in the Lean verification pipeline,
- A memory-safety bug in `native/` (C11/ASM/C++20) or `zig_oracle/`,
- A supply-chain or checksum discrepancy in `MANIFEST.sha256` or `third_party/moonlab/`,

please email **Alexander Stephen Donahue** at `0_0@0thernes.art` with reproduction steps. You will receive an acknowledgement within 72 hours. Do not disclose exploitable native memory-corruption bugs publicly before a fix or advisory is coordinated.

## Defensive Engineering Controls
- Rust crate `rust/yb-forge` enforces `#![forbid(unsafe_code)]`.
- C11/C++20 code has a libFuzzer harness (`native/c/yb_fuzz.c`), CBMC harness (`formal/yb_cbmc_harness.c`), and AddressSanitizer/UBSan CI builds.
- CI workflows run with `persist-credentials: false`, read-only token permissions, and report-only secret/dependency scanning (`gitleaks`, `cargo audit`).
- Frozen release artifacts carry SHA-256 checksums (`MANIFEST.sha256`), RFC 3161 TSA timestamps, Bitcoin OpenTimestamps, and SLSA build-provenance attestations on GitHub Releases.
