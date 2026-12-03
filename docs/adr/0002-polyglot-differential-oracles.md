<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->

# ADR 0002: Polyglot Differential Oracle Stack Across Eight Toolchains

- **Status:** Accepted (2026-12-03)
- **Deciders:** Alexander Stephen Donahue

## Context
Computational discoveries (finite SAT witnesses, exhaustive $\mathrm{GL}_4(\mathbb{F}_q)$ censuses, Laver periods through $A_{11}$, 30-seed benchmarks, and 6-qubit QYBE / QGT physical checks) can suffer from subtle single-implementation bugs if written in only one language.

## Decision
Implement independent verification and synthesis engines across eight distinct toolchains: Lean 4.35.0 (formal proof), x86-64 NASM ASM + ISO C11 (differential fuzzing & exhaustive enumeration), Modern C++20 (`GL_4(F_q)` census), Safe Rust `#![forbid(unsafe_code)]` (unbounded depth-$k$ shard forge & 30-seed benchmark), Zig 0.17.0 `ReleaseSafe` (bounds-checked oracle with negative tamper test), Eshkol v1.3.6 (live dual-number AD), Moonlab v1.2.1 WASM (6-qubit statevector simulation), and pure Python (`reference/syba_reference.py` naive oracle + CaDiCaL SAT orchestration).

## Consequences
- **Positive:** Eliminates single-implementation bugs, verifies 2,000/2,000 ASM-vs-C11 differential cases with zero mismatches, and enforces strict epistemic separation between `kernel-checked`, `certificate-checked`, and `numerical_approximation` results.
- **Trade-off:** Requires multi-toolchain setup for full rebuilds; mitigated by zero-dependency Python stdlib core tests and self-contained Lean verification.
