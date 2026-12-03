<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->

# Upgrading Guide

## Upgrading to `1.0.0`
`1.0.0` is the initial frozen release of `yang-baxter-equational-frontier` (BRAID-LATTICE).

## Stability & Deprecation Policy
- **Lean theorem names:** All 32 Palomar challenge targets in `lean/Challenge.lean` and all 20,258 shard theorem identifiers (`imp_Liii_Ljjj` / `sep_Liii_Ljjj`) are stable across `1.x`. Closing any of the 334 open frontier pairs in `1.x` strictly adds new theorems without removing or renaming existing ones.
- **Schema compatibility:** `data/atlas_manifest.json` follows SemVer via its `schema_version` field (`1.0.0`). Breaking schema changes require a major version bump (`2.0.0`) with at least one minor release deprecation window.
- **Lean toolchain pinning:** `lean/lean-toolchain` is pinned explicitly (`leanprover/lean4:v4.35.0`). Any future toolchain bump will be accompanied by a fresh 6-kernel verification receipt in `results/six_kernels_receipt.json`.
