<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->

# ADR 0003: 36-Shard Palomar Architecture for the 20,258-Theorem SYBA Atlas

- **Status:** Accepted (2026-12-03)
- **Deciders:** Alexander Stephen Donahue

## Context
Formalizing $20{,}258$ individually named equational implication and separation theorems (`imp_Liii_Ljjj` and `sep_Liii_Ljjj`) in a single Lean file creates severe elaboration memory pressure and sequential build bottlenecks.

## Decision
Factor the atlas into shared compact foundations (`Covers.lean` with 222 atomic universal proofs, `ImplicationCore.lean` with transitive/conjunctive closure, `WitnessDefs.lean` with 77 minimal witnesses, `WitnessPos.lean` with 1,107 positive Boolean soundness proofs, and `WitnessNeg.lean` with 1,730 concrete 1-tuple refutations) and emit **36 parallel Palomar shard modules** (`Shard00.lean`..`Shard35.lean`, 4 source laws per shard) generated deterministically by `scripts/generate_lean_atlas.py`.

## Consequences
- **Positive:** Every single theorem among the 20,258 resolved pairs has a distinct, inspectable Lean declaration name, compiles in parallel across CPU cores in seconds, and uses zero `native_decide` (1,845 universal theorems use 0 axioms).
- **Trade-off:** Updating the witness bank requires re-running `scripts/generate_lean_atlas.py` to regenerate shards deterministically from `data/atlas_manifest.json`.
