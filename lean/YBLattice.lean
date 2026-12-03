/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue

Root library for BRAID-LATTICE (`YBLattice`):
  - Core SYBA & CRing definitions (`Basic`)
  - Canonical 144-Law Catalog (`Laws`)
  - Deep Frontier Chains T01-T23 (`UnitarityEntangling`, `UnimodularSL4`, `CocycleQGT`, `VendraminLaver`)
  - Universal Algebraic Covers (`Covers`, `BoolCheckers`, `TrivialAndDecomp`, `ImplicationCore`)
  - Minimal Separating Witness Bank (`WitnessDefs`, `WitnessPos`, `WitnessNeg`)
  - 36 Parallel Palomar Shards: 20,258 individually named SYBA equational theorems (`AtlasSummary`)
  - Non-Vacuity & Adversarial Refutation Suites (`NonVacuity`, `AdversarialTests`).
-/
module

public import YBLattice.Basic
public import YBLattice.Laws
public import YBLattice.UnitarityEntangling
public import YBLattice.UnimodularSL4
public import YBLattice.CocycleQGT
public import YBLattice.VendraminLaver
public import YBLattice.Covers
public import YBLattice.BoolCheckers
public import YBLattice.TrivialAndDecomp
public import YBLattice.ImplicationCore
public import YBLattice.WitnessDefs
public import YBLattice.WitnessPos
public import YBLattice.WitnessNeg
public import YBLattice.AtlasSummary
public import YBLattice.NonVacuity
public import YBLattice.AdversarialTests
