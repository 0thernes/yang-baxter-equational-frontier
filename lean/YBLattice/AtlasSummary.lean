/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue

Master Index importing all 36 parallel Palomar Atlas Shards (20258 individually
named SYBA equational implication and separation theorems out of 20592 ordered pairs).
-/
module

public import YBLattice.Shards.Shard00
public import YBLattice.Shards.Shard01
public import YBLattice.Shards.Shard02
public import YBLattice.Shards.Shard03
public import YBLattice.Shards.Shard04
public import YBLattice.Shards.Shard05
public import YBLattice.Shards.Shard06
public import YBLattice.Shards.Shard07
public import YBLattice.Shards.Shard08
public import YBLattice.Shards.Shard09
public import YBLattice.Shards.Shard10
public import YBLattice.Shards.Shard11
public import YBLattice.Shards.Shard12
public import YBLattice.Shards.Shard13
public import YBLattice.Shards.Shard14
public import YBLattice.Shards.Shard15
public import YBLattice.Shards.Shard16
public import YBLattice.Shards.Shard17
public import YBLattice.Shards.Shard18
public import YBLattice.Shards.Shard19
public import YBLattice.Shards.Shard20
public import YBLattice.Shards.Shard21
public import YBLattice.Shards.Shard22
public import YBLattice.Shards.Shard23
public import YBLattice.Shards.Shard24
public import YBLattice.Shards.Shard25
public import YBLattice.Shards.Shard26
public import YBLattice.Shards.Shard27
public import YBLattice.Shards.Shard28
public import YBLattice.Shards.Shard29
public import YBLattice.Shards.Shard30
public import YBLattice.Shards.Shard31
public import YBLattice.Shards.Shard32
public import YBLattice.Shards.Shard33
public import YBLattice.Shards.Shard34
public import YBLattice.Shards.Shard35

@[expose] public section

namespace YBLattice

/-- Total number of canonical SYBA laws in the atlas. -/
def atlasLawCount : Nat := 144
/-- Total number of ordered distinct law pairs `144 * 143 = 20592`. -/
def atlasTotalPairs : Nat := 20592
/-- Total kernel-checked universal algebraic implications across all 36 shards. -/
def atlasProvedImplications : Nat := 1845
/-- Total kernel-checked finite witness separations across all 36 shards. -/
def atlasProvedSeparations : Nat := 18413
/-- Total kernel-checked resolved pairs in the 144x144 SYBA atlas. -/
def atlasResolvedPairs : Nat := 20258
/-- Open frontier pairs remaining for `yb-forge` and higher-order SAT/algebraic work. -/
def atlasOpenFrontierPairs : Nat := 334

theorem atlas_partition_exact :
    atlasProvedImplications + atlasProvedSeparations = atlasResolvedPairs ∧
    atlasResolvedPairs + atlasOpenFrontierPairs = atlasTotalPairs := by
  decide

end YBLattice
