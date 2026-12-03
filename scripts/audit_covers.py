# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Classify all surviving clusters and Hasse covers into syntactic vs algebraic vs suspicious."""

from __future__ import annotations
import json
import os
import sys

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
sys.path.insert(0, os.path.join(ROOT, "python"))
from yblattice.laws import LAWS

# Exact atomic decomposition (mirrors Lean definitions!)
DECOMP = {
    "BothCommutative": {"CommutativeL", "CommutativeR"},
    "Involutive": {"BraidSqLeft", "BraidSqRight"},
    "CubicBraid": {"CubicLeft", "CubicRight"},
    "NonDegenerate": {"LeftCancelL", "RightCancelR"},
    "LeftLatin": {"LeftCancelL", "RightCancelL"},
    "RightLatin": {"LeftCancelR", "RightCancelR"},
    "BiLatin": {"LeftCancelL", "RightCancelL", "LeftCancelR", "RightCancelR"},
    "DualUnitary": {"InjectiveR", "LeftCancelL", "RightCancelR"},
    "TwoUnitary": {"InjectiveR", "LeftCancelL", "RightCancelL", "LeftCancelR", "RightCancelR"},
    "InvolTwoUnitary": {"BraidSqLeft", "BraidSqRight", "InjectiveR", "LeftCancelL", "RightCancelL", "LeftCancelR", "RightCancelR"},
    "SquareFree": {"LeftIdem", "RightIdem"},
    "RackLaw": {"RightProjR", "LeftCancelL"},
    "QuandleLaw": {"RightProjR", "LeftCancelL", "LeftIdem"},
    "KeiLaw": {"RightProjR", "LeftIdem", "LeftActionInv"},
    "LatinQuandle": {"RightProjR", "LeftCancelL", "LeftIdem", "RightCancelL"},
    "RightRackLaw": {"LeftProjL", "RightCancelR"},
    "RightQuandleLaw": {"LeftProjL", "RightCancelR", "RightIdem"},
    "Lyubashenko": {"LeftLyubashenko", "RightLyubashenko"},
    "InvolLyubashenko": {"LeftLyubashenko", "RightLyubashenko", "BraidSqLeft", "BraidSqRight"},
    "BiCommutingAct": {"LeftCommutingAct", "RightCommutingAct"},
    "BiActionInv": {"LeftActionInv", "RightActionInv"},
    "GI_StrongL1": {"GI_L1_Left", "GI_L1_Right"},
    "BiCyclic": {"CyclicLeft", "CyclicRight"},
    "BothAssoc": {"AssocL", "AssocR"},
    "BothMedial": {"MedialL", "MedialR"},
    "BiHomomorphic": {"CrossDistLR", "CrossDistRL"},
    "FlippedInvol": {"FlipInvL", "FlipInvR"},
    "InvolNonDegen": {"BraidSqLeft", "BraidSqRight", "LeftCancelL", "RightCancelR"},
    "InvolSqFreeND": {"BraidSqLeft", "BraidSqRight", "LeftIdem", "RightIdem", "LeftCancelL", "RightCancelR"},
    "InvolSqFreeIrret": {"BraidSqLeft", "BraidSqRight", "LeftIdem", "RightIdem", "LeftCancelL", "RightCancelR", "Irretractable"},
    "QuarticDualUnitary": {"InjectiveR", "LeftCancelL", "RightCancelR", "QuarticBraid"},
    "SexticTwoUnitary": {"InjectiveR", "LeftCancelL", "RightCancelL", "LeftCancelR", "RightCancelR", "SexticBraid"},
    "QuarticTwoUnitary": {"InjectiveR", "LeftCancelL", "RightCancelL", "LeftCancelR", "RightCancelR", "QuarticBraid"},
    "LeftIdemLeftLatin": {"LeftIdem", "LeftCancelL", "RightCancelL"},
    "RightIdemRightLatin": {"RightIdem", "LeftCancelR", "RightCancelR"},
    "SqFreeTwoUnitary": {"LeftIdem", "RightIdem", "InjectiveR", "LeftCancelL", "RightCancelL", "LeftCancelR", "RightCancelR"},
    "DualSymInvol": {"DualSymmetric", "BraidSqLeft", "BraidSqRight"},
    "DualSymNonDegen": {"DualSymmetric", "LeftCancelL", "RightCancelR"},
    "DualSymTwoUnitary": {"DualSymmetric", "InjectiveR", "LeftCancelL", "RightCancelL", "LeftCancelR", "RightCancelR"},
    "CommLNonDegen": {"CommutativeL", "LeftCancelL", "RightCancelR"},
    "AssocLNonDegen": {"AssocL", "LeftCancelL", "RightCancelR"},
    "MedialNonDegen": {"MedialL", "MedialR", "LeftCancelL", "RightCancelR"},
    "CyclicInvolND": {"CyclicLeft", "BraidSqLeft", "BraidSqRight", "LeftCancelL", "RightCancelR"},
    "BiCyclicInvol2U": {"CyclicLeft", "CyclicRight", "BraidSqLeft", "BraidSqRight", "InjectiveR", "LeftCancelL", "RightCancelL", "LeftCancelR", "RightCancelR"},
    "RackPeriod2": {"RightProjR", "LeftActionInv"},
    "LD_Idem": {"LeftSelfDist", "LeftIdem"},
    "LD_Cancel": {"LeftSelfDist", "LeftCancelL"},
    "BiSelfDist": {"LeftSelfDist", "RightSelfDistR"},
    "AllFourSelfDist": {"LeftSelfDist", "RightSelfDistL", "LeftSelfDistR", "RightSelfDistR"},
    "SteinerL": {"CommutativeL", "LeftIdem", "LeftActionInv"},
}


def atoms(nm: str):
    if nm == "AnySYBA":
        return set()
    return DECOMP.get(nm, {nm})


with open(os.path.join(ROOT, "data", "refined_witnesses.json"), encoding="utf-8") as fh:
    d = json.load(fh)

print("=== NON-TRIVIAL CLUSTERS ===")
for cls in d["clusters"]:
    if len(cls) > 1:
        print(" ", [(LAWS[k].code, LAWS[k].name) for k in cls])

syntactic = []
nontrivial = []
for a, b in d["covers"]:
    na, nb = LAWS[a].name, LAWS[b].name
    if na == "TrivialSYBA" or nb == "AnySYBA" or atoms(nb).issubset(atoms(na)):
        syntactic.append((a, b))
    else:
        nontrivial.append((a, b))

print(f"\nTotal covers: {len(d['covers'])} = {len(syntactic)} syntactic/conjunctive + {len(nontrivial)} NON-TRIVIAL")
print("\n=== ALL NON-TRIVIAL COVERS ===")
for idx, (a, b) in enumerate(nontrivial):
    print(f"{idx:3d}: {LAWS[a].code}:{LAWS[a].name:22s} -> {LAWS[b].code}:{LAWS[b].name}")
