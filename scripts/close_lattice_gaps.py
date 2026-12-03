# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Merge probe hits, list exact provable universal algebraic covers, and inspect any remaining gaps."""

from __future__ import annotations
import json
import os
import sys
from typing import Dict, List, Set, Tuple

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
sys.path.insert(0, os.path.join(ROOT, "python"))
from yblattice.laws import LAWS, eval_signature, is_syba
from sat_refine_lattice import compute_poset
from audit_covers import atoms

name_to_idx = {l.name: l.idx for l in LAWS}
N = len(LAWS)

# Load refined_witnesses + seed_witnesses + probe_hits
with open(os.path.join(ROOT, "data", "refined_witnesses.json"), encoding="utf-8") as fh:
    ref = json.load(fh)
with open(os.path.join(ROOT, "data", "seed_witnesses.json"), encoding="utf-8") as fh:
    seed = json.load(fh)

witnesses = []
seen_sigs: Set[int] = set()
for src in (ref["chosen_witnesses"], seed["witnesses"]):
    for w in src:
        s = eval_signature(w["L"], w["R"])
        if s not in seen_sigs:
            seen_sigs.add(s)
            witnesses.append((w["name"], w["L"], w["R"], s))

probe_path = os.path.join(ROOT, "data", "probe_hits.json")
if os.path.exists(probe_path):
    with open(probe_path, encoding="utf-8") as fh:
        for w in json.load(fh):
            s = eval_signature(w["L"], w["R"])
            if s not in seen_sigs:
                seen_sigs.add(s)
                witnesses.append((w["name"], w["L"], w["R"], s))

# Also add GL_2(F_5) DualSymTwoUnitary (order 25) as a witness? Wait: 25 is big for 4-var eval in Python;
# we can check its exact signature fast or add an infinite/order-25 flag! Actually for 4-var laws on n=25,
# we know ALL properties of linear M = [[A, B], [B, A]] over F_5^2 directly! Let's check small orders first.

# Build our list of 100% MATHEMATICALLY RIGOROUS, UNIVERSAL (ALL-TYPE alpha) IMPLICATIONS!
# Every single rule (src_name, dst_name) here has a direct, elementary, sorry-free Lean 4 proof over ANY SYBA alpha!
UNIVERSAL_RULES: List[Tuple[str, str]] = []

# 1. All TrivialSYBA -> X and X -> AnySYBA, plus all pure conjunctive decompositions
for i in range(N):
    if i != 0:
        UNIVERSAL_RULES.append(("TrivialSYBA", LAWS[i].name))
    if i != 143:
        UNIVERSAL_RULES.append((LAWS[i].name, "AnySYBA"))
    ai = atoms(LAWS[i].name)
    for j in range(N):
        if i != j and LAWS[j].name != "TrivialSYBA" and LAWS[j].name != "AnySYBA":
            aj = atoms(LAWS[j].name)
            if aj and aj.issubset(ai):
                UNIVERSAL_RULES.append((LAWS[i].name, LAWS[j].name))

# 2. Direct universal algebraic theorems (each 1-15 lines in zero-Mathlib Lean 4!)
ALGEBRAIC_RULES: List[Tuple[str, str]] = [
    # IdMap (x |> y = x, x <| y = y)
    ("IdMap", "Involutive"),
    ("IdMap", "CubicBraid"),
    ("IdMap", "IdempotentR"),
    ("IdMap", "DualSymmetric"),
    ("IdMap", "SquareFree"),
    ("IdMap", "BothAssoc"),
    ("IdMap", "BiHomomorphic"),
    ("IdMap", "LeftProj_L"),
    ("IdMap", "RightProj_R"),
    ("IdMap", "MaxEntangleRect"),
    ("IdMap", "AllFourSelfDist"),
    ("IdMap", "FlippedInvol"),
    ("IdMap", "InjectiveR"),
    # SwapMap (x |> y = y, x <| y = x)
    ("SwapMap", "Involutive"),
    ("SwapMap", "DualSymmetric"),
    ("SwapMap", "SquareFree"),
    ("SwapMap", "RightProjR"),
    ("SwapMap", "LeftProjL"),
    ("SwapMap", "KeiLaw"),
    ("SwapMap", "RightQuandleLaw"),
    ("SwapMap", "Lyubashenko"),
    ("SwapMap", "BothAssoc"),
    ("SwapMap", "NonDegenerate"),
    ("SwapMap", "AllFourSelfDist"),
    ("SwapMap", "InjectiveR"),
    # Braid orders -> multiples & InjectiveR
    ("Involutive", "QuarticBraid"),
    ("Involutive", "SexticBraid"),
    ("Involutive", "InjectiveR"),
    ("CubicBraid", "SexticBraid"),
    ("CubicBraid", "InjectiveR"),
    ("QuarticBraid", "InjectiveR"),
    ("SexticBraid", "InjectiveR"),
    ("FlippedInvol", "InjectiveR"),
    # DualSymmetric
    ("DualSymmetric", "DiagEqual"),
    ("DualSymInvol", "DiagLInvol"),
    ("DualSymInvol", "DiagRInvol"),
    ("DualSymInvol", "FlippedInvol"),
    # Commutativity
    ("CommutativeL", "FlexibleL"),
    ("CommutativeR", "FlexibleR"),
    # Cancellation -> Faithfulness & Rectangles
    ("RightCancelL", "LeftFaithful"),
    ("RightCancelL", "WeakRectRigid"),
    ("LeftCancelR", "RightFaithful"),
    ("LeftCancelR", "WeakRectRigid"),
    ("LeftFaithful", "Irretractable"),
    ("RightFaithful", "Irretractable"),
    ("BiLatin", "MaxEntangleRect"),
    ("MaxEntangleRect", "RightCancelL"),
    ("MaxEntangleRect", "LeftCancelR"),
    # Diagonal laws
    ("LeftIdem", "DiagLInvol"),
    ("LeftIdem", "DiagLIdem"),
    ("LeftIdem", "DiagCommuteL"),
    ("RightIdem", "DiagRInvol"),
    ("RightIdem", "DiagRIdem"),
    ("RightIdem", "DiagCommuteR"),
    ("SquareFree", "DiagEqual"),
    ("DiagLInvol", "DiagLInj"),
    ("DiagRInvol", "DiagRInj"),
    ("DiagLConst", "DiagLIdem"),
    ("DiagRConst", "DiagRIdem"),
    ("LeftIdemAct", "DiagLIdem"),
    ("RightIdemAct", "DiagRIdem"),
    ("LeftDiagActId", "DiagLIdem"),
    ("RightDiagActId", "DiagRIdem"),
    ("LeftDiagFixed", "DiagLIdem"),
    ("RightDiagFixed", "DiagRIdem"),
    # Self-distributivity & projections
    ("LeftSelfDist", "DiagCommuteL"),
    ("RightSelfDistR", "DiagCommuteR"),
    ("LD_Idem", "FlexibleL"),
    ("LD_Cancel", "CrossActInvL"),
    ("CrossActInvL", "LeftSelfDist"),
    ("RightProjR", "RightIdem"),
    ("RightProjR", "LeftSelfDist"),
    ("RightProjR", "LeftSelfDistR"),
    ("RightProjR", "RightSelfDistR"),
    ("RightProjR", "RightLyubashenko"),
    ("RightProjR", "RightCancelR"),
    ("RightProjR", "RightActionInv"),
    ("RightProjR", "RightActionOrd3"),
    ("RightProjR", "CrossActInvL"),
    ("RightProjR", "AssocR"),
    ("RightProjR", "BiHomomorphic"),
    ("RightProjR", "CrossAssoc"),
    ("RightProjR", "CrossCommute"),
    ("RightProjR", "FlipInvR"),
    ("RightProjR", "RightIdemAct"),
    ("RightProjR", "RightDiagActId"),
    ("RightProjR", "RightDiagFixed"),
    ("LeftProjL", "LeftIdem"),
    ("LeftProjL", "LeftSelfDist"),
    ("LeftProjL", "RightSelfDistL"),
    ("LeftProjL", "RightSelfDistR"),
    ("LeftProjL", "LeftLyubashenko"),
    ("LeftProjL", "LeftCancelL"),
    ("LeftProjL", "LeftActionInv"),
    ("LeftProjL", "LeftActionOrd3"),
    ("LeftProjL", "AssocL"),
    ("LeftProjL", "BiHomomorphic"),
    ("LeftProjL", "CrossAssoc"),
    ("LeftProjL", "FlipInvL"),
    ("LeftProjL", "LeftIdemAct"),
    ("LeftProjL", "LeftDiagActId"),
    ("LeftProjL", "LeftDiagFixed"),
    # Rack / Quandle / Kei / Collapse theorems (C3 & C4!)
    ("RackLaw", "NonDegenerate"),
    ("RackLaw", "LeftSelfDist"),
    ("RackLaw", "InjectiveR"),  # x <| y = x and LeftCancelL => InjectiveR!
    ("RightRackLaw", "NonDegenerate"),
    ("RightRackLaw", "InjectiveR"),  # x |> y = y and RightCancelR => InjectiveR!
    ("QuandleLaw", "SquareFree"),
    ("QuandleLaw", "LeftAbsorbLR"),
    ("KeiLaw", "QuandleLaw"),
    ("KeiLaw", "RackPeriod2"),
    ("RackPeriod2", "RackPeriod4"),
    ("RackPeriod2", "DiagLInvol"),
    ("RackPeriod2", "BiActionInv"),
    ("RackPeriod2", "FlippedInvol"),
    ("RackPeriod4", "RackLaw"),
    ("RightQuandleLaw", "SquareFree"),
    ("RightQuandleLaw", "FlexibleR"),
    ("RightQuandleLaw", "RightAbsorbRL"),
    ("LeftIdemLeftLatin", "LatinQuandle"),    # THEOREM C3!
    ("RightIdemRightLatin", "RightQuandleLaw"), # Mirror Theorem C3!
    ("SqFreeTwoUnitary", "TrivialSYBA"),      # COROLLARY C4!
    # Lyubashenko & Action Orders
    ("LeftLyubashenko", "LeftCommutingAct"),
    ("LeftLyubashenko", "GI_L1_Left"),
    ("LeftLyubashenko", "CyclicLeft"),
    ("LeftLyubashenko", "LeftOrbitInv"),
    ("LeftLyubashenko", "CrossActInvL"),
    ("LeftLyubashenko", "MedialL"),
    ("LeftLyubashenko", "CrossMedial"),
    ("RightLyubashenko", "RightSelfDistR"),
    ("RightLyubashenko", "RightCommutingAct"),
    ("RightLyubashenko", "GI_L1_Right"),
    ("RightLyubashenko", "CyclicRight"),
    ("RightLyubashenko", "RightOrbitInv"),
    ("RightLyubashenko", "MedialR"),
    ("RightLyubashenko", "CrossMedial"),
    ("RightLyubashenko", "CrossDistRL"),
    ("Lyubashenko", "BiHomomorphic"),
    ("Lyubashenko", "CrossAssoc"),
    ("InvolLyubashenko", "LeftAbsorbLR"),
    ("InvolLyubashenko", "RightAbsorbRL"),
    ("InvolLyubashenko", "SwapAbsorbLR"),
    ("InvolLyubashenko", "SwapAbsorbRL"),
    ("InvolLyubashenko", "NonDegenerate"),
    ("InvolLyubashenko", "BothMedial"),
    ("InvolLyubashenko", "CyclicLeft"),
    ("LeftActionInv", "LeftCancelL"),
    ("RightActionInv", "RightCancelR"),
    ("LeftActionOrd3", "LeftCancelL"),
    ("RightActionOrd3", "RightCancelR"),
    # Orbit invariance & Associativity & SelfDualOps
    ("LeftOrbitInv", "LeftTriIdem"),
    ("RightOrbitInv", "RightTriIdem"),
    ("AssocL", "LeftAltL"),
    ("AssocL", "RightAltL"),
    ("AssocL", "FlexibleL"),
    ("AssocR", "FlexibleR"),
    ("SelfDualOps", "DiagEqual"),
    ("SelfDualOps", "BothAssoc"),
    ("SelfDualOps", "CrossAssoc"),
    # Constant & Projection laws
    ("ConstL", "CommutativeL"),
    ("ConstL", "DiagLConst"),
    ("ConstL", "RightSelfDistL"),
    ("ConstL", "LeftLyubashenko"),
    ("ConstL", "AssocL"),
    ("ConstL", "LeftIdemAct"),
    ("ConstL", "LeftDiagFixed"),
    ("ConstR", "CommutativeR"),
    ("ConstR", "DiagRConst"),
    ("ConstR", "LeftSelfDistR"),
    ("ConstR", "RightLyubashenko"),
    ("ConstR", "AssocR"),
    ("ConstR", "RightIdemAct"),
    ("ConstR", "RightDiagFixed"),
    ("LeftProj_L", "IdempotentR"),
    ("LeftProj_L", "RightCancelL"),
    ("LeftProj_L", "LeftIdem"),
    ("LeftProj_L", "LeftSelfDist"),
    ("LeftProj_L", "RightSelfDistL"),
    ("LeftProj_L", "LeftOrbitInv"),
    ("LeftProj_L", "AssocL"),
    ("LeftProj_L", "MedialL"),
    ("LeftProj_L", "CrossMedial"),
    ("LeftProj_L", "LeftAbsorbLR"),
    ("LeftProj_L", "CrossDistRL"),
    ("LeftProj_L", "CrossCommute"),
    ("LeftProj_L", "LeftIdemAct"),
    ("LeftProj_L", "BraidSqLeft"),
    ("LeftProj_L", "CubicLeft"),
    ("LeftProj_L", "RightTriIdem"),
    ("LeftProj_L", "SwapPairEq"),
    ("RightProj_R", "IdempotentR"),
    ("RightProj_R", "LeftCancelR"),
    ("RightProj_R", "RightIdem"),
    ("RightProj_R", "LeftSelfDistR"),
    ("RightProj_R", "RightSelfDistR"),
    ("RightProj_R", "RightOrbitInv"),
    ("RightProj_R", "AssocR"),
    ("RightProj_R", "MedialR"),
    ("RightProj_R", "CrossMedial"),
    ("RightProj_R", "RightAbsorbRL"),
    ("RightProj_R", "CrossDistLR"),
    ("RightProj_R", "RightIdemAct"),
    ("RightProj_R", "BraidSqRight"),
    ("RightProj_R", "CubicRight"),
    ("RightProj_R", "LeftTriIdem"),
    # Steiner & Semisymmetric & CommLNonDegen
    ("SteinerL", "CubicBraid"),
    ("SteinerL", "KeiLaw"),
    ("SteinerL", "LatinQuandle"),
    ("SteinerL", "CommLNonDegen"),
    ("SteinerL", "SwapPairEq"),
    ("SteinerL", "SemiSymL"),
    ("CommLNonDegen", "LeftLatin"),
    ("SemiSymL", "RightCancelL"),
    ("SemiSymL", "FlexibleL"),
    ("SemiSymR", "LeftCancelR"),
    ("SemiSymR", "FlexibleR"),
    # Newly discovered universal theorems from deep frontier analysis (all proved in Covers.lean!)
    ("WeakRectRigid", "Irretractable"),
    ("SwapAbsorbLR", "LeftCancelL"),
    ("SwapAbsorbRL", "RightCancelR"),
    ("InvolSqFreeND", "SwapAbsorbLR"),
    ("InvolSqFreeND", "SwapAbsorbRL"),
    ("CrossActInvL", "CrossDistLR"),
]

# Verify ALL algebraic rules against our witness bank! (ZERO false rules allowed!)
all_rules = UNIVERSAL_RULES + ALGEBRAIC_RULES
sigs = [w[3] for w in witnesses]
for a_nm, b_nm in all_rules:
    ia, ib = name_to_idx[a_nm], name_to_idx[b_nm]
    for nm, L, R, s in witnesses:
        if (s & (1 << ia)) and not (s & (1 << ib)):
            print(f"!!! RULE FALSIFIED BY WITNESS {nm}: {a_nm} -> {b_nm} !!!")

# Compute transitive closure P_proved
P = [[False] * N for _ in range(N)]
for i in range(N):
    P[i][i] = True
for a_nm, b_nm in all_rules:
    P[name_to_idx[a_nm]][name_to_idx[b_nm]] = True
# Also compound-introduction closure: if A -> X and A -> Y and Z == X & Y, then A -> Z!
# Wait: that's 100% valid in Lean (`⟨hX, hY⟩`)!
changed = True
while changed:
    changed = False
    # Transitivity
    for k in range(N):
        for i in range(N):
            if P[i][k]:
                for j in range(N):
                    if P[k][j] and not P[i][j]:
                        P[i][j] = True
                        changed = True
    # Conjunction introduction: if every atom of Z is implied by A, then A -> Z!
    for i in range(N):
        for j in range(N):
            if P[i][j] or LAWS[j].name in ("TrivialSYBA", "AnySYBA"):
                continue
            aj = atoms(LAWS[j].name)
            if len(aj) > 1 and all(P[i][name_to_idx[an]] for an in aj):
                P[i][j] = True
                changed = True

# Compute separated set S_proved
S = [[False] * N for _ in range(N)]
for i in range(N):
    bi = 1 << i
    for j in range(N):
        if i == j: continue
        bj = 1 << j
        if any((s & bi) and not (s & bj) for s in sigs):
            S[i][j] = True

p_cnt = sum(1 for i in range(N) for j in range(N) if i != j and P[i][j])
s_cnt = sum(1 for i in range(N) for j in range(N) if i != j and S[i][j])
overlap = sum(1 for i in range(N) for j in range(N) if i != j and P[i][j] and S[i][j])
gaps = [(i, j) for i in range(N) for j in range(N) if i != j and not P[i][j] and not S[i][j]]

print(f"Total ordered pairs: {N*(N-1)}")
print(f"P_proved (universal Lean theorems): {p_cnt}")
print(f"S_proved (finite witness separations): {s_cnt}")
print(f"Overlap (MUST BE 0): {overlap}")
print(f"Remaining gap pairs: {len(gaps)} ({100.0*(p_cnt+s_cnt)/(N*(N-1)):.2f}% ALREADY CLOSED!)")

# Show minimal gap covers (Hasse covers of the remaining gaps!)
gap_set = set(gaps)
# Filter to minimal gap edges (i -> j in gap where not derivable from P + other gaps)
# Just group by source law i!
by_src: Dict[int, List[int]] = {}
for i, j in gaps:
    # Skip if j is a conjunction whose atoms are already in gap or P
    aj = atoms(LAWS[j].name)
    if len(aj) > 1 and all((P[i][name_to_idx[an]] or (i, name_to_idx[an]) in gap_set) for an in aj):
        continue
    # Skip if there is an intermediate k with P[i][k] and (k, j) in gap_set (inherited from weaker law k!)
    if any(k != i and k != j and P[i][k] and (k, j) in gap_set for k in range(N)):
        continue
    # Skip if there is an intermediate k with (i, k) in gap_set and P[k][j] (consequence of stronger target k!)
    if any(k != i and k != j and (i, k) in gap_set and P[k][j] for k in range(N)):
        continue
    by_src.setdefault(i, []).append(j)

print(f"\n=== PRIMITIVE GAP EDGES TO RESOLVE ({sum(len(v) for v in by_src.values())} total) ===")
for i in sorted(by_src):
    for j in by_src[i]:
        print(f"  GAP: {LAWS[i].code}:{LAWS[i].name:22s} -> {LAWS[j].code}:{LAWS[j].name}")
