# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Quick targeted SAT check at n=5/6 on remaining primitive gap edges that might have order-5/6 countermodels."""

from __future__ import annotations
import json
import os
import sys

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
sys.path.insert(0, os.path.join(ROOT, "python"))
from yblattice.laws import LAWS, eval_signature, is_syba
from probe_frontier_covers import solve_pair_compact

candidates = [
    (5, "InvolSqFreeND", "SwapAbsorbLR"),
    (5, "InvolSqFreeND", "SwapAbsorbRL"),
    (5, "InvolSqFreeND", "CyclicLeft"),
    (5, "BiActionInv", "DiagLInj"),
    (5, "CrossActInvL", "CrossDistLR"),
    (5, "AllFourSelfDist", "FlexibleL"),
    (5, "SemiSymL", "DiagEqual"),
    (5, "SemiSymL", "LeftAbsorbLR"),
    (5, "CommLNonDegen", "LeftAbsorbLR"),
    (5, "CommLNonDegen", "DiagRInj"),
    (5, "CubicLeft", "Irretractable"),
    (5, "SwapPairEq", "Irretractable"),
    (5, "MaxEntangleRect", "InjectiveR"),
    (5, "LD_Cancel", "DiagLInj"),
    (5, "DualSymNonDegen", "DiagLInj"),
    (5, "CyclicInvolND", "DiagLInj"),
    (5, "SwapAbsorbLR", "DiagLInj"),
    (5, "SwapAbsorbLR", "DiagRInj"),
]

hits = []
for n, a, b in candidates:
    st, mod = solve_pair_compact(n, a, b, timeout_s=2.5)
    print(f"n={n} {a:20s} -/-> {b:20s}: {st}", flush=True)
    if mod is not None:
        hits.append({"name": f"gap5_{a}_not_{b}", "order": n, "L": mod[0], "R": mod[1]})

if hits:
    p = os.path.join(ROOT, "data", "probe_hits.json")
    old = json.load(open(p, encoding="utf-8")) if os.path.exists(p) else []
    old.extend(hits)
    with open(p, "w", encoding="utf-8") as fh:
        json.dump(old, fh, indent=2)
    print(f"Appended {len(hits)} hits to {p} (total {len(old)})")
