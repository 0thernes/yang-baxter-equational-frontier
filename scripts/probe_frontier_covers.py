# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Surgical probe of the ~18 subtle boundary covers via n=4/5 SAT, GL_2(F_5), and algebra."""

from __future__ import annotations
import json
import os
import sys

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
sys.path.insert(0, os.path.join(ROOT, "python"))
from yblattice.laws import LAWS, eval_signature, is_syba
from sat_refine_lattice import FastSAT, CADICAL, solve_pair

name_to_idx = {l.name: l.idx for l in LAWS}

# 1. Test specific pairs on n=4 (for WeakRectRigid which we skipped earlier!) and n=5!
probe_pairs = [
    (4, "WeakRectRigid", "Irretractable"),
    (4, "CubicLeft", "Irretractable"),
    (4, "CubicBraid", "WeakRectRigid"),
    (4, "MaxEntangleRect", "InjectiveR"),
    (5, "NonDegenerate", "InjectiveR"),
    (5, "BothCommutative", "AssocL"),
    (5, "SwapAbsorbLR", "SwapAbsorbRL"),
    (5, "SwapAbsorbLR", "QuarticBraid"),
    (5, "CommLNonDegen", "RightActionOrd3"),
    (5, "CommLNonDegen", "RightLyubashenko"),
    (5, "SemiSymL", "RightLyubashenko"),
    (5, "SemiSymL", "LeftCancelL"),
    (5, "AllFourSelfDist", "MedialL"),
    (5, "SwapPairEq", "LeftIdem"),
    (5, "MedialNonDegen", "CrossMedial"),
    (5, "DualSymNonDegen", "DiagLInj"),
    (5, "BiActionInv", "DiagLInj"),
    (5, "RackLaw", "LD_Cancel"),
    (5, "RightRackLaw", "DiagRInj"),
]

# Enable WeakRectRigid for n=4 in a local helper (compactly via auxiliary eq variables!)
def solve_pair_compact(n: int, nm_i: str, nm_j: str, timeout_s: float = 4.0):
    i, j = name_to_idx[nm_i], name_to_idx[nm_j]
    sat = FastSAT(n)
    if nm_i == "WeakRectRigid":
        # Compact Tseitin encoding of WeakRectRigid: O(n^4) clauses instead of O(n^8)!
        # For each a1 < a2, b1 < b2: NOT(L[a1,b1]=L[a2,b1] & L[a1,b2]=L[a2,b2] & R[a1,b1]=R[a1,b2] & R[a2,b1]=R[a2,b2])
        eqL = {}
        eqR = {}
        for a1 in range(n):
            for a2 in range(a1 + 1, n):
                for b in range(n):
                    e = sat.alloc()
                    eqL[(a1, a2, b)] = e
                    for v in range(n):
                        sat.clauses.append([-sat.vL(a1, b, v), -sat.vL(a2, b, v), e])
        for a in range(n):
            for b1 in range(n):
                for b2 in range(b1 + 1, n):
                    e = sat.alloc()
                    eqR[(a, b1, b2)] = e
                    for v in range(n):
                        sat.clauses.append([-sat.vR(a, b1, v), -sat.vR(a, b2, v), e])
        for a1 in range(n):
            for a2 in range(a1 + 1, n):
                for b1 in range(n):
                    for b2 in range(b1 + 1, n):
                        sat.clauses.append([-eqL[(a1, a2, b1)], -eqL[(a1, a2, b2)], -eqR[(a1, b1, b2)], -eqR[(a2, b1, b2)]])
    else:
        sat.assert_law_true(nm_i)
    sat.assert_law_false(nm_j)
    import tempfile, subprocess
    with tempfile.NamedTemporaryFile("w", suffix=".cnf", delete=False) as fh:
        fn = fh.name
        fh.write(f"p cnf {sat.nxt - 1} {len(sat.clauses)}\n")
        for c in sat.clauses:
            fh.write(" ".join(map(str, c)) + " 0\n")
    try:
        res = subprocess.run([CADICAL, fn], capture_output=True, text=True, timeout=timeout_s)
        if res.returncode == 10:
            vals = set()
            for line in res.stdout.splitlines():
                if line.startswith("v "):
                    for tok in line.split()[1:]:
                        iv = int(tok)
                        if iv > 0: vals.add(iv)
            L = [[next(v for v in range(n) if sat.vL(x, y, v) in vals) for y in range(n)] for x in range(n)]
            R = [[next(v for v in range(n) if sat.vR(x, y, v) in vals) for y in range(n)] for x in range(n)]
            assert is_syba(L, R)
            sig = eval_signature(L, R)
            assert (sig & (1 << i)) and not (sig & (1 << j))
            return "SAT", (L, R)
        return ("UNSAT" if res.returncode == 20 else f"RC={res.returncode}"), None
    except subprocess.TimeoutExpired:
        return "TIMEOUT", None
    finally:
        os.unlink(fn)

def main() -> None:
    new_hits = []
    for n, a, b in probe_pairs:
        st, mod = solve_pair_compact(n, a, b, timeout_s=3.0)
        print(f"n={n} {a:20s} -/-> {b:20s}: {st}", flush=True)
        if mod is not None:
            new_hits.append((f"probe_n{n}_{a}_not_{b}", mod[0], mod[1]))

    # 2. Check GL_2(F_5) for DualSymTwoUnitary (A == E and B == C!) & braid order != 3!
    q = 5
    I = (1, 0, 0, 1)
    mm = lambda X, Y: ((X[0] * Y[0] + X[1] * Y[2]) % q, (X[0] * Y[1] + X[1] * Y[3]) % q, (X[2] * Y[0] + X[3] * Y[2]) % q, (X[2] * Y[1] + X[3] * Y[3]) % q)
    ms = lambda X, Y: tuple((X[i] - Y[i]) % q for i in range(4))
    ma = lambda X, Y: tuple((X[i] + Y[i]) % q for i in range(4))
    det = lambda X: (X[0] * X[3] - X[1] * X[2]) % q
    inv = lambda X: ((X[3] * pow(det(X), -1, q)) % q, (-X[1] * pow(det(X), -1, q)) % q, (-X[2] * pow(det(X), -1, q)) % q, (X[0] * pow(det(X), -1, q)) % q)
    GL5 = [(a, b, c, d) for a in range(q) for b in range(q) for c in range(q) for d in range(q) if (a * d - b * c) % q != 0]
    ds2u_f5 = []
    for A in GL5:
        IA = ms(I, A)
        if det(IA) == 0:
            continue
        Ai = inv(A)
        for B in GL5:
            Bi = inv(B)
            E = ms(I, mm(mm(Ai, Bi), mm(A, B)))
            if E != A:
                continue
            C = mm(mm(Ai, Bi), mm(A, IA))
            if C != B:
                continue
            if mm(mm(C, E), IA) != mm(E, C):
                continue
            if mm(E, IA) != mm(mm(C, E), B):
                continue
            if mm(mm(IA, A), C) != mm(C, A):
                continue
            if mm(mm(IA, E), B) != mm(B, E):
                continue
            if ma(mm(C, B), mm(mm(E, A), E)) != ma(mm(mm(A, E), A), mm(B, C)):
                continue
            if det(ms(E, mm(mm(C, Ai), B))) == 0:
                continue
            ds2u_f5.append((A, B))
    print(f"GL_2(F_5) DualSymTwoUnitary (A=E, B=C) count: {len(ds2u_f5)}")
    if ds2u_f5:
        print("  sample:", ds2u_f5[0])

    if new_hits:
        with open(os.path.join(ROOT, "data", "probe_hits.json"), "w", encoding="utf-8", newline="\n") as fh:
            json.dump([{"name": nm, "order": len(L), "L": L, "R": R} for nm, L, R in new_hits], fh, indent=2)
        print(f"Saved {len(new_hits)} new probe hits to data/probe_hits.json")


if __name__ == "__main__":
    main()
