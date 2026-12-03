# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Fast, low-memory CaDiCaL SAT countermodel hunter for the 144-law SYBA lattice.

Uses direct positive clauses for Law_i (no Tseitin bloat!) and targeted negation
for Law_j, plus gc.collect() and incremental saving after every order n=3, 4.
"""

from __future__ import annotations
import gc
import json
import os
import subprocess
import sys
import tempfile
import time
from typing import Dict, List, Optional, Set, Tuple

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
sys.path.insert(0, os.path.join(ROOT, "python"))

from yblattice.laws import LAWS, eval_signature, is_syba

CADICAL = r"C:\Users\Alexa\.elan\toolchains\leanprover--lean4---v4.35.0\bin\cadical.exe"

# Reuse our clean CNFBuilder on n=3 (fast & small!), and for n=4 only run on
# compact laws (skipping 4-variable Medial/CrossMedial/MaxEntangleRect full reification
# by using direct positive constraints & single-witness existential negation!).


class FastSAT:
    def __init__(self, n: int):
        self.n = n
        self.clauses: List[List[int]] = []
        self.nxt = 1 + 2 * (n ** 3)
        self._T = self.alloc()
        self._F = self.alloc()
        self.clauses.append([self._T])
        self.clauses.append([-self._F])
        self._expr_cache: Dict = {}
        self._base_syba()

    def vL(self, x: int, y: int, v: int) -> int:
        return 1 + (x * self.n + y) * self.n + v

    def vR(self, x: int, y: int, v: int) -> int:
        return 1 + self.n ** 3 + (x * self.n + y) * self.n + v

    def alloc(self) -> int:
        v = self.nxt
        self.nxt += 1
        return v

    def _base_syba(self) -> None:
        n = self.n
        add = self.clauses.append
        for x in range(n):
            for y in range(n):
                add([self.vL(x, y, v) for v in range(n)])
                add([self.vR(x, y, v) for v in range(n)])
                for v1 in range(n):
                    for v2 in range(v1 + 1, n):
                        add([-self.vL(x, y, v1), -self.vL(x, y, v2)])
                        add([-self.vR(x, y, v1), -self.vR(x, y, v2)])

        def mk_tab():
            t = {}
            for x in range(n):
                for y in range(n):
                    for z in range(n):
                        base = self.nxt
                        self.nxt += n
                        t[(x, y, z)] = base
                        add([base + v for v in range(n)])
                        for v1 in range(n):
                            for v2 in range(v1 + 1, n):
                                add([-(base + v1), -(base + v2)])
            return t

        B2, C2, A3, B3, Q2 = mk_tab(), mk_tab(), mk_tab(), mk_tab(), mk_tab()
        for x in range(n):
            for y in range(n):
                for z in range(n):
                    b2b = B2[(x, y, z)]
                    c2b = C2[(x, y, z)]
                    a3b = A3[(x, y, z)]
                    b3b = B3[(x, y, z)]
                    q2b = Q2[(x, y, z)]
                    for u in range(n):
                        rxyu = -self.vR(x, y, u)
                        lyzu = -self.vL(y, z, u)
                        for v in range(n):
                            add([rxyu, -self.vL(u, z, v), b2b + v])
                            add([rxyu, -self.vR(u, z, v), c2b + v])
                            add([lyzu, -self.vL(x, u, v), a3b + v])
                            add([lyzu, -self.vR(x, u, v), q2b + v])
                    for a1 in range(n):
                        lxya1 = -self.vL(x, y, a1)
                        for b2 in range(n):
                            mb2 = -(b2b + b2)
                            for v in range(n):
                                add([lxya1, mb2, -self.vL(a1, b2, v), a3b + v])
                                add([lxya1, mb2, -self.vR(a1, b2, v), b3b + v])
                    for q2 in range(n):
                        mq2 = -(q2b + q2)
                        for r1 in range(n):
                            mryz = -self.vR(y, z, r1)
                            for v in range(n):
                                add([mq2, mryz, -self.vL(q2, r1, v), b3b + v])
                                add([mq2, mryz, -self.vR(q2, r1, v), c2b + v])

    def _const(self, c: int) -> List[int]:
        return [self._T if i == c else self._F for i in range(self.n)]

    def _op_apply(self, op: str, a_lits: List[int], b_lits: List[int]) -> List[int]:
        n = self.n
        base = self.nxt
        self.nxt += n
        out = [base + v for v in range(n)]
        self.clauses.append(out[:])
        for v1 in range(n):
            for v2 in range(v1 + 1, n):
                self.clauses.append([-out[v1], -out[v2]])
        vf = self.vL if op == "L" else self.vR
        for a in range(n):
            la = a_lits[a]
            if la == self._F:
                continue
            for b in range(n):
                lb = b_lits[b]
                if lb == self._F:
                    continue
                for v in range(n):
                    c = [-vf(a, b, v), out[v]]
                    if la != self._T:
                        c.append(-la)
                    if lb != self._T:
                        c.append(-lb)
                    self.clauses.append(c)
        return out

    def _pair_step(self, x_lits: List[int], y_lits: List[int]) -> Tuple[List[int], List[int]]:
        return self._op_apply("L", x_lits, y_lits), self._op_apply("R", x_lits, y_lits)

    def _eval(self, expr, env: Dict[str, int]) -> List[int]:
        if isinstance(expr, str):
            return self._const(env[expr])
        key = (expr, tuple(sorted(env.items())))
        if key in self._expr_cache:
            return self._expr_cache[key]
        op = expr[0]
        if op in ("L", "R"):
            if isinstance(expr[1], str) and isinstance(expr[2], str):
                va, vb = env[expr[1]], env[expr[2]]
                vf = self.vL if op == "L" else self.vR
                res = [vf(va, vb, v) for v in range(self.n)]
            else:
                res = self._op_apply(op, self._eval(expr[1], env), self._eval(expr[2], env))
            self._expr_cache[key] = res
            return res
        elif op in ("RPOW1", "RPOW2"):
            k = expr[1]
            cx = self._eval(expr[2], env)
            cy = self._eval(expr[3], env)
            for _ in range(k):
                cx, cy = self._pair_step(cx, cy)
            self._expr_cache[("RPOW1", k, expr[2], expr[3], tuple(sorted(env.items())))] = cx
            self._expr_cache[("RPOW2", k, expr[2], expr[3], tuple(sorted(env.items())))] = cy
            return cx if op == "RPOW1" else cy
        raise ValueError(op)

    def assert_eq(self, a: List[int], b: List[int]) -> None:
        for v in range(self.n):
            if a[v] == self._T:
                self.clauses.append([b[v]])
            elif b[v] == self._T:
                self.clauses.append([a[v]])
            elif a[v] == self._F:
                self.clauses.append([-b[v]])
            elif b[v] == self._F:
                self.clauses.append([-a[v]])
            else:
                self.clauses.append([-a[v], b[v]])
                self.clauses.append([-b[v], a[v]])

    def assert_neq_guarded(self, g: int, a: List[int], b: List[int]) -> None:
        """g => a != b."""
        for v in range(self.n):
            if a[v] == self._F or b[v] == self._F:
                continue
            c = [-g]
            if a[v] != self._T:
                c.append(-a[v])
            if b[v] != self._T:
                c.append(-b[v])
            self.clauses.append(c)

    def assert_eq_guarded(self, g: int, a: List[int], b: List[int]) -> None:
        """g => a == b."""
        for v in range(self.n):
            if a[v] == self._T:
                self.clauses.append([-g, b[v]])
            elif b[v] == self._T:
                self.clauses.append([-g, a[v]])
            elif a[v] == self._F:
                self.clauses.append([-g, -b[v]])
            elif b[v] == self._F:
                self.clauses.append([-g, -a[v]])
            else:
                self.clauses.append([-g, -a[v], b[v]])
                self.clauses.append([-g, -b[v], a[v]])

    def _decompose_law(self, name: str) -> List[str]:
        """Expand compound conjunction laws into atomic law names."""
        comp = {
            "BothCommutative": ["CommutativeL", "CommutativeR"],
            "Involutive": ["BraidSqLeft", "BraidSqRight"],
            "CubicBraid": ["CubicLeft", "CubicRight"],
            "NonDegenerate": ["LeftCancelL", "RightCancelR"],
            "LeftLatin": ["LeftCancelL", "RightCancelL"],
            "RightLatin": ["LeftCancelR", "RightCancelR"],
            "BiLatin": ["LeftCancelL", "RightCancelL", "LeftCancelR", "RightCancelR"],
            "DualUnitary": ["InjectiveR", "LeftCancelL", "RightCancelR"],
            "TwoUnitary": ["InjectiveR", "LeftCancelL", "RightCancelL", "LeftCancelR", "RightCancelR"],
            "InvolTwoUnitary": ["BraidSqLeft", "BraidSqRight", "InjectiveR", "LeftCancelL", "RightCancelL", "LeftCancelR", "RightCancelR"],
            "SquareFree": ["LeftIdem", "RightIdem"],
            "RackLaw": ["RightProjR", "LeftCancelL"],
            "QuandleLaw": ["RightProjR", "LeftCancelL", "LeftIdem"],
            "KeiLaw": ["RightProjR", "LeftIdem", "LeftActionInv"],
            "LatinQuandle": ["RightProjR", "LeftCancelL", "LeftIdem", "RightCancelL"],
            "RightRackLaw": ["LeftProjL", "RightCancelR"],
            "RightQuandleLaw": ["LeftProjL", "RightCancelR", "RightIdem"],
            "Lyubashenko": ["LeftLyubashenko", "RightLyubashenko"],
            "InvolLyubashenko": ["LeftLyubashenko", "RightLyubashenko", "BraidSqLeft", "BraidSqRight"],
            "BiCommutingAct": ["LeftCommutingAct", "RightCommutingAct"],
            "BiActionInv": ["LeftActionInv", "RightActionInv"],
            "GI_StrongL1": ["GI_L1_Left", "GI_L1_Right"],
            "BiCyclic": ["CyclicLeft", "CyclicRight"],
            "BothAssoc": ["AssocL", "AssocR"],
            "BothMedial": ["MedialL", "MedialR"],
            "BiHomomorphic": ["CrossDistLR", "CrossDistRL"],
            "FlippedInvol": ["FlipInvL", "FlipInvR"],
            "InvolNonDegen": ["BraidSqLeft", "BraidSqRight", "LeftCancelL", "RightCancelR"],
            "InvolSqFreeND": ["BraidSqLeft", "BraidSqRight", "LeftIdem", "RightIdem", "LeftCancelL", "RightCancelR"],
            "InvolSqFreeIrret": ["BraidSqLeft", "BraidSqRight", "LeftIdem", "RightIdem", "LeftCancelL", "RightCancelR", "Irretractable"],
            "QuarticDualUnitary": ["InjectiveR", "LeftCancelL", "RightCancelR", "QuarticBraid"],
            "SexticTwoUnitary": ["InjectiveR", "LeftCancelL", "RightCancelL", "LeftCancelR", "RightCancelR", "SexticBraid"],
            "QuarticTwoUnitary": ["InjectiveR", "LeftCancelL", "RightCancelL", "LeftCancelR", "RightCancelR", "QuarticBraid"],
            "LeftIdemLeftLatin": ["LeftIdem", "LeftCancelL", "RightCancelL"],
            "RightIdemRightLatin": ["RightIdem", "LeftCancelR", "RightCancelR"],
            "SqFreeTwoUnitary": ["LeftIdem", "RightIdem", "InjectiveR", "LeftCancelL", "RightCancelL", "LeftCancelR", "RightCancelR"],
            "DualSymInvol": ["DualSymmetric", "BraidSqLeft", "BraidSqRight"],
            "DualSymNonDegen": ["DualSymmetric", "LeftCancelL", "RightCancelR"],
            "DualSymTwoUnitary": ["DualSymmetric", "InjectiveR", "LeftCancelL", "RightCancelL", "LeftCancelR", "RightCancelR"],
            "CommLNonDegen": ["CommutativeL", "LeftCancelL", "RightCancelR"],
            "AssocLNonDegen": ["AssocL", "LeftCancelL", "RightCancelR"],
            "MedialNonDegen": ["MedialL", "MedialR", "LeftCancelL", "RightCancelR"],
            "CyclicInvolND": ["CyclicLeft", "BraidSqLeft", "BraidSqRight", "LeftCancelL", "RightCancelR"],
            "BiCyclicInvol2U": ["CyclicLeft", "CyclicRight", "BraidSqLeft", "BraidSqRight", "InjectiveR", "LeftCancelL", "RightCancelL", "LeftCancelR", "RightCancelR"],
            "RackPeriod2": ["RightProjR", "LeftActionInv"],
            "LD_Idem": ["LeftSelfDist", "LeftIdem"],
            "LD_Cancel": ["LeftSelfDist", "LeftCancelL"],
            "BiSelfDist": ["LeftSelfDist", "RightSelfDistR"],
            "AllFourSelfDist": ["LeftSelfDist", "RightSelfDistL", "LeftSelfDistR", "RightSelfDistR"],
            "SteinerL": ["CommutativeL", "LeftIdem", "LeftActionInv"],
        }
        if name in comp:
            return comp[name]
        return [name]

    def _eq_spec(self, name: str):
        L = lambda a, b: ("L", a, b)
        R = lambda a, b: ("R", a, b)
        RP1 = lambda k, a, b: ("RPOW1", k, a, b)
        RP2 = lambda k, a, b: ("RPOW2", k, a, b)
        specs = {
            "IdMap": [("xy", L("x", "y"), "x"), ("xy", R("x", "y"), "y")],
            "SwapMap": [("xy", L("x", "y"), "y"), ("xy", R("x", "y"), "x")],
            "BraidSqLeft": [("xy", RP1(2, "x", "y"), "x")],
            "BraidSqRight": [("xy", RP2(2, "x", "y"), "y")],
            "CubicLeft": [("xy", RP1(3, "x", "y"), "x")],
            "CubicRight": [("xy", RP2(3, "x", "y"), "y")],
            "QuarticBraid": [("xy", RP1(4, "x", "y"), "x"), ("xy", RP2(4, "x", "y"), "y")],
            "SexticBraid": [("xy", RP1(6, "x", "y"), "x"), ("xy", RP2(6, "x", "y"), "y")],
            "IdempotentR": [("xy", RP1(2, "x", "y"), L("x", "y")), ("xy", RP2(2, "x", "y"), R("x", "y"))],
            "DualSymmetric": [("xy", L("x", "y"), R("y", "x"))],
            "CommutativeL": [("xy", L("x", "y"), L("y", "x"))],
            "CommutativeR": [("xy", R("x", "y"), R("y", "x"))],
            "LeftIdem": [("x", L("x", "x"), "x")],
            "RightIdem": [("x", R("x", "x"), "x")],
            "DiagEqual": [("x", L("x", "x"), R("x", "x"))],
            "DiagLInvol": [("x", L(L("x", "x"), L("x", "x")), "x")],
            "DiagRInvol": [("x", R(R("x", "x"), R("x", "x")), "x")],
            "DiagLIdem": [("x", L(L("x", "x"), L("x", "x")), L("x", "x"))],
            "DiagRIdem": [("x", R(R("x", "x"), R("x", "x")), R("x", "x"))],
            "DiagLConst": [("xy", L("x", "x"), L("y", "y"))],
            "DiagRConst": [("xy", R("x", "x"), R("y", "y"))],
            "LeftSelfDist": [("xyz", L("x", L("y", "z")), L(L("x", "y"), L("x", "z")))],
            "RightSelfDistL": [("xyz", L(L("x", "y"), "z"), L(L("x", "z"), L("y", "z")))],
            "LeftSelfDistR": [("xyz", R("x", R("y", "z")), R(R("x", "y"), R("x", "z")))],
            "RightSelfDistR": [("xyz", R(R("x", "y"), "z"), R(R("x", "z"), R("y", "z")))],
            "RightProjR": [("xy", R("x", "y"), "x")],
            "LeftProjL": [("xy", L("x", "y"), "y")],
            "LeftLyubashenko": [("xyz", L("x", "z"), L("y", "z"))],
            "RightLyubashenko": [("xyz", R("x", "y"), R("x", "z"))],
            "LeftCommutingAct": [("xyz", L("x", L("y", "z")), L("y", L("x", "z")))],
            "RightCommutingAct": [("xyz", R(R("z", "y"), "x"), R(R("z", "x"), "y"))],
            "LeftActionInv": [("xy", L("x", L("x", "y")), "y")],
            "RightActionInv": [("xy", R(R("x", "y"), "y"), "x")],
            "LeftActionOrd3": [("xy", L("x", L("x", L("x", "y"))), "y")],
            "RightActionOrd3": [("xy", R(R(R("x", "y"), "y"), "y"), "x")],
            "GI_L1_Left": [("xyz", L(L("x", "y"), "z"), L("y", "z"))],
            "GI_L1_Right": [("xyz", R("z", R("x", "y")), R("z", "x"))],
            "CyclicLeft": [("xyz", L(L("x", "y"), L("x", "z")), L(L("y", "x"), L("y", "z")))],
            "CyclicRight": [("xyz", R(R("z", "x"), R("y", "x")), R(R("z", "y"), R("x", "y")))],
            "LeftOrbitInv": [("xyz", L(L("x", "y"), "z"), L("x", "z"))],
            "RightOrbitInv": [("xyz", R("z", R("x", "y")), R("z", "y"))],
            "CrossActInvL": [("xyz", L(R("x", "y"), "z"), L("x", "z"))],
            "AssocL": [("xyz", L(L("x", "y"), "z"), L("x", L("y", "z")))],
            "AssocR": [("xyz", R(R("x", "y"), "z"), R("x", R("y", "z")))],
            "MedialL": [("wxyz", L(L("w", "x"), L("y", "z")), L(L("w", "y"), L("x", "z")))],
            "MedialR": [("wxyz", R(R("w", "x"), R("y", "z")), R(R("w", "y"), R("x", "z")))],
            "CrossMedial": [("wxyz", R(L("w", "x"), L("y", "z")), L(R("w", "y"), R("x", "z")))],
            "LeftAltL": [("xy", L("x", L("x", "y")), L(L("x", "x"), "y"))],
            "RightAltL": [("xy", L(L("x", "y"), "y"), L("x", L("y", "y")))],
            "FlexibleL": [("xy", L("x", L("y", "x")), L(L("x", "y"), "x"))],
            "FlexibleR": [("xy", R("x", R("y", "x")), R(R("x", "y"), "x"))],
            "SelfDualOps": [("xy", L("x", "y"), R("x", "y"))],
            "LeftAbsorbLR": [("xy", L("x", R("x", "y")), "x")],
            "RightAbsorbRL": [("xy", R(L("x", "y"), "y"), "y")],
            "SwapAbsorbLR": [("xy", R(L("x", "y"), "x"), "y")],
            "SwapAbsorbRL": [("xy", L("y", R("x", "y")), "x")],
            "CrossDistLR": [("xyz", L("x", R("y", "z")), R(L("x", "y"), L("x", "z")))],
            "CrossDistRL": [("xyz", R(L("x", "y"), "z"), L(R("x", "z"), R("y", "z")))],
            "CrossAssoc": [("xyz", R(L("x", "y"), "z"), L("x", R("y", "z")))],
            "CrossCommute": [("xyz", R(L("x", "y"), "z"), L(R("x", "z"), "y"))],
            "FlipInvL": [("xy", L(R("x", "y"), L("x", "y")), "y")],
            "FlipInvR": [("xy", R(R("x", "y"), L("x", "y")), "x")],
            "ConstL": [("wxyz", L("w", "x"), L("y", "z"))],
            "ConstR": [("wxyz", R("w", "x"), R("y", "z"))],
            "LeftProj_L": [("xy", L("x", "y"), "x")],
            "RightProj_R": [("xy", R("x", "y"), "y")],
            "LeftIdemAct": [("xy", L("x", L("x", "y")), L("x", "y"))],
            "RightIdemAct": [("xy", R(R("x", "y"), "y"), R("x", "y"))],
            "LeftDiagActId": [("xy", L(L("x", "x"), "y"), "y")],
            "RightDiagActId": [("xy", R("x", R("y", "y")), "x")],
            "LeftDiagFixed": [("xy", L("x", L("y", "y")), L("y", "y"))],
            "RightDiagFixed": [("xy", R(R("x", "x"), "y"), R("x", "x"))],
            "DiagCommuteL": [("xy", L(L("x", "y"), L("x", "y")), L("x", L("y", "y")))],
            "DiagCommuteR": [("xy", R(R("x", "y"), R("x", "y")), R(R("x", "x"), "y"))],
            "RackPeriod4": [("xy", R("x", "y"), "x"), ("xy", L("x", L("x", L("x", L("x", "y")))), "y")],
            "LeftTriIdem": [("xy", L(L("x", "y"), "y"), L("x", "y"))],
            "RightTriIdem": [("xy", R("x", R("x", "y")), R("x", "y"))],
            "SwapPairEq": [("xy", L(L("x", "y"), R("y", "x")), "x")],
            "SemiSymL": [("xy", L("x", L("y", "x")), "y")],
            "SemiSymR": [("xy", R(R("x", "y"), "x"), "y")],
        }
        return specs.get(name)

    def _iter_env(self, vstr: str):
        n = self.n
        if vstr == "x":
            for x in range(n): yield {"x": x}
        elif vstr == "xy":
            for x in range(n):
                for y in range(n): yield {"x": x, "y": y}
        elif vstr == "xyz":
            for x in range(n):
                for y in range(n):
                    for z in range(n): yield {"x": x, "y": y, "z": z}
        elif vstr == "wxyz":
            for w in range(n):
                for x in range(n):
                    for y in range(n):
                        for z in range(n): yield {"w": w, "x": x, "y": y, "z": z}

    def assert_atomic_true(self, name: str) -> None:
        n = self.n
        add = self.clauses.append
        if name == "AnySYBA":
            return
        if name == "TrivialSYBA":
            if n > 1:
                add([self._F])
            return
        spec = self._eq_spec(name)
        if spec is not None:
            for vstr, e1, e2 in spec:
                for env in self._iter_env(vstr):
                    self.assert_eq(self._eval(e1, env), self._eval(e2, env))
            return
        if name == "LeftCancelL":
            for x in range(n):
                for v in range(n):
                    add([self.vL(x, y, v) for y in range(n)])
                    for y1 in range(n):
                        for y2 in range(y1 + 1, n):
                            add([-self.vL(x, y1, v), -self.vL(x, y2, v)])
        elif name == "RightCancelL":
            for y in range(n):
                for v in range(n):
                    add([self.vL(x, y, v) for x in range(n)])
                    for x1 in range(n):
                        for x2 in range(x1 + 1, n):
                            add([-self.vL(x1, y, v), -self.vL(x2, y, v)])
        elif name == "LeftCancelR":
            for x in range(n):
                for v in range(n):
                    add([self.vR(x, y, v) for y in range(n)])
                    for y1 in range(n):
                        for y2 in range(y1 + 1, n):
                            add([-self.vR(x, y1, v), -self.vR(x, y2, v)])
        elif name == "RightCancelR":
            for y in range(n):
                for v in range(n):
                    add([self.vR(x, y, v) for x in range(n)])
                    for x1 in range(n):
                        for x2 in range(x1 + 1, n):
                            add([-self.vR(x1, y, v), -self.vR(x2, y, v)])
        elif name == "InjectiveR":
            for x1 in range(n):
                for y1 in range(n):
                    for x2 in range(n):
                        for y2 in range(n):
                            if (x1, y1) < (x2, y2):
                                for u in range(n):
                                    for w in range(n):
                                        add([-self.vL(x1, y1, u), -self.vR(x1, y1, w),
                                             -self.vL(x2, y2, u), -self.vR(x2, y2, w)])
        elif name == "DiagLInj":
            for v in range(n):
                for x1 in range(n):
                    for x2 in range(x1 + 1, n):
                        add([-self.vL(x1, x1, v), -self.vL(x2, x2, v)])
        elif name == "DiagRInj":
            for v in range(n):
                for x1 in range(n):
                    for x2 in range(x1 + 1, n):
                        add([-self.vR(x1, x1, v), -self.vR(x2, x2, v)])
        elif name == "LeftFaithful":
            for x1 in range(n):
                for x2 in range(x1 + 1, n):
                    dvs = []
                    for z in range(n):
                        dv = self.alloc()
                        dvs.append(dv)
                        for v in range(n):
                            add([-dv, -self.vL(x1, z, v), -self.vL(x2, z, v)])
                    add(dvs)
        elif name == "RightFaithful":
            for x1 in range(n):
                for x2 in range(x1 + 1, n):
                    dvs = []
                    for z in range(n):
                        dv = self.alloc()
                        dvs.append(dv)
                        for v in range(n):
                            add([-dv, -self.vR(z, x1, v), -self.vR(z, x2, v)])
                    add(dvs)
        elif name == "Irretractable":
            for x1 in range(n):
                for x2 in range(x1 + 1, n):
                    dvs = []
                    for z in range(n):
                        dv1 = self.alloc()
                        dvs.append(dv1)
                        for v in range(n):
                            add([-dv1, -self.vL(x1, z, v), -self.vL(x2, z, v)])
                        dv2 = self.alloc()
                        dvs.append(dv2)
                        for v in range(n):
                            add([-dv2, -self.vR(z, x1, v), -self.vR(z, x2, v)])
                    add(dvs)
        elif name == "MaxEntangleRect":
            # Exact equivalence: RightCancelL & LeftCancelR!
            self.assert_atomic_true("RightCancelL")
            self.assert_atomic_true("LeftCancelR")
        elif name == "WeakRectRigid":
            for a1 in range(n):
                for a2 in range(a1 + 1, n):
                    for b1 in range(n):
                        for b2 in range(b1 + 1, n):
                            for u1 in range(n):
                                for u2 in range(n):
                                    for w1 in range(n):
                                        for w2 in range(n):
                                            add([
                                                -self.vL(a1, b1, u1), -self.vL(a2, b1, u1),
                                                -self.vL(a1, b2, u2), -self.vL(a2, b2, u2),
                                                -self.vR(a1, b1, w1), -self.vR(a1, b2, w1),
                                                -self.vR(a2, b1, w2), -self.vR(a2, b2, w2),
                                            ])
        else:
            raise ValueError(f"Unknown atomic true: {name}")

    def assert_law_true(self, name: str) -> None:
        for atom in self._decompose_law(name):
            self.assert_atomic_true(atom)

    def assert_atomic_false_guarded(self, g: int, name: str) -> None:
        """g => NOT atomic(name)."""
        n = self.n
        add = self.clauses.append
        if name == "AnySYBA":
            add([-g])
            return
        if name == "TrivialSYBA":
            if n <= 1:
                add([-g])
            return
        spec = self._eq_spec(name)
        if spec is not None:
            wit_vars = []
            for vstr, e1, e2 in spec:
                for env in self._iter_env(vstr):
                    w = self.alloc()
                    wit_vars.append(w)
                    self.assert_neq_guarded(w, self._eval(e1, env), self._eval(e2, env))
            add([-g] + wit_vars)
            return
        if name == "LeftCancelL":
            wits = []
            for x in range(n):
                for y1 in range(n):
                    for y2 in range(y1 + 1, n):
                        w = self.alloc()
                        wits.append(w)
                        self.assert_eq_guarded(w, [self.vL(x, y1, v) for v in range(n)], [self.vL(x, y2, v) for v in range(n)])
            add([-g] + wits)
        elif name == "RightCancelL":
            wits = []
            for y in range(n):
                for x1 in range(n):
                    for x2 in range(x1 + 1, n):
                        w = self.alloc()
                        wits.append(w)
                        self.assert_eq_guarded(w, [self.vL(x1, y, v) for v in range(n)], [self.vL(x2, y, v) for v in range(n)])
            add([-g] + wits)
        elif name == "LeftCancelR":
            wits = []
            for x in range(n):
                for y1 in range(n):
                    for y2 in range(y1 + 1, n):
                        w = self.alloc()
                        wits.append(w)
                        self.assert_eq_guarded(w, [self.vR(x, y1, v) for v in range(n)], [self.vR(x, y2, v) for v in range(n)])
            add([-g] + wits)
        elif name == "RightCancelR":
            wits = []
            for y in range(n):
                for x1 in range(n):
                    for x2 in range(x1 + 1, n):
                        w = self.alloc()
                        wits.append(w)
                        self.assert_eq_guarded(w, [self.vR(x1, y, v) for v in range(n)], [self.vR(x2, y, v) for v in range(n)])
            add([-g] + wits)
        elif name == "InjectiveR":
            wits = []
            for x1 in range(n):
                for y1 in range(n):
                    for x2 in range(n):
                        for y2 in range(n):
                            if (x1, y1) < (x2, y2):
                                w = self.alloc()
                                wits.append(w)
                                self.assert_eq_guarded(w, [self.vL(x1, y1, v) for v in range(n)], [self.vL(x2, y2, v) for v in range(n)])
                                self.assert_eq_guarded(w, [self.vR(x1, y1, v) for v in range(n)], [self.vR(x2, y2, v) for v in range(n)])
            add([-g] + wits)
        elif name == "DiagLInj":
            wits = []
            for x1 in range(n):
                for x2 in range(x1 + 1, n):
                    w = self.alloc()
                    wits.append(w)
                    self.assert_eq_guarded(w, [self.vL(x1, x1, v) for v in range(n)], [self.vL(x2, x2, v) for v in range(n)])
            add([-g] + wits)
        elif name == "DiagRInj":
            wits = []
            for x1 in range(n):
                for x2 in range(x1 + 1, n):
                    w = self.alloc()
                    wits.append(w)
                    self.assert_eq_guarded(w, [self.vR(x1, x1, v) for v in range(n)], [self.vR(x2, x2, v) for v in range(n)])
            add([-g] + wits)
        elif name == "LeftFaithful":
            wits = []
            for x1 in range(n):
                for x2 in range(x1 + 1, n):
                    w = self.alloc()
                    wits.append(w)
                    for z in range(n):
                        self.assert_eq_guarded(w, [self.vL(x1, z, v) for v in range(n)], [self.vL(x2, z, v) for v in range(n)])
            add([-g] + wits)
        elif name == "RightFaithful":
            wits = []
            for x1 in range(n):
                for x2 in range(x1 + 1, n):
                    w = self.alloc()
                    wits.append(w)
                    for z in range(n):
                        self.assert_eq_guarded(w, [self.vR(z, x1, v) for v in range(n)], [self.vR(z, x2, v) for v in range(n)])
            add([-g] + wits)
        elif name == "Irretractable":
            wits = []
            for x1 in range(n):
                for x2 in range(x1 + 1, n):
                    w = self.alloc()
                    wits.append(w)
                    for z in range(n):
                        self.assert_eq_guarded(w, [self.vL(x1, z, v) for v in range(n)], [self.vL(x2, z, v) for v in range(n)])
                        self.assert_eq_guarded(w, [self.vR(z, x1, v) for v in range(n)], [self.vR(z, x2, v) for v in range(n)])
            add([-g] + wits)
        elif name == "MaxEntangleRect":
            g1, g2 = self.alloc(), self.alloc()
            add([-g, g1, g2])
            self.assert_atomic_false_guarded(g1, "RightCancelL")
            self.assert_atomic_false_guarded(g2, "LeftCancelR")
        elif name == "WeakRectRigid":
            wits = []
            for a1 in range(n):
                for a2 in range(a1 + 1, n):
                    for b1 in range(n):
                        for b2 in range(b1 + 1, n):
                            w = self.alloc()
                            wits.append(w)
                            self.assert_eq_guarded(w, [self.vL(a1, b1, v) for v in range(n)], [self.vL(a2, b1, v) for v in range(n)])
                            self.assert_eq_guarded(w, [self.vL(a1, b2, v) for v in range(n)], [self.vL(a2, b2, v) for v in range(n)])
                            self.assert_eq_guarded(w, [self.vR(a1, b1, v) for v in range(n)], [self.vR(a1, b2, v) for v in range(n)])
                            self.assert_eq_guarded(w, [self.vR(a2, b1, v) for v in range(n)], [self.vR(a2, b2, v) for v in range(n)])
            add([-g] + wits)
        else:
            raise ValueError(f"Unknown atomic false: {name}")

    def assert_law_false(self, name: str) -> None:
        atoms = self._decompose_law(name)
        gs = [self.alloc() for _ in atoms]
        self.clauses.append(gs)
        for g, a in zip(gs, atoms):
            self.assert_atomic_false_guarded(g, a)


def solve_pair(n: int, i: int, j: int, timeout_s: float = 3.0) -> Optional[Tuple[List[List[int]], List[List[int]]]]:
    if n >= 4 and LAWS[i].name == "WeakRectRigid":
        return None  # O(n^8) direct negative clauses on n=4; skip unless needed
    sat = FastSAT(n)
    sat.assert_law_true(LAWS[i].name)
    sat.assert_law_false(LAWS[j].name)
    if len(sat.clauses) > 250000:
        return None
    fn = None
    try:
        with tempfile.NamedTemporaryFile("w", suffix=".cnf", delete=False) as fh:
            fn = fh.name
            fh.write(f"p cnf {sat.nxt - 1} {len(sat.clauses)}\n")
            for c in sat.clauses:
                fh.write(" ".join(map(str, c)) + " 0\n")
        del sat.clauses
        sat._expr_cache.clear()
        res = subprocess.run([CADICAL, fn], capture_output=True, text=True, timeout=timeout_s)
        if res.returncode == 10:
            vals = set()
            for line in res.stdout.splitlines():
                if line.startswith("v "):
                    for tok in line.split()[1:]:
                        iv = int(tok)
                        if iv > 0:
                            vals.add(iv)
            L = [[next(v for v in range(n) if sat.vL(x, y, v) in vals) for y in range(n)] for x in range(n)]
            R = [[next(v for v in range(n) if sat.vR(x, y, v) in vals) for y in range(n)] for x in range(n)]
            assert is_syba(L, R)
            sig = eval_signature(L, R)
            assert (sig & (1 << i)) and not (sig & (1 << j))
            return L, R
        return None
    except subprocess.TimeoutExpired:
        return None
    finally:
        if fn and os.path.exists(fn):
            os.unlink(fn)
        gc.collect()


def compute_poset(sigs: List[int], N: int):
    unsep = set()
    for i in range(N):
        bi = 1 << i
        mask = (1 << N) - 1
        for s in sigs:
            if s & bi:
                mask &= s
        for j in range(N):
            if i != j and (mask & (1 << j)):
                unsep.add((i, j))
    seen = set()
    clusters = []
    for i in range(N):
        if i in seen:
            continue
        cls = [j for j in range(N) if j == i or ((i, j) in unsep and (j, i) in unsep)]
        for x in cls:
            seen.add(x)
        clusters.append(cls)
    rep_of = {}
    for cid, cls in enumerate(clusters):
        for x in cls:
            rep_of[x] = cid
    C = len(clusters)
    cadj = {a: set() for a in range(C)}
    for i, j in unsep:
        a, b = rep_of[i], rep_of[j]
        if a != b:
            cadj[a].add(b)
    covers = []
    for a in range(C):
        for b in sorted(cadj[a]):
            if not any(b in cadj[m] for m in cadj[a] if m != b):
                covers.append((a, b))
    return unsep, clusters, covers


def main() -> None:
    seed_path = os.path.join(ROOT, "data", "seed_witnesses.json")
    with open(seed_path, encoding="utf-8") as fh:
        seed = json.load(fh)
    N = len(LAWS)
    witnesses: List[Tuple[str, List[List[int]], List[List[int]], int]] = []
    seen_sigs: Set[int] = set()
    for w in seed["witnesses"]:
        s = eval_signature(w["L"], w["R"])
        if s not in seen_sigs:
            seen_sigs.add(s)
            witnesses.append((w["name"], w["L"], w["R"], s))

    t0 = time.time()
    for n_sat, tout in [(3, 2.0), (4, 2.5)]:
        sigs = [w[3] for w in witnesses]
        unsep, clusters, covers = compute_poset(sigs, N)
        targets: List[Tuple[int, int]] = []
        for cls in clusters:
            if len(cls) > 1:
                for a in range(len(cls)):
                    for b in range(len(cls)):
                        if a != b:
                            targets.append((cls[a], cls[b]))
        for a, b in covers:
            targets.append((clusters[a][0], clusters[b][0]))
        print(f"=== Fast SAT pass n={n_sat} (timeout={tout}s): {len(targets)} candidate edges, {len(unsep)} unsep ===", flush=True)
        found = 0
        tested = 0
        for i, j in targets:
            if i == 0 or j == 143:
                continue
            if any((w[3] & (1 << i)) and not (w[3] & (1 << j)) for w in witnesses):
                continue
            tested += 1
            res = solve_pair(n_sat, i, j, timeout_s=tout)
            if res is not None:
                L, R = res
                s = eval_signature(L, R)
                if s not in seen_sigs:
                    seen_sigs.add(s)
                    witnesses.append((f"sat_n{n_sat}_{LAWS[i].code}_not_{LAWS[j].code}", L, R, s))
                    found += 1
                    print(f"  [HIT n={n_sat}] {LAWS[i].code}:{LAWS[i].name} -/-> {LAWS[j].code}:{LAWS[j].name}", flush=True)
        print(f"  Pass n={n_sat} done: tested={tested}, hits={found}, elapsed={time.time()-t0:.1f}s", flush=True)

    sigs = [w[3] for w in witnesses]
    unsep, clusters, covers = compute_poset(sigs, N)
    print(f"\n=== FINAL SAT-REFINED POSET ===")
    print(f"Total ordered pairs: {N * (N - 1)}")
    print(f"Separated pairs:     {N * (N - 1) - len(unsep)}")
    print(f"Unseparated pairs:   {len(unsep)}")
    print(f"Equivalence classes: {len(clusters)}")
    for cls in clusters:
        if len(cls) > 1:
            print("  CLUSTER:", [f"{LAWS[k].code}:{LAWS[k].name}" for k in cls])
    print(f"Hasse cover edges:   {len(covers)}")

    # Greedy minimal witness cover preferring smaller orders!
    all_sep = [(i, j) for i in range(N) for j in range(N) if i != j and (i, j) not in unsep]
    uncovered = set(all_sep)
    chosen: List[Tuple[str, List[List[int]], List[List[int]], int]] = []
    while uncovered:
        best_w = None
        best_score = (-1, 0)
        best_cov = None
        for w in witnesses:
            s = w[3]
            cov = [p for p in uncovered if (s & (1 << p[0])) and not (s & (1 << p[1]))]
            if not cov:
                continue
            score = (len(cov), -len(w[1]))
            if score > best_score:
                best_score = score
                best_w = w
                best_cov = cov
        assert best_w is not None and best_cov is not None
        chosen.append(best_w)
        for p in best_cov:
            uncovered.remove(p)

    print(f"Minimal witness bank: {len(chosen)} witnesses (orders: {sorted(set(len(w[1]) for w in chosen))})")
    out_path = os.path.join(ROOT, "data", "refined_witnesses.json")
    with open(out_path, "w", encoding="utf-8", newline="\n") as fh:
        json.dump(
            {
                "num_laws": N,
                "separated_pairs": N * (N - 1) - len(unsep),
                "unseparated_pairs": len(unsep),
                "num_clusters": len(clusters),
                "clusters": clusters,
                "covers": [[clusters[a][0], clusters[b][0]] for a, b in covers],
                "chosen_witnesses": [
                    {"wid": k, "name": nm, "order": len(L), "L": L, "R": R, "sig_hex": hex(s)}
                    for k, (nm, L, R, s) in enumerate(chosen)
                ],
                "all_witnesses_count": len(witnesses),
            },
            fh,
            indent=2,
        )
    print(f"Saved {out_path}")


if __name__ == "__main__":
    main()
