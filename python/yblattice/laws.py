# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Canonical 144-law catalog for Set-Theoretic Yang-Baxter Algebras (SYBA).

Every law L000..L143 is defined uniformly across Python, Lean 4.35.0, C11, C++20,
x86-64 Assembly, Rust, and Zig. A finite SYBA of order n is a pair of tables
L, R : Fin n -> Fin n -> Fin n satisfying the three coupled QYBE identities:
  (YB1) L[x][L[y][z]] == L[L[x][y]][L[R[x][y]][z]]
  (YB2) R[L[x][y]][L[R[x][y]][z]] == L[R[x][L[y][z]]][R[y][z]]
  (YB3) R[R[x][y]][z] == R[R[x][L[y][z]]][R[y][z]]
"""

from __future__ import annotations
from dataclasses import dataclass
from typing import Callable, List, Sequence, Tuple
import json

Table = Sequence[Sequence[int]]


def is_syba(L: Table, R: Table) -> bool:
    """Exact O(n^3) check of the three coupled set-theoretic Yang-Baxter equations."""
    n = len(L)
    if len(R) != n:
        return False
    for x in range(n):
        if len(L[x]) != n or len(R[x]) != n:
            return False
        for y in range(n):
            a1 = L[x][y]
            b1 = R[x][y]
            if not (0 <= a1 < n and 0 <= b1 < n):
                return False
            for z in range(n):
                b2 = L[b1][z]
                c2 = R[b1][z]
                a3 = L[a1][b2]
                b3 = R[a1][b2]
                q1 = L[y][z]
                r1 = R[y][z]
                p2 = L[x][q1]
                q2 = R[x][q1]
                if a3 != p2 or b3 != L[q2][r1] or c2 != R[q2][r1]:
                    return False
    return True


def r_pow(L: Table, R: Table, x: int, y: int, k: int) -> Tuple[int, int]:
    cx, cy = x, y
    for _ in range(k):
        cx, cy = L[cx][cy], R[cx][cy]
    return cx, cy


def entangling_rect_count(L: Table, R: Table) -> int:
    """Exact quartic partial-transpose trace I_EP = Tr((P_r^Gamma^dag P_r^Gamma)^2)."""
    n = len(L)
    cnt = 0
    for a1 in range(n):
        for a2 in range(n):
            for b1 in range(n):
                if L[a1][b1] != L[a2][b1]:
                    continue
                for b2 in range(n):
                    if (
                        L[a1][b2] == L[a2][b2]
                        and R[a1][b1] == R[a1][b2]
                        and R[a2][b1] == R[a2][b2]
                    ):
                        cnt += 1
    return cnt


@dataclass(frozen=True)
class LawSpec:
    idx: int
    code: str
    name: str
    family: str
    latex: str
    lean_body: str
    fn: Callable[[Table, Table], bool]


def _make_laws() -> List[LawSpec]:
    specs: List[Tuple[str, str, str, str, Callable[[Table, Table], bool]]] = []

    def add(name: str, family: str, latex: str, lean_body: str, fn: Callable[[Table, Table], bool]) -> None:
        specs.append((name, family, latex, lean_body, fn))

    # --- Helpers for primitive predicates ---
    def trivial(L: Table, R: Table) -> bool:
        return len(L) <= 1

    def id_map(L: Table, R: Table) -> bool:
        n = len(L)
        return all(L[x][y] == x and R[x][y] == y for x in range(n) for y in range(n))

    def swap_map(L: Table, R: Table) -> bool:
        n = len(L)
        return all(L[x][y] == y and R[x][y] == x for x in range(n) for y in range(n))

    def invol(L: Table, R: Table) -> bool:
        n = len(L)
        return all(r_pow(L, R, x, y, 2) == (x, y) for x in range(n) for y in range(n))

    def cubic(L: Table, R: Table) -> bool:
        n = len(L)
        return all(r_pow(L, R, x, y, 3) == (x, y) for x in range(n) for y in range(n))

    def quartic(L: Table, R: Table) -> bool:
        n = len(L)
        return all(r_pow(L, R, x, y, 4) == (x, y) for x in range(n) for y in range(n))

    def sextic(L: Table, R: Table) -> bool:
        n = len(L)
        return all(r_pow(L, R, x, y, 6) == (x, y) for x in range(n) for y in range(n))

    def idem_r(L: Table, R: Table) -> bool:
        n = len(L)
        return all(r_pow(L, R, x, y, 2) == (L[x][y], R[x][y]) for x in range(n) for y in range(n))

    def dual_sym(L: Table, R: Table) -> bool:
        n = len(L)
        return all(L[x][y] == R[y][x] for x in range(n) for y in range(n))

    def comm_l(L: Table, R: Table) -> bool:
        n = len(L)
        return all(L[x][y] == L[y][x] for x in range(n) for y in range(n))

    def comm_r(L: Table, R: Table) -> bool:
        n = len(L)
        return all(R[x][y] == R[y][x] for x in range(n) for y in range(n))

    def lc_l(L: Table, R: Table) -> bool:
        n = len(L)
        return all(len(set(L[x])) == n for x in range(n))

    def rc_l(L: Table, R: Table) -> bool:
        n = len(L)
        return all(len({L[x][y] for x in range(n)}) == n for y in range(n))

    def lc_r(L: Table, R: Table) -> bool:
        n = len(L)
        return all(len(set(R[x])) == n for x in range(n))

    def rc_r(L: Table, R: Table) -> bool:
        n = len(L)
        return all(len({R[x][y] for x in range(n)}) == n for y in range(n))

    def inj_r(L: Table, R: Table) -> bool:
        n = len(L)
        return len({(L[x][y], R[x][y]) for x in range(n) for y in range(n)}) == n * n

    def nondeg(L: Table, R: Table) -> bool:
        return lc_l(L, R) and rc_r(L, R)

    def l_latin(L: Table, R: Table) -> bool:
        return lc_l(L, R) and rc_l(L, R)

    def r_latin(L: Table, R: Table) -> bool:
        return lc_r(L, R) and rc_r(L, R)

    def bi_latin(L: Table, R: Table) -> bool:
        return l_latin(L, R) and r_latin(L, R)

    def dual_unitary(L: Table, R: Table) -> bool:
        return inj_r(L, R) and nondeg(L, R)

    def two_unitary(L: Table, R: Table) -> bool:
        return inj_r(L, R) and bi_latin(L, R)

    def l_idem(L: Table, R: Table) -> bool:
        return all(L[x][x] == x for x in range(len(L)))

    def r_idem(L: Table, R: Table) -> bool:
        return all(R[x][x] == x for x in range(len(L)))

    def sqfree(L: Table, R: Table) -> bool:
        return l_idem(L, R) and r_idem(L, R)

    def lsd(L: Table, R: Table) -> bool:
        n = len(L)
        return all(L[x][L[y][z]] == L[L[x][y]][L[x][z]] for x in range(n) for y in range(n) for z in range(n))

    def rsd_l(L: Table, R: Table) -> bool:
        n = len(L)
        return all(L[L[x][y]][z] == L[L[x][z]][L[y][z]] for x in range(n) for y in range(n) for z in range(n))

    def lsd_r(L: Table, R: Table) -> bool:
        n = len(L)
        return all(R[x][R[y][z]] == R[R[x][y]][R[x][z]] for x in range(n) for y in range(n) for z in range(n))

    def rsd_r(L: Table, R: Table) -> bool:
        n = len(L)
        return all(R[R[x][y]][z] == R[R[x][z]][R[y][z]] for x in range(n) for y in range(n) for z in range(n))

    def r_proj_r(L: Table, R: Table) -> bool:
        n = len(L)
        return all(R[x][y] == x for x in range(n) for y in range(n))

    def l_proj_l(L: Table, R: Table) -> bool:
        n = len(L)
        return all(L[x][y] == y for x in range(n) for y in range(n))

    def lact_inv(L: Table, R: Table) -> bool:
        n = len(L)
        return all(L[x][L[x][y]] == y for x in range(n) for y in range(n))

    def ract_inv(L: Table, R: Table) -> bool:
        n = len(L)
        return all(R[R[x][y]][y] == x for x in range(n) for y in range(n))

    def l_lyub(L: Table, R: Table) -> bool:
        n = len(L)
        return all(L[x][z] == L[y][z] for x in range(n) for y in range(n) for z in range(n))

    def r_lyub(L: Table, R: Table) -> bool:
        n = len(L)
        return all(R[x][y] == R[x][z] for x in range(n) for y in range(n) for z in range(n))

    def lyub(L: Table, R: Table) -> bool:
        return l_lyub(L, R) and r_lyub(L, R)

    def l_comm_act(L: Table, R: Table) -> bool:
        n = len(L)
        return all(L[x][L[y][z]] == L[y][L[x][z]] for x in range(n) for y in range(n) for z in range(n))

    def r_comm_act(L: Table, R: Table) -> bool:
        n = len(L)
        return all(R[R[z][y]][x] == R[R[z][x]][y] for x in range(n) for y in range(n) for z in range(n))

    def gi_l1_l(L: Table, R: Table) -> bool:
        n = len(L)
        return all(L[L[x][y]][z] == L[y][z] for x in range(n) for y in range(n) for z in range(n))

    def gi_l1_r(L: Table, R: Table) -> bool:
        n = len(L)
        return all(R[z][R[x][y]] == R[z][x] for x in range(n) for y in range(n) for z in range(n))

    def cyc_l(L: Table, R: Table) -> bool:
        n = len(L)
        return all(L[L[x][y]][L[x][z]] == L[L[y][x]][L[y][z]] for x in range(n) for y in range(n) for z in range(n))

    def cyc_r(L: Table, R: Table) -> bool:
        n = len(L)
        return all(R[R[z][x]][R[y][x]] == R[R[z][y]][R[x][y]] for x in range(n) for y in range(n) for z in range(n))

    def l_faith(L: Table, R: Table) -> bool:
        n = len(L)
        return len({tuple(L[x]) for x in range(n)}) == n

    def r_faith(L: Table, R: Table) -> bool:
        n = len(L)
        return len({tuple(R[z][x] for z in range(n)) for x in range(n)}) == n

    def irret(L: Table, R: Table) -> bool:
        n = len(L)
        return len({(tuple(L[x]), tuple(R[z][x] for z in range(n))) for x in range(n)}) == n

    def assoc_l(L: Table, R: Table) -> bool:
        n = len(L)
        return all(L[L[x][y]][z] == L[x][L[y][z]] for x in range(n) for y in range(n) for z in range(n))

    def assoc_r(L: Table, R: Table) -> bool:
        n = len(L)
        return all(R[R[x][y]][z] == R[x][R[y][z]] for x in range(n) for y in range(n) for z in range(n))

    def med_l(L: Table, R: Table) -> bool:
        n = len(L)
        return all(L[L[w][x]][L[y][z]] == L[L[w][y]][L[x][z]] for w in range(n) for x in range(n) for y in range(n) for z in range(n))

    def med_r(L: Table, R: Table) -> bool:
        n = len(L)
        return all(R[R[w][x]][R[y][z]] == R[R[w][y]][R[x][z]] for w in range(n) for x in range(n) for y in range(n) for z in range(n))

    def xdist_lr(L: Table, R: Table) -> bool:
        n = len(L)
        return all(L[x][R[y][z]] == R[L[x][y]][L[x][z]] for x in range(n) for y in range(n) for z in range(n))

    def xdist_rl(L: Table, R: Table) -> bool:
        n = len(L)
        return all(R[L[x][y]][z] == L[R[x][z]][R[y][z]] for x in range(n) for y in range(n) for z in range(n))

    def flip_inv_l(L: Table, R: Table) -> bool:
        n = len(L)
        return all(L[R[x][y]][L[x][y]] == y for x in range(n) for y in range(n))

    def flip_inv_r(L: Table, R: Table) -> bool:
        n = len(L)
        return all(R[R[x][y]][L[x][y]] == x for x in range(n) for y in range(n))

    def max_ent_rect(L: Table, R: Table) -> bool:
        n = len(L)
        return entangling_rect_count(L, R) == n * n

    def weak_rect_rigid(L: Table, R: Table) -> bool:
        n = len(L)
        for a1 in range(n):
            for a2 in range(a1 + 1, n):
                for b1 in range(n):
                    if L[a1][b1] != L[a2][b1]:
                        continue
                    for b2 in range(b1 + 1, n):
                        if (
                            L[a1][b2] == L[a2][b2]
                            and R[a1][b1] == R[a1][b2]
                            and R[a2][b1] == R[a2][b2]
                        ):
                            return False
        return True

    # === Family 0: Core Braid-Order & Symmetry (L000..L011) ===
    add("TrivialSYBA", "F0_BraidOrder", r"\forall x,y,\; x = y",
        "∀ x y : α, x = y", trivial)
    add("IdMap", "F0_BraidOrder", r"\forall x,y,\; x \triangleright y = x \land x \triangleleft y = y",
        "∀ x y : α, A.actL x y = x ∧ A.actR x y = y", id_map)
    add("SwapMap", "F0_BraidOrder", r"\forall x,y,\; x \triangleright y = y \land x \triangleleft y = x",
        "∀ x y : α, A.actL x y = y ∧ A.actR x y = x", swap_map)
    add("Involutive", "F0_BraidOrder", r"\forall x,y,\; r^2(x,y) = (x,y)",
        "∀ x y : α, A.rPow 2 (x, y) = (x, y)", invol)
    add("CubicBraid", "F0_BraidOrder", r"\forall x,y,\; r^3(x,y) = (x,y)",
        "∀ x y : α, A.rPow 3 (x, y) = (x, y)", cubic)
    add("QuarticBraid", "F0_BraidOrder", r"\forall x,y,\; r^4(x,y) = (x,y)",
        "∀ x y : α, A.rPow 4 (x, y) = (x, y)", quartic)
    add("SexticBraid", "F0_BraidOrder", r"\forall x,y,\; r^6(x,y) = (x,y)",
        "∀ x y : α, A.rPow 6 (x, y) = (x, y)", sextic)
    add("IdempotentR", "F0_BraidOrder", r"\forall x,y,\; r^2(x,y) = r(x,y)",
        "∀ x y : α, A.rPow 2 (x, y) = A.rMap (x, y)", idem_r)
    add("DualSymmetric", "F0_BraidOrder", r"\forall x,y,\; x \triangleright y = y \triangleleft x",
        "∀ x y : α, A.actL x y = A.actR y x", dual_sym)
    add("CommutativeL", "F0_BraidOrder", r"\forall x,y,\; x \triangleright y = y \triangleright x",
        "∀ x y : α, A.actL x y = A.actL y x", comm_l)
    add("CommutativeR", "F0_BraidOrder", r"\forall x,y,\; x \triangleleft y = y \triangleleft x",
        "∀ x y : α, A.actR x y = A.actR y x", comm_r)
    add("BothCommutative", "F0_BraidOrder", r"\mathrm{CommutativeL} \land \mathrm{CommutativeR}",
        "(∀ x y : α, A.actL x y = A.actL y x) ∧ (∀ x y : α, A.actR x y = A.actR y x)",
        lambda L, R: comm_l(L, R) and comm_r(L, R))

    # === Family 1: Cancellation, Dual-Unitarity & 2-Unitarity (L012..L023) ===
    add("LeftCancelL", "F1_Unitarity", r"\forall x,y,z,\; x\triangleright y = x\triangleright z \Rightarrow y=z",
        "∀ x y z : α, A.actL x y = A.actL x z → y = z", lc_l)
    add("RightCancelL", "F1_Unitarity", r"\forall x,y,z,\; x\triangleright z = y\triangleright z \Rightarrow x=y",
        "∀ x y z : α, A.actL x z = A.actL y z → x = y", rc_l)
    add("LeftCancelR", "F1_Unitarity", r"\forall x,y,z,\; x\triangleleft y = x\triangleleft z \Rightarrow y=z",
        "∀ x y z : α, A.actR x y = A.actR x z → y = z", lc_r)
    add("RightCancelR", "F1_Unitarity", r"\forall x,y,z,\; x\triangleleft z = y\triangleleft z \Rightarrow x=y",
        "∀ x y z : α, A.actR x z = A.actR y z → x = y", rc_r)
    add("NonDegenerate", "F1_Unitarity", r"\mathrm{LeftCancelL} \land \mathrm{RightCancelR}",
        "(∀ x y z : α, A.actL x y = A.actL x z → y = z) ∧ (∀ x y z : α, A.actR x z = A.actR y z → x = y)",
        nondeg)
    add("LeftLatin", "F1_Unitarity", r"\mathrm{LeftCancelL} \land \mathrm{RightCancelL}",
        "(∀ x y z : α, A.actL x y = A.actL x z → y = z) ∧ (∀ x y z : α, A.actL x z = A.actL y z → x = y)",
        l_latin)
    add("RightLatin", "F1_Unitarity", r"\mathrm{LeftCancelR} \land \mathrm{RightCancelR}",
        "(∀ x y z : α, A.actR x y = A.actR x z → y = z) ∧ (∀ x y z : α, A.actR x z = A.actR y z → x = y)",
        r_latin)
    add("BiLatin", "F1_Unitarity", r"\mathrm{LeftLatin} \land \mathrm{RightLatin}",
        "(∀ x y z : α, A.actL x y = A.actL x z → y = z) ∧ (∀ x y z : α, A.actL x z = A.actL y z → x = y) ∧ (∀ x y z : α, A.actR x y = A.actR x z → y = z) ∧ (∀ x y z : α, A.actR x z = A.actR y z → x = y)",
        bi_latin)
    add("InjectiveR", "F1_Unitarity", r"\forall x_1,y_1,x_2,y_2,\; r(x_1,y_1)=r(x_2,y_2) \Rightarrow x_1=x_2 \land y_1=y_2",
        "∀ x₁ y₁ x₂ y₂ : α, A.actL x₁ y₁ = A.actL x₂ y₂ → A.actR x₁ y₁ = A.actR x₂ y₂ → x₁ = x₂ ∧ y₁ = y₂",
        inj_r)
    add("DualUnitary", "F1_Unitarity", r"\mathrm{InjectiveR} \land \mathrm{NonDegenerate}",
        "(∀ x₁ y₁ x₂ y₂ : α, A.actL x₁ y₁ = A.actL x₂ y₂ → A.actR x₁ y₁ = A.actR x₂ y₂ → x₁ = x₂ ∧ y₁ = y₂) ∧ (∀ x y z : α, A.actL x y = A.actL x z → y = z) ∧ (∀ x y z : α, A.actR x z = A.actR y z → x = y)",
        dual_unitary)
    add("TwoUnitary", "F1_Unitarity", r"\mathrm{InjectiveR} \land \mathrm{BiLatin}",
        "(∀ x₁ y₁ x₂ y₂ : α, A.actL x₁ y₁ = A.actL x₂ y₂ → A.actR x₁ y₁ = A.actR x₂ y₂ → x₁ = x₂ ∧ y₁ = y₂) ∧ (∀ x y z : α, A.actL x y = A.actL x z → y = z) ∧ (∀ x y z : α, A.actL x z = A.actL y z → x = y) ∧ (∀ x y z : α, A.actR x y = A.actR x z → y = z) ∧ (∀ x y z : α, A.actR x z = A.actR y z → x = y)",
        two_unitary)
    add("InvolTwoUnitary", "F1_Unitarity", r"\mathrm{Involutive} \land \mathrm{TwoUnitary}",
        "(∀ x y : α, A.rPow 2 (x, y) = (x, y)) ∧ (∀ x₁ y₁ x₂ y₂ : α, A.actL x₁ y₁ = A.actL x₂ y₂ → A.actR x₁ y₁ = A.actR x₂ y₂ → x₁ = x₂ ∧ y₁ = y₂) ∧ (∀ x y z : α, A.actL x y = A.actL x z → y = z) ∧ (∀ x y z : α, A.actL x z = A.actL y z → x = y) ∧ (∀ x y z : α, A.actR x y = A.actR x z → y = z) ∧ (∀ x y z : α, A.actR x z = A.actR y z → x = y)",
        lambda L, R: invol(L, R) and two_unitary(L, R))

    # === Family 2: Diagonal, Idempotency & Reidemeister-I (L024..L035) ===
    add("LeftIdem", "F2_Diagonal", r"\forall x,\; x\triangleright x = x",
        "∀ x : α, A.actL x x = x", l_idem)
    add("RightIdem", "F2_Diagonal", r"\forall x,\; x\triangleleft x = x",
        "∀ x : α, A.actR x x = x", r_idem)
    add("SquareFree", "F2_Diagonal", r"\mathrm{LeftIdem} \land \mathrm{RightIdem}",
        "(∀ x : α, A.actL x x = x) ∧ (∀ x : α, A.actR x x = x)", sqfree)
    add("DiagEqual", "F2_Diagonal", r"\forall x,\; x\triangleright x = x\triangleleft x",
        "∀ x : α, A.actL x x = A.actR x x", lambda L, R: all(L[x][x] == R[x][x] for x in range(len(L))))
    add("DiagLInvol", "F2_Diagonal", r"\forall x,\; (x\triangleright x)\triangleright(x\triangleright x) = x",
        "∀ x : α, A.actL (A.actL x x) (A.actL x x) = x",
        lambda L, R: all(L[L[x][x]][L[x][x]] == x for x in range(len(L))))
    add("DiagRInvol", "F2_Diagonal", r"\forall x,\; (x\triangleleft x)\triangleleft(x\triangleleft x) = x",
        "∀ x : α, A.actR (A.actR x x) (A.actR x x) = x",
        lambda L, R: all(R[R[x][x]][R[x][x]] == x for x in range(len(L))))
    add("DiagLIdem", "F2_Diagonal", r"\forall x,\; (x\triangleright x)\triangleright(x\triangleright x) = x\triangleright x",
        "∀ x : α, A.actL (A.actL x x) (A.actL x x) = A.actL x x",
        lambda L, R: all(L[L[x][x]][L[x][x]] == L[x][x] for x in range(len(L))))
    add("DiagRIdem", "F2_Diagonal", r"\forall x,\; (x\triangleleft x)\triangleleft(x\triangleleft x) = x\triangleleft x",
        "∀ x : α, A.actR (A.actR x x) (A.actR x x) = A.actR x x",
        lambda L, R: all(R[R[x][x]][R[x][x]] == R[x][x] for x in range(len(L))))
    add("DiagLInj", "F2_Diagonal", r"\forall x,y,\; x\triangleright x = y\triangleright y \Rightarrow x=y",
        "∀ x y : α, A.actL x x = A.actL y y → x = y",
        lambda L, R: len({L[x][x] for x in range(len(L))}) == len(L))
    add("DiagRInj", "F2_Diagonal", r"\forall x,y,\; x\triangleleft x = y\triangleleft y \Rightarrow x=y",
        "∀ x y : α, A.actR x x = A.actR y y → x = y",
        lambda L, R: len({R[x][x] for x in range(len(L))}) == len(L))
    add("DiagLConst", "F2_Diagonal", r"\forall x,y,\; x\triangleright x = y\triangleright y",
        "∀ x y : α, A.actL x x = A.actL y y",
        lambda L, R: len({L[x][x] for x in range(len(L))}) <= 1)
    add("DiagRConst", "F2_Diagonal", r"\forall x,y,\; x\triangleleft x = y\triangleleft y",
        "∀ x y : α, A.actR x x = A.actR y y",
        lambda L, R: len({R[x][x] for x in range(len(L))}) <= 1)

    # === Family 3: Self-Distributivity, Racks, Quandles, Keis & Laver LD (L036..L047) ===
    add("LeftSelfDist", "F3_SelfDist", r"\forall x,y,z,\; x\triangleright(y\triangleright z) = (x\triangleright y)\triangleright(x\triangleright z)",
        "∀ x y z : α, A.actL x (A.actL y z) = A.actL (A.actL x y) (A.actL x z)", lsd)
    add("RightSelfDistL", "F3_SelfDist", r"\forall x,y,z,\; (x\triangleright y)\triangleright z = (x\triangleright z)\triangleright(y\triangleright z)",
        "∀ x y z : α, A.actL (A.actL x y) z = A.actL (A.actL x z) (A.actL y z)", rsd_l)
    add("LeftSelfDistR", "F3_SelfDist", r"\forall x,y,z,\; x\triangleleft(y\triangleleft z) = (x\triangleleft y)\triangleleft(x\triangleleft z)",
        "∀ x y z : α, A.actR x (A.actR y z) = A.actR (A.actR x y) (A.actR x z)", lsd_r)
    add("RightSelfDistR", "F3_SelfDist", r"\forall x,y,z,\; (x\triangleleft y)\triangleleft z = (x\triangleleft z)\triangleleft(y\triangleleft z)",
        "∀ x y z : α, A.actR (A.actR x y) z = A.actR (A.actR x z) (A.actR y z)", rsd_r)
    add("RightProjR", "F3_SelfDist", r"\forall x,y,\; x\triangleleft y = x",
        "∀ x y : α, A.actR x y = x", r_proj_r)
    add("LeftProjL", "F3_SelfDist", r"\forall x,y,\; x\triangleright y = y",
        "∀ x y : α, A.actL x y = y", l_proj_l)
    add("RackLaw", "F3_SelfDist", r"\mathrm{RightProjR} \land \mathrm{LeftCancelL}",
        "(∀ x y : α, A.actR x y = x) ∧ (∀ x y z : α, A.actL x y = A.actL x z → y = z)",
        lambda L, R: r_proj_r(L, R) and lc_l(L, R))
    add("QuandleLaw", "F3_SelfDist", r"\mathrm{RackLaw} \land \mathrm{LeftIdem}",
        "(∀ x y : α, A.actR x y = x) ∧ (∀ x y z : α, A.actL x y = A.actL x z → y = z) ∧ (∀ x : α, A.actL x x = x)",
        lambda L, R: r_proj_r(L, R) and lc_l(L, R) and l_idem(L, R))
    add("KeiLaw", "F3_SelfDist", r"\mathrm{RightProjR} \land \mathrm{LeftIdem} \land \mathrm{LeftActionInv}",
        "(∀ x y : α, A.actR x y = x) ∧ (∀ x : α, A.actL x x = x) ∧ (∀ x y : α, A.actL x (A.actL x y) = y)",
        lambda L, R: r_proj_r(L, R) and l_idem(L, R) and lact_inv(L, R))
    add("LatinQuandle", "F3_SelfDist", r"\mathrm{QuandleLaw} \land \mathrm{RightCancelL}",
        "(∀ x y : α, A.actR x y = x) ∧ (∀ x y z : α, A.actL x y = A.actL x z → y = z) ∧ (∀ x : α, A.actL x x = x) ∧ (∀ x y z : α, A.actL x z = A.actL y z → x = y)",
        lambda L, R: r_proj_r(L, R) and lc_l(L, R) and l_idem(L, R) and rc_l(L, R))
    add("RightRackLaw", "F3_SelfDist", r"\mathrm{LeftProjL} \land \mathrm{RightCancelR}",
        "(∀ x y : α, A.actL x y = y) ∧ (∀ x y z : α, A.actR x z = A.actR y z → x = y)",
        lambda L, R: l_proj_l(L, R) and rc_r(L, R))
    add("RightQuandleLaw", "F3_SelfDist", r"\mathrm{RightRackLaw} \land \mathrm{RightIdem}",
        "(∀ x y : α, A.actL x y = y) ∧ (∀ x y z : α, A.actR x z = A.actR y z → x = y) ∧ (∀ x : α, A.actR x x = x)",
        lambda L, R: l_proj_l(L, R) and rc_r(L, R) and r_idem(L, R))

    # === Family 4: Multipermutation, Lyubashenko & Action Orders (L048..L059) ===
    add("LeftLyubashenko", "F4_Lyubashenko", r"\forall x,y,z,\; x\triangleright z = y\triangleright z",
        "∀ x y z : α, A.actL x z = A.actL y z", l_lyub)
    add("RightLyubashenko", "F4_Lyubashenko", r"\forall x,y,z,\; x\triangleleft y = x\triangleleft z",
        "∀ x y z : α, A.actR x y = A.actR x z", r_lyub)
    add("Lyubashenko", "F4_Lyubashenko", r"\mathrm{LeftLyubashenko} \land \mathrm{RightLyubashenko}",
        "(∀ x y z : α, A.actL x z = A.actL y z) ∧ (∀ x y z : α, A.actR x y = A.actR x z)", lyub)
    add("InvolLyubashenko", "F4_Lyubashenko", r"\mathrm{Lyubashenko} \land \mathrm{Involutive}",
        "(∀ x y z : α, A.actL x z = A.actL y z) ∧ (∀ x y z : α, A.actR x y = A.actR x z) ∧ (∀ x y : α, A.rPow 2 (x, y) = (x, y))",
        lambda L, R: lyub(L, R) and invol(L, R))
    add("LeftCommutingAct", "F4_Lyubashenko", r"\forall x,y,z,\; x\triangleright(y\triangleright z) = y\triangleright(x\triangleright z)",
        "∀ x y z : α, A.actL x (A.actL y z) = A.actL y (A.actL x z)", l_comm_act)
    add("RightCommutingAct", "F4_Lyubashenko", r"\forall x,y,z,\; (z\triangleleft y)\triangleleft x = (z\triangleleft x)\triangleleft y",
        "∀ x y z : α, A.actR (A.actR z y) x = A.actR (A.actR z x) y", r_comm_act)
    add("BiCommutingAct", "F4_Lyubashenko", r"\mathrm{LeftCommutingAct} \land \mathrm{RightCommutingAct}",
        "(∀ x y z : α, A.actL x (A.actL y z) = A.actL y (A.actL x z)) ∧ (∀ x y z : α, A.actR (A.actR z y) x = A.actR (A.actR z x) y)",
        lambda L, R: l_comm_act(L, R) and r_comm_act(L, R))
    add("LeftActionInv", "F4_Lyubashenko", r"\forall x,y,\; x\triangleright(x\triangleright y) = y",
        "∀ x y : α, A.actL x (A.actL x y) = y", lact_inv)
    add("RightActionInv", "F4_Lyubashenko", r"\forall x,y,\; (x\triangleleft y)\triangleleft y = x",
        "∀ x y : α, A.actR (A.actR x y) y = x", ract_inv)
    add("BiActionInv", "F4_Lyubashenko", r"\mathrm{LeftActionInv} \land \mathrm{RightActionInv}",
        "(∀ x y : α, A.actL x (A.actL x y) = y) ∧ (∀ x y : α, A.actR (A.actR x y) y = x)",
        lambda L, R: lact_inv(L, R) and ract_inv(L, R))
    add("LeftActionOrd3", "F4_Lyubashenko", r"\forall x,y,\; x\triangleright(x\triangleright(x\triangleright y)) = y",
        "∀ x y : α, A.actL x (A.actL x (A.actL x y)) = y",
        lambda L, R: all(L[x][L[x][L[x][y]]] == y for x in range(len(L)) for y in range(len(L))))
    add("RightActionOrd3", "F4_Lyubashenko", r"\forall x,y,\; ((x\triangleleft y)\triangleleft y)\triangleleft y = x",
        "∀ x y : α, A.actR (A.actR (A.actR x y) y) y = x",
        lambda L, R: all(R[R[R[x][y]][y]][y] == x for x in range(len(L)) for y in range(len(L))))

    # === Family 5: Gateva-Ivanova, Cycle Sets & Retractability (L060..L071) ===
    add("GI_L1_Left", "F5_Retract", r"\forall x,y,z,\; (x\triangleright y)\triangleright z = y\triangleright z",
        "∀ x y z : α, A.actL (A.actL x y) z = A.actL y z", gi_l1_l)
    add("GI_L1_Right", "F5_Retract", r"\forall x,y,z,\; z\triangleleft(x\triangleleft y) = z\triangleleft x",
        "∀ x y z : α, A.actR z (A.actR x y) = A.actR z x", gi_l1_r)
    add("GI_StrongL1", "F5_Retract", r"\mathrm{GI\_L1\_Left} \land \mathrm{GI\_L1\_Right}",
        "(∀ x y z : α, A.actL (A.actL x y) z = A.actL y z) ∧ (∀ x y z : α, A.actR z (A.actR x y) = A.actR z x)",
        lambda L, R: gi_l1_l(L, R) and gi_l1_r(L, R))
    add("CyclicLeft", "F5_Retract", r"\forall x,y,z,\; (x\triangleright y)\triangleright(x\triangleright z) = (y\triangleright x)\triangleright(y\triangleright z)",
        "∀ x y z : α, A.actL (A.actL x y) (A.actL x z) = A.actL (A.actL y x) (A.actL y z)", cyc_l)
    add("CyclicRight", "F5_Retract", r"\forall x,y,z,\; (z\triangleleft x)\triangleleft(y\triangleleft x) = (z\triangleleft y)\triangleleft(x\triangleleft y)",
        "∀ x y z : α, A.actR (A.actR z x) (A.actR y x) = A.actR (A.actR z y) (A.actR x y)", cyc_r)
    add("BiCyclic", "F5_Retract", r"\mathrm{CyclicLeft} \land \mathrm{CyclicRight}",
        "(∀ x y z : α, A.actL (A.actL x y) (A.actL x z) = A.actL (A.actL y x) (A.actL y z)) ∧ (∀ x y z : α, A.actR (A.actR z x) (A.actR y x) = A.actR (A.actR z y) (A.actR x y))",
        lambda L, R: cyc_l(L, R) and cyc_r(L, R))
    add("LeftFaithful", "F5_Retract", r"\forall x,y,\; (\forall z,\; x\triangleright z = y\triangleright z) \Rightarrow x=y",
        "∀ x y : α, (∀ z : α, A.actL x z = A.actL y z) → x = y", l_faith)
    add("RightFaithful", "F5_Retract", r"\forall x,y,\; (\forall z,\; z\triangleleft x = z\triangleleft y) \Rightarrow x=y",
        "∀ x y : α, (∀ z : α, A.actR z x = A.actR z y) → x = y", r_faith)
    add("Irretractable", "F5_Retract", r"\forall x,y,\; (\forall z, x\triangleright z=y\triangleright z) \land (\forall z, z\triangleleft x=z\triangleleft y) \Rightarrow x=y",
        "∀ x y : α, (∀ z : α, A.actL x z = A.actL y z) → (∀ z : α, A.actR z x = A.actR z y) → x = y", irret)
    add("LeftOrbitInv", "F5_Retract", r"\forall x,y,z,\; (x\triangleright y)\triangleright z = x\triangleright z",
        "∀ x y z : α, A.actL (A.actL x y) z = A.actL x z",
        lambda L, R: all(L[L[x][y]][z] == L[x][z] for x in range(len(L)) for y in range(len(L)) for z in range(len(L))))
    add("RightOrbitInv", "F5_Retract", r"\forall x,y,z,\; z\triangleleft(x\triangleleft y) = z\triangleleft y",
        "∀ x y z : α, A.actR z (A.actR x y) = A.actR z y",
        lambda L, R: all(R[z][R[x][y]] == R[z][y] for x in range(len(L)) for y in range(len(L)) for z in range(len(L))))
    add("CrossActInvL", "F5_Retract", r"\forall x,y,z,\; (x\triangleleft y)\triangleright z = x\triangleright z",
        "∀ x y z : α, A.actL (A.actR x y) z = A.actL x z",
        lambda L, R: all(L[R[x][y]][z] == L[x][z] for x in range(len(L)) for y in range(len(L)) for z in range(len(L))))

    # === Family 6: Associativity, Mediality & Flexibility (L072..L083) ===
    add("AssocL", "F6_Medial", r"\forall x,y,z,\; (x\triangleright y)\triangleright z = x\triangleright(y\triangleright z)",
        "∀ x y z : α, A.actL (A.actL x y) z = A.actL x (A.actL y z)", assoc_l)
    add("AssocR", "F6_Medial", r"\forall x,y,z,\; (x\triangleleft y)\triangleleft z = x\triangleleft(y\triangleleft z)",
        "∀ x y z : α, A.actR (A.actR x y) z = A.actR x (A.actR y z)", assoc_r)
    add("BothAssoc", "F6_Medial", r"\mathrm{AssocL} \land \mathrm{AssocR}",
        "(∀ x y z : α, A.actL (A.actL x y) z = A.actL x (A.actL y z)) ∧ (∀ x y z : α, A.actR (A.actR x y) z = A.actR x (A.actR y z))",
        lambda L, R: assoc_l(L, R) and assoc_r(L, R))
    add("MedialL", "F6_Medial", r"\forall w,x,y,z,\; (w\triangleright x)\triangleright(y\triangleright z) = (w\triangleright y)\triangleright(x\triangleright z)",
        "∀ w x y z : α, A.actL (A.actL w x) (A.actL y z) = A.actL (A.actL w y) (A.actL x z)", med_l)
    add("MedialR", "F6_Medial", r"\forall w,x,y,z,\; (w\triangleleft x)\triangleleft(y\triangleleft z) = (w\triangleleft y)\triangleleft(x\triangleleft z)",
        "∀ w x y z : α, A.actR (A.actR w x) (A.actR y z) = A.actR (A.actR w y) (A.actR x z)", med_r)
    add("BothMedial", "F6_Medial", r"\mathrm{MedialL} \land \mathrm{MedialR}",
        "(∀ w x y z : α, A.actL (A.actL w x) (A.actL y z) = A.actL (A.actL w y) (A.actL x z)) ∧ (∀ w x y z : α, A.actR (A.actR w x) (A.actR y z) = A.actR (A.actR w y) (A.actR x z))",
        lambda L, R: med_l(L, R) and med_r(L, R))
    add("CrossMedial", "F6_Medial", r"\forall w,x,y,z,\; (w\triangleright x)\triangleleft(y\triangleright z) = (w\triangleleft y)\triangleright(x\triangleleft z)",
        "∀ w x y z : α, A.actR (A.actL w x) (A.actL y z) = A.actL (A.actR w y) (A.actR x z)",
        lambda L, R: all(R[L[w][x]][L[y][z]] == L[R[w][y]][R[x][z]] for w in range(len(L)) for x in range(len(L)) for y in range(len(L)) for z in range(len(L))))
    add("LeftAltL", "F6_Medial", r"\forall x,y,\; x\triangleright(x\triangleright y) = (x\triangleright x)\triangleright y",
        "∀ x y : α, A.actL x (A.actL x y) = A.actL (A.actL x x) y",
        lambda L, R: all(L[x][L[x][y]] == L[L[x][x]][y] for x in range(len(L)) for y in range(len(L))))
    add("RightAltL", "F6_Medial", r"\forall x,y,\; (x\triangleright y)\triangleright y = x\triangleright(y\triangleright y)",
        "∀ x y : α, A.actL (A.actL x y) y = A.actL x (A.actL y y)",
        lambda L, R: all(L[L[x][y]][y] == L[x][L[y][y]] for x in range(len(L)) for y in range(len(L))))
    add("FlexibleL", "F6_Medial", r"\forall x,y,\; x\triangleright(y\triangleright x) = (x\triangleright y)\triangleright x",
        "∀ x y : α, A.actL x (A.actL y x) = A.actL (A.actL x y) x",
        lambda L, R: all(L[x][L[y][x]] == L[L[x][y]][x] for x in range(len(L)) for y in range(len(L))))
    add("FlexibleR", "F6_Medial", r"\forall x,y,\; x\triangleleft(y\triangleleft x) = (x\triangleleft y)\triangleleft x",
        "∀ x y : α, A.actR x (A.actR y x) = A.actR (A.actR x y) x",
        lambda L, R: all(R[x][R[y][x]] == R[R[x][y]][x] for x in range(len(L)) for y in range(len(L))))
    add("SelfDualOps", "F6_Medial", r"\forall x,y,\; x\triangleright y = x\triangleleft y",
        "∀ x y : α, A.actL x y = A.actR x y",
        lambda L, R: all(L[x][y] == R[x][y] for x in range(len(L)) for y in range(len(L))))

    # === Family 7: Cross-Interaction, Absorption & Flipped Braid (L084..L095) ===
    add("LeftAbsorbLR", "F7_Cross", r"\forall x,y,\; x\triangleright(x\triangleleft y) = x",
        "∀ x y : α, A.actL x (A.actR x y) = x",
        lambda L, R: all(L[x][R[x][y]] == x for x in range(len(L)) for y in range(len(L))))
    add("RightAbsorbRL", "F7_Cross", r"\forall x,y,\; (x\triangleright y)\triangleleft y = y",
        "∀ x y : α, A.actR (A.actL x y) y = y",
        lambda L, R: all(R[L[x][y]][y] == y for x in range(len(L)) for y in range(len(L))))
    add("SwapAbsorbLR", "F7_Cross", r"\forall x,y,\; (x\triangleright y)\triangleleft x = y",
        "∀ x y : α, A.actR (A.actL x y) x = y",
        lambda L, R: all(R[L[x][y]][x] == y for x in range(len(L)) for y in range(len(L))))
    add("SwapAbsorbRL", "F7_Cross", r"\forall x,y,\; y\triangleright(x\triangleleft y) = x",
        "∀ x y : α, A.actL y (A.actR x y) = x",
        lambda L, R: all(L[y][R[x][y]] == x for x in range(len(L)) for y in range(len(L))))
    add("CrossDistLR", "F7_Cross", r"\forall x,y,z,\; x\triangleright(y\triangleleft z) = (x\triangleright y)\triangleleft(x\triangleright z)",
        "∀ x y z : α, A.actL x (A.actR y z) = A.actR (A.actL x y) (A.actL x z)", xdist_lr)
    add("CrossDistRL", "F7_Cross", r"\forall x,y,z,\; (x\triangleright y)\triangleleft z = (x\triangleleft z)\triangleright(y\triangleleft z)",
        "∀ x y z : α, A.actR (A.actL x y) z = A.actL (A.actR x z) (A.actR y z)", xdist_rl)
    add("BiHomomorphic", "F7_Cross", r"\mathrm{CrossDistLR} \land \mathrm{CrossDistRL}",
        "(∀ x y z : α, A.actL x (A.actR y z) = A.actR (A.actL x y) (A.actL x z)) ∧ (∀ x y z : α, A.actR (A.actL x y) z = A.actL (A.actR x z) (A.actR y z))",
        lambda L, R: xdist_lr(L, R) and xdist_rl(L, R))
    add("CrossAssoc", "F7_Cross", r"\forall x,y,z,\; (x\triangleright y)\triangleleft z = x\triangleright(y\triangleleft z)",
        "∀ x y z : α, A.actR (A.actL x y) z = A.actL x (A.actR y z)",
        lambda L, R: all(R[L[x][y]][z] == L[x][R[y][z]] for x in range(len(L)) for y in range(len(L)) for z in range(len(L))))
    add("CrossCommute", "F7_Cross", r"\forall x,y,z,\; (x\triangleright y)\triangleleft z = (x\triangleleft z)\triangleright y",
        "∀ x y z : α, A.actR (A.actL x y) z = A.actL (A.actR x z) y",
        lambda L, R: all(R[L[x][y]][z] == L[R[x][z]][y] for x in range(len(L)) for y in range(len(L)) for z in range(len(L))))
    add("FlipInvL", "F7_Cross", r"\forall x,y,\; (x\triangleleft y)\triangleright(x\triangleright y) = y",
        "∀ x y : α, A.actL (A.actR x y) (A.actL x y) = y", flip_inv_l)
    add("FlipInvR", "F7_Cross", r"\forall x,y,\; (x\triangleleft y)\triangleleft(x\triangleright y) = x",
        "∀ x y : α, A.actR (A.actR x y) (A.actL x y) = x", flip_inv_r)
    add("FlippedInvol", "F7_Cross", r"\mathrm{FlipInvL} \land \mathrm{FlipInvR}",
        "(∀ x y : α, A.actL (A.actR x y) (A.actL x y) = y) ∧ (∀ x y : α, A.actR (A.actR x y) (A.actL x y) = x)",
        lambda L, R: flip_inv_l(L, R) and flip_inv_r(L, R))

    # === Family 8: Constant, Projection & Diagonal-Action Laws (L096..L107) ===
    add("ConstL", "F8_ProjDiag", r"\forall x,y,z,w,\; x\triangleright y = z\triangleright w",
        "∀ x y z w : α, A.actL x y = A.actL z w",
        lambda L, R: len({L[x][y] for x in range(len(L)) for y in range(len(L))}) <= 1)
    add("ConstR", "F8_ProjDiag", r"\forall x,y,z,w,\; x\triangleleft y = z\triangleleft w",
        "∀ x y z w : α, A.actR x y = A.actR z w",
        lambda L, R: len({R[x][y] for x in range(len(L)) for y in range(len(L))}) <= 1)
    add("LeftProj_L", "F8_ProjDiag", r"\forall x,y,\; x\triangleright y = x",
        "∀ x y : α, A.actL x y = x",
        lambda L, R: all(L[x][y] == x for x in range(len(L)) for y in range(len(L))))
    add("RightProj_R", "F8_ProjDiag", r"\forall x,y,\; x\triangleleft y = y",
        "∀ x y : α, A.actR x y = y",
        lambda L, R: all(R[x][y] == y for x in range(len(L)) for y in range(len(L))))
    add("LeftIdemAct", "F8_ProjDiag", r"\forall x,y,\; x\triangleright(x\triangleright y) = x\triangleright y",
        "∀ x y : α, A.actL x (A.actL x y) = A.actL x y",
        lambda L, R: all(L[x][L[x][y]] == L[x][y] for x in range(len(L)) for y in range(len(L))))
    add("RightIdemAct", "F8_ProjDiag", r"\forall x,y,\; (x\triangleleft y)\triangleleft y = x\triangleleft y",
        "∀ x y : α, A.actR (A.actR x y) y = A.actR x y",
        lambda L, R: all(R[R[x][y]][y] == R[x][y] for x in range(len(L)) for y in range(len(L))))
    add("LeftDiagActId", "F8_ProjDiag", r"\forall x,y,\; (x\triangleright x)\triangleright y = y",
        "∀ x y : α, A.actL (A.actL x x) y = y",
        lambda L, R: all(L[L[x][x]][y] == y for x in range(len(L)) for y in range(len(L))))
    add("RightDiagActId", "F8_ProjDiag", r"\forall x,y,\; x\triangleleft(y\triangleleft y) = x",
        "∀ x y : α, A.actR x (A.actR y y) = x",
        lambda L, R: all(R[x][R[y][y]] == x for x in range(len(L)) for y in range(len(L))))
    add("LeftDiagFixed", "F8_ProjDiag", r"\forall x,y,\; x\triangleright(y\triangleright y) = y\triangleright y",
        "∀ x y : α, A.actL x (A.actL y y) = A.actL y y",
        lambda L, R: all(L[x][L[y][y]] == L[y][y] for x in range(len(L)) for y in range(len(L))))
    add("RightDiagFixed", "F8_ProjDiag", r"\forall x,y,\; (x\triangleleft x)\triangleleft y = x\triangleleft x",
        "∀ x y : α, A.actR (A.actR x x) y = A.actR x x",
        lambda L, R: all(R[R[x][x]][y] == R[x][x] for x in range(len(L)) for y in range(len(L))))
    add("DiagCommuteL", "F8_ProjDiag", r"\forall x,y,\; (x\triangleright y)\triangleright(x\triangleright y) = x\triangleright(y\triangleright y)",
        "∀ x y : α, A.actL (A.actL x y) (A.actL x y) = A.actL x (A.actL y y)",
        lambda L, R: all(L[L[x][y]][L[x][y]] == L[x][L[y][y]] for x in range(len(L)) for y in range(len(L))))
    add("DiagCommuteR", "F8_ProjDiag", r"\forall x,y,\; (x\triangleleft y)\triangleleft(x\triangleleft y) = (x\triangleleft x)\triangleleft y",
        "∀ x y : α, A.actR (A.actR x y) (A.actR x y) = A.actR (A.actR x x) y",
        lambda L, R: all(R[R[x][y]][R[x][y]] == R[R[x][x]][y] for x in range(len(L)) for y in range(len(L))))

    # === Family 9: Entangling Power, Rectangle Obstruction & Braid-Order Frontier (L108..L119) ===
    add("MaxEntangleRect", "F9_Entangle", r"\forall a_1,a_2,b_1,b_2,\; \mathrm{Rect}(a_1,a_2,b_1,b_2) \Rightarrow a_1=a_2 \land b_1=b_2",
        "∀ a₁ a₂ b₁ b₂ : α, A.actL a₁ b₁ = A.actL a₂ b₁ → A.actL a₁ b₂ = A.actL a₂ b₂ → A.actR a₁ b₁ = A.actR a₁ b₂ → A.actR a₂ b₁ = A.actR a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂",
        max_ent_rect)
    add("WeakRectRigid", "F9_Entangle", r"\forall a_1,a_2,b_1,b_2,\; \mathrm{Rect}(a_1,a_2,b_1,b_2) \Rightarrow a_1=a_2 \lor b_1=b_2",
        "∀ a₁ a₂ b₁ b₂ : α, A.actL a₁ b₁ = A.actL a₂ b₁ → A.actL a₁ b₂ = A.actL a₂ b₂ → A.actR a₁ b₁ = A.actR a₁ b₂ → A.actR a₂ b₁ = A.actR a₂ b₂ → a₁ = a₂ ∨ b₁ = b₂",
        weak_rect_rigid)
    add("BraidSqLeft", "F9_Entangle", r"\forall x,y,\; (x\triangleright y)\triangleright(x\triangleleft y) = x",
        "∀ x y : α, (A.rPow 2 (x, y)).1 = x",
        lambda L, R: all(r_pow(L, R, x, y, 2)[0] == x for x in range(len(L)) for y in range(len(L))))
    add("BraidSqRight", "F9_Entangle", r"\forall x,y,\; (x\triangleright y)\triangleleft(x\triangleleft y) = y",
        "∀ x y : α, (A.rPow 2 (x, y)).2 = y",
        lambda L, R: all(r_pow(L, R, x, y, 2)[1] == y for x in range(len(L)) for y in range(len(L))))
    add("CubicLeft", "F9_Entangle", r"\forall x,y,\; \mathrm{fst}(r^3(x,y)) = x",
        "∀ x y : α, (A.rPow 3 (x, y)).1 = x",
        lambda L, R: all(r_pow(L, R, x, y, 3)[0] == x for x in range(len(L)) for y in range(len(L))))
    add("CubicRight", "F9_Entangle", r"\forall x,y,\; \mathrm{snd}(r^3(x,y)) = y",
        "∀ x y : α, (A.rPow 3 (x, y)).2 = y",
        lambda L, R: all(r_pow(L, R, x, y, 3)[1] == y for x in range(len(L)) for y in range(len(L))))
    add("InvolNonDegen", "F9_Entangle", r"\mathrm{Involutive} \land \mathrm{NonDegenerate}",
        "(∀ x y : α, A.rPow 2 (x, y) = (x, y)) ∧ (∀ x y z : α, A.actL x y = A.actL x z → y = z) ∧ (∀ x y z : α, A.actR x z = A.actR y z → x = y)",
        lambda L, R: invol(L, R) and nondeg(L, R))
    add("InvolSqFreeND", "F9_Entangle", r"\mathrm{Involutive} \land \mathrm{SquareFree} \land \mathrm{NonDegenerate}",
        "(∀ x y : α, A.rPow 2 (x, y) = (x, y)) ∧ (∀ x : α, A.actL x x = x) ∧ (∀ x : α, A.actR x x = x) ∧ (∀ x y z : α, A.actL x y = A.actL x z → y = z) ∧ (∀ x y z : α, A.actR x z = A.actR y z → x = y)",
        lambda L, R: invol(L, R) and sqfree(L, R) and nondeg(L, R))
    add("InvolSqFreeIrret", "F9_Entangle", r"\mathrm{InvolSqFreeND} \land \mathrm{Irretractable}",
        "(∀ x y : α, A.rPow 2 (x, y) = (x, y)) ∧ (∀ x : α, A.actL x x = x) ∧ (∀ x : α, A.actR x x = x) ∧ (∀ x y z : α, A.actL x y = A.actL x z → y = z) ∧ (∀ x y z : α, A.actR x z = A.actR y z → x = y) ∧ (∀ x y : α, (∀ z : α, A.actL x z = A.actL y z) → (∀ z : α, A.actR z x = A.actR z y) → x = y)",
        lambda L, R: invol(L, R) and sqfree(L, R) and nondeg(L, R) and irret(L, R))
    add("QuarticDualUnitary", "F9_Entangle", r"\mathrm{DualUnitary} \land \mathrm{QuarticBraid}",
        "(∀ x₁ y₁ x₂ y₂ : α, A.actL x₁ y₁ = A.actL x₂ y₂ → A.actR x₁ y₁ = A.actR x₂ y₂ → x₁ = x₂ ∧ y₁ = y₂) ∧ (∀ x y z : α, A.actL x y = A.actL x z → y = z) ∧ (∀ x y z : α, A.actR x z = A.actR y z → x = y) ∧ (∀ x y : α, A.rPow 4 (x, y) = (x, y))",
        lambda L, R: dual_unitary(L, R) and quartic(L, R))
    add("SexticTwoUnitary", "F9_Entangle", r"\mathrm{TwoUnitary} \land \mathrm{SexticBraid}",
        "(∀ x₁ y₁ x₂ y₂ : α, A.actL x₁ y₁ = A.actL x₂ y₂ → A.actR x₁ y₁ = A.actR x₂ y₂ → x₁ = x₂ ∧ y₁ = y₂) ∧ (∀ x y z : α, A.actL x y = A.actL x z → y = z) ∧ (∀ x y z : α, A.actL x z = A.actL y z → x = y) ∧ (∀ x y z : α, A.actR x y = A.actR x z → y = z) ∧ (∀ x y z : α, A.actR x z = A.actR y z → x = y) ∧ (∀ x y : α, A.rPow 6 (x, y) = (x, y))",
        lambda L, R: two_unitary(L, R) and sextic(L, R))
    add("QuarticTwoUnitary", "F9_Entangle", r"\mathrm{TwoUnitary} \land \mathrm{QuarticBraid}",
        "(∀ x₁ y₁ x₂ y₂ : α, A.actL x₁ y₁ = A.actL x₂ y₂ → A.actR x₁ y₁ = A.actR x₂ y₂ → x₁ = x₂ ∧ y₁ = y₂) ∧ (∀ x y z : α, A.actL x y = A.actL x z → y = z) ∧ (∀ x y z : α, A.actL x z = A.actL y z → x = y) ∧ (∀ x y z : α, A.actR x y = A.actR x z → y = z) ∧ (∀ x y z : α, A.actR x z = A.actR y z → x = y) ∧ (∀ x y : α, A.rPow 4 (x, y) = (x, y))",
        lambda L, R: two_unitary(L, R) and quartic(L, R))

    # === Family 10: Cross-Subfield Collapse & Frontier Intersections (L120..L131) ===
    add("LeftIdemLeftLatin", "F10_Collapse", r"\mathrm{LeftIdem} \land \mathrm{LeftLatin}",
        "(∀ x : α, A.actL x x = x) ∧ (∀ x y z : α, A.actL x y = A.actL x z → y = z) ∧ (∀ x y z : α, A.actL x z = A.actL y z → x = y)",
        lambda L, R: l_idem(L, R) and l_latin(L, R))
    add("RightIdemRightLatin", "F10_Collapse", r"\mathrm{RightIdem} \land \mathrm{RightLatin}",
        "(∀ x : α, A.actR x x = x) ∧ (∀ x y z : α, A.actR x y = A.actR x z → y = z) ∧ (∀ x y z : α, A.actR x z = A.actR y z → x = y)",
        lambda L, R: r_idem(L, R) and r_latin(L, R))
    add("SqFreeTwoUnitary", "F10_Collapse", r"\mathrm{SquareFree} \land \mathrm{TwoUnitary}",
        "(∀ x : α, A.actL x x = x) ∧ (∀ x : α, A.actR x x = x) ∧ (∀ x₁ y₁ x₂ y₂ : α, A.actL x₁ y₁ = A.actL x₂ y₂ → A.actR x₁ y₁ = A.actR x₂ y₂ → x₁ = x₂ ∧ y₁ = y₂) ∧ (∀ x y z : α, A.actL x y = A.actL x z → y = z) ∧ (∀ x y z : α, A.actL x z = A.actL y z → x = y) ∧ (∀ x y z : α, A.actR x y = A.actR x z → y = z) ∧ (∀ x y z : α, A.actR x z = A.actR y z → x = y)",
        lambda L, R: sqfree(L, R) and two_unitary(L, R))
    add("DualSymInvol", "F10_Collapse", r"\mathrm{DualSymmetric} \land \mathrm{Involutive}",
        "(∀ x y : α, A.actL x y = A.actR y x) ∧ (∀ x y : α, A.rPow 2 (x, y) = (x, y))",
        lambda L, R: dual_sym(L, R) and invol(L, R))
    add("DualSymNonDegen", "F10_Collapse", r"\mathrm{DualSymmetric} \land \mathrm{NonDegenerate}",
        "(∀ x y : α, A.actL x y = A.actR y x) ∧ (∀ x y z : α, A.actL x y = A.actL x z → y = z) ∧ (∀ x y z : α, A.actR x z = A.actR y z → x = y)",
        lambda L, R: dual_sym(L, R) and nondeg(L, R))
    add("DualSymTwoUnitary", "F10_Collapse", r"\mathrm{DualSymmetric} \land \mathrm{TwoUnitary}",
        "(∀ x y : α, A.actL x y = A.actR y x) ∧ (∀ x₁ y₁ x₂ y₂ : α, A.actL x₁ y₁ = A.actL x₂ y₂ → A.actR x₁ y₁ = A.actR x₂ y₂ → x₁ = x₂ ∧ y₁ = y₂) ∧ (∀ x y z : α, A.actL x y = A.actL x z → y = z) ∧ (∀ x y z : α, A.actL x z = A.actL y z → x = y) ∧ (∀ x y z : α, A.actR x y = A.actR x z → y = z) ∧ (∀ x y z : α, A.actR x z = A.actR y z → x = y)",
        lambda L, R: dual_sym(L, R) and two_unitary(L, R))
    add("CommLNonDegen", "F10_Collapse", r"\mathrm{CommutativeL} \land \mathrm{NonDegenerate}",
        "(∀ x y : α, A.actL x y = A.actL y x) ∧ (∀ x y z : α, A.actL x y = A.actL x z → y = z) ∧ (∀ x y z : α, A.actR x z = A.actR y z → x = y)",
        lambda L, R: comm_l(L, R) and nondeg(L, R))
    add("AssocLNonDegen", "F10_Collapse", r"\mathrm{AssocL} \land \mathrm{NonDegenerate}",
        "(∀ x y z : α, A.actL (A.actL x y) z = A.actL x (A.actL y z)) ∧ (∀ x y z : α, A.actL x y = A.actL x z → y = z) ∧ (∀ x y z : α, A.actR x z = A.actR y z → x = y)",
        lambda L, R: assoc_l(L, R) and nondeg(L, R))
    add("MedialNonDegen", "F10_Collapse", r"\mathrm{BothMedial} \land \mathrm{NonDegenerate}",
        "(∀ w x y z : α, A.actL (A.actL w x) (A.actL y z) = A.actL (A.actL w y) (A.actL x z)) ∧ (∀ w x y z : α, A.actR (A.actR w x) (A.actR y z) = A.actR (A.actR w y) (A.actR x z)) ∧ (∀ x y z : α, A.actL x y = A.actL x z → y = z) ∧ (∀ x y z : α, A.actR x z = A.actR y z → x = y)",
        lambda L, R: med_l(L, R) and med_r(L, R) and nondeg(L, R))
    add("CyclicInvolND", "F10_Collapse", r"\mathrm{CyclicLeft} \land \mathrm{InvolNonDegen}",
        "(∀ x y z : α, A.actL (A.actL x y) (A.actL x z) = A.actL (A.actL y x) (A.actL y z)) ∧ (∀ x y : α, A.rPow 2 (x, y) = (x, y)) ∧ (∀ x y z : α, A.actL x y = A.actL x z → y = z) ∧ (∀ x y z : α, A.actR x z = A.actR y z → x = y)",
        lambda L, R: cyc_l(L, R) and invol(L, R) and nondeg(L, R))
    add("BiCyclicInvol2U", "F10_Collapse", r"\mathrm{BiCyclic} \land \mathrm{InvolTwoUnitary}",
        "(∀ x y z : α, A.actL (A.actL x y) (A.actL x z) = A.actL (A.actL y x) (A.actL y z)) ∧ (∀ x y z : α, A.actR (A.actR z x) (A.actR y x) = A.actR (A.actR z y) (A.actR x y)) ∧ (∀ x y : α, A.rPow 2 (x, y) = (x, y)) ∧ (∀ x₁ y₁ x₂ y₂ : α, A.actL x₁ y₁ = A.actL x₂ y₂ → A.actR x₁ y₁ = A.actR x₂ y₂ → x₁ = x₂ ∧ y₁ = y₂) ∧ (∀ x y z : α, A.actL x y = A.actL x z → y = z) ∧ (∀ x y z : α, A.actL x z = A.actL y z → x = y) ∧ (∀ x y z : α, A.actR x y = A.actR x z → y = z) ∧ (∀ x y z : α, A.actR x z = A.actR y z → x = y)",
        lambda L, R: cyc_l(L, R) and cyc_r(L, R) and invol(L, R) and two_unitary(L, R))
    add("RackPeriod2", "F10_Collapse", r"\mathrm{RightProjR} \land \mathrm{LeftActionInv}",
        "(∀ x y : α, A.actR x y = x) ∧ (∀ x y : α, A.actL x (A.actL x y) = y)",
        lambda L, R: r_proj_r(L, R) and lact_inv(L, R))

    # === Family 11: Laver-Period, Deep LD, Semisymmetric & Steiner Laws (L132..L143) ===
    add("RackPeriod4", "F11_LaverSteiner", r"\mathrm{RightProjR} \land (\forall x,y,\; \lambda_x^4(y)=y)",
        "(∀ x y : α, A.actR x y = x) ∧ (∀ x y : α, A.actL x (A.actL x (A.actL x (A.actL x y))) = y)",
        lambda L, R: r_proj_r(L, R) and all(L[x][L[x][L[x][L[x][y]]]] == y for x in range(len(L)) for y in range(len(L))))
    add("LD_Idem", "F11_LaverSteiner", r"\mathrm{LeftSelfDist} \land \mathrm{LeftIdem}",
        "(∀ x y z : α, A.actL x (A.actL y z) = A.actL (A.actL x y) (A.actL x z)) ∧ (∀ x : α, A.actL x x = x)",
        lambda L, R: lsd(L, R) and l_idem(L, R))
    add("LD_Cancel", "F11_LaverSteiner", r"\mathrm{LeftSelfDist} \land \mathrm{LeftCancelL}",
        "(∀ x y z : α, A.actL x (A.actL y z) = A.actL (A.actL x y) (A.actL x z)) ∧ (∀ x y z : α, A.actL x y = A.actL x z → y = z)",
        lambda L, R: lsd(L, R) and lc_l(L, R))
    add("BiSelfDist", "F11_LaverSteiner", r"\mathrm{LeftSelfDist} \land \mathrm{RightSelfDistR}",
        "(∀ x y z : α, A.actL x (A.actL y z) = A.actL (A.actL x y) (A.actL x z)) ∧ (∀ x y z : α, A.actR (A.actR x y) z = A.actR (A.actR x z) (A.actR y z))",
        lambda L, R: lsd(L, R) and rsd_r(L, R))
    add("AllFourSelfDist", "F11_LaverSteiner", r"\mathrm{LSD}_L \land \mathrm{RSD}_L \land \mathrm{LSD}_R \land \mathrm{RSD}_R",
        "(∀ x y z : α, A.actL x (A.actL y z) = A.actL (A.actL x y) (A.actL x z)) ∧ (∀ x y z : α, A.actL (A.actL x y) z = A.actL (A.actL x z) (A.actL y z)) ∧ (∀ x y z : α, A.actR x (A.actR y z) = A.actR (A.actR x y) (A.actR x z)) ∧ (∀ x y z : α, A.actR (A.actR x y) z = A.actR (A.actR x z) (A.actR y z))",
        lambda L, R: lsd(L, R) and rsd_l(L, R) and lsd_r(L, R) and rsd_r(L, R))
    add("LeftTriIdem", "F11_LaverSteiner", r"\forall x,y,\; (x\triangleright y)\triangleright y = x\triangleright y",
        "∀ x y : α, A.actL (A.actL x y) y = A.actL x y",
        lambda L, R: all(L[L[x][y]][y] == L[x][y] for x in range(len(L)) for y in range(len(L))))
    add("RightTriIdem", "F11_LaverSteiner", r"\forall x,y,\; x\triangleleft(x\triangleleft y) = x\triangleleft y",
        "∀ x y : α, A.actR x (A.actR x y) = A.actR x y",
        lambda L, R: all(R[x][R[x][y]] == R[x][y] for x in range(len(L)) for y in range(len(L))))
    add("SwapPairEq", "F11_LaverSteiner", r"\forall x,y,\; (x\triangleright y)\triangleright(y\triangleleft x) = x",
        "∀ x y : α, A.actL (A.actL x y) (A.actR y x) = x",
        lambda L, R: all(L[L[x][y]][R[y][x]] == x for x in range(len(L)) for y in range(len(L))))
    add("SemiSymL", "F11_LaverSteiner", r"\forall x,y,\; x\triangleright(y\triangleright x) = y",
        "∀ x y : α, A.actL x (A.actL y x) = y",
        lambda L, R: all(L[x][L[y][x]] == y for x in range(len(L)) for y in range(len(L))))
    add("SemiSymR", "F11_LaverSteiner", r"\forall x,y,\; (x\triangleleft y)\triangleleft x = y",
        "∀ x y : α, A.actR (A.actR x y) x = y",
        lambda L, R: all(R[R[x][y]][x] == y for x in range(len(L)) for y in range(len(L))))
    add("SteinerL", "F11_LaverSteiner", r"\mathrm{CommutativeL} \land \mathrm{LeftIdem} \land \mathrm{LeftActionInv}",
        "(∀ x y : α, A.actL x y = A.actL y x) ∧ (∀ x : α, A.actL x x = x) ∧ (∀ x y : α, A.actL x (A.actL x y) = y)",
        lambda L, R: comm_l(L, R) and l_idem(L, R) and lact_inv(L, R))
    add("AnySYBA", "F11_LaverSteiner", r"\top",
        "True", lambda L, R: True)

    assert len(specs) == 144, f"Expected 144 laws, got {len(specs)}"
    return [
        LawSpec(i, f"L{i:03d}", name, fam, tex, lean, fn)
        for i, (name, fam, tex, lean, fn) in enumerate(specs)
    ]


LAWS: List[LawSpec] = _make_laws()


def eval_signature(L: Table, R: Table) -> int:
    """Return 144-bit integer mask: bit i is 1 iff (L, R) satisfies LAWS[i]."""
    mask = 0
    for law in LAWS:
        if law.fn(L, R):
            mask |= (1 << law.idx)
    return mask


def export_catalog(path: str) -> None:
    data = [
        {
            "idx": l.idx,
            "code": l.code,
            "name": l.name,
            "family": l.family,
            "latex": l.latex,
            "lean_body": l.lean_body,
        }
        for l in LAWS
    ]
    with open(path, "w", encoding="utf-8", newline="\n") as fh:
        json.dump({"count": len(data), "laws": data}, fh, indent=2)


if __name__ == "__main__":
    import os
    out = os.path.join(os.path.dirname(__file__), "..", "..", "data", "laws_catalog.json")
    export_catalog(out)
    print(f"Exported {len(LAWS)} canonical SYBA laws to {os.path.abspath(out)}")
