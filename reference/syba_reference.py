#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Unoptimized textbook mathematical reference oracle for Set-Theoretic Yang-Baxter Algebras (SYBA).

Serves as the independent naive oracle (Build Standard B12) for differential testing
against x86-64 NASM ASM, ISO C11, Modern C++20, Safe Rust, Zig, and vectorized Python.
"""

from __future__ import annotations

from fractions import Fraction
from math import gcd
from typing import Sequence

Table = Sequence[Sequence[int]]


def lcm(a: int, b: int) -> int:
    return 0 if (a == 0 or b == 0) else abs(a * b) // gcd(a, b)


def is_syba(L: Table, R: Table) -> bool:
    """Directly verify all three coupled QYBE axioms on every triple (x, y, z)."""
    n = len(L)
    if len(R) != n:
        return False
    for row in L:
        if len(row) != n:
            return False
    for row in R:
        if len(row) != n:
            return False
    for x in range(n):
        for y in range(n):
            for z in range(n):
                if L[x][L[y][z]] != L[L[x][y]][L[R[x][y]][z]]:
                    return False
                if R[L[x][y]][L[R[x][y]][z]] != L[R[x][L[y][z]]][R[y][z]]:
                    return False
                if R[R[x][y]][z] != R[R[x][L[y][z]]][R[y][z]]:
                    return False
    return True


def is_unitary(L: Table, R: Table) -> bool:
    """Return True iff r(x, y) = (L[x][y], R[x][y]) is bijective on X x X."""
    n = len(L)
    seen = {(L[x][y], R[x][y]) for x in range(n) for y in range(n)}
    return len(seen) == n * n


def is_non_degenerate(L: Table, R: Table) -> bool:
    """Return True iff all rows of L and all columns of R are bijections."""
    n = len(L)
    for x in range(n):
        if len(set(L[x])) != n:
            return False
    for y in range(n):
        if len({R[x][y] for x in range(n)}) != n:
            return False
    return True


def is_bi_latin(L: Table, R: Table) -> bool:
    """Return True iff both L and R are Latin squares."""
    n = len(L)
    if not is_non_degenerate(L, R):
        return False
    for y in range(n):
        if len({L[x][y] for x in range(n)}) != n:
            return False
    for x in range(n):
        if len(set(R[x])) != n:
            return False
    return True


def is_two_unitary(L: Table, R: Table) -> bool:
    return is_syba(L, R) and is_unitary(L, R) and is_bi_latin(L, R)


def is_involutive(L: Table, R: Table) -> bool:
    n = len(L)
    for x in range(n):
        for y in range(n):
            u, v = L[x][y], R[x][y]
            if L[u][v] != x or R[u][v] != y:
                return False
    return True


def braid_order(L: Table, R: Table, max_k: int = 256) -> int:
    """Compute exact smallest k >= 1 with r^k = id, or 0 if > max_k."""
    n = len(L)
    cur = [[(x, y) for y in range(n)] for x in range(n)]
    for k in range(1, max_k + 1):
        nxt = [[(L[cur[x][y][0]][cur[x][y][1]], R[cur[x][y][0]][cur[x][y][1]]) for y in range(n)] for x in range(n)]
        cur = nxt
        if all(cur[x][y] == (x, y) for x in range(n) for y in range(n)):
            return k
    return 0


def entangling_rect_count(L: Table, R: Table) -> int:
    """Directly count quadruples (a1, a2, b1, b2) satisfying the rectangle obstruction equations."""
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


def m_linear_mod(mat: Sequence[Sequence[int]], m: int) -> tuple[list[list[int]], list[list[int]]]:
    """Construct FinSYBA on (Z/mZ)^2 (encoded as a = m*a0 + a1) from a 4x4 integer matrix."""
    d = m * m
    L = [[0] * d for _ in range(d)]
    R = [[0] * d for _ in range(d)]
    for x in range(d):
        x0, x1 = divmod(x, m)
        for y in range(d):
            y0, y1 = divmod(y, m)
            vec = (x0, x1, y0, y1)
            out = [sum(mat[i][j] * vec[j] for j in range(4)) % m for i in range(4)]
            L[x][y] = out[0] * m + out[1]
            R[x][y] = out[2] * m + out[3]
    return L, R


M_ORD6 = (
    (0, -1, -1, -1),
    (1, 1, 0, -1),
    (-1, 0, 1, 1),
    (1, -1, -1, -2),
)

M_FIB = (
    (0, 1, -1, 0),
    (1, -1, 1, -1),
    (0, -1, 1, -1),
    (1, -2, 1, 0),
)


def m_ord6_mod(m: int) -> tuple[list[list[int]], list[list[int]]]:
    return m_linear_mod(M_ORD6, m)


def m_fib_mod(m: int) -> tuple[list[list[int]], list[list[int]]]:
    return m_linear_mod(M_FIB, m)


def laver_table(k: int) -> tuple[list[list[int]], list[list[int]], int]:
    """Construct the classical Laver table A_k of order 2^k and return (L, R, first_row_period)."""
    n = 1 << k
    # 1-indexed Laver table: a * 1 = a + 1 (mod n); a * (b + 1) = (a * b) * (a * 1)
    tbl = [[0] * (n + 1) for _ in range(n + 1)]
    for b in range(1, n + 1):
        tbl[n][b] = b
    for a in range(n - 1, 0, -1):
        tbl[a][1] = a + 1
        for b in range(1, n):
            tbl[a][b + 1] = tbl[tbl[a][b]][tbl[a][1]]
    L = [[tbl[x + 1][y + 1] - 1 for y in range(n)] for x in range(n)]
    R = [[x for _ in range(n)] for x in range(n)]
    row1 = [tbl[1][b] for b in range(1, n + 1)]
    period = n
    for p in range(1, n + 1):
        if n % p == 0 and all(row1[i] == row1[i % p] for i in range(n)):
            period = p
            break
    return L, R, period


def mirror_syba(L: Table, R: Table) -> tuple[list[list[int]], list[list[int]]]:
    """Mirror dual SYBA: L'(x, y) = R(y, x), R'(x, y) = L(y, x)."""
    n = len(L)
    return (
        [[R[y][x] for y in range(n)] for x in range(n)],
        [[L[y][x] for y in range(n)] for x in range(n)],
    )


def relabel_syba(L: Table, R: Table, perm: Sequence[int]) -> tuple[list[list[int]], list[list[int]]]:
    """Conjugate SYBA by a bijection perm: new_op(perm[x], perm[y]) = perm[op(x, y)]."""
    n = len(L)
    inv = [0] * n
    for i, p in enumerate(perm):
        inv[p] = i
    L2 = [[perm[L[inv[x]][inv[y]]] for y in range(n)] for x in range(n)]
    R2 = [[perm[R[inv[x]][inv[y]]] for y in range(n)] for x in range(n)]
    return L2, R2


def is_yb_2cocycle(L: Table, R: Table, phi: Table) -> bool:
    """Check the additive birack 2-cocycle equation over exact integers/rationals."""
    n = len(L)
    for x in range(n):
        for y in range(n):
            for z in range(n):
                lhs = phi[x][y] + phi[R[x][y]][z] + phi[L[x][y]][L[R[x][y]][z]]
                rhs = phi[y][z] + phi[x][L[y][z]] + phi[R[x][L[y][z]]][R[y][z]]
                if lhs != rhs:
                    return False
    return True


def qgt_exact(phi1: Table, phi2: Table) -> tuple[Fraction, Fraction, Fraction, Fraction]:
    """Return exact rational (g11, g12, g22, det_g) for uniform Choi state on N = n^2 pairs."""
    n = len(phi1)
    N = Fraction(n * n)
    v1 = [Fraction(phi1[a][b]) for a in range(n) for b in range(n)]
    v2 = [Fraction(phi2[a][b]) for a in range(n) for b in range(n)]
    m1 = sum(v1) / N
    m2 = sum(v2) / N
    g11 = sum((x - m1) * (x - m1) for x in v1) / N
    g22 = sum((y - m2) * (y - m2) for y in v2) / N
    g12 = sum((x - m1) * (y - m2) for x, y in zip(v1, v2)) / N
    return g11, g12, g22, g11 * g22 - g12 * g12
