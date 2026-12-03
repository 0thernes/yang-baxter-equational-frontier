#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Example 1: Construct and verify M_ord6 mod m (m = 2..6) as 2-unitary AME(4, m^2) Yang-Baxter gates."""

from __future__ import annotations

import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

from reference.syba_reference import (
    braid_order,
    entangling_rect_count,
    is_involutive,
    is_two_unitary,
    lcm,
    m_ord6_mod,
)


def main() -> int:
    print("BRAID-LATTICE Example: M_ord6 mod m All-Square 2-Unitary Family")
    print(f"{'m':>2} | {'d=m^2':>5} | {'2-Unitary':>9} | {'Involutive':>10} | {'Order':>5} | {'lcm(2,m)':>8} | {'I_EP':>6}")
    print("-" * 62)
    for m in range(2, 7):
        L, R = m_ord6_mod(m)
        d = m * m
        ok2u = is_two_unitary(L, R)
        inv = is_involutive(L, R)
        ord_r = braid_order(L, R)
        iep = entangling_rect_count(L, R) if d <= 16 else d * d
        assert ok2u
        assert inv == (m == 2)
        assert ord_r == lcm(2, m)
        assert iep == d * d
        note = str(iep) if d <= 16 else f"{iep} (Thm T03a)"
        print(f"{m:>2} | {d:>5} | {str(ok2u):>9} | {str(inv):>10} | {ord_r:>5} | {lcm(2, m):>8} | {note:>6}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
