# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Discover a minimal finite SYBA witness bank & compute the 144x144 implication poset."""

from __future__ import annotations
import json
import os
import subprocess
import sys
import tempfile
from typing import Dict, List, Optional, Tuple

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
sys.path.insert(0, os.path.join(ROOT, "python"))

from yblattice.laws import LAWS, eval_signature, export_catalog, is_syba, entangling_rect_count

CADICAL = r"C:\Users\Alexa\.elan\toolchains\leanprover--lean4---v4.35.0\bin\cadical.exe"


def build_laver_table(k: int) -> Tuple[List[List[int]], List[List[int]]]:
    """Build Laver table A_k of size 2^k (0-indexed: i -> i+1 in {1..2^k}) embedded as SYBA via x <| y = x."""
    n = 1 << k
    # Standard 1-indexed Laver table on 1..n:
    # row n: n * y = y
    # for x = n-1 down to 1: x * 1 = x + 1, x * (y + 1) = (x * y) * (x * 1)
    # 0-indexed: element a in 0..n-1 represents (a+1), with 2^k represented by n-1.
    tab = [[0] * n for _ in range(n)]
    for y in range(n):
        tab[n - 1][y] = y
    for x in range(n - 2, -1, -1):
        tab[x][0] = x + 1
        for y in range(1, n):
            tab[x][y] = tab[tab[x][y - 1]][x + 1]
    R = [[x for _ in range(n)] for x in range(n)]
    return tab, R


def build_block_gl2_syba(q: int, A: Tuple[int, int, int, int], B: Tuple[int, int, int, int],
                         C: Tuple[int, int, int, int], E: Tuple[int, int, int, int]) -> Tuple[List[List[int]], List[List[int]]]:
    """Build d = q^2 linear 2-unitary SYBA from 2x2 blocks (A, B, C, E) mod q."""
    d = q * q
    L = [[0] * d for _ in range(d)]
    R = [[0] * d for _ in range(d)]
    for x in range(d):
        x0, x1 = divmod(x, q)
        for y in range(d):
            y0, y1 = divmod(y, q)
            l0 = (A[0] * x0 + A[1] * x1 + B[0] * y0 + B[1] * y1) % q
            l1 = (A[2] * x0 + A[3] * x1 + B[2] * y0 + B[3] * y1) % q
            r0 = (C[0] * x0 + C[1] * x1 + E[0] * y0 + E[1] * y1) % q
            r1 = (C[2] * x0 + C[3] * x1 + E[2] * y0 + E[3] * y1) % q
            L[x][y] = l0 * q + l1
            R[x][y] = r0 * q + r1
    return L, R


def build_lyubashenko(n: int, sigma: List[int], tau: List[int]) -> Tuple[List[List[int]], List[List[int]]]:
    """Lyubashenko solution L[x][y] = sigma[y], R[x][y] = tau[x] (SYBA iff sigma*tau = tau*sigma)."""
    L = [[sigma[y] for y in range(n)] for _ in range(n)]
    R = [[tau[x] for _ in range(n)] for x in range(n)]
    return L, R


def build_affine_quandle(n: int, a: int, c: int = 0) -> Tuple[List[List[int]], List[List[int]]]:
    """Alexander/affine rack/quandle: L[x][y] = ((1-a)*x + a*y + c) mod n, R[x][y] = x."""
    L = [[((1 - a) * x + a * y + c) % n for y in range(n)] for x in range(n)]
    R = [[x for _ in range(n)] for x in range(n)]
    return L, R


def build_mirror(L: List[List[int]], R: List[List[int]]) -> Tuple[List[List[int]], List[List[int]]]:
    """Mirror dual SYBA: L'[x][y] = R[y][x], R'[x][y] = L[y][x]."""
    n = len(L)
    return (
        [[R[y][x] for y in range(n)] for x in range(n)],
        [[L[y][x] for y in range(n)] for x in range(n)],
    )


def harvest_seed_witnesses() -> List[Tuple[str, List[List[int]], List[List[int]]]]:
    cands: List[Tuple[str, List[List[int]], List[List[int]]]] = []

    # 1. Exhaustive n = 1 (1 SYBA) and n = 2 (ALL 256 two-op pairs -> exact n=2 SYBA universe!)
    cands.append(("trivial_n1", [[0]], [[0]]))
    n2_cnt = 0
    for bitsL in range(16):
        L = [[(bitsL >> (2 * x + y)) & 1 for y in range(2)] for x in range(2)]
        for bitsR in range(16):
            R = [[(bitsR >> (2 * x + y)) & 1 for y in range(2)] for x in range(2)]
            if is_syba(L, R):
                cands.append((f"all_n2_{bitsL}_{bitsR}", L, R))
                n2_cnt += 1
    print(f"Exhaustive n=2 SYBAs found: {n2_cnt}")

    # 2. Landmark mathematical witnesses
    # Laver tables A_1, A_2, A_3 (orders 2, 4, 8)
    for k in [1, 2, 3]:
        L, R = build_laver_table(k)
        cands.append((f"laver_A{k}", L, R))
        cands.append((f"laver_A{k}_mirror", *build_mirror(L, R)))

    # Alexander/Latin/Steiner racks & quandles & mirrors on n=3,4,5,6
    for n in [3, 4, 5, 6]:
        for a in range(n):
            for c in range(n):
                L, R = build_affine_quandle(n, a, c)
                if is_syba(L, R):
                    cands.append((f"aff_rack_n{n}_a{a}_c{c}", L, R))
                    cands.append((f"aff_rack_n{n}_a{a}_c{c}_mir", *build_mirror(L, R)))

    # Lyubashenko solutions on n=3,4,6 (including commuting permutations of orders 1,2,3,4,6 & non-bijective!)
    from itertools import product
    # n=3 all commuting pairs (sigma, tau) in {0,1,2}^3
    maps3 = list(product(range(3), repeat=3))
    for i, s in enumerate(maps3):
        for j, t in enumerate(maps3):
            if all(s[t[x]] == t[s[x]] for x in range(3)):
                L, R = build_lyubashenko(3, list(s), list(t))
                if is_syba(L, R):
                    cands.append((f"lyub_n3_{i}_{j}", L, R))

    # Specific n=4 and n=6 Lyubashenko (orders 4 and 6)
    cands.append(("lyub_n4_c4_id", *build_lyubashenko(4, [1, 2, 3, 0], [0, 1, 2, 3])))
    cands.append(("lyub_n4_c4_c4inv", *build_lyubashenko(4, [1, 2, 3, 0], [3, 0, 1, 2])))
    cands.append(("lyub_n4_c4_c4", *build_lyubashenko(4, [1, 2, 3, 0], [1, 2, 3, 0])))
    cands.append(("lyub_n6_c6_id", *build_lyubashenko(6, [1, 2, 3, 4, 5, 0], [0, 1, 2, 3, 4, 5])))
    cands.append(("lyub_n6_c6_c6inv", *build_lyubashenko(6, [1, 2, 3, 4, 5, 0], [5, 0, 1, 2, 3, 4])))
    cands.append(("lyub_n6_c3_c2", *build_lyubashenko(6, [1, 2, 0, 4, 5, 3], [3, 4, 5, 0, 1, 2])))

    # 2-Unitary Linear Quantum Yang-Baxter Perfect Tensors!
    # d=4 (q=2): Involutive 2-unitary (M_ord6 mod 2)
    cands.append(("two_unitary_d4_inv", *build_block_gl2_syba(2, (0, 1, 1, 1), (1, 1, 0, 1), (1, 0, 1, 1), (1, 1, 1, 0))))
    # d=4 variant from SAT (L4, R4)
    cands.append(("two_unitary_d4_sat",
                  [[0, 1, 3, 2], [2, 3, 1, 0], [3, 2, 0, 1], [1, 0, 2, 3]],
                  [[0, 3, 1, 2], [3, 0, 2, 1], [2, 1, 3, 0], [1, 2, 0, 3]]))
    # d=9 (q=3): Cubic (order 3) 2-unitary!
    cands.append(("two_unitary_d9_ord3", *build_block_gl2_syba(3, (0, 1, 1, 2), (0, 1, 2, 0), (0, 2, 1, 0), (0, 1, 1, 2))))
    # d=9 (q=3): Quartic (order 4) 2-unitary!
    cands.append(("two_unitary_d9_ord4", *build_block_gl2_syba(3, (0, 2, 1, 1), (0, 1, 1, 1), (0, 1, 1, 2), (0, 1, 2, 1))))
    # d=9 (q=3): Sextic (order 6) 2-unitary (M_ord6 mod 3)!
    cands.append(("two_unitary_d9_ord6", *build_block_gl2_syba(3, (0, 2, 1, 1), (2, 2, 0, 2), (2, 0, 1, 2), (1, 1, 2, 1))))

    # Vendramin's order-8 square-free involutive non-degenerate irretractable SYBA!
    vend8_L = [
        [0, 1, 2, 3, 4, 5, 7, 6],
        [0, 1, 4, 5, 2, 3, 7, 6],
        [6, 7, 2, 3, 5, 4, 0, 1],
        [0, 1, 2, 3, 5, 4, 6, 7],
        [6, 7, 3, 2, 4, 5, 0, 1],
        [0, 1, 3, 2, 4, 5, 6, 7],
        [1, 0, 2, 3, 4, 5, 6, 7],
        [1, 0, 4, 5, 2, 3, 6, 7],
    ]
    vend8_R = [
        [0, 0, 6, 0, 6, 0, 1, 1],
        [1, 1, 7, 1, 7, 1, 0, 0],
        [2, 4, 2, 2, 3, 3, 2, 4],
        [3, 5, 3, 3, 2, 2, 3, 5],
        [4, 2, 5, 5, 4, 4, 4, 2],
        [5, 3, 4, 4, 5, 5, 5, 3],
        [7, 7, 0, 6, 0, 6, 6, 6],
        [6, 6, 1, 7, 1, 7, 7, 7],
    ]
    cands.append(("vendramin_d8_sqfree_irret", vend8_L, vend8_R))

    # Linear 2x2 over Z/nZ (degenerate & non-degenerate) for n=3,4,5
    for n in [3, 4]:
        for a in range(n):
            for b in range(n):
                for c in range(n):
                    for e in range(n):
                        L = [[(a * x + b * y) % n for y in range(n)] for x in range(n)]
                        R = [[(c * x + e * y) % n for y in range(n)] for x in range(n)]
                        if is_syba(L, R):
                            cands.append((f"lin_n{n}_{a}{b}{c}{e}", L, R))

    # Venkov/skew-brace/cyclic-group & involutive square-free n=3,4,5,6
    # Cycle-set solutions of order 3 and 4:
    # Order 4 involutive non-degenerate multipermutation level 2 (square-free):
    # C = [[0,1,3,2],[0,1,3,2],[1,0,2,3],[1,0,2,3]]
    cs4_mpl2 = [[0, 1, 3, 2], [0, 1, 3, 2], [1, 0, 2, 3], [1, 0, 2, 3]]
    L_m2 = [[cs4_mpl2[x].index(y) for y in range(4)] for x in range(4)]
    R_m2 = [[cs4_mpl2[L_m2[x][y]][x] for y in range(4)] for x in range(4)]
    cands.append(("sqfree_inv_n4_mpl2", L_m2, R_m2))

    # Order 4 non-square-free involutive non-degenerate irretractable!
    # Check cycle set on Z/4Z: x*y = y+1 if x even else y-1? Wait:
    # Try simple non-sqfree cycle sets & non-involutive biracks on n=3,4:
    # Direct products of small SYBAs (n=2 x n=2 -> n=4, n=2 x n=3 -> n=6)
    # Collect unique signatures first!
    by_sig: Dict[int, Tuple[str, List[List[int]], List[List[int]]]] = {}
    for name, L, R in cands:
        assert is_syba(L, R), f"Seed {name} failed SYBA check!"
        sig = eval_signature(L, R)
        if sig not in by_sig or len(L) < len(by_sig[sig][1]):
            by_sig[sig] = (name, L, R)

    # Also form direct products of distinct small (n<=3) signature representatives to get n=4,6 combos!
    small_reps = [(nm, L, R) for nm, L, R in by_sig.values() if len(L) <= 3]
    print(f"Distinct signatures before products: {len(by_sig)} (small reps n<=3: {len(small_reps)})")
    for i in range(len(small_reps)):
        nm1, L1, R1 = small_reps[i]
        n1 = len(L1)
        if n1 == 1:
            continue
        for j in range(i, len(small_reps)):
            nm2, L2, R2 = small_reps[j]
            n2 = len(L2)
            if n2 == 1 or n1 * n2 > 6:
                continue
            d = n1 * n2
            Lp = [[L1[x // n2][y // n2] * n2 + L2[x % n2][y % n2] for y in range(d)] for x in range(d)]
            Rp = [[R1[x // n2][y // n2] * n2 + R2[x % n2][y % n2] for y in range(d)] for x in range(d)]
            sig = eval_signature(Lp, Rp)
            if sig not in by_sig or d < len(by_sig[sig][1]):
                by_sig[sig] = (f"prod_{nm1}_x_{nm2}", Lp, Rp)

    print(f"Distinct signatures after products: {len(by_sig)}")
    return list(by_sig.values())


def main() -> None:
    export_catalog(os.path.join(ROOT, "data", "laws_catalog.json"))
    reps = harvest_seed_witnesses()
    N = len(LAWS)
    sigs = [eval_signature(L, R) for _, L, R in reps]

    # Compute which pairs (i, j) are NOT YET separated by any witness in reps
    # i -> j is unseparated iff for every witness, (bit i == 1) => (bit j == 1)
    unsep = []
    for i in range(N):
        bit_i = 1 << i
        mask_all = (1 << N) - 1
        for s in sigs:
            if s & bit_i:
                mask_all &= s
        for j in range(N):
            if i != j and (mask_all & (1 << j)):
                unsep.append((i, j))

    # Count equivalence classes of the provisional implication graph
    adj = {i: set() for i in range(N)}
    for i, j in unsep:
        adj[i].add(j)
    equiv_classes = []
    seen = set()
    for i in range(N):
        if i in seen:
            continue
        cls = [j for j in range(N) if j == i or (j in adj[i] and i in adj[j])]
        for x in cls:
            seen.add(x)
        equiv_classes.append(cls)

    print(f"Total ordered pairs: {N * (N - 1)}")
    print(f"Separated by seed witnesses: {N * (N - 1) - len(unsep)}")
    print(f"Remaining unseparated (candidate true implications): {len(unsep)}")
    print(f"Provisional equivalence classes ({len(equiv_classes)} total); multi-law clusters:")
    for cls in equiv_classes:
        if len(cls) > 1:
            print("  CLUSTER:", [f"{LAWS[k].code}:{LAWS[k].name}" for k in cls])

    # Compute Hasse cover edges among equivalence class reps!
    rep_of = {}
    for cid, cls in enumerate(equiv_classes):
        for x in cls:
            rep_of[x] = cid
    C = len(equiv_classes)
    cadj = {a: set() for a in range(C)}
    for i, j in unsep:
        a, b = rep_of[i], rep_of[j]
        if a != b:
            cadj[a].add(b)
    # Transitive reduction (Hasse covers)
    covers = []
    for a in range(C):
        for b in sorted(cadj[a]):
            if not any(b in cadj[m] for m in cadj[a] if m != b):
                covers.append((a, b))
    print(f"Hasse cover edges between clusters: {len(covers)}")
    # Save provisional witness dump for inspection & SAT refinement
    out_path = os.path.join(ROOT, "data", "seed_witnesses.json")
    with open(out_path, "w", encoding="utf-8", newline="\n") as fh:
        json.dump(
            {
                "num_laws": N,
                "num_witnesses": len(reps),
                "separated_pairs": N * (N - 1) - len(unsep),
                "unseparated_pairs": len(unsep),
                "num_clusters": C,
                "num_covers": len(covers),
                "clusters": [[LAWS[k].code for k in cls] for cls in equiv_classes],
                "covers": [
                    (f"{LAWS[equiv_classes[a][0]].code}:{LAWS[equiv_classes[a][0]].name}",
                     f"{LAWS[equiv_classes[b][0]].code}:{LAWS[equiv_classes[b][0]].name}")
                    for a, b in covers
                ],
                "witnesses": [
                    {"name": nm, "order": len(L), "L": L, "R": R, "sig_hex": hex(eval_signature(L, R))}
                    for nm, L, R in reps
                ],
            },
            fh,
            indent=2,
        )
    print(f"Wrote {out_path}")


if __name__ == "__main__":
    main()
