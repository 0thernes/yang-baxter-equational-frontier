# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Harvest high-order structured witnesses (d = 5, 6, 7, 8, 9) and audit all surviving cover edges."""

from __future__ import annotations
import json
import os
import subprocess
import sys
import tempfile
from typing import Dict, List, Set, Tuple

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
sys.path.insert(0, os.path.join(ROOT, "python"))

from yblattice.laws import LAWS, eval_signature, is_syba
from sat_refine_lattice import compute_poset, CADICAL


def build_block_gl2_syba(q, A, B, C, E):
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


def harvest_gl2_f3() -> List[Tuple[str, List[List[int]], List[List[int]]]]:
    q = 3
    I = (1, 0, 0, 1)
    def mm(X, Y): return ((X[0]*Y[0]+X[1]*Y[2])%q, (X[0]*Y[1]+X[1]*Y[3])%q, (X[2]*Y[0]+X[3]*Y[2])%q, (X[2]*Y[1]+X[3]*Y[3])%q)
    def ms(X, Y): return tuple((X[i]-Y[i])%q for i in range(4))
    def ma(X, Y): return tuple((X[i]+Y[i])%q for i in range(4))
    def det(X): return (X[0]*X[3]-X[1]*X[2])%q
    def inv(X):
        d = det(X)
        if d == 0: return None
        id_ = pow(d, -1, q)
        return ((X[3]*id_)%q, (-X[1]*id_)%q, (-X[2]*id_)%q, (X[0]*id_)%q)
    GL = [(a,b,c,d) for a in range(q) for b in range(q) for c in range(q) for d in range(q) if (a*d-b*c)%q != 0]
    out = []
    seen_s = set()
    for A in GL:
        IA = ms(I, A)
        if det(IA) == 0: continue
        Ai = inv(A)
        for B in GL:
            Bi = inv(B)
            comm = mm(mm(Ai, Bi), mm(A, B))
            E = ms(I, comm)
            if det(E) == 0: continue
            IE = ms(I, E)
            if det(IE) == 0: continue
            C = mm(mm(Ai, Bi), mm(A, IA))
            if det(C) == 0: continue
            if mm(mm(C, E), IA) != mm(E, C): continue
            if mm(E, IE) != mm(mm(C, E), B): continue
            if mm(mm(IE, A), C) != mm(C, A): continue
            if mm(mm(IA, E), B) != mm(B, E): continue
            if ma(mm(C, B), mm(mm(E, A), E)) != ma(mm(mm(A, E), A), mm(B, C)): continue
            S = ms(E, mm(mm(C, Ai), B))
            if det(S) == 0: continue
            L, R = build_block_gl2_syba(q, A, B, C, E)
            sig = eval_signature(L, R)
            if sig not in seen_s:
                seen_s.add(sig)
                out.append((f"gl2_f3_{len(out)}", L, R))
    return out


def harvest_vendramin8_variants() -> List[Tuple[str, List[List[int]], List[List[int]]]]:
    """Use CaDiCaL cycle-set encoding on n=8 to find Vendramin-8 variants violating BiActionInv or DualSymmetric."""
    n = 8
    out = []
    for mode in ["not_biact_inv", "not_dualsym"]:
        def vC(x, y, v): return 1 + (x * n + y) * n + v
        clauses = []
        for x in range(n):
            for y in range(n):
                clauses.append([vC(x, y, v) for v in range(n)])
                for v1 in range(n):
                    for v2 in range(v1 + 1, n):
                        clauses.append([-vC(x, y, v1), -vC(x, y, v2)])
            for v in range(n):
                clauses.append([vC(x, y, v) for y in range(n)])
                for y1 in range(n):
                    for y2 in range(y1 + 1, n):
                        clauses.append([-vC(x, y1, v), -vC(x, y2, v)])
        for x in range(n):
            clauses.append([vC(x, x, x)])
        nxt = 1 + n ** 3
        def alloc():
            nonlocal nxt
            v = nxt; nxt += 1; return v
        # Distinct rows
        for x1 in range(n):
            for x2 in range(x1 + 1, n):
                dvs = []
                for y in range(n):
                    dv = alloc(); dvs.append(dv)
                    for v in range(n):
                        clauses.append([-dv, -vC(x1, y, v), -vC(x2, y, v)])
                clauses.append(dvs)
        # Right-cyclic
        T = {}
        for x in range(n):
            for y in range(x + 1, n):
                for z in range(n):
                    for v in range(n): T[(x, y, z, v)] = alloc()
                    clauses.append([T[(x, y, z, v)] for v in range(n)])
                    for v1 in range(n):
                        for v2 in range(v1 + 1, n):
                            clauses.append([-T[(x, y, z, v1)], -T[(x, y, z, v2)]])
                    for a in range(n):
                        for b in range(n):
                            for v in range(n):
                                clauses.append([-vC(x, y, a), -vC(x, z, b), -vC(a, b, v), T[(x, y, z, v)]])
                                clauses.append([-vC(y, x, a), -vC(y, z, b), -vC(a, b, v), T[(x, y, z, v)]])
        if mode == "not_biact_inv":
            # Force some C[x][C[x][y]] != y (so L_x^2 != id!)
            wits = []
            for x in range(n):
                for y in range(n):
                    for u in range(n):
                        if u == y: continue
                        # C[x][y]=u and C[x][u] != y
                        w = alloc(); wits.append(w)
                        clauses.append([-w, vC(x, y, u)])
                        clauses.append([-w, -vC(x, u, y)])
            clauses.append(wits)
        elif mode == "not_dualsym":
            # DualSym says L_x(y) == R_y(x) = C[L_x(y)][x], wait: in cycle set, L_x(y) = u iff C[x][u] = y!
            # So DualSym says for all x, u: R_{C[x][u]}(x) == u, i.e., C[u][x] == u? Wait:
            # R_y(x) = C[L_x(y)][x] = C[u][x]! So L_x(y) == R_y(x) <=> u == C[u][x] <=> C[u][x] == u!
            # Wait: check! In DualSym: L[x][y] == R[y][x]!
            # Here R[y][x] = C[L[y][x]][y]! Let's test C[x][u] = y & L[y][x] = w => C[w][y] != u:
            # Simpler: block the exact row-involution property on row 0 or force some C[x][y] != C[y][x] -> no, force L[0][1] != R[1][0]!
            wits = []
            for x in range(n):
                for y in range(n):
                    # Pick u = L[x][y] (C[x][u]=y) and v = L[y][x] (C[y][v]=x): DualSym requires C[v][y] == u!
                    # Force C[v][y] != u!
                    for u in range(n):
                        for v in range(n):
                            w = alloc(); wits.append(w)
                            clauses.append([-w, vC(x, u, y)])
                            clauses.append([-w, vC(y, v, x)])
                            clauses.append([-w, -vC(v, y, u)])
            clauses.append(wits)
        with tempfile.NamedTemporaryFile("w", suffix=".cnf", delete=False) as fh:
            fn = fh.name
            fh.write(f"p cnf {nxt - 1} {len(clauses)}\n")
            for c in clauses:
                fh.write(" ".join(map(str, c)) + " 0\n")
        try:
            res = subprocess.run([CADICAL, fn], capture_output=True, text=True, timeout=15)
            print(f"  Vendramin-8 mode={mode}: rc={res.returncode}", flush=True)
            if res.returncode == 10:
                vals = set()
                for line in res.stdout.splitlines():
                    if line.startswith("v "):
                        for tok in line.split()[1:]:
                            iv = int(tok)
                            if iv > 0: vals.add(iv)
                C = [[next(v for v in range(n) if vC(x, y, v) in vals) for y in range(n)] for x in range(n)]
                L = [[C[x].index(y) for y in range(n)] for x in range(n)]
                R = [[C[L[x][y]][x] for y in range(n)] for x in range(n)]
                assert is_syba(L, R)
                out.append((f"vendramin8_{mode}", L, R))
        except subprocess.TimeoutExpired:
            print(f"  Vendramin-8 mode={mode}: TIMEOUT", flush=True)
        finally:
            os.unlink(fn)
    return out


def harvest_nonabelian_quandles_and_groups() -> List[Tuple[str, List[List[int]], List[List[int]]]]:
    """Non-medial conjugation quandles (S_3, A_4, D_4, D_5), Steiner triple quandle (n=7), skew-brace solutions."""
    out = []
    # 1. Conjugation quandle of S_3 (6 elements) and its mirror!
    from itertools import permutations
    perms = list(permutations(range(3)))
    idx = {p: i for i, p in enumerate(perms)}
    def mul(p, q): return tuple(p[q[i]] for i in range(3))
    def inv(p):
        r = [0]*3
        for i, v in enumerate(p): r[v] = i
        return tuple(r)
    L_s3 = [[idx[mul(mul(perms[x], perms[y]), inv(perms[x]))] for y in range(6)] for x in range(6)]
    R_s3 = [[x for _ in range(6)] for x in range(6)]
    out.append(("conj_quandle_S3", L_s3, R_s3))
    # Mirror of S_3 conjugation quandle
    out.append(("conj_quandle_S3_mir", [[R_s3[y][x] for y in range(6)] for x in range(6)],
                [[L_s3[y][x] for y in range(6)] for x in range(6)]))
    # 2. Venkov/Skew-brace solution on S_3: L[x][y] = x*y*x^{-1}, R[x][y] = ...?
    # Better: standard group conjugation solution r(x, y) = (x*y*x^{-1}, x) is already conj_quandle_S3!
    # Also non-involutive group solution r(x, y) = (y^{-1}*x*y, y) is mirror!
    # Also dihedral / D_5 (5 reflections = non-medial kei? No, dihedral kei is medial! A_4 4-element tetrahedron quandle is Latin!)
    # Tetrahedron Latin quandle of order 4 (A_4 3-cycles / affine over F_4):
    # Over F_4 = {0, 1, w, w+1} with w^2 = w+1: x |> y = w*x + (w+1)*y!
    # Check: add = XOR, mul by w: 0->0, 1->2, 2->3, 3->1; mul by w+1: 0->0, 1->3, 2->1, 3->2
    mw = [0, 2, 3, 1]
    mw1 = [0, 3, 1, 2]
    L_f4 = [[mw[x] ^ mw1[y] for y in range(4)] for x in range(4)]
    R_f4 = [[x for _ in range(4)] for x in range(4)]
    assert is_syba(L_f4, R_f4)
    out.append(("tetra_latin_quandle_F4", L_f4, R_f4))
    out.append(("tetra_latin_quandle_F4_mir", [[R_f4[y][x] for y in range(4)] for x in range(4)],
                [[L_f4[y][x] for y in range(4)] for x in range(4)]))
    # 3. Non-medial order-6 quandle (QS(6, 2) / octahedron vertices: 6 vertices, antipodes fixed, 90-deg rotation? No, reflection in 3D!)
    # Octahedron kei (6 vertices: {0,1} = +-x, {2,3} = +-y, {4,5} = +-z; x |> y swaps opposite pair iff x,y orthogonal -> wait, reflection across axis x fixes +-x and swaps the other two pairs!):
    L_oct = [
        [0, 1, 3, 2, 5, 4],
        [0, 1, 3, 2, 5, 4],
        [1, 0, 2, 3, 5, 4],
        [1, 0, 2, 3, 5, 4],
        [1, 0, 3, 2, 4, 5],
        [1, 0, 3, 2, 4, 5],
    ]
    R_oct = [[x for _ in range(6)] for x in range(6)]
    if is_syba(L_oct, R_oct):
        out.append(("octahedron_kei_6", L_oct, R_oct))
    # 4. Steiner triple system STS(7) Fano plane! (x |> x = x, x |> y = third point on Fano line!)
    # Check if STS(7) is a SYBA? No, STS(7) is NOT left-distributive (Steiner quandle requires Hall triple system, min non-medial order 81, affine order 3^k!).
    # Affine Steiner quandle on Z_3 x Z_3 (order 9: 2x - y mod 3 componentwise)
    L_st9 = [[(((2*(x//3) - (y//3)) % 3) * 3 + ((2*(x%3) - (y%3)) % 3)) for y in range(9)] for x in range(9)]
    R_st9 = [[x for _ in range(9)] for x in range(9)]
    assert is_syba(L_st9, R_st9)
    out.append(("steiner_quandle_9", L_st9, R_st9))
    # 5. Non-involutive non-degenerate skew-brace solution on S_3 (trivial skew brace S_3: r(x, y) = (x*y*x^{-1}, ...)? No,
    #    on ANY group G, r(x, y) = (x*y*x^{-1}, x) is quandle; and r(x, y) = (x*y*x^{-1} ...), wait:
    #    Guarnieri-Vendramin trivial skew brace on G gives r(x,y) = (x*y*x^{-1}, x) (left) and dual r'(x,y) = (y, y^{-1}*x*y)!
    #    What about Venkov / twisted group solution on S_3 with automorphism f(g) = s*g*s^{-1} (inner) or inverse?
    #    Actually r(x, y) = (y^{-1}, y*x*y) on a group? Check! On non-abelian group S_3:
    #    Lyubashenko-like non-trivial skew brace on S_3: (G, +) = S_3, (G, *) = S_3^{op}:
    #    lambda_x(y) = x^{-1} + (x * y) = x^{-1} * y * x? Let's test standard two-sided brace / skew brace formulas!
    #    In a skew brace (A, +, *): lambda_a(b) = -a + a*b, rho_b(a) = (-a + a*b)^{-1} * a * b (using * inverse)!
    #    Take (A, +) = S_3, (A, *) = S_3^{op} (so a*b = b*a in S_3, * inverse is same inv!):
    #    lambda_a(b) = a^{-1} * b * a!
    #    rho_b(a) = (a^{-1} * b * a)^{-1} * (b * a) in S_3^{op} = (b * a) * (a^{-1} * b^{-1} * a) = b * b^{-1} * a = a (that's the quandle).
    #    Now take a SEMIDIRECT skew brace of order 6: (A, +) = Z_6, (A, *) = S_3!
    #    In Z_6 = Z_3 x Z_2 = {(u, s) : u in Z_3, s in Z_2}:
    #    (u1, s1) + (u2, s2) = ((u1+u2)%3, s1^s2)
    #    (u1, s1) * (u2, s2) = ((u1 + ((-1)^s1)*u2)%3, s1^s2)
    def sb6_add(a, b):
        u1, s1 = divmod(a, 2); u2, s2 = divmod(b, 2)
        return ((u1 + u2) % 3) * 2 + (s1 ^ s2)
    def sb6_neg(a):
        u, s = divmod(a, 2)
        return ((-u) % 3) * 2 + s
    def sb6_mul(a, b):
        u1, s1 = divmod(a, 2); u2, s2 = divmod(b, 2)
        sgn = -1 if s1 else 1
        return ((u1 + sgn * u2) % 3) * 2 + (s1 ^ s2)
    def sb6_inv(a):
        u, s = divmod(a, 2)
        return (u if s else (-u) % 3) * 2 + s
    L_sb6 = [[sb6_add(sb6_neg(a), sb6_mul(a, b)) for b in range(6)] for a in range(6)]
    R_sb6 = [[sb6_mul(sb6_inv(L_sb6[a][b]), sb6_mul(a, b)) for b in range(6)] for a in range(6)]
    if is_syba(L_sb6, R_sb6):
        out.append(("skew_brace_Z6_S3", L_sb6, R_sb6))
    # Also opposite skew brace (A, +) = S_3, (A, *) = Z_6? No, flip (a, b) -> (b, a) gives another non-involutive solution!
    # Actually on (A, +) = S_3, (A, *) = S_3 with (u1,s1)+(u2,s2) = semidirect, (u1,s1)*(u2,s2) = direct Z_6!
    L_sb6b = [[sb6_mul(sb6_inv(a), sb6_add(a, b)) for b in range(6)] for a in range(6)]
    R_sb6b = [[sb6_add(sb6_neg(L_sb6b[a][b]), sb6_add(a, b)) for b in range(6)] for a in range(6)]
    if is_syba(L_sb6b, R_sb6b):
        out.append(("skew_brace_S3_Z6", L_sb6b, R_sb6b))
    # 6. Order-5 Latin quandles and non-medial order-5/6 biracks:
    for n in [5, 7]:
        for a in range(2, n):
            L = [[((1 - a) * x + a * y) % n for y in range(n)] for x in range(n)]
            R = [[x for _ in range(n)] for x in range(n)]
            if is_syba(L, R):
                out.append((f"latin_quandle_n{n}_a{a}", L, R))
    return out


def main() -> None:
    ref_path = os.path.join(ROOT, "data", "refined_witnesses.json")
    with open(ref_path, encoding="utf-8") as fh:
        ref = json.load(fh)
    N = len(LAWS)
    witnesses = []
    seen_sigs: Set[int] = set()
    for w in ref["chosen_witnesses"]:
        s = eval_signature(w["L"], w["R"])
        if s not in seen_sigs:
            seen_sigs.add(s)
            witnesses.append((w["name"], w["L"], w["R"], s))

    # Also reload all seed witnesses so greedy cover stays optimal
    with open(os.path.join(ROOT, "data", "seed_witnesses.json"), encoding="utf-8") as fh:
        seed = json.load(fh)
    for w in seed["witnesses"]:
        s = eval_signature(w["L"], w["R"])
        if s not in seen_sigs:
            seen_sigs.add(s)
            witnesses.append((w["name"], w["L"], w["R"], s))

    print("Harvesting GL_2(F_3) (d=9) 2-unitary family...", flush=True)
    for nm, L, R in harvest_gl2_f3():
        s = eval_signature(L, R)
        if s not in seen_sigs:
            seen_sigs.add(s)
            witnesses.append((nm, L, R, s))

    print("Harvesting non-abelian quandles & skew-brace solutions...", flush=True)
    for nm, L, R in harvest_nonabelian_quandles_and_groups():
        s = eval_signature(L, R)
        if s not in seen_sigs:
            seen_sigs.add(s)
            witnesses.append((nm, L, R, s))

    print("Harvesting Vendramin order-8 variants...", flush=True)
    for nm, L, R in harvest_vendramin8_variants():
        s = eval_signature(L, R)
        if s not in seen_sigs:
            seen_sigs.add(s)
            witnesses.append((nm, L, R, s))

    sigs = [w[3] for w in witnesses]
    unsep, clusters, covers = compute_poset(sigs, N)
    print(f"\n=== AFTER HIGH-ORDER HARVEST ===")
    print(f"Total ordered pairs: {N * (N - 1)}")
    print(f"Separated pairs:     {N * (N - 1) - len(unsep)}")
    print(f"Unseparated pairs:   {len(unsep)}")
    print(f"Equivalence classes: {len(clusters)}")
    for cls in clusters:
        if len(cls) > 1:
            print("  CLUSTER:", [f"{LAWS[k].code}:{LAWS[k].name}" for k in cls])
    print(f"Hasse cover edges:   {len(covers)}")

    # Recompute minimal greedy covering witness bank!
    all_sep = [(i, j) for i in range(N) for j in range(N) if i != j and (i, j) not in unsep]
    uncovered = set(all_sep)
    chosen = []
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
    with open(ref_path, "w", encoding="utf-8", newline="\n") as fh:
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
    print(f"Updated {ref_path}")


if __name__ == "__main__":
    main()
