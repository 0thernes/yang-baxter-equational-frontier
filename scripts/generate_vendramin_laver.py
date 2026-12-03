# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Deterministically generate lean/YBLattice/VendraminLaver.lean (T21-T23)."""

from __future__ import annotations
import json
import os

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))


def laver(k: int):
    n = 1 << k
    t = [[0] * n for _ in range(n)]
    for y in range(n):
        t[n - 1][y] = y
    for x in range(n - 2, -1, -1):
        t[x][0] = x + 1
        for y in range(1, n):
            t[x][y] = t[t[x][y - 1]][x + 1]
    return t


def emit_fin_table(name: str, T) -> str:
    n = len(T)
    lines = [f"def {name} (x y : Fin {n}) : Fin {n} :=", "  match x.val with"]
    for i, row in enumerate(T):
        if i == n - 1:
            lines.append("  | _ => match y.val with")
        else:
            lines.append(f"  | {i} => match y.val with")
        for j, v in enumerate(row):
            if j == n - 1:
                lines.append(f"    | _ => ⟨{v}, by decide⟩")
            else:
                lines.append(f"    | {j} => ⟨{v}, by decide⟩")
    return "\n".join(lines)


def build_mord6_mod3():
    A = [[0, -1], [1, 1]]
    B = [[-1, -1], [0, -1]]
    C = [[-1, 0], [1, -1]]
    E = [[1, 1], [-1, -2]]
    L = [[0] * 9 for _ in range(9)]
    R = [[0] * 9 for _ in range(9)]
    for x in range(9):
        x0, x1 = divmod(x, 3)
        for y in range(9):
            y0, y1 = divmod(y, 3)
            l0 = (A[0][0] * x0 + A[0][1] * x1 + B[0][0] * y0 + B[0][1] * y1) % 3
            l1 = (A[1][0] * x0 + A[1][1] * x1 + B[1][0] * y0 + B[1][1] * y1) % 3
            r0 = (C[0][0] * x0 + C[0][1] * x1 + E[0][0] * y0 + E[0][1] * y1) % 3
            r1 = (C[1][0] * x0 + C[1][1] * x1 + E[1][0] * y0 + E[1][1] * y1) % 3
            L[x][y] = l0 * 3 + l1
            R[x][y] = r0 * 3 + r1
    return L, R


def main() -> None:
    with open(os.path.join(ROOT, "data", "refined_witnesses.json"), encoding="utf-8") as fh:
        ref = json.load(fh)
    by_name = {w["name"]: w for w in ref["chosen_witnesses"]}
    vend = by_name["vendramin_d8_sqfree_irret"]
    ord4 = by_name["two_unitary_d9_ord4"]
    ord6_L, ord6_R = build_mord6_mod3()

    parts = [
        """/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue

Deep Frontier Module 4:
  - T21: Vendramin Order-8 Square-Free Involutive Non-Degenerate Irretractable Witness
         (`InvolSqFreeIrret`, exact intermediate entangling power `I_EP = 400`).
  - T22: Faithful Universal Embedding of Left Self-Distributive (LD) Magmas into SYBA,
         plus Kernel-Checked Laver Tables `A_0..A_4` with exact first-row periods `1, 1, 2, 4, 4`.
  - T23: Order-9 Non-Involutive 2-Unitary Perfect-Tensor Spectra:
         - `M_ord6 mod 3` (exact order 6: `SexticTwoUnitary`, `¬ Involutive`, `¬ CubicBraid`, `I_EP = 81`)
         - Order-9 Quartic 2-Unitary witness (`QuarticTwoUnitary`, `¬ Involutive`, `I_EP = 81`).
Zero Mathlib, zero sorry, zero native_decide; axioms strictly <= [propext, Classical.choice, Quot.sound].
-/
module

public import YBLattice.CocycleQGT

@[expose] public section

namespace YBLattice

/-! ### T21: Vendramin Order-8 Square-Free Involutive Irretractable Witness -/
""",
        emit_fin_table("vendramin8L", vend["L"]),
        "",
        emit_fin_table("vendramin8R", vend["R"]),
        """
/-- Vendramin order-8 square-free involutive non-degenerate irretractable `FinSYBA 8`. -/
def vendramin8 : FinSYBA 8 :=
  mkFinSYBA vendramin8L vendramin8R (by decide)

private theorem vendramin8_invol : Involutive vendramin8 := by
  have h : (List.finRange 8).all (fun x => (List.finRange 8).all (fun y =>
      vendramin8.rPow 2 (x, y) == (x, y))) = true := by decide
  intro x y
  have h1 := List.all_eq_true.mp h x (List.mem_finRange x)
  have h2 := List.all_eq_true.mp h1 y (List.mem_finRange y)
  exact eq_of_beq h2

private theorem vendramin8_sqfree : SquareFree vendramin8 := by
  refine ⟨?_, ?_⟩
  · have h : (List.finRange 8).all (fun x => vendramin8.actL x x == x) = true := by decide
    intro x; exact eq_of_beq (List.all_eq_true.mp h x (List.mem_finRange x))
  · have h : (List.finRange 8).all (fun x => vendramin8.actR x x == x) = true := by decide
    intro x; exact eq_of_beq (List.all_eq_true.mp h x (List.mem_finRange x))

private theorem vendramin8_nondeg : NonDegenerate vendramin8 := by
  refine ⟨?_, ?_⟩
  · have h : (List.finRange 8).all (fun x => (List.finRange 8).all (fun y => (List.finRange 8).all (fun z =>
        !(vendramin8.actL x y == vendramin8.actL x z) || (y == z)))) = true := by decide
    intro x y z hyz
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h x (List.mem_finRange x)) y (List.mem_finRange y)) z (List.mem_finRange z)
    simp only [hyz, beq_self_eq_true, Bool.not_true, Bool.false_or, beq_iff_eq] at h1
    exact h1
  · have h : (List.finRange 8).all (fun x => (List.finRange 8).all (fun y => (List.finRange 8).all (fun z =>
        !(vendramin8.actR x z == vendramin8.actR y z) || (x == y)))) = true := by decide
    intro x y z hxz
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h x (List.mem_finRange x)) y (List.mem_finRange y)) z (List.mem_finRange z)
    simp only [hxz, beq_self_eq_true, Bool.not_true, Bool.false_or, beq_iff_eq] at h1
    exact h1

private theorem vendramin8_irret : Irretractable vendramin8 := by
  have h : (List.finRange 8).all (fun x => (List.finRange 8).all (fun y =>
      (x == y) ||
      (List.finRange 8).any (fun z => vendramin8.actL x z != vendramin8.actL y z) ||
      (List.finRange 8).any (fun z => vendramin8.actR z x != vendramin8.actR z y))) = true := by decide
  intro x y hL hR
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp h x (List.mem_finRange x)) y (List.mem_finRange y)
  simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true, bne_iff_ne] at h1
  rcases h1 with (hxy | ⟨z, _, hne⟩) | ⟨z, _, hne⟩
  · exact hxy
  · exact absurd (hL z) hne
  · exact absurd (hR z) hne

set_option maxRecDepth 16384 in
/-- **Theorem T21 (Vendramin Order-8 Witness & Intermediate Entangling Power):**
    `vendramin8` satisfies `InvolSqFreeIrret` and has exact quartic partial-transpose trace
    `I_EP = 400` (strictly between `8² = 64` and `8⁴ = 4096`). -/
theorem vendramin8_invol_sqfree_irretractable :
    InvolSqFreeIrret vendramin8 ∧ entanglingRectCount vendramin8 = 400 := by
  refine ⟨⟨vendramin8_invol, vendramin8_sqfree.1, vendramin8_sqfree.2,
           vendramin8_nondeg.1, vendramin8_nondeg.2, vendramin8_irret⟩, ?_⟩
  rfl

/-! ### T22: Faithful Universal LD-Magma Embedding & Kernel-Checked Laver Tables A_0..A_4 -/

/-- **Theorem T22a (Universal LD-to-SYBA Embedding):** Every left self-distributive magma
    `(α, ▷)` embeds faithfully into a `SYBA α` with `x ◁ y = x` (`RightProjR`), and conversely
    any `SYBA α` with `RightProjR` satisfies `LeftSelfDist`. -/
def mkLDSYBA {α : Type} (op : α → α → α)
    (hLD : ∀ x y z : α, op x (op y z) = op (op x y) (op x z)) : SYBA α where
  actL := op
  actR x _ := x
  yb1 := hLD
  yb2 _ _ _ := rfl
  yb3 _ _ _ := rfl

theorem mkLDSYBA_laws {α : Type} (op : α → α → α)
    (hLD : ∀ x y z : α, op x (op y z) = op (op x y) (op x z)) :
    LeftSelfDist (mkLDSYBA op hLD) ∧ RightProjR (mkLDSYBA op hLD) :=
  ⟨hLD, fun _ _ => rfl⟩

/-- Boolean Left Self-Distributivity checker on `Fin n`. -/
def checkLDBool {n : Nat} (op : Fin n → Fin n → Fin n) : Bool :=
  (List.finRange n).all fun x =>
    (List.finRange n).all fun y =>
      (List.finRange n).all fun z =>
        op x (op y z) == op (op x y) (op x z)

theorem ld_of_checkLDBool {n : Nat} (op : Fin n → Fin n → Fin n)
    (h : checkLDBool op = true) : ∀ x y z : Fin n, op x (op y z) = op (op x y) (op x z) := by
  intro x y z
  have hx := List.all_eq_true.mp h x (List.mem_finRange x)
  have hy := List.all_eq_true.mp hx y (List.mem_finRange y)
  have hz := List.all_eq_true.mp hy z (List.mem_finRange z)
  exact eq_of_beq hz
""",
    ]

    for k in range(5):
        t = laver(k)
        parts.append(emit_fin_table(f"laverOp{k}", t))
        parts.append(
            f"\ndef laverSYBA{k} : FinSYBA {1 << k} := mkLDSYBA laverOp{k} (ld_of_checkLDBool laverOp{k} (by decide))\n"
        )

    parts.append(
        """/-- **Theorem T22b (Kernel-Checked Laver Tables A_0..A_4 & Exact First-Row Periods 1, 1, 2, 4, 4):**
    Every classical Laver table `A_0..A_4` (orders `1, 2, 4, 8, 16`) embeds faithfully as a
    kernel-checked `FinSYBA (2^k)` satisfying `LeftSelfDist` and `RightProjR`, with exact
    first-row period `p(0)=1, p(1)=1, p(2)=2, p(3)=4, p(4)=4`. -/
theorem laver_tables_periods_A0_to_A4 :
    (laverOp0 ⟨0, by decide⟩ ⟨0, by decide⟩ = ⟨0, by decide⟩) ∧
    (laverOp1 ⟨0, by decide⟩ ⟨0, by decide⟩ = ⟨1, by decide⟩) ∧
    (laverOp2 ⟨0, by decide⟩ ⟨1, by decide⟩ = ⟨3, by decide⟩ ∧
     ∀ y : Fin 4, laverOp2 ⟨0, by decide⟩ y = laverOp2 ⟨0, by decide⟩ ⟨y.val % 2, by omega⟩) ∧
    (laverOp3 ⟨0, by decide⟩ ⟨3, by decide⟩ = ⟨7, by decide⟩ ∧
     ∀ y : Fin 8, laverOp3 ⟨0, by decide⟩ y = laverOp3 ⟨0, by decide⟩ ⟨y.val % 4, by omega⟩) ∧
    (laverOp4 ⟨0, by decide⟩ ⟨3, by decide⟩ = ⟨15, by decide⟩ ∧
     ∀ y : Fin 16, laverOp4 ⟨0, by decide⟩ y = laverOp4 ⟨0, by decide⟩ ⟨y.val % 4, by omega⟩) := by
  decide

/-! ### T23: Order-9 Non-Involutive 2-Unitary Perfect-Tensor Spectra -/
"""
    )
    parts.append(emit_fin_table("mOrd6Mod3L", ord6_L))
    parts.append("")
    parts.append(emit_fin_table("mOrd6Mod3R", ord6_R))
    parts.append("")
    parts.append(emit_fin_table("twoUnitaryD9Ord4L", ord4["L"]))
    parts.append("")
    parts.append(emit_fin_table("twoUnitaryD9Ord4R", ord4["R"]))
    parts.append(
        """
/-- Explicit `FinSYBA 9` for `M_ord6 mod 3` (exact braid order 6, 2-unitary AME(4,9)). -/
def mOrd6Mod3Fin : FinSYBA 9 :=
  mkFinSYBA mOrd6Mod3L mOrd6Mod3R (by decide)

/-- Explicit `FinSYBA 9` non-involutive 2-unitary gate of exact braid order 4 (`QuarticTwoUnitary`). -/
def twoUnitaryD9Ord4Fin : FinSYBA 9 :=
  mkFinSYBA twoUnitaryD9Ord4L twoUnitaryD9Ord4R (by decide)

/-- Boolean 2-unitary verifier on `FinSYBA n`. -/
def checkTwoUnitaryBool {n : Nat} (A : FinSYBA n) : Bool :=
  let r := List.finRange n
  (r.all fun x1 => r.all fun y1 => r.all fun x2 => r.all fun y2 =>
    !(A.actL x1 y1 == A.actL x2 y2 && A.actR x1 y1 == A.actR x2 y2) || (x1 == x2 && y1 == y2)) &&
  (r.all fun x => r.all fun y => r.all fun z => !(A.actL x y == A.actL x z) || (y == z)) &&
  (r.all fun x => r.all fun y => r.all fun z => !(A.actL x z == A.actL y z) || (x == y)) &&
  (r.all fun x => r.all fun y => r.all fun z => !(A.actR x y == A.actR x z) || (y == z)) &&
  (r.all fun x => r.all fun y => r.all fun z => !(A.actR x z == A.actR y z) || (x == y))

theorem twoUnitary_of_bool {n : Nat} (A : FinSYBA n) (h : checkTwoUnitaryBool A = true) :
    TwoUnitary A := by
  unfold checkTwoUnitaryBool at h
  simp only [Bool.and_eq_true] at h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x1 y1 x2 y2 hL hR
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h.1.1.1.1 x1 (List.mem_finRange x1)) y1 (List.mem_finRange y1)) x2 (List.mem_finRange x2)) y2 (List.mem_finRange y2)
    simp only [hL, hR, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at h1
    exact h1
  · intro x y z h1
    have hc := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h.1.1.1.2 x (List.mem_finRange x)) y (List.mem_finRange y)) z (List.mem_finRange z)
    simp only [h1, beq_self_eq_true, Bool.not_true, Bool.false_or, beq_iff_eq] at hc
    exact hc
  · intro x y z h1
    have hc := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h.1.1.2 x (List.mem_finRange x)) y (List.mem_finRange y)) z (List.mem_finRange z)
    simp only [h1, beq_self_eq_true, Bool.not_true, Bool.false_or, beq_iff_eq] at hc
    exact hc
  · intro x y z h1
    have hc := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h.1.2 x (List.mem_finRange x)) y (List.mem_finRange y)) z (List.mem_finRange z)
    simp only [h1, beq_self_eq_true, Bool.not_true, Bool.false_or, beq_iff_eq] at hc
    exact hc
  · intro x y z h1
    have hc := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h.2 x (List.mem_finRange x)) y (List.mem_finRange y)) z (List.mem_finRange z)
    simp only [h1, beq_self_eq_true, Bool.not_true, Bool.false_or, beq_iff_eq] at hc
    exact hc

private theorem rPow_of_bool {n : Nat} (A : FinSYBA n) (k : Nat)
    (h : (List.finRange n).all (fun x => (List.finRange n).all (fun y => A.rPow k (x, y) == (x, y))) = true) :
    ∀ x y : Fin n, A.rPow k (x, y) = (x, y) := by
  intro x y
  exact eq_of_beq (List.all_eq_true.mp (List.all_eq_true.mp h x (List.mem_finRange x)) y (List.mem_finRange y))

/-- **Theorem T23 (Order-9 Non-Involutive 2-Unitary Spectra):**
    Both `mOrd6Mod3Fin` (exact order 6) and `twoUnitaryD9Ord4Fin` (exact order 4) are
    kernel-checked non-involutive 2-unitary `AME(4, 9)` perfect-tensor SYBAs with `I_EP = 81`. -/
theorem order9_noninvolutive_twoUnitary_spectra :
    (SexticTwoUnitary mOrd6Mod3Fin ∧ ¬ Involutive mOrd6Mod3Fin ∧ ¬ CubicBraid mOrd6Mod3Fin ∧
     entanglingRectCount mOrd6Mod3Fin = 81) ∧
    (QuarticTwoUnitary twoUnitaryD9Ord4Fin ∧ ¬ Involutive twoUnitaryD9Ord4Fin ∧
     entanglingRectCount twoUnitaryD9Ord4Fin = 81) := by
  have h2u6 : TwoUnitary mOrd6Mod3Fin := twoUnitary_of_bool mOrd6Mod3Fin (by decide)
  have hsex6 : SexticBraid mOrd6Mod3Fin := rPow_of_bool mOrd6Mod3Fin 6 (by decide)
  have hnotInv6 : ¬ Involutive mOrd6Mod3Fin := by
    intro h; have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
  have hnotCub6 : ¬ CubicBraid mOrd6Mod3Fin := by
    intro h; have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
  have h2u4 : TwoUnitary twoUnitaryD9Ord4Fin := twoUnitary_of_bool twoUnitaryD9Ord4Fin (by decide)
  have hq4 : QuarticBraid twoUnitaryD9Ord4Fin := rPow_of_bool twoUnitaryD9Ord4Fin 4 (by decide)
  have hnotInv4 : ¬ Involutive twoUnitaryD9Ord4Fin := by
    intro h; have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
  have hEp6 : entanglingRectCount mOrd6Mod3Fin = 81 :=
    (entanglingRectCount_eq_sq_iff mOrd6Mod3Fin).mpr
      ((maxEntangleRect_iff_rightCancelL_leftCancelR mOrd6Mod3Fin).mpr ⟨h2u6.2.2.1, h2u6.2.2.2.1⟩)
  have hEp4 : entanglingRectCount twoUnitaryD9Ord4Fin = 81 :=
    (entanglingRectCount_eq_sq_iff twoUnitaryD9Ord4Fin).mpr
      ((maxEntangleRect_iff_rightCancelL_leftCancelR twoUnitaryD9Ord4Fin).mpr ⟨h2u4.2.2.1, h2u4.2.2.2.1⟩)
  refine ⟨⟨⟨h2u6.1, h2u6.2.1, h2u6.2.2.1, h2u6.2.2.2.1, h2u6.2.2.2.2, hsex6⟩,
           hnotInv6, hnotCub6, hEp6⟩,
          ⟨⟨h2u4.1, h2u4.2.1, h2u4.2.2.1, h2u4.2.2.2.1, h2u4.2.2.2.2, hq4⟩,
           hnotInv4, hEp4⟩⟩

end YBLattice
"""
    )

    out = "\n".join(parts)
    bad = [ord(c) for c in out if ord(c) < 32 and c != "\n"]
    assert not bad, f"Unexpected control chars: {bad}"
    dest = os.path.join(ROOT, "lean", "YBLattice", "VendraminLaver.lean")
    with open(dest, "w", encoding="utf-8", newline="\n") as fh:
        fh.write(out)
    print(f"Generated {dest} ({len(out.splitlines())} lines)")


if __name__ == "__main__":
    main()
