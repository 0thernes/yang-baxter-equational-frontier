/-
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

def vendramin8L (x y : Fin 8) : Fin 8 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨2, by decide⟩
    | 3 => ⟨3, by decide⟩
    | 4 => ⟨4, by decide⟩
    | 5 => ⟨5, by decide⟩
    | 6 => ⟨7, by decide⟩
    | _ => ⟨6, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨4, by decide⟩
    | 3 => ⟨5, by decide⟩
    | 4 => ⟨2, by decide⟩
    | 5 => ⟨3, by decide⟩
    | 6 => ⟨7, by decide⟩
    | _ => ⟨6, by decide⟩
  | 2 => match y.val with
    | 0 => ⟨6, by decide⟩
    | 1 => ⟨7, by decide⟩
    | 2 => ⟨2, by decide⟩
    | 3 => ⟨3, by decide⟩
    | 4 => ⟨5, by decide⟩
    | 5 => ⟨4, by decide⟩
    | 6 => ⟨0, by decide⟩
    | _ => ⟨1, by decide⟩
  | 3 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨2, by decide⟩
    | 3 => ⟨3, by decide⟩
    | 4 => ⟨5, by decide⟩
    | 5 => ⟨4, by decide⟩
    | 6 => ⟨6, by decide⟩
    | _ => ⟨7, by decide⟩
  | 4 => match y.val with
    | 0 => ⟨6, by decide⟩
    | 1 => ⟨7, by decide⟩
    | 2 => ⟨3, by decide⟩
    | 3 => ⟨2, by decide⟩
    | 4 => ⟨4, by decide⟩
    | 5 => ⟨5, by decide⟩
    | 6 => ⟨0, by decide⟩
    | _ => ⟨1, by decide⟩
  | 5 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨3, by decide⟩
    | 3 => ⟨2, by decide⟩
    | 4 => ⟨4, by decide⟩
    | 5 => ⟨5, by decide⟩
    | 6 => ⟨6, by decide⟩
    | _ => ⟨7, by decide⟩
  | 6 => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨0, by decide⟩
    | 2 => ⟨2, by decide⟩
    | 3 => ⟨3, by decide⟩
    | 4 => ⟨4, by decide⟩
    | 5 => ⟨5, by decide⟩
    | 6 => ⟨6, by decide⟩
    | _ => ⟨7, by decide⟩
  | _ => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨0, by decide⟩
    | 2 => ⟨4, by decide⟩
    | 3 => ⟨5, by decide⟩
    | 4 => ⟨2, by decide⟩
    | 5 => ⟨3, by decide⟩
    | 6 => ⟨6, by decide⟩
    | _ => ⟨7, by decide⟩

def vendramin8R (x y : Fin 8) : Fin 8 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨0, by decide⟩
    | 2 => ⟨6, by decide⟩
    | 3 => ⟨0, by decide⟩
    | 4 => ⟨6, by decide⟩
    | 5 => ⟨0, by decide⟩
    | 6 => ⟨1, by decide⟩
    | _ => ⟨1, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨7, by decide⟩
    | 3 => ⟨1, by decide⟩
    | 4 => ⟨7, by decide⟩
    | 5 => ⟨1, by decide⟩
    | 6 => ⟨0, by decide⟩
    | _ => ⟨0, by decide⟩
  | 2 => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨4, by decide⟩
    | 2 => ⟨2, by decide⟩
    | 3 => ⟨2, by decide⟩
    | 4 => ⟨3, by decide⟩
    | 5 => ⟨3, by decide⟩
    | 6 => ⟨2, by decide⟩
    | _ => ⟨4, by decide⟩
  | 3 => match y.val with
    | 0 => ⟨3, by decide⟩
    | 1 => ⟨5, by decide⟩
    | 2 => ⟨3, by decide⟩
    | 3 => ⟨3, by decide⟩
    | 4 => ⟨2, by decide⟩
    | 5 => ⟨2, by decide⟩
    | 6 => ⟨3, by decide⟩
    | _ => ⟨5, by decide⟩
  | 4 => match y.val with
    | 0 => ⟨4, by decide⟩
    | 1 => ⟨2, by decide⟩
    | 2 => ⟨5, by decide⟩
    | 3 => ⟨5, by decide⟩
    | 4 => ⟨4, by decide⟩
    | 5 => ⟨4, by decide⟩
    | 6 => ⟨4, by decide⟩
    | _ => ⟨2, by decide⟩
  | 5 => match y.val with
    | 0 => ⟨5, by decide⟩
    | 1 => ⟨3, by decide⟩
    | 2 => ⟨4, by decide⟩
    | 3 => ⟨4, by decide⟩
    | 4 => ⟨5, by decide⟩
    | 5 => ⟨5, by decide⟩
    | 6 => ⟨5, by decide⟩
    | _ => ⟨3, by decide⟩
  | 6 => match y.val with
    | 0 => ⟨7, by decide⟩
    | 1 => ⟨7, by decide⟩
    | 2 => ⟨0, by decide⟩
    | 3 => ⟨6, by decide⟩
    | 4 => ⟨0, by decide⟩
    | 5 => ⟨6, by decide⟩
    | 6 => ⟨6, by decide⟩
    | _ => ⟨6, by decide⟩
  | _ => match y.val with
    | 0 => ⟨6, by decide⟩
    | 1 => ⟨6, by decide⟩
    | 2 => ⟨1, by decide⟩
    | 3 => ⟨7, by decide⟩
    | 4 => ⟨1, by decide⟩
    | 5 => ⟨7, by decide⟩
    | 6 => ⟨7, by decide⟩
    | _ => ⟨7, by decide⟩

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

def laverOp0 (x y : Fin 1) : Fin 1 :=
  match x.val with
  | _ => match y.val with
    | _ => ⟨0, by decide⟩

def laverSYBA0 : FinSYBA 1 := mkLDSYBA laverOp0 (ld_of_checkLDBool laverOp0 (by decide))

def laverOp1 (x y : Fin 2) : Fin 2 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨1, by decide⟩
    | _ => ⟨1, by decide⟩
  | _ => match y.val with
    | 0 => ⟨0, by decide⟩
    | _ => ⟨1, by decide⟩

def laverSYBA1 : FinSYBA 2 := mkLDSYBA laverOp1 (ld_of_checkLDBool laverOp1 (by decide))

def laverOp2 (x y : Fin 4) : Fin 4 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨3, by decide⟩
    | 2 => ⟨1, by decide⟩
    | _ => ⟨3, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨3, by decide⟩
    | 2 => ⟨2, by decide⟩
    | _ => ⟨3, by decide⟩
  | 2 => match y.val with
    | 0 => ⟨3, by decide⟩
    | 1 => ⟨3, by decide⟩
    | 2 => ⟨3, by decide⟩
    | _ => ⟨3, by decide⟩
  | _ => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨2, by decide⟩
    | _ => ⟨3, by decide⟩

def laverSYBA2 : FinSYBA 4 := mkLDSYBA laverOp2 (ld_of_checkLDBool laverOp2 (by decide))

def laverOp3 (x y : Fin 8) : Fin 8 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨3, by decide⟩
    | 2 => ⟨5, by decide⟩
    | 3 => ⟨7, by decide⟩
    | 4 => ⟨1, by decide⟩
    | 5 => ⟨3, by decide⟩
    | 6 => ⟨5, by decide⟩
    | _ => ⟨7, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨3, by decide⟩
    | 2 => ⟨6, by decide⟩
    | 3 => ⟨7, by decide⟩
    | 4 => ⟨2, by decide⟩
    | 5 => ⟨3, by decide⟩
    | 6 => ⟨6, by decide⟩
    | _ => ⟨7, by decide⟩
  | 2 => match y.val with
    | 0 => ⟨3, by decide⟩
    | 1 => ⟨7, by decide⟩
    | 2 => ⟨3, by decide⟩
    | 3 => ⟨7, by decide⟩
    | 4 => ⟨3, by decide⟩
    | 5 => ⟨7, by decide⟩
    | 6 => ⟨3, by decide⟩
    | _ => ⟨7, by decide⟩
  | 3 => match y.val with
    | 0 => ⟨4, by decide⟩
    | 1 => ⟨5, by decide⟩
    | 2 => ⟨6, by decide⟩
    | 3 => ⟨7, by decide⟩
    | 4 => ⟨4, by decide⟩
    | 5 => ⟨5, by decide⟩
    | 6 => ⟨6, by decide⟩
    | _ => ⟨7, by decide⟩
  | 4 => match y.val with
    | 0 => ⟨5, by decide⟩
    | 1 => ⟨7, by decide⟩
    | 2 => ⟨5, by decide⟩
    | 3 => ⟨7, by decide⟩
    | 4 => ⟨5, by decide⟩
    | 5 => ⟨7, by decide⟩
    | 6 => ⟨5, by decide⟩
    | _ => ⟨7, by decide⟩
  | 5 => match y.val with
    | 0 => ⟨6, by decide⟩
    | 1 => ⟨7, by decide⟩
    | 2 => ⟨6, by decide⟩
    | 3 => ⟨7, by decide⟩
    | 4 => ⟨6, by decide⟩
    | 5 => ⟨7, by decide⟩
    | 6 => ⟨6, by decide⟩
    | _ => ⟨7, by decide⟩
  | 6 => match y.val with
    | 0 => ⟨7, by decide⟩
    | 1 => ⟨7, by decide⟩
    | 2 => ⟨7, by decide⟩
    | 3 => ⟨7, by decide⟩
    | 4 => ⟨7, by decide⟩
    | 5 => ⟨7, by decide⟩
    | 6 => ⟨7, by decide⟩
    | _ => ⟨7, by decide⟩
  | _ => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨2, by decide⟩
    | 3 => ⟨3, by decide⟩
    | 4 => ⟨4, by decide⟩
    | 5 => ⟨5, by decide⟩
    | 6 => ⟨6, by decide⟩
    | _ => ⟨7, by decide⟩

def laverSYBA3 : FinSYBA 8 := mkLDSYBA laverOp3 (ld_of_checkLDBool laverOp3 (by decide))

def laverOp4 (x y : Fin 16) : Fin 16 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨11, by decide⟩
    | 2 => ⟨13, by decide⟩
    | 3 => ⟨15, by decide⟩
    | 4 => ⟨1, by decide⟩
    | 5 => ⟨11, by decide⟩
    | 6 => ⟨13, by decide⟩
    | 7 => ⟨15, by decide⟩
    | 8 => ⟨1, by decide⟩
    | 9 => ⟨11, by decide⟩
    | 10 => ⟨13, by decide⟩
    | 11 => ⟨15, by decide⟩
    | 12 => ⟨1, by decide⟩
    | 13 => ⟨11, by decide⟩
    | 14 => ⟨13, by decide⟩
    | _ => ⟨15, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨11, by decide⟩
    | 2 => ⟨14, by decide⟩
    | 3 => ⟨15, by decide⟩
    | 4 => ⟨2, by decide⟩
    | 5 => ⟨11, by decide⟩
    | 6 => ⟨14, by decide⟩
    | 7 => ⟨15, by decide⟩
    | 8 => ⟨2, by decide⟩
    | 9 => ⟨11, by decide⟩
    | 10 => ⟨14, by decide⟩
    | 11 => ⟨15, by decide⟩
    | 12 => ⟨2, by decide⟩
    | 13 => ⟨11, by decide⟩
    | 14 => ⟨14, by decide⟩
    | _ => ⟨15, by decide⟩
  | 2 => match y.val with
    | 0 => ⟨3, by decide⟩
    | 1 => ⟨7, by decide⟩
    | 2 => ⟨11, by decide⟩
    | 3 => ⟨15, by decide⟩
    | 4 => ⟨3, by decide⟩
    | 5 => ⟨7, by decide⟩
    | 6 => ⟨11, by decide⟩
    | 7 => ⟨15, by decide⟩
    | 8 => ⟨3, by decide⟩
    | 9 => ⟨7, by decide⟩
    | 10 => ⟨11, by decide⟩
    | 11 => ⟨15, by decide⟩
    | 12 => ⟨3, by decide⟩
    | 13 => ⟨7, by decide⟩
    | 14 => ⟨11, by decide⟩
    | _ => ⟨15, by decide⟩
  | 3 => match y.val with
    | 0 => ⟨4, by decide⟩
    | 1 => ⟨5, by decide⟩
    | 2 => ⟨6, by decide⟩
    | 3 => ⟨7, by decide⟩
    | 4 => ⟨12, by decide⟩
    | 5 => ⟨13, by decide⟩
    | 6 => ⟨14, by decide⟩
    | 7 => ⟨15, by decide⟩
    | 8 => ⟨4, by decide⟩
    | 9 => ⟨5, by decide⟩
    | 10 => ⟨6, by decide⟩
    | 11 => ⟨7, by decide⟩
    | 12 => ⟨12, by decide⟩
    | 13 => ⟨13, by decide⟩
    | 14 => ⟨14, by decide⟩
    | _ => ⟨15, by decide⟩
  | 4 => match y.val with
    | 0 => ⟨5, by decide⟩
    | 1 => ⟨7, by decide⟩
    | 2 => ⟨13, by decide⟩
    | 3 => ⟨15, by decide⟩
    | 4 => ⟨5, by decide⟩
    | 5 => ⟨7, by decide⟩
    | 6 => ⟨13, by decide⟩
    | 7 => ⟨15, by decide⟩
    | 8 => ⟨5, by decide⟩
    | 9 => ⟨7, by decide⟩
    | 10 => ⟨13, by decide⟩
    | 11 => ⟨15, by decide⟩
    | 12 => ⟨5, by decide⟩
    | 13 => ⟨7, by decide⟩
    | 14 => ⟨13, by decide⟩
    | _ => ⟨15, by decide⟩
  | 5 => match y.val with
    | 0 => ⟨6, by decide⟩
    | 1 => ⟨7, by decide⟩
    | 2 => ⟨14, by decide⟩
    | 3 => ⟨15, by decide⟩
    | 4 => ⟨6, by decide⟩
    | 5 => ⟨7, by decide⟩
    | 6 => ⟨14, by decide⟩
    | 7 => ⟨15, by decide⟩
    | 8 => ⟨6, by decide⟩
    | 9 => ⟨7, by decide⟩
    | 10 => ⟨14, by decide⟩
    | 11 => ⟨15, by decide⟩
    | 12 => ⟨6, by decide⟩
    | 13 => ⟨7, by decide⟩
    | 14 => ⟨14, by decide⟩
    | _ => ⟨15, by decide⟩
  | 6 => match y.val with
    | 0 => ⟨7, by decide⟩
    | 1 => ⟨15, by decide⟩
    | 2 => ⟨7, by decide⟩
    | 3 => ⟨15, by decide⟩
    | 4 => ⟨7, by decide⟩
    | 5 => ⟨15, by decide⟩
    | 6 => ⟨7, by decide⟩
    | 7 => ⟨15, by decide⟩
    | 8 => ⟨7, by decide⟩
    | 9 => ⟨15, by decide⟩
    | 10 => ⟨7, by decide⟩
    | 11 => ⟨15, by decide⟩
    | 12 => ⟨7, by decide⟩
    | 13 => ⟨15, by decide⟩
    | 14 => ⟨7, by decide⟩
    | _ => ⟨15, by decide⟩
  | 7 => match y.val with
    | 0 => ⟨8, by decide⟩
    | 1 => ⟨9, by decide⟩
    | 2 => ⟨10, by decide⟩
    | 3 => ⟨11, by decide⟩
    | 4 => ⟨12, by decide⟩
    | 5 => ⟨13, by decide⟩
    | 6 => ⟨14, by decide⟩
    | 7 => ⟨15, by decide⟩
    | 8 => ⟨8, by decide⟩
    | 9 => ⟨9, by decide⟩
    | 10 => ⟨10, by decide⟩
    | 11 => ⟨11, by decide⟩
    | 12 => ⟨12, by decide⟩
    | 13 => ⟨13, by decide⟩
    | 14 => ⟨14, by decide⟩
    | _ => ⟨15, by decide⟩
  | 8 => match y.val with
    | 0 => ⟨9, by decide⟩
    | 1 => ⟨11, by decide⟩
    | 2 => ⟨13, by decide⟩
    | 3 => ⟨15, by decide⟩
    | 4 => ⟨9, by decide⟩
    | 5 => ⟨11, by decide⟩
    | 6 => ⟨13, by decide⟩
    | 7 => ⟨15, by decide⟩
    | 8 => ⟨9, by decide⟩
    | 9 => ⟨11, by decide⟩
    | 10 => ⟨13, by decide⟩
    | 11 => ⟨15, by decide⟩
    | 12 => ⟨9, by decide⟩
    | 13 => ⟨11, by decide⟩
    | 14 => ⟨13, by decide⟩
    | _ => ⟨15, by decide⟩
  | 9 => match y.val with
    | 0 => ⟨10, by decide⟩
    | 1 => ⟨11, by decide⟩
    | 2 => ⟨14, by decide⟩
    | 3 => ⟨15, by decide⟩
    | 4 => ⟨10, by decide⟩
    | 5 => ⟨11, by decide⟩
    | 6 => ⟨14, by decide⟩
    | 7 => ⟨15, by decide⟩
    | 8 => ⟨10, by decide⟩
    | 9 => ⟨11, by decide⟩
    | 10 => ⟨14, by decide⟩
    | 11 => ⟨15, by decide⟩
    | 12 => ⟨10, by decide⟩
    | 13 => ⟨11, by decide⟩
    | 14 => ⟨14, by decide⟩
    | _ => ⟨15, by decide⟩
  | 10 => match y.val with
    | 0 => ⟨11, by decide⟩
    | 1 => ⟨15, by decide⟩
    | 2 => ⟨11, by decide⟩
    | 3 => ⟨15, by decide⟩
    | 4 => ⟨11, by decide⟩
    | 5 => ⟨15, by decide⟩
    | 6 => ⟨11, by decide⟩
    | 7 => ⟨15, by decide⟩
    | 8 => ⟨11, by decide⟩
    | 9 => ⟨15, by decide⟩
    | 10 => ⟨11, by decide⟩
    | 11 => ⟨15, by decide⟩
    | 12 => ⟨11, by decide⟩
    | 13 => ⟨15, by decide⟩
    | 14 => ⟨11, by decide⟩
    | _ => ⟨15, by decide⟩
  | 11 => match y.val with
    | 0 => ⟨12, by decide⟩
    | 1 => ⟨13, by decide⟩
    | 2 => ⟨14, by decide⟩
    | 3 => ⟨15, by decide⟩
    | 4 => ⟨12, by decide⟩
    | 5 => ⟨13, by decide⟩
    | 6 => ⟨14, by decide⟩
    | 7 => ⟨15, by decide⟩
    | 8 => ⟨12, by decide⟩
    | 9 => ⟨13, by decide⟩
    | 10 => ⟨14, by decide⟩
    | 11 => ⟨15, by decide⟩
    | 12 => ⟨12, by decide⟩
    | 13 => ⟨13, by decide⟩
    | 14 => ⟨14, by decide⟩
    | _ => ⟨15, by decide⟩
  | 12 => match y.val with
    | 0 => ⟨13, by decide⟩
    | 1 => ⟨15, by decide⟩
    | 2 => ⟨13, by decide⟩
    | 3 => ⟨15, by decide⟩
    | 4 => ⟨13, by decide⟩
    | 5 => ⟨15, by decide⟩
    | 6 => ⟨13, by decide⟩
    | 7 => ⟨15, by decide⟩
    | 8 => ⟨13, by decide⟩
    | 9 => ⟨15, by decide⟩
    | 10 => ⟨13, by decide⟩
    | 11 => ⟨15, by decide⟩
    | 12 => ⟨13, by decide⟩
    | 13 => ⟨15, by decide⟩
    | 14 => ⟨13, by decide⟩
    | _ => ⟨15, by decide⟩
  | 13 => match y.val with
    | 0 => ⟨14, by decide⟩
    | 1 => ⟨15, by decide⟩
    | 2 => ⟨14, by decide⟩
    | 3 => ⟨15, by decide⟩
    | 4 => ⟨14, by decide⟩
    | 5 => ⟨15, by decide⟩
    | 6 => ⟨14, by decide⟩
    | 7 => ⟨15, by decide⟩
    | 8 => ⟨14, by decide⟩
    | 9 => ⟨15, by decide⟩
    | 10 => ⟨14, by decide⟩
    | 11 => ⟨15, by decide⟩
    | 12 => ⟨14, by decide⟩
    | 13 => ⟨15, by decide⟩
    | 14 => ⟨14, by decide⟩
    | _ => ⟨15, by decide⟩
  | 14 => match y.val with
    | 0 => ⟨15, by decide⟩
    | 1 => ⟨15, by decide⟩
    | 2 => ⟨15, by decide⟩
    | 3 => ⟨15, by decide⟩
    | 4 => ⟨15, by decide⟩
    | 5 => ⟨15, by decide⟩
    | 6 => ⟨15, by decide⟩
    | 7 => ⟨15, by decide⟩
    | 8 => ⟨15, by decide⟩
    | 9 => ⟨15, by decide⟩
    | 10 => ⟨15, by decide⟩
    | 11 => ⟨15, by decide⟩
    | 12 => ⟨15, by decide⟩
    | 13 => ⟨15, by decide⟩
    | 14 => ⟨15, by decide⟩
    | _ => ⟨15, by decide⟩
  | _ => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨2, by decide⟩
    | 3 => ⟨3, by decide⟩
    | 4 => ⟨4, by decide⟩
    | 5 => ⟨5, by decide⟩
    | 6 => ⟨6, by decide⟩
    | 7 => ⟨7, by decide⟩
    | 8 => ⟨8, by decide⟩
    | 9 => ⟨9, by decide⟩
    | 10 => ⟨10, by decide⟩
    | 11 => ⟨11, by decide⟩
    | 12 => ⟨12, by decide⟩
    | 13 => ⟨13, by decide⟩
    | 14 => ⟨14, by decide⟩
    | _ => ⟨15, by decide⟩

def laverSYBA4 : FinSYBA 16 := mkLDSYBA laverOp4 (ld_of_checkLDBool laverOp4 (by decide))

/-- **Theorem T22b (Kernel-Checked Laver Tables A_0..A_4 & Exact First-Row Periods 1, 1, 2, 4, 4):**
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

def mOrd6Mod3L (x y : Fin 9) : Fin 9 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨8, by decide⟩
    | 2 => ⟨4, by decide⟩
    | 3 => ⟨6, by decide⟩
    | 4 => ⟨5, by decide⟩
    | 5 => ⟨1, by decide⟩
    | 6 => ⟨3, by decide⟩
    | 7 => ⟨2, by decide⟩
    | _ => ⟨7, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨7, by decide⟩
    | 1 => ⟨3, by decide⟩
    | 2 => ⟨2, by decide⟩
    | 3 => ⟨4, by decide⟩
    | 4 => ⟨0, by decide⟩
    | 5 => ⟨8, by decide⟩
    | 6 => ⟨1, by decide⟩
    | 7 => ⟨6, by decide⟩
    | _ => ⟨5, by decide⟩
  | 2 => match y.val with
    | 0 => ⟨5, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨6, by decide⟩
    | 3 => ⟨2, by decide⟩
    | 4 => ⟨7, by decide⟩
    | 5 => ⟨3, by decide⟩
    | 6 => ⟨8, by decide⟩
    | 7 => ⟨4, by decide⟩
    | _ => ⟨0, by decide⟩
  | 3 => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨6, by decide⟩
    | 2 => ⟨5, by decide⟩
    | 3 => ⟨7, by decide⟩
    | 4 => ⟨3, by decide⟩
    | 5 => ⟨2, by decide⟩
    | 6 => ⟨4, by decide⟩
    | 7 => ⟨0, by decide⟩
    | _ => ⟨8, by decide⟩
  | 4 => match y.val with
    | 0 => ⟨8, by decide⟩
    | 1 => ⟨4, by decide⟩
    | 2 => ⟨0, by decide⟩
    | 3 => ⟨5, by decide⟩
    | 4 => ⟨1, by decide⟩
    | 5 => ⟨6, by decide⟩
    | 6 => ⟨2, by decide⟩
    | 7 => ⟨7, by decide⟩
    | _ => ⟨3, by decide⟩
  | 5 => match y.val with
    | 0 => ⟨3, by decide⟩
    | 1 => ⟨2, by decide⟩
    | 2 => ⟨7, by decide⟩
    | 3 => ⟨0, by decide⟩
    | 4 => ⟨8, by decide⟩
    | 5 => ⟨4, by decide⟩
    | 6 => ⟨6, by decide⟩
    | 7 => ⟨5, by decide⟩
    | _ => ⟨1, by decide⟩
  | 6 => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨7, by decide⟩
    | 2 => ⟨3, by decide⟩
    | 3 => ⟨8, by decide⟩
    | 4 => ⟨4, by decide⟩
    | 5 => ⟨0, by decide⟩
    | 6 => ⟨5, by decide⟩
    | 7 => ⟨1, by decide⟩
    | _ => ⟨6, by decide⟩
  | 7 => match y.val with
    | 0 => ⟨6, by decide⟩
    | 1 => ⟨5, by decide⟩
    | 2 => ⟨1, by decide⟩
    | 3 => ⟨3, by decide⟩
    | 4 => ⟨2, by decide⟩
    | 5 => ⟨7, by decide⟩
    | 6 => ⟨0, by decide⟩
    | 7 => ⟨8, by decide⟩
    | _ => ⟨4, by decide⟩
  | _ => match y.val with
    | 0 => ⟨4, by decide⟩
    | 1 => ⟨0, by decide⟩
    | 2 => ⟨8, by decide⟩
    | 3 => ⟨1, by decide⟩
    | 4 => ⟨6, by decide⟩
    | 5 => ⟨5, by decide⟩
    | 6 => ⟨7, by decide⟩
    | 7 => ⟨3, by decide⟩
    | _ => ⟨2, by decide⟩

def mOrd6Mod3R (x y : Fin 9) : Fin 9 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨4, by decide⟩
    | 2 => ⟨8, by decide⟩
    | 3 => ⟨5, by decide⟩
    | 4 => ⟨6, by decide⟩
    | 5 => ⟨1, by decide⟩
    | 6 => ⟨7, by decide⟩
    | 7 => ⟨2, by decide⟩
    | _ => ⟨3, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨3, by decide⟩
    | 2 => ⟨7, by decide⟩
    | 3 => ⟨4, by decide⟩
    | 4 => ⟨8, by decide⟩
    | 5 => ⟨0, by decide⟩
    | 6 => ⟨6, by decide⟩
    | 7 => ⟨1, by decide⟩
    | _ => ⟨5, by decide⟩
  | 2 => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨5, by decide⟩
    | 2 => ⟨6, by decide⟩
    | 3 => ⟨3, by decide⟩
    | 4 => ⟨7, by decide⟩
    | 5 => ⟨2, by decide⟩
    | 6 => ⟨8, by decide⟩
    | 7 => ⟨0, by decide⟩
    | _ => ⟨4, by decide⟩
  | 3 => match y.val with
    | 0 => ⟨7, by decide⟩
    | 1 => ⟨2, by decide⟩
    | 2 => ⟨3, by decide⟩
    | 3 => ⟨0, by decide⟩
    | 4 => ⟨4, by decide⟩
    | 5 => ⟨8, by decide⟩
    | 6 => ⟨5, by decide⟩
    | 7 => ⟨6, by decide⟩
    | _ => ⟨1, by decide⟩
  | 4 => match y.val with
    | 0 => ⟨6, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨5, by decide⟩
    | 3 => ⟨2, by decide⟩
    | 4 => ⟨3, by decide⟩
    | 5 => ⟨7, by decide⟩
    | 6 => ⟨4, by decide⟩
    | 7 => ⟨8, by decide⟩
    | _ => ⟨0, by decide⟩
  | 5 => match y.val with
    | 0 => ⟨8, by decide⟩
    | 1 => ⟨0, by decide⟩
    | 2 => ⟨4, by decide⟩
    | 3 => ⟨1, by decide⟩
    | 4 => ⟨5, by decide⟩
    | 5 => ⟨6, by decide⟩
    | 6 => ⟨3, by decide⟩
    | 7 => ⟨7, by decide⟩
    | _ => ⟨2, by decide⟩
  | 6 => match y.val with
    | 0 => ⟨5, by decide⟩
    | 1 => ⟨6, by decide⟩
    | 2 => ⟨1, by decide⟩
    | 3 => ⟨7, by decide⟩
    | 4 => ⟨2, by decide⟩
    | 5 => ⟨3, by decide⟩
    | 6 => ⟨0, by decide⟩
    | 7 => ⟨4, by decide⟩
    | _ => ⟨8, by decide⟩
  | 7 => match y.val with
    | 0 => ⟨4, by decide⟩
    | 1 => ⟨8, by decide⟩
    | 2 => ⟨0, by decide⟩
    | 3 => ⟨6, by decide⟩
    | 4 => ⟨1, by decide⟩
    | 5 => ⟨5, by decide⟩
    | 6 => ⟨2, by decide⟩
    | 7 => ⟨3, by decide⟩
    | _ => ⟨7, by decide⟩
  | _ => match y.val with
    | 0 => ⟨3, by decide⟩
    | 1 => ⟨7, by decide⟩
    | 2 => ⟨2, by decide⟩
    | 3 => ⟨8, by decide⟩
    | 4 => ⟨0, by decide⟩
    | 5 => ⟨4, by decide⟩
    | 6 => ⟨1, by decide⟩
    | 7 => ⟨5, by decide⟩
    | _ => ⟨6, by decide⟩

def twoUnitaryD9Ord4L (x y : Fin 9) : Fin 9 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨4, by decide⟩
    | 2 => ⟨8, by decide⟩
    | 3 => ⟨1, by decide⟩
    | 4 => ⟨5, by decide⟩
    | 5 => ⟨6, by decide⟩
    | 6 => ⟨2, by decide⟩
    | 7 => ⟨3, by decide⟩
    | _ => ⟨7, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨7, by decide⟩
    | 1 => ⟨2, by decide⟩
    | 2 => ⟨3, by decide⟩
    | 3 => ⟨8, by decide⟩
    | 4 => ⟨0, by decide⟩
    | 5 => ⟨4, by decide⟩
    | 6 => ⟨6, by decide⟩
    | 7 => ⟨1, by decide⟩
    | _ => ⟨5, by decide⟩
  | 2 => match y.val with
    | 0 => ⟨5, by decide⟩
    | 1 => ⟨6, by decide⟩
    | 2 => ⟨1, by decide⟩
    | 3 => ⟨3, by decide⟩
    | 4 => ⟨7, by decide⟩
    | 5 => ⟨2, by decide⟩
    | 6 => ⟨4, by decide⟩
    | 7 => ⟨8, by decide⟩
    | _ => ⟨0, by decide⟩
  | 3 => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨5, by decide⟩
    | 2 => ⟨6, by decide⟩
    | 3 => ⟨2, by decide⟩
    | 4 => ⟨3, by decide⟩
    | 5 => ⟨7, by decide⟩
    | 6 => ⟨0, by decide⟩
    | 7 => ⟨4, by decide⟩
    | _ => ⟨8, by decide⟩
  | 4 => match y.val with
    | 0 => ⟨8, by decide⟩
    | 1 => ⟨0, by decide⟩
    | 2 => ⟨4, by decide⟩
    | 3 => ⟨6, by decide⟩
    | 4 => ⟨1, by decide⟩
    | 5 => ⟨5, by decide⟩
    | 6 => ⟨7, by decide⟩
    | 7 => ⟨2, by decide⟩
    | _ => ⟨3, by decide⟩
  | 5 => match y.val with
    | 0 => ⟨3, by decide⟩
    | 1 => ⟨7, by decide⟩
    | 2 => ⟨2, by decide⟩
    | 3 => ⟨4, by decide⟩
    | 4 => ⟨8, by decide⟩
    | 5 => ⟨0, by decide⟩
    | 6 => ⟨5, by decide⟩
    | 7 => ⟨6, by decide⟩
    | _ => ⟨1, by decide⟩
  | 6 => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨3, by decide⟩
    | 2 => ⟨7, by decide⟩
    | 3 => ⟨0, by decide⟩
    | 4 => ⟨4, by decide⟩
    | 5 => ⟨8, by decide⟩
    | 6 => ⟨1, by decide⟩
    | 7 => ⟨5, by decide⟩
    | _ => ⟨6, by decide⟩
  | 7 => match y.val with
    | 0 => ⟨6, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨5, by decide⟩
    | 3 => ⟨7, by decide⟩
    | 4 => ⟨2, by decide⟩
    | 5 => ⟨3, by decide⟩
    | 6 => ⟨8, by decide⟩
    | 7 => ⟨0, by decide⟩
    | _ => ⟨4, by decide⟩
  | _ => match y.val with
    | 0 => ⟨4, by decide⟩
    | 1 => ⟨8, by decide⟩
    | 2 => ⟨0, by decide⟩
    | 3 => ⟨5, by decide⟩
    | 4 => ⟨6, by decide⟩
    | 5 => ⟨1, by decide⟩
    | 6 => ⟨3, by decide⟩
    | 7 => ⟨7, by decide⟩
    | _ => ⟨2, by decide⟩

def twoUnitaryD9Ord4R (x y : Fin 9) : Fin 9 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨4, by decide⟩
    | 2 => ⟨8, by decide⟩
    | 3 => ⟨2, by decide⟩
    | 4 => ⟨3, by decide⟩
    | 5 => ⟨7, by decide⟩
    | 6 => ⟨1, by decide⟩
    | 7 => ⟨5, by decide⟩
    | _ => ⟨6, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨5, by decide⟩
    | 1 => ⟨6, by decide⟩
    | 2 => ⟨1, by decide⟩
    | 3 => ⟨4, by decide⟩
    | 4 => ⟨8, by decide⟩
    | 5 => ⟨0, by decide⟩
    | 6 => ⟨3, by decide⟩
    | 7 => ⟨7, by decide⟩
    | _ => ⟨2, by decide⟩
  | 2 => match y.val with
    | 0 => ⟨7, by decide⟩
    | 1 => ⟨2, by decide⟩
    | 2 => ⟨3, by decide⟩
    | 3 => ⟨6, by decide⟩
    | 4 => ⟨1, by decide⟩
    | 5 => ⟨5, by decide⟩
    | 6 => ⟨8, by decide⟩
    | 7 => ⟨0, by decide⟩
    | _ => ⟨4, by decide⟩
  | 3 => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨5, by decide⟩
    | 2 => ⟨6, by decide⟩
    | 3 => ⟨0, by decide⟩
    | 4 => ⟨4, by decide⟩
    | 5 => ⟨8, by decide⟩
    | 6 => ⟨2, by decide⟩
    | 7 => ⟨3, by decide⟩
    | _ => ⟨7, by decide⟩
  | 4 => match y.val with
    | 0 => ⟨3, by decide⟩
    | 1 => ⟨7, by decide⟩
    | 2 => ⟨2, by decide⟩
    | 3 => ⟨5, by decide⟩
    | 4 => ⟨6, by decide⟩
    | 5 => ⟨1, by decide⟩
    | 6 => ⟨4, by decide⟩
    | 7 => ⟨8, by decide⟩
    | _ => ⟨0, by decide⟩
  | 5 => match y.val with
    | 0 => ⟨8, by decide⟩
    | 1 => ⟨0, by decide⟩
    | 2 => ⟨4, by decide⟩
    | 3 => ⟨7, by decide⟩
    | 4 => ⟨2, by decide⟩
    | 5 => ⟨3, by decide⟩
    | 6 => ⟨6, by decide⟩
    | 7 => ⟨1, by decide⟩
    | _ => ⟨5, by decide⟩
  | 6 => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨3, by decide⟩
    | 2 => ⟨7, by decide⟩
    | 3 => ⟨1, by decide⟩
    | 4 => ⟨5, by decide⟩
    | 5 => ⟨6, by decide⟩
    | 6 => ⟨0, by decide⟩
    | 7 => ⟨4, by decide⟩
    | _ => ⟨8, by decide⟩
  | 7 => match y.val with
    | 0 => ⟨4, by decide⟩
    | 1 => ⟨8, by decide⟩
    | 2 => ⟨0, by decide⟩
    | 3 => ⟨3, by decide⟩
    | 4 => ⟨7, by decide⟩
    | 5 => ⟨2, by decide⟩
    | 6 => ⟨5, by decide⟩
    | 7 => ⟨6, by decide⟩
    | _ => ⟨1, by decide⟩
  | _ => match y.val with
    | 0 => ⟨6, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨5, by decide⟩
    | 3 => ⟨8, by decide⟩
    | 4 => ⟨0, by decide⟩
    | 5 => ⟨4, by decide⟩
    | 6 => ⟨7, by decide⟩
    | 7 => ⟨2, by decide⟩
    | _ => ⟨3, by decide⟩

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
