/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue

Palomar Challenge Specification (`Challenge.lean`, <= 1000 lines, <= 100 KiB).
Contains the exact target statements for all headline frontier theorems (T01-T23)
and flagship SYBA equational implication/separation targets. Intentional `sorry` stubs
here ONLY; `Challenge` is excluded from `defaultTargets` and checked against `Solution`
via `lean-comparator`.
-/
module

public import YBLattice.VendraminLaver

@[expose] public section

namespace YBLatticeChallenge

open YBLattice

theorem challenge_T01_dualUnitary_iff_nonDegenerate {n : Nat} (A : FinSYBA n) :
    (IsUnitaryGate A ∧ IsRealignedUnitary A) ↔ DualUnitary A := by sorry

theorem challenge_T02_twoUnitary_iff_biLatin_unitary {n : Nat} (A : FinSYBA n) :
    (IsUnitaryGate A ∧ IsRealignedUnitary A ∧ IsPartialTransposeUnitary A) ↔ TwoUnitary A := by sorry

theorem challenge_T03a_entanglingRectCount_eq_sq_iff {n : Nat} (A : FinSYBA n) :
    entanglingRectCount A = n * n ↔ MaxEntangleRect A := by sorry

theorem challenge_T03b_lyubashenko_entanglingRectCount {n : Nat} (A : FinSYBA n) (h : Lyubashenko A) :
    entanglingRectCount A = n * (n * (n * n)) := by sorry

theorem challenge_T04_leftLatin_idempotent_quandle_collapse {α : Type} (A : SYBA α)
    (h : LeftIdemLeftLatin A) : LatinQuandle A := by sorry

theorem challenge_T05_squareFree_twoUnitary_trivial_collapse {α : Type} (A : SYBA α)
    (h : SqFreeTwoUnitary A) : TrivialSYBA A := by sorry

theorem challenge_T06_twoUnitary_implies_irretractable {α : Type} (A : SYBA α)
    (h : TwoUnitary A) : Irretractable A := by sorry

theorem challenge_T07_selfDualOps_implies_bothAssoc_crossAssoc {α : Type} (A : SYBA α)
    (h : SelfDualOps A) : BothAssoc A ∧ CrossAssoc A := by sorry

theorem challenge_T08_steinerL_implies_quandle_and_cubicBraid {α : Type} (A : SYBA α)
    (h : SteinerL A) : LatinQuandle A ∧ KeiLaw A ∧ CubicBraid A := by sorry

theorem challenge_T09_ld_cancel_iff_crossActInvL {α : Type} (A : SYBA α) (hLCL : LeftCancelL A) :
    LeftSelfDist A ↔ CrossActInvL A := by sorry

theorem challenge_T10_mirrorSYBA_preserves_twoUnitary {α : Type} (A : SYBA α) :
    TwoUnitary A ↔ TwoUnitary (mirrorSYBA A) := by sorry

theorem challenge_T11_scalar_commRing_no_twoUnitary {R : Type} [CRing R]
    (a b c e : R) (ha : IsRingUnit a) (hb : IsRingUnit b) (he : IsRingUnit e)
    (hyb1 : ∀ x y z : R,
      CRing.add (CRing.mul a x) (CRing.mul b (CRing.add (CRing.mul a y) (CRing.mul b z))) =
      CRing.add (CRing.mul a (CRing.add (CRing.mul a x) (CRing.mul b y)))
                (CRing.mul b (CRing.add (CRing.mul a (CRing.add (CRing.mul c x) (CRing.mul e y)))
                                        (CRing.mul b z)))) :
    CRing.one = (CRing.zero : R) := by sorry

theorem challenge_T12_char2_rigidity_involutive_gl4 {R : Type} [CRing R]
    (A B C E : Mat2 R)
    (hA : Mat2.IsUnit2 A) (hB : Mat2.IsUnit2 B)
    (hC : Mat2.IsUnit2 C) (hE : Mat2.IsUnit2 E)
    (S : SYBA (Vec2 R))
    (hL : ∀ u v, S.actL u v = Mat2.vadd2 (Mat2.mv2 A u) (Mat2.mv2 B v))
    (hR : ∀ u v, S.actR u v = Mat2.vadd2 (Mat2.mv2 C u) (Mat2.mv2 E v))
    (hInvol : Involutive S) :
    CRing.add CRing.one CRing.one = (CRing.zero : R) := by sorry

theorem challenge_T13_mOrd6_universal_ring_twoUnitary (R : Type) [CRing R] :
    TwoUnitary (mOrd6SYBA R) := by sorry

theorem challenge_T14_mOrd6_nilpotent_square_power (R : Type) [CRing R] (k : Nat) (u v : Vec2 R) :
    (mOrd6SYBA R).rPow (2 * k) (u, v) =
    let δ := CRing.add v.2 (CRing.neg u.1)
    let shift := CRing.mul (ofNatCRing R (2 * k)) δ
    ((CRing.add u.1 shift, u.2), (v.1, CRing.add v.2 shift)) := by sorry

theorem challenge_T15a_mOrd6_all_squares_twoUnitary (m : Nat) (hm : 2 ≤ m) :
    TwoUnitary (mOrd6Mod m (Nat.lt_of_lt_of_le (by decide) hm)) := by sorry

theorem challenge_T15b_mOrd6_all_squares_exact_order (m : Nat) (hm : 2 ≤ m) (k : Nat) :
    (∀ p, (mOrd6Mod m (Nat.lt_of_lt_of_le (by decide) hm)).rPow k p = p) ↔ Nat.lcm 2 m ∣ k := by sorry

theorem challenge_T15c_mOrd6_all_squares_involutive_iff (m : Nat) (hm : 2 ≤ m) :
    Involutive (mOrd6Mod m (Nat.lt_of_lt_of_le (by decide) hm)) ↔ m = 2 := by sorry

theorem challenge_T16_mOrd6_int_infinite_order_twoUnitary :
    TwoUnitary (mOrd6SYBA Int) ∧
    (∀ k : Nat, 0 < k → ∃ p : Vec2 Int × Vec2 Int, (mOrd6SYBA Int).rPow k p ≠ p) := by sorry

theorem challenge_T17_mFib_universal_ring_twoUnitary (R : Type) [CRing R] :
    TwoUnitary (mFibSYBA R) := by sorry

theorem challenge_T18_twoUnitary_product_closure {α β : Type} (A : SYBA α) (B : SYBA β)
    (hA : TwoUnitary A) (hB : TwoUnitary B) : TwoUnitary (prodSYBA A B) := by sorry

theorem challenge_T19a_mOrd6Mod2_cocycle_torus (R : Type) [CRing R] (θ₁ θ₂ : R) :
    IsYB2Cocycle mOrd6Mod2Fin
      (fun x y => CRing.add (CRing.mul θ₁ (ofIntCRing R (phi5Int x y)))
                            (CRing.mul θ₂ (ofIntCRing R (phi2Int x y)))) := by sorry

theorem challenge_T19b_mOrd6Mod2_cocycle_independent (R : Type) [CRing R] (θ₁ θ₂ : R) :
    IsYB2Coboundary mOrd6Mod2Fin
      (fun x y => CRing.add (CRing.mul θ₁ (ofIntCRing R (phi5Int x y)))
                            (CRing.mul θ₂ (ofIntCRing R (phi2Int x y)))) ↔
    (θ₁ = CRing.zero ∧ θ₂ = CRing.zero) := by sorry

theorem challenge_T20_mOrd6Mod2_flat_qgt_metric :
    qgtMetric256 phi5Int phi5Int = 48 ∧
    qgtMetric256 phi2Int phi2Int = 48 ∧
    qgtMetric256 phi5Int phi2Int = -16 ∧
    qgtMetric256 phi5Int phi5Int * qgtMetric256 phi2Int phi2Int -
      qgtMetric256 phi5Int phi2Int * qgtMetric256 phi5Int phi2Int = 2048 ∧
    (∀ a b : Fin 4, phi5Int a b * phi2Int a b = 0) := by sorry

theorem challenge_T21_vendramin8_invol_sqfree_irretractable :
    InvolSqFreeIrret vendramin8 ∧ entanglingRectCount vendramin8 = 400 := by sorry

theorem challenge_T22_laver_tables_periods_A0_to_A4 :
    (laverOp0 ⟨0, by decide⟩ ⟨0, by decide⟩ = ⟨0, by decide⟩) ∧
    (laverOp1 ⟨0, by decide⟩ ⟨0, by decide⟩ = ⟨1, by decide⟩) ∧
    (laverOp2 ⟨0, by decide⟩ ⟨1, by decide⟩ = ⟨3, by decide⟩ ∧
     ∀ y : Fin 4, laverOp2 ⟨0, by decide⟩ y = laverOp2 ⟨0, by decide⟩ ⟨y.val % 2, by omega⟩) ∧
    (laverOp3 ⟨0, by decide⟩ ⟨3, by decide⟩ = ⟨7, by decide⟩ ∧
     ∀ y : Fin 8, laverOp3 ⟨0, by decide⟩ y = laverOp3 ⟨0, by decide⟩ ⟨y.val % 4, by omega⟩) ∧
    (laverOp4 ⟨0, by decide⟩ ⟨3, by decide⟩ = ⟨15, by decide⟩ ∧
     ∀ y : Fin 16, laverOp4 ⟨0, by decide⟩ y = laverOp4 ⟨0, by decide⟩ ⟨y.val % 4, by omega⟩) := by sorry

theorem challenge_T23_order9_noninvolutive_twoUnitary_spectra :
    (SexticTwoUnitary mOrd6Mod3Fin ∧ ¬ Involutive mOrd6Mod3Fin ∧ ¬ CubicBraid mOrd6Mod3Fin ∧
     entanglingRectCount mOrd6Mod3Fin = 81) ∧
    (QuarticTwoUnitary twoUnitaryD9Ord4Fin ∧ ¬ Involutive twoUnitaryD9Ord4Fin ∧
     entanglingRectCount twoUnitaryD9Ord4Fin = 81) := by sorry

theorem challenge_A01_involSqFreeND_implies_swapAbsorbLR :
    LawImplies InvolSqFreeND SwapAbsorbLR := by sorry

theorem challenge_A02_weakRectRigid_implies_irretractable :
    LawImplies WeakRectRigid Irretractable := by sorry

theorem challenge_A03_twoUnitary_not_implies_involutive :
    ¬ LawImplies TwoUnitary Involutive := by sorry

theorem challenge_A04_involSqFreeND_not_implies_twoUnitary :
    ¬ LawImplies InvolSqFreeND TwoUnitary := by sorry

theorem challenge_A05_selfDualOps_not_implies_diagCommuteR :
    ¬ LawImplies SelfDualOps DiagCommuteR := by sorry

end YBLatticeChallenge
