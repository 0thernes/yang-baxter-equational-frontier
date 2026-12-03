/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue

Adversarial Self-Test Suite (Playbook v1.3):
Kernel-proved refutations of deliberately weakened or false mathematical variants,
confirming that hypotheses in T01-T23 are tight and non-redundant.
Zero Mathlib, zero sorry, zero native_decide; axioms strictly <= [propext, Classical.choice, Quot.sound].
-/
module

public import YBLattice.NonVacuity

@[expose] public section

namespace YBLattice

/-- Adversarial Test 1: Refute scalar linear 2-unitary QYBE over `Fin 3` (via Theorem T11). -/
theorem adv_refute_scalar_2u_fin3 :
    letI : CRing (Fin 3) := finModRing 3 (by decide)
    ¬ ∃ a b c e : Fin 3, IsRingUnit a ∧ IsRingUnit b ∧ IsRingUnit e ∧
        ∀ x y z : Fin 3,
          CRing.add (CRing.mul a x) (CRing.mul b (CRing.add (CRing.mul a y) (CRing.mul b z))) =
          CRing.add (CRing.mul a (CRing.add (CRing.mul a x) (CRing.mul b y)))
                    (CRing.mul b (CRing.add (CRing.mul a (CRing.add (CRing.mul c x) (CRing.mul e y)))
                                            (CRing.mul b z))) := by
  letI : CRing (Fin 3) := finModRing 3 (by decide)
  rintro ⟨a, b, c, e, ha, hb, he, hyb1⟩
  have h10 := scalar_commRing_no_twoUnitary a b c e ha hb he hyb1
  have hv := congrArg Fin.val h10
  revert hv; decide

/-- Adversarial Test 2: Refute existence of ANY involutive block-linear 2-unitary SYBA in
    `GL_4(Fin 3)` (odd characteristic, via brand-new Theorem T12). -/
theorem adv_refute_invol_gl4_fin3 :
    letI : CRing (Fin 3) := finModRing 3 (by decide)
    ¬ ∃ (A B C E : Mat2 (Fin 3)) (S : SYBA (Vec2 (Fin 3))),
        Mat2.IsUnit2 A ∧ Mat2.IsUnit2 B ∧ Mat2.IsUnit2 C ∧ Mat2.IsUnit2 E ∧
        (∀ u v, S.actL u v = Mat2.vadd2 (Mat2.mv2 A u) (Mat2.mv2 B v)) ∧
        (∀ u v, S.actR u v = Mat2.vadd2 (Mat2.mv2 C u) (Mat2.mv2 E v)) ∧
        Involutive S := by
  letI : CRing (Fin 3) := finModRing 3 (by decide)
  rintro ⟨A, B, C, E, S, hA, hB, hC, hE, hL, hR, hInv⟩
  have h20 := char2_rigidity_involutive_gl4 A B C E hA hB hC hE S hL hR hInv
  have hv := congrArg Fin.val h20
  revert hv; decide

/-- Adversarial Test 3: Refute existence of ANY involutive block-linear 2-unitary SYBA in
    `GL_4(Int)` (characteristic 0, via brand-new Theorem T12). -/
theorem adv_refute_invol_gl4_int :
    ¬ ∃ (A B C E : Mat2 Int) (S : SYBA (Vec2 Int)),
        Mat2.IsUnit2 A ∧ Mat2.IsUnit2 B ∧ Mat2.IsUnit2 C ∧ Mat2.IsUnit2 E ∧
        (∀ u v, S.actL u v = Mat2.vadd2 (Mat2.mv2 A u) (Mat2.mv2 B v)) ∧
        (∀ u v, S.actR u v = Mat2.vadd2 (Mat2.mv2 C u) (Mat2.mv2 E v)) ∧
        Involutive S := by
  rintro ⟨A, B, C, E, S, hA, hB, hC, hE, hL, hR, hInv⟩
  have h20 := char2_rigidity_involutive_gl4 A B C E hA hB hC hE S hL hR hInv
  exact absurd h20 (by decide)

/-- Adversarial Test 4: Refute non-trivial square-free 2-unitary `FinSYBA 2` (via Theorem T05b). -/
theorem adv_refute_sqfree_2u_n2 : ¬ ∃ A : FinSYBA 2, SqFreeTwoUnitary A := by
  rintro ⟨A, h⟩
  have htriv := squareFree_twoUnitary_trivial_collapse A h
  have h01 := htriv ⟨0, by decide⟩ ⟨1, by decide⟩
  revert h01; decide

/-- Adversarial Test 5: Refute involutivity of `M_ord6 mod 3` (via Theorem T15). -/
theorem adv_refute_mOrd6_mod3_involutive : ¬ Involutive (mOrd6Mod 3 (by decide)) := by
  intro h
  have h32 := (mOrd6_all_squares_involutive_iff 3 (by decide)).mp h
  omega

/-- Adversarial Test 6: Refute maximal entangling power (`I_EP = 4`) for SWAP on `Fin 2`. -/
theorem adv_refute_swap_max_entangling : entanglingRectCount swapFin2 ≠ 4 := by
  rw [nv_T03_entangling_regimes.2.1]
  decide

/-- Adversarial Test 7: Refute `NonDegenerate → TwoUnitary` (dual-unitary ≠ 2-unitary). -/
theorem adv_refute_nondeg_implies_twoUnitary : ¬ LawImplies NonDegenerate TwoUnitary := by
  intro hImp
  have hND : NonDegenerate swapFin2 := ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
  have h2u := hImp swapFin2 hND
  have h01 := h2u.2.2.1 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ rfl
  revert h01; decide

/-- Adversarial Test 8: Refute triviality of `φ₅` in 2-cocycle cohomology over `Int`. -/
theorem adv_refute_phi5_coboundary_int : ¬ IsYB2Coboundary mOrd6Mod2Fin phi5Int := by
  intro h
  have hEq : (fun x y => CRing.add (CRing.mul (1 : Int) (ofIntCRing Int (phi5Int x y)))
                                   (CRing.mul (0 : Int) (ofIntCRing Int (phi2Int x y)))) = phi5Int := by
    funext x y
    have hnat : ∀ n : Nat, ofNatCRing Int n = Int.ofNat n := by
      intro n; induction n with
      | zero => rfl
      | succ n ih => change ofNatCRing Int n + 1 = Int.ofNat (n + 1); rw [ih]; rfl
    have hof : ∀ k : Int, ofIntCRing Int k = k := by
      intro k; cases k with
      | ofNat n => exact hnat n
      | negSucc n => change -(ofNatCRing Int (n + 1)) = Int.negSucc n; rw [hnat (n + 1)]; rfl
    change 1 * ofIntCRing Int (phi5Int x y) + 0 * ofIntCRing Int (phi2Int x y) = phi5Int x y
    rw [hof, hof, Int.one_mul, Int.zero_mul, Int.add_zero]
  have hc := (mOrd6Mod2_cocycle_cohomologically_independent Int 1 0).mp (hEq.symm ▸ h)
  exact absurd hc.1 (by decide)

end YBLattice
