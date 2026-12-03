/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue

Comprehensive Axiom Audit (`VerifyAxioms.lean`):
  1. Prints `#print axioms` for every headline theorem in `Solution`.
  2. Programmatically sweeps EVERY SINGLE declaration in `YBLattice.*` and `YBLatticeChallenge.*`
     (all 20,258 atlas theorems + all deep frontier theorems + all witness/cover/non-vacuity/
     adversarial theorems) via `Lean.collectAxioms`, asserting strictly:
       - ZERO `sorryAx`
       - ZERO `Lean.ofReduceBool` / `Lean.trustCompiler` (`native_decide`)
       - ZERO custom `axiom` declarations
       - Every axiom strictly inside Lean's 3 standard axioms `{propext, Classical.choice, Quot.sound}`!
-/
import Lean
import Solution

#print axioms YBLatticeChallenge.challenge_T01_dualUnitary_iff_nonDegenerate
#print axioms YBLatticeChallenge.challenge_T02_twoUnitary_iff_biLatin_unitary
#print axioms YBLatticeChallenge.challenge_T03a_entanglingRectCount_eq_sq_iff
#print axioms YBLatticeChallenge.challenge_T03b_lyubashenko_entanglingRectCount
#print axioms YBLatticeChallenge.challenge_T04_leftLatin_idempotent_quandle_collapse
#print axioms YBLatticeChallenge.challenge_T05_squareFree_twoUnitary_trivial_collapse
#print axioms YBLatticeChallenge.challenge_T06_twoUnitary_implies_irretractable
#print axioms YBLatticeChallenge.challenge_T07_selfDualOps_implies_bothAssoc_crossAssoc
#print axioms YBLatticeChallenge.challenge_T08_steinerL_implies_quandle_and_cubicBraid
#print axioms YBLatticeChallenge.challenge_T09_ld_cancel_iff_crossActInvL
#print axioms YBLatticeChallenge.challenge_T10_mirrorSYBA_preserves_twoUnitary
#print axioms YBLatticeChallenge.challenge_T11_scalar_commRing_no_twoUnitary
#print axioms YBLatticeChallenge.challenge_T12_char2_rigidity_involutive_gl4
#print axioms YBLatticeChallenge.challenge_T13_mOrd6_universal_ring_twoUnitary
#print axioms YBLatticeChallenge.challenge_T14_mOrd6_nilpotent_square_power
#print axioms YBLatticeChallenge.challenge_T15a_mOrd6_all_squares_twoUnitary
#print axioms YBLatticeChallenge.challenge_T15b_mOrd6_all_squares_exact_order
#print axioms YBLatticeChallenge.challenge_T15c_mOrd6_all_squares_involutive_iff
#print axioms YBLatticeChallenge.challenge_T16_mOrd6_int_infinite_order_twoUnitary
#print axioms YBLatticeChallenge.challenge_T17_mFib_universal_ring_twoUnitary
#print axioms YBLatticeChallenge.challenge_T18_twoUnitary_product_closure
#print axioms YBLatticeChallenge.challenge_T19a_mOrd6Mod2_cocycle_torus
#print axioms YBLatticeChallenge.challenge_T19b_mOrd6Mod2_cocycle_independent
#print axioms YBLatticeChallenge.challenge_T20_mOrd6Mod2_flat_qgt_metric
#print axioms YBLatticeChallenge.challenge_T21_vendramin8_invol_sqfree_irretractable
#print axioms YBLatticeChallenge.challenge_T22_laver_tables_periods_A0_to_A4
#print axioms YBLatticeChallenge.challenge_T23_order9_noninvolutive_twoUnitary_spectra
#print axioms YBLatticeChallenge.challenge_A01_involSqFreeND_implies_swapAbsorbLR
#print axioms YBLatticeChallenge.challenge_A02_weakRectRigid_implies_irretractable
#print axioms YBLatticeChallenge.challenge_A03_twoUnitary_not_implies_involutive
#print axioms YBLatticeChallenge.challenge_A04_involSqFreeND_not_implies_twoUnitary
#print axioms YBLatticeChallenge.challenge_A05_selfDualOps_not_implies_diagCommuteR

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let mut checkedTotal : Nat := 0
  let mut checkedAtlasImp : Nat := 0
  let mut checkedAtlasSep : Nat := 0
  let mut checkedChallenge : Nat := 0
  let mut zeroAxiomCount : Nat := 0
  let mut usedAxioms : NameSet := {}
  for (name, cinfo) in env.constants.map₁.toList do
    let s := name.toString
    let isOurs := s.startsWith "YBLattice." || s.startsWith "YBLatticeChallenge."
    if isOurs then
      match cinfo with
      | .thmInfo _ =>
        let axs ← Lean.collectAxioms name
        if axs.isEmpty then
          zeroAxiomCount := zeroAxiomCount + 1
        for ax in axs do
          usedAxioms := usedAxioms.insert ax
          if !allowed.contains ax then
            throwError "FORBIDDEN AXIOM {ax} used in theorem {name}!"
        checkedTotal := checkedTotal + 1
        if s.startsWith "YBLattice.imp_L" && !(s.splitOn "._proof_").length.ble 1 == false then
          pure ()
        let isAux := (s.splitOn "._proof_").length > 1 || (s.splitOn ".proof_").length > 1
        if !isAux then
          if s.startsWith "YBLattice.imp_L" then checkedAtlasImp := checkedAtlasImp + 1
          if s.startsWith "YBLattice.sep_L" then checkedAtlasSep := checkedAtlasSep + 1
          if s.startsWith "YBLatticeChallenge.challenge_" then checkedChallenge := checkedChallenge + 1
      | _ => pure ()
  let axList := usedAxioms.toList.map Name.toString
  IO.println s!"AXIOM_SWEEP_PASS: checkedTotal={checkedTotal} atlasImp={checkedAtlasImp} atlasSep={checkedAtlasSep} challenge={checkedChallenge} zeroAxiomTheorems={zeroAxiomCount} axioms={axList}"
  if checkedAtlasImp + checkedAtlasSep != 20258 then
    throwError "Expected 20258 atlas theorems, found {checkedAtlasImp + checkedAtlasSep}!"
  if checkedChallenge != 32 then
    throwError "Expected 32 challenge theorems, found {checkedChallenge}!"
