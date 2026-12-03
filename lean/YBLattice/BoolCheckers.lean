/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue

Generic Zero-Axiom Boolean Soundness Checkers for Finite SYBA Laws on `Fin n`.
Reduces every positive atomic law proof on `FinSYBA n` to a single kernel-checked `decide`
call with zero sorry and zero native_decide.
-/
module

public import YBLattice.Covers

@[expose] public section

namespace YBLattice

theorem all1_eq_of_bool {n : Nat} {β : Type} [DecidableEq β]
    (f g : Fin n → β)
    (h : (List.finRange n).all (fun x => f x == g x) = true) :
    ∀ x : Fin n, f x = g x := by
  intro x
  exact eq_of_beq (List.all_eq_true.mp h x (List.mem_finRange x))

theorem all2_eq_of_bool {n : Nat} {β : Type} [DecidableEq β]
    (f g : Fin n → Fin n → β)
    (h : (List.finRange n).all (fun x => (List.finRange n).all (fun y => f x y == g x y)) = true) :
    ∀ x y : Fin n, f x y = g x y := by
  intro x y
  exact eq_of_beq (List.all_eq_true.mp (List.all_eq_true.mp h x (List.mem_finRange x)) y (List.mem_finRange y))

theorem all3_eq_of_bool {n : Nat} {β : Type} [DecidableEq β]
    (f g : Fin n → Fin n → Fin n → β)
    (h : (List.finRange n).all (fun x => (List.finRange n).all (fun y =>
         (List.finRange n).all (fun z => f x y z == g x y z))) = true) :
    ∀ x y z : Fin n, f x y z = g x y z := by
  intro x y z
  have hx := List.all_eq_true.mp h x (List.mem_finRange x)
  have hy := List.all_eq_true.mp hx y (List.mem_finRange y)
  exact eq_of_beq (List.all_eq_true.mp hy z (List.mem_finRange z))

theorem all4_eq_of_bool {n : Nat} {β : Type} [DecidableEq β]
    (f g : Fin n → Fin n → Fin n → Fin n → β)
    (h : (List.finRange n).all (fun w => (List.finRange n).all (fun x =>
         (List.finRange n).all (fun y => (List.finRange n).all (fun z =>
           f w x y z == g w x y z)))) = true) :
    ∀ w x y z : Fin n, f w x y z = g w x y z := by
  intro w x y z
  have hw := List.all_eq_true.mp h w (List.mem_finRange w)
  have hx := List.all_eq_true.mp hw x (List.mem_finRange x)
  have hy := List.all_eq_true.mp hx y (List.mem_finRange y)
  exact eq_of_beq (List.all_eq_true.mp hy z (List.mem_finRange z))

theorem all2_imp_of_bool {n : Nat} (f : Fin n → Fin n)
    (h : (List.finRange n).all (fun x => (List.finRange n).all (fun y =>
         !(f x == f y) || (x == y))) = true) :
    ∀ x y : Fin n, f x = f y → x = y := by
  intro x y heq
  have hx := List.all_eq_true.mp h x (List.mem_finRange x)
  have hy := List.all_eq_true.mp hx y (List.mem_finRange y)
  simp only [heq, beq_self_eq_true, Bool.not_true, Bool.false_or, beq_iff_eq] at hy
  exact hy

theorem all3_imp_of_bool {n : Nat} (p q : Fin n → Fin n → Fin n → Fin n)
    (r s : Fin n → Fin n → Fin n → Fin n)
    (h : (List.finRange n).all (fun x => (List.finRange n).all (fun y =>
         (List.finRange n).all (fun z =>
           !(p x y z == q x y z) || (r x y z == s x y z)))) = true) :
    ∀ x y z : Fin n, p x y z = q x y z → r x y z = s x y z := by
  intro x y z heq
  have hx := List.all_eq_true.mp h x (List.mem_finRange x)
  have hy := List.all_eq_true.mp hx y (List.mem_finRange y)
  have hz := List.all_eq_true.mp hy z (List.mem_finRange z)
  simp only [heq, beq_self_eq_true, Bool.not_true, Bool.false_or, beq_iff_eq] at hz
  exact hz

theorem injectiveR_of_bool {n : Nat} (A : FinSYBA n)
    (h : (List.finRange n).all (fun x₁ => (List.finRange n).all (fun y₁ =>
         (List.finRange n).all (fun x₂ => (List.finRange n).all (fun y₂ =>
           !(A.actL x₁ y₁ == A.actL x₂ y₂ && A.actR x₁ y₁ == A.actR x₂ y₂) ||
           (x₁ == x₂ && y₁ == y₂))))) = true) :
    InjectiveR A := by
  intro x₁ y₁ x₂ y₂ hL hR
  have h1 := List.all_eq_true.mp h x₁ (List.mem_finRange x₁)
  have h2 := List.all_eq_true.mp h1 y₁ (List.mem_finRange y₁)
  have h3 := List.all_eq_true.mp h2 x₂ (List.mem_finRange x₂)
  have h4 := List.all_eq_true.mp h3 y₂ (List.mem_finRange y₂)
  simp only [hL, hR, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or,
             Bool.and_eq_true, beq_iff_eq] at h4
  exact h4

theorem weakRectRigid_of_bool {n : Nat} (A : FinSYBA n)
    (h : (List.finRange n).all (fun a₁ => (List.finRange n).all (fun a₂ =>
         (List.finRange n).all (fun b₁ => (List.finRange n).all (fun b₂ =>
           !((A.actL a₁ b₁ == A.actL a₂ b₁) && (A.actL a₁ b₂ == A.actL a₂ b₂) &&
             (A.actR a₁ b₁ == A.actR a₁ b₂) && (A.actR a₂ b₁ == A.actR a₂ b₂)) ||
           (a₁ == a₂ || b₁ == b₂))))) = true) :
    WeakRectRigid A := by
  intro a₁ a₂ b₁ b₂ e1 e2 e3 e4
  have h1 := List.all_eq_true.mp h a₁ (List.mem_finRange a₁)
  have h2 := List.all_eq_true.mp h1 a₂ (List.mem_finRange a₂)
  have h3 := List.all_eq_true.mp h2 b₁ (List.mem_finRange b₁)
  have h4 := List.all_eq_true.mp h3 b₂ (List.mem_finRange b₂)
  simp only [e1, e2, e3, e4, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or,
             Bool.or_eq_true, beq_iff_eq] at h4
  exact h4

theorem leftFaithful_of_bool {n : Nat} (A : FinSYBA n)
    (h : (List.finRange n).all (fun x => (List.finRange n).all (fun y =>
         (x == y) || (List.finRange n).any (fun z => A.actL x z != A.actL y z))) = true) :
    LeftFaithful A := by
  intro x y hL
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp h x (List.mem_finRange x)) y (List.mem_finRange y)
  simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true, bne_iff_ne] at h1
  rcases h1 with hxy | ⟨z, _, hne⟩
  · exact hxy
  · exact absurd (hL z) hne

theorem rightFaithful_of_bool {n : Nat} (A : FinSYBA n)
    (h : (List.finRange n).all (fun x => (List.finRange n).all (fun y =>
         (x == y) || (List.finRange n).any (fun z => A.actR z x != A.actR z y))) = true) :
    RightFaithful A := by
  intro x y hR
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp h x (List.mem_finRange x)) y (List.mem_finRange y)
  simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true, bne_iff_ne] at h1
  rcases h1 with hxy | ⟨z, _, hne⟩
  · exact hxy
  · exact absurd (hR z) hne

theorem irretractable_of_bool {n : Nat} (A : FinSYBA n)
    (h : (List.finRange n).all (fun x => (List.finRange n).all (fun y =>
         (x == y) ||
         (List.finRange n).any (fun z => A.actL x z != A.actL y z) ||
         (List.finRange n).any (fun z => A.actR z x != A.actR z y))) = true) :
    Irretractable A := by
  intro x y hL hR
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp h x (List.mem_finRange x)) y (List.mem_finRange y)
  simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true, bne_iff_ne] at h1
  rcases h1 with (hxy | ⟨z, _, hne⟩) | ⟨z, _, hne⟩
  · exact hxy
  · exact absurd (hL z) hne
  · exact absurd (hR z) hne

end YBLattice
