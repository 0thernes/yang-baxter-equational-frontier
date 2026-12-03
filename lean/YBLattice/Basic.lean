/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue

Core definitions for Set-Theoretic Quantum Yang-Baxter Algebras (SYBA),
finite-order specializations FinSYBA, braid iteration rPow, exact quartic
entangling-power trace invariant I_EP, and zero-Mathlib commutative ring structure.
-/
module

@[expose] public section

namespace YBLattice

/-- A two-operation algebra `(X, ▷, ◁)` encoding a map `r(x, y) = (x ▷ y, x ◁ y)`. -/
structure TwoOp (α : Type) where
  actL : α → α → α
  actR : α → α → α

/-- A Set-Theoretic Yang-Baxter Algebra (SYBA): a two-operation algebra satisfying the
    three coupled Quantum Yang-Baxter (braid) equations `r₁₂ r₂₃ r₁₂ = r₂₃ r₁₂ r₂₃`. -/
structure SYBA (α : Type) extends TwoOp α where
  yb1 : ∀ x y z : α, actL x (actL y z) = actL (actL x y) (actL (actR x y) z)
  yb2 : ∀ x y z : α, actR (actL x y) (actL (actR x y) z) = actL (actR x (actL y z)) (actR y z)
  yb3 : ∀ x y z : α, actR (actR x y) z = actR (actR x (actL y z)) (actR y z)

/-- Finite Set-Theoretic Yang-Baxter Algebra of cardinality `n`. -/
abbrev FinSYBA (n : Nat) := SYBA (Fin n)

/-- The set-theoretic braid map `r(x, y) = (x ▷ y, x ◁ y)`. -/
def SYBA.rMap {α : Type} (A : SYBA α) (p : α × α) : α × α :=
  (A.actL p.1 p.2, A.actR p.1 p.2)

/-- `k`-fold composition `r^k(x, y)` of the set-theoretic braid map. -/
def SYBA.rPow {α : Type} (A : SYBA α) : Nat → α × α → α × α
  | 0, p => p
  | k + 1, p => A.rPow k (A.rMap p)

theorem SYBA.rPow_zero {α : Type} (A : SYBA α) (p : α × α) :
    A.rPow 0 p = p := rfl

theorem SYBA.rPow_succ {α : Type} (A : SYBA α) (k : Nat) (p : α × α) :
    A.rPow (k + 1) p = A.rPow k (A.rMap p) := rfl

theorem SYBA.rPow_add {α : Type} (A : SYBA α) (m n : Nat) (p : α × α) :
    A.rPow (m + n) p = A.rPow n (A.rPow m p) := by
  induction m generalizing p with
  | zero => simp [SYBA.rPow]
  | succ m ih =>
    rw [Nat.succ_add, SYBA.rPow_succ, SYBA.rPow_succ]
    exact ih (A.rMap p)

theorem SYBA.rPow_two {α : Type} (A : SYBA α) (x y : α) :
    A.rPow 2 (x, y) = (A.actL (A.actL x y) (A.actR x y), A.actR (A.actL x y) (A.actR x y)) := rfl

/-- Equivalent pair-level Quantum Yang-Baxter Equation `r₁₂ r₂₃ r₁₂ = r₂₃ r₁₂ r₂₃`. -/
def SYBA.r12 {α : Type} (A : SYBA α) (t : α × α × α) : α × α × α :=
  let (x, y, z) := t
  (A.actL x y, A.actR x y, z)

def SYBA.r23 {α : Type} (A : SYBA α) (t : α × α × α) : α × α × α :=
  let (x, y, z) := t
  (x, A.actL y z, A.actR y z)

theorem SYBA.braid_eq {α : Type} (A : SYBA α) (x y z : α) :
    A.r12 (A.r23 (A.r12 (x, y, z))) = A.r23 (A.r12 (A.r23 (x, y, z))) := by
  simp only [SYBA.r12, SYBA.r23]
  exact Prod.ext (A.yb1 x y z).symm (Prod.ext (A.yb2 x y z) (A.yb3 x y z))

/-- Mirror dual SYBA: `x ▷' y = y ◁ x`, `x ◁' y = y ▷ x`. -/
def mirrorSYBA {α : Type} (A : SYBA α) : SYBA α where
  actL x y := A.actR y x
  actR x y := A.actL y x
  yb1 x y z := (A.yb3 z y x)
  yb2 x y z := (A.yb2 z y x).symm
  yb3 x y z := A.yb1 z y x

/-- Direct product of two SYBAs `A × B`. -/
def prodSYBA {α β : Type} (A : SYBA α) (B : SYBA β) : SYBA (α × β) where
  actL p q := (A.actL p.1 q.1, B.actL p.2 q.2)
  actR p q := (A.actR p.1 q.1, B.actR p.2 q.2)
  yb1 x y z := Prod.ext (A.yb1 x.1 y.1 z.1) (B.yb1 x.2 y.2 z.2)
  yb2 x y z := Prod.ext (A.yb2 x.1 y.1 z.1) (B.yb2 x.2 y.2 z.2)
  yb3 x y z := Prod.ext (A.yb3 x.1 y.1 z.1) (B.yb3 x.2 y.2 z.2)

/-- Boolean QYBE checker on `Fin n` for fast zero-axiom kernel verification of finite tables. -/
def checkQYBEBool {n : Nat} (fL fR : Fin n → Fin n → Fin n) : Bool :=
  (List.finRange n).all fun x =>
    (List.finRange n).all fun y =>
      (List.finRange n).all fun z =>
        let a1 := fL x y
        let b1 := fR x y
        let b2 := fL b1 z
        let c2 := fR b1 z
        let q1 := fL y z
        let r1 := fR y z
        let q2 := fR x q1
        (fL x q1 == fL a1 b2) &&
        (fR a1 b2 == fL q2 r1) &&
        (c2 == fR q2 r1)

private theorem all_finRange_eq_true {n : Nat} {p : Fin n → Bool}
    (h : (List.finRange n).all p = true) (x : Fin n) : p x = true := by
  exact List.all_eq_true.mp h x (List.mem_finRange x)

/-- Sound constructor lifting `checkQYBEBool fL fR = true` into a kernel-checked `FinSYBA n`. -/
def mkFinSYBA {n : Nat} (fL fR : Fin n → Fin n → Fin n)
    (h : checkQYBEBool fL fR = true) : FinSYBA n where
  actL := fL
  actR := fR
  yb1 x y z := by
    have h1 := all_finRange_eq_true (all_finRange_eq_true (all_finRange_eq_true h x) y) z
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    exact h1.1.1
  yb2 x y z := by
    have h1 := all_finRange_eq_true (all_finRange_eq_true (all_finRange_eq_true h x) y) z
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    exact h1.1.2
  yb3 x y z := by
    have h1 := all_finRange_eq_true (all_finRange_eq_true (all_finRange_eq_true h x) y) z
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    exact h1.2

/-- Exact quartic partial-transpose trace invariant `I_EP = Tr((P_r^Γ† P_r^Γ)^2)` for `FinSYBA n`:
    counts all quadruples `(a₁, a₂, b₁, b₂) ∈ (Fin n)^4` forming an entangling obstruction rectangle. -/
def entanglingRectCount {n : Nat} (A : FinSYBA n) : Nat :=
  (List.finRange n).foldl (fun acc a1 =>
    (List.finRange n).foldl (fun acc2 a2 =>
      (List.finRange n).foldl (fun acc3 b1 =>
        if A.actL a1 b1 == A.actL a2 b1 then
          (List.finRange n).foldl (fun acc4 b2 =>
            if (A.actL a1 b2 == A.actL a2 b2) &&
               (A.actR a1 b1 == A.actR a1 b2) &&
               (A.actR a2 b1 == A.actR a2 b2)
            then acc4 + 1 else acc4) acc3
        else acc3) acc2) acc) 0

/-- Minimal zero-Mathlib commutative ring typeclass for ring-universal theorems
    (zero `Classical.choice`, zero Mathlib dependencies). -/
class CRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : R, add a b = add b a
  zero_add : ∀ a : R, add zero a = a
  add_left_neg : ∀ a : R, add (neg a) a = zero
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : R, mul a b = mul b a
  one_mul : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)

namespace CRing

variable {R : Type} [CRing R]

def sub (a b : R) : R := CRing.add a (CRing.neg b)

theorem add_zero (a : R) : CRing.add a CRing.zero = a := by
  rw [CRing.add_comm, CRing.zero_add]

theorem add_right_neg (a : R) : CRing.add a (CRing.neg a) = CRing.zero := by
  rw [CRing.add_comm, CRing.add_left_neg]

theorem mul_one (a : R) : CRing.mul a CRing.one = a := by
  rw [CRing.mul_comm, CRing.one_mul]

theorem right_distrib (a b c : R) : CRing.mul (CRing.add a b) c = CRing.add (CRing.mul a c) (CRing.mul b c) := by
  rw [CRing.mul_comm, CRing.left_distrib, CRing.mul_comm c a, CRing.mul_comm c b]

theorem add_left_cancel {a b c : R} (h : CRing.add a b = CRing.add a c) : b = c := by
  have h1 := congrArg (CRing.add (CRing.neg a)) h
  rw [← CRing.add_assoc, ← CRing.add_assoc, CRing.add_left_neg, CRing.zero_add, CRing.zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : R} (h : CRing.add a c = CRing.add b c) : a = b := by
  rw [CRing.add_comm a c, CRing.add_comm b c] at h
  exact add_left_cancel h

theorem mul_zero (a : R) : CRing.mul a CRing.zero = CRing.zero := by
  have h : CRing.add (CRing.mul a CRing.zero) (CRing.mul a CRing.zero) =
           CRing.add (CRing.mul a CRing.zero) CRing.zero := by
    rw [← CRing.left_distrib, CRing.zero_add, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : R) : CRing.mul CRing.zero a = CRing.zero := by
  rw [CRing.mul_comm, mul_zero]

theorem neg_eq_of_add_eq_zero {a b : R} (h : CRing.add a b = CRing.zero) : CRing.neg a = b := by
  have h1 : CRing.add a (CRing.neg a) = CRing.add a b := by rw [add_right_neg, h]
  exact add_left_cancel h1

theorem neg_neg (a : R) : CRing.neg (CRing.neg a) = a :=
  neg_eq_of_add_eq_zero (CRing.add_left_neg a)

theorem neg_zero : CRing.neg (CRing.zero : R) = CRing.zero :=
  neg_eq_of_add_eq_zero (CRing.zero_add CRing.zero)

theorem neg_add (a b : R) : CRing.neg (CRing.add a b) = CRing.add (CRing.neg a) (CRing.neg b) := by
  apply neg_eq_of_add_eq_zero
  rw [CRing.add_assoc, CRing.add_comm (CRing.neg a) (CRing.neg b), ← CRing.add_assoc b,
      add_right_neg, CRing.zero_add, add_right_neg]

theorem mul_neg (a b : R) : CRing.mul a (CRing.neg b) = CRing.neg (CRing.mul a b) := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [← CRing.left_distrib, add_right_neg, mul_zero]

theorem neg_mul (a b : R) : CRing.mul (CRing.neg a) b = CRing.neg (CRing.mul a b) := by
  rw [CRing.mul_comm, mul_neg, CRing.mul_comm]

theorem neg_mul_neg (a b : R) : CRing.mul (CRing.neg a) (CRing.neg b) = CRing.mul a b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem sub_self (a : R) : sub a a = CRing.zero := add_right_neg a

theorem eq_of_sub_eq_zero {a b : R} (h : sub a b = CRing.zero) : a = b := by
  have h1 : CRing.add a (CRing.neg b) = CRing.add b (CRing.neg b) := by
    change sub a b = CRing.add b (CRing.neg b)
    rw [h, add_right_neg]
  exact add_right_cancel h1

theorem add_neg_cancel_right (a b : R) : CRing.add (CRing.add a b) (CRing.neg b) = a := by
  rw [CRing.add_assoc, add_right_neg, add_zero]

theorem neg_add_cancel_left (a b : R) : CRing.add (CRing.neg a) (CRing.add a b) = b := by
  rw [← CRing.add_assoc, CRing.add_left_neg, CRing.zero_add]

theorem add_right_comm (a b c : R) : CRing.add (CRing.add a b) c = CRing.add (CRing.add a c) b := by
  rw [CRing.add_assoc, CRing.add_comm b c, ← CRing.add_assoc]

theorem mul_right_comm (a b c : R) : CRing.mul (CRing.mul a b) c = CRing.mul (CRing.mul a c) b := by
  rw [CRing.mul_assoc, CRing.mul_comm b c, ← CRing.mul_assoc]

end CRing

/-- Standard `CRing Int` instance. -/
instance : CRing Int where
  zero := 0
  one := 1
  add := Int.add
  neg := Int.neg
  mul := Int.mul
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_left_neg := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  one_mul := Int.one_mul
  left_distrib := Int.mul_add

/-- Standard `CRing (Fin m)` modular ring `Z / mZ` for any `m ≥ 1`. -/
@[instance_reducible]
def finModRing (m : Nat) (hm : 0 < m) : CRing (Fin m) where
  zero := ⟨0, hm⟩
  one := ⟨1 % m, Nat.mod_lt 1 hm⟩
  add a b := ⟨(a.val + b.val) % m, Nat.mod_lt _ hm⟩
  neg a := ⟨(m - a.val % m) % m, Nat.mod_lt _ hm⟩
  mul a b := ⟨(a.val * b.val) % m, Nat.mod_lt _ hm⟩
  add_assoc a b c := by
    apply Fin.ext; dsimp
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  add_comm a b := by
    apply Fin.ext; dsimp
    rw [Nat.add_comm]
  zero_add a := by
    apply Fin.ext; dsimp
    rw [Nat.zero_add, Nat.mod_eq_of_lt a.isLt]
  add_left_neg a := by
    apply Fin.ext; dsimp
    have hlt : a.val < m := a.isLt
    rw [Nat.mod_eq_of_lt hlt, Nat.mod_add_mod]
    have : m - a.val + a.val = m := Nat.sub_add_cancel (Nat.le_of_lt hlt)
    rw [this, Nat.mod_self]
  mul_assoc a b c := by
    apply Fin.ext; dsimp
    rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]
  mul_comm a b := by
    apply Fin.ext; dsimp
    rw [Nat.mul_comm]
  one_mul a := by
    apply Fin.ext; dsimp
    rw [Nat.mod_mul_mod, Nat.one_mul, Nat.mod_eq_of_lt a.isLt]
  left_distrib a b c := by
    apply Fin.ext; dsimp
    rw [Nat.mul_mod_mod, Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod, Nat.mul_add]

end YBLattice
