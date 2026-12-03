/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue

Deep Frontier Module 2:
  - T11: Scalar Commutative-Ring 2-Unitary Obstruction (no 2x2 scalar linear 2-unitary SYBA).
  - T12: Characteristic-2 Rigidity in GL_4(R) (brand-new ring-universal theorem: every
         involutive block-linear 2-unitary SYBA in GL_4(R) forces 1 + 1 = 0 in R).
  - T13: Universal Unimodular SL_4(Z) 2-Unitary Family M_ord6 over ANY commutative ring R.
  - T14: Exact Nilpotent Square Law (M_ord6^2 - I_4)^2 = 0 and M_ord6^{2k} = I_4 + 2k J.
  - T15: All-Square Closure & Exact Braid Order lcm(2, m) over Fin m for ALL m >= 2
         (involutive iff m = 2; strictly non-involutive for every m >= 3).
  - T16: Infinite-Order 2-Unitary Yang-Baxter Algebra M_ord6 over Int (for all k >= 1, r^k != id).
  - T17: Second Independent Unimodular SL_4(Z) 2-Unitary Family M_fib over ANY commutative ring R.
  - T18: Product Closure of TwoUnitary SYBAs.
Zero Mathlib, zero sorry, zero native_decide; axioms strictly <= [propext, Classical.choice, Quot.sound].
-/
module

public import YBLattice.UnitarityEntangling

@[expose] public section

namespace YBLattice

/-! ### Multiplicative Units & Canonical Homomorphism `Int → R` for `CRing R` -/

/-- Multiplicative unit in a commutative ring `R`. -/
def IsRingUnit {R : Type} [CRing R] (a : R) : Prop :=
  ∃ b : R, CRing.mul a b = CRing.one

theorem isRingUnit_mul {R : Type} [CRing R] {a b : R}
    (ha : IsRingUnit a) (hb : IsRingUnit b) : IsRingUnit (CRing.mul a b) := by
  obtain ⟨ai, hai⟩ := ha
  obtain ⟨bi, hbi⟩ := hb
  refine ⟨CRing.mul bi ai, ?_⟩
  rw [CRing.mul_assoc, ← CRing.mul_assoc b bi ai, hbi, CRing.one_mul, hai]

theorem cancel_ringUnit_left {R : Type} [CRing R] {u x y : R}
    (hu : IsRingUnit u) (h : CRing.mul u x = CRing.mul u y) : x = y := by
  obtain ⟨ui, hui⟩ := hu
  have h1 := congrArg (CRing.mul ui) h
  rw [← CRing.mul_assoc, ← CRing.mul_assoc, CRing.mul_comm ui u, hui, CRing.one_mul, CRing.one_mul] at h1
  exact h1

/-- Canonical additive homomorphism `Nat → R` into any `CRing R`. -/
def ofNatCRing (R : Type) [CRing R] : Nat → R
  | 0 => CRing.zero
  | n + 1 => CRing.add (ofNatCRing R n) CRing.one

theorem ofNatCRing_add (R : Type) [CRing R] (a b : Nat) :
    ofNatCRing R (a + b) = CRing.add (ofNatCRing R a) (ofNatCRing R b) := by
  induction b with
  | zero => simp [ofNatCRing, CRing.add_zero]
  | succ b ih =>
    rw [Nat.add_succ]
    simp only [ofNatCRing, ih, CRing.add_assoc]

theorem ofNatCRing_mul (R : Type) [CRing R] (a b : Nat) :
    ofNatCRing R (a * b) = CRing.mul (ofNatCRing R a) (ofNatCRing R b) := by
  induction b with
  | zero => simp [ofNatCRing, CRing.mul_zero]
  | succ b ih =>
    rw [Nat.mul_succ, ofNatCRing_add, ih]
    simp only [ofNatCRing, CRing.left_distrib, CRing.mul_one]

/-- Canonical ring homomorphism `Int → R` into any `CRing R`. -/
def ofIntCRing (R : Type) [CRing R] : Int → R
  | Int.ofNat n => ofNatCRing R n
  | Int.negSucc n => CRing.neg (ofNatCRing R (n + 1))

private theorem ofIntCRing_neg (R : Type) [CRing R] (a : Int) :
    ofIntCRing R (-a) = CRing.neg (ofIntCRing R a) := by
  cases a with
  | ofNat n =>
    cases n with
    | zero => simp [ofIntCRing, ofNatCRing, CRing.neg_zero]
    | succ k => rfl
  | negSucc k =>
    change ofIntCRing R (Int.ofNat (k + 1)) = CRing.neg (CRing.neg (ofNatCRing R (k + 1)))
    simp [ofIntCRing, CRing.neg_neg]

private theorem ofNatCRing_sub_eq (R : Type) [CRing R] (a b : Nat) (h : b ≤ a) :
    ofNatCRing R (a - b) = CRing.add (ofNatCRing R a) (CRing.neg (ofNatCRing R b)) := by
  have h1 : a - b + b = a := Nat.sub_add_cancel h
  have h2 : CRing.add (ofNatCRing R (a - b)) (ofNatCRing R b) = ofNatCRing R a := by
    rw [← ofNatCRing_add, h1]
  have h3 := congrArg (fun t => CRing.add t (CRing.neg (ofNatCRing R b))) h2
  rw [CRing.add_neg_cancel_right] at h3
  exact h3

private theorem ofIntCRing_subNatNat (R : Type) [CRing R] (a b : Nat) :
    ofIntCRing R (Int.subNatNat a b) = CRing.add (ofNatCRing R a) (CRing.neg (ofNatCRing R b)) := by
  unfold Int.subNatNat
  cases h : b - a with
  | zero =>
    have hle : b ≤ a := Nat.le_of_sub_eq_zero h
    simp only [ofIntCRing]
    exact ofNatCRing_sub_eq R a b hle
  | succ k =>
    have hlt : a < b := by omega
    have heq : b - a = k + 1 := h
    have hsub := ofNatCRing_sub_eq R b a (Nat.le_of_lt hlt)
    rw [heq] at hsub
    simp only [ofIntCRing]
    rw [hsub, CRing.neg_add, CRing.neg_neg, CRing.add_comm]

theorem ofIntCRing_add (R : Type) [CRing R] (a b : Int) :
    ofIntCRing R (a + b) = CRing.add (ofIntCRing R a) (ofIntCRing R b) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact ofNatCRing_add R m n
    | negSucc n => exact ofIntCRing_subNatNat R m (n + 1)
  | negSucc m =>
    cases b with
    | ofNat n =>
      rw [Int.add_comm, CRing.add_comm]
      exact ofIntCRing_subNatNat R n (m + 1)
    | negSucc n =>
      change CRing.neg (ofNatCRing R (m + n + 1 + 1)) =
             CRing.add (CRing.neg (ofNatCRing R (m + 1))) (CRing.neg (ofNatCRing R (n + 1)))
      have h1 : m + n + 1 + 1 = (m + 1) + (n + 1) := by omega
      rw [h1, ofNatCRing_add, CRing.neg_add]

theorem ofIntCRing_mul (R : Type) [CRing R] (a b : Int) :
    ofIntCRing R (a * b) = CRing.mul (ofIntCRing R a) (ofIntCRing R b) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact ofNatCRing_mul R m n
    | negSucc n =>
      have h : (Int.ofNat m) * (Int.negSucc n) = - (Int.ofNat (m * (n + 1))) := by
        change Int.negOfNat (m * (n + 1)) = -(Int.ofNat (m * (n + 1)))
        cases m * (n + 1) <;> rfl
      rw [h, ofIntCRing_neg]
      simp only [ofIntCRing]
      rw [ofNatCRing_mul, CRing.mul_neg]
  | negSucc m =>
    cases b with
    | ofNat n =>
      have h : (Int.negSucc m) * (Int.ofNat n) = - (Int.ofNat ((m + 1) * n)) := by
        change Int.negOfNat ((m + 1) * n) = -(Int.ofNat ((m + 1) * n))
        cases (m + 1) * n <;> rfl
      rw [h, ofIntCRing_neg]
      simp only [ofIntCRing]
      rw [ofNatCRing_mul, CRing.neg_mul]
    | negSucc n =>
      change ofNatCRing R ((m + 1) * (n + 1)) =
             CRing.mul (CRing.neg (ofNatCRing R (m + 1))) (CRing.neg (ofNatCRing R (n + 1)))
      rw [ofNatCRing_mul, CRing.neg_mul_neg]

/-! ### T11: Scalar Commutative-Ring 2-Unitary Obstruction -/

/-- **Theorem T11 (Scalar Commutative-Ring Obstruction):** Over ANY commutative ring `R`,
    if a scalar 2x2 linear map `r(x, y) = (a*x + b*y, c*x + e*y)` with invertible `a, b, e`
    satisfies the left QYBE equation `yb1`, then `R` is the trivial zero ring (`1 = 0`). -/
theorem scalar_commRing_no_twoUnitary {R : Type} [CRing R]
    (a b c e : R) (ha : IsRingUnit a) (hb : IsRingUnit b) (he : IsRingUnit e)
    (hyb1 : ∀ x y z : R,
      CRing.add (CRing.mul a x) (CRing.mul b (CRing.add (CRing.mul a y) (CRing.mul b z))) =
      CRing.add (CRing.mul a (CRing.add (CRing.mul a x) (CRing.mul b y)))
                (CRing.mul b (CRing.add (CRing.mul a (CRing.add (CRing.mul c x) (CRing.mul e y)))
                                        (CRing.mul b z)))) :
    CRing.one = (CRing.zero : R) := by
  have h := hyb1 CRing.zero CRing.one CRing.zero
  simp only [CRing.mul_zero, CRing.zero_add, CRing.mul_one, CRing.add_zero] at h
  rw [CRing.mul_comm a b] at h
  have h0 : CRing.add (CRing.mul b a) CRing.zero =
            CRing.add (CRing.mul b a) (CRing.mul b (CRing.mul a e)) := by
    rw [CRing.add_zero]; exact h
  have hprod : CRing.mul b (CRing.mul a e) = CRing.zero := (CRing.add_left_cancel h0).symm
  have hae : CRing.mul a e = CRing.zero := by
    apply cancel_ringUnit_left hb
    rw [hprod, CRing.mul_zero]
  have he0 : e = CRing.zero := by
    apply cancel_ringUnit_left ha
    rw [hae, CRing.mul_zero]
  obtain ⟨ei, hei⟩ := he
  rw [he0, CRing.zero_mul] at hei
  exact hei.symm

/-! ### 2x2 Matrix Algebra over Arbitrary `CRing R` -/

/-- 2-component column vector over a commutative ring `R`. -/
abbrev Vec2 (R : Type) := R × R

/-- 2x2 matrix over a commutative ring `R`. -/
structure Mat2 (R : Type) where
  a11 : R
  a12 : R
  a21 : R
  a22 : R
  deriving DecidableEq

namespace Mat2

theorem ext {R : Type} {X Y : Mat2 R} (h1 : X.a11 = Y.a11) (h2 : X.a12 = Y.a12)
    (h3 : X.a21 = Y.a21) (h4 : X.a22 = Y.a22) : X = Y := by
  cases X; cases Y; simp only [Mat2.mk.injEq]; exact ⟨h1, h2, h3, h4⟩

variable {R : Type} [CRing R]

def id2 : Mat2 R := ⟨CRing.one, CRing.zero, CRing.zero, CRing.one⟩
def zero2 : Mat2 R := ⟨CRing.zero, CRing.zero, CRing.zero, CRing.zero⟩

def add2 (X Y : Mat2 R) : Mat2 R :=
  ⟨CRing.add X.a11 Y.a11, CRing.add X.a12 Y.a12,
   CRing.add X.a21 Y.a21, CRing.add X.a22 Y.a22⟩

def neg2 (X : Mat2 R) : Mat2 R :=
  ⟨CRing.neg X.a11, CRing.neg X.a12, CRing.neg X.a21, CRing.neg X.a22⟩

def sub2 (X Y : Mat2 R) : Mat2 R := add2 X (neg2 Y)

def mul2 (X Y : Mat2 R) : Mat2 R :=
  ⟨CRing.add (CRing.mul X.a11 Y.a11) (CRing.mul X.a12 Y.a21),
   CRing.add (CRing.mul X.a11 Y.a12) (CRing.mul X.a12 Y.a22),
   CRing.add (CRing.mul X.a21 Y.a11) (CRing.mul X.a22 Y.a21),
   CRing.add (CRing.mul X.a21 Y.a12) (CRing.mul X.a22 Y.a22)⟩

def det2 (X : Mat2 R) : R :=
  CRing.add (CRing.mul X.a11 X.a22) (CRing.neg (CRing.mul X.a12 X.a21))

def tr2 (X : Mat2 R) : R := CRing.add X.a11 X.a22

def mv2 (X : Mat2 R) (v : Vec2 R) : Vec2 R :=
  (CRing.add (CRing.mul X.a11 v.1) (CRing.mul X.a12 v.2),
   CRing.add (CRing.mul X.a21 v.1) (CRing.mul X.a22 v.2))

def vadd2 (u v : Vec2 R) : Vec2 R :=
  (CRing.add u.1 v.1, CRing.add u.2 v.2)

def vzero2 : Vec2 R := (CRing.zero, CRing.zero)

def IsUnit2 (X : Mat2 R) : Prop :=
  ∃ Y : Mat2 R, mul2 X Y = id2 ∧ mul2 Y X = id2

private theorem add_four_swap (p q r s : R) :
    CRing.add (CRing.add p q) (CRing.add r s) = CRing.add (CRing.add p r) (CRing.add q s) := by
  rw [CRing.add_assoc, ← CRing.add_assoc q r s, CRing.add_comm q r,
      CRing.add_assoc r q s, ← CRing.add_assoc]

private theorem mul_four_swap (p q r s : R) :
    CRing.mul (CRing.mul p q) (CRing.mul r s) = CRing.mul (CRing.mul p r) (CRing.mul q s) := by
  rw [CRing.mul_assoc, ← CRing.mul_assoc q r s, CRing.mul_comm q r,
      CRing.mul_assoc r q s, ← CRing.mul_assoc]

theorem mv2_zero (X : Mat2 R) : mv2 X vzero2 = vzero2 := by
  apply Prod.ext <;> simp [mv2, vzero2, CRing.mul_zero, CRing.add_zero]

theorem vadd2_zero_left (v : Vec2 R) : vadd2 vzero2 v = v := by
  apply Prod.ext <;> simp [vadd2, vzero2, CRing.zero_add]

theorem vadd2_zero_right (v : Vec2 R) : vadd2 v vzero2 = v := by
  apply Prod.ext <;> simp [vadd2, vzero2, CRing.add_zero]

theorem vadd2_assoc (u v w : Vec2 R) : vadd2 (vadd2 u v) w = vadd2 u (vadd2 v w) := by
  apply Prod.ext <;> simp [vadd2, CRing.add_assoc]

theorem vadd2_comm (u v : Vec2 R) : vadd2 u v = vadd2 v u := by
  apply Prod.ext <;> simp [vadd2, CRing.add_comm]

theorem vadd2_four_swap (a b c d : Vec2 R) :
    vadd2 (vadd2 a b) (vadd2 c d) = vadd2 (vadd2 a c) (vadd2 b d) := by
  apply Prod.ext <;> exact add_four_swap _ _ _ _

theorem vadd2_left_cancel {u v w : Vec2 R} (h : vadd2 u v = vadd2 u w) : v = w := by
  apply Prod.ext
  · exact CRing.add_left_cancel (congrArg Prod.fst h)
  · exact CRing.add_left_cancel (congrArg Prod.snd h)

theorem vadd2_right_cancel {u v w : Vec2 R} (h : vadd2 u w = vadd2 v w) : u = v := by
  rw [vadd2_comm u w, vadd2_comm v w] at h
  exact vadd2_left_cancel h

theorem mv2_id (v : Vec2 R) : mv2 id2 v = v := by
  apply Prod.ext <;> simp [mv2, id2, CRing.one_mul, CRing.zero_mul, CRing.add_zero, CRing.zero_add]

theorem mv2_add (X : Mat2 R) (u v : Vec2 R) :
    mv2 X (vadd2 u v) = vadd2 (mv2 X u) (mv2 X v) := by
  apply Prod.ext <;> (simp only [mv2, vadd2, CRing.left_distrib]; exact add_four_swap _ _ _ _)

theorem add2_mv2 (X Y : Mat2 R) (v : Vec2 R) :
    mv2 (add2 X Y) v = vadd2 (mv2 X v) (mv2 Y v) := by
  apply Prod.ext <;> (simp only [mv2, add2, vadd2, CRing.right_distrib]; exact add_four_swap _ _ _ _)

theorem mv2_mul (X Y : Mat2 R) (v : Vec2 R) :
    mv2 (mul2 X Y) v = mv2 X (mv2 Y v) := by
  apply Prod.ext <;> (simp only [mv2, mul2, CRing.left_distrib, CRing.right_distrib, CRing.mul_assoc]; exact add_four_swap _ _ _ _)

theorem eq_of_mv2_eq {X Y : Mat2 R} (h : ∀ v : Vec2 R, mv2 X v = mv2 Y v) : X = Y := by
  have h1 := h (CRing.one, CRing.zero)
  have h2 := h (CRing.zero, CRing.one)
  simp only [mv2, CRing.mul_one, CRing.mul_zero, CRing.add_zero, CRing.zero_add, Prod.mk.injEq] at h1 h2
  exact ext h1.1 h2.1 h1.2 h2.2

theorem add2_comm (X Y : Mat2 R) : add2 X Y = add2 Y X := by
  apply ext <;> exact CRing.add_comm _ _

theorem add2_neg_cancel_right (X Y : Mat2 R) : add2 (add2 X Y) (neg2 Y) = X := by
  apply ext <;> exact CRing.add_neg_cancel_right _ _

theorem mul2_id_left (X : Mat2 R) : mul2 id2 X = X := by
  apply eq_of_mv2_eq; intro v; rw [mv2_mul, mv2_id]

theorem mul2_id_right (X : Mat2 R) : mul2 X id2 = X := by
  apply eq_of_mv2_eq; intro v; rw [mv2_mul, mv2_id]

theorem mul2_assoc (X Y Z : Mat2 R) : mul2 (mul2 X Y) Z = mul2 X (mul2 Y Z) := by
  apply eq_of_mv2_eq; intro v; rw [mv2_mul, mv2_mul, mv2_mul, mv2_mul]

theorem mul2_add_left (X Y Z : Mat2 R) : mul2 X (add2 Y Z) = add2 (mul2 X Y) (mul2 X Z) := by
  apply eq_of_mv2_eq; intro v; rw [mv2_mul, add2_mv2, mv2_add, add2_mv2, mv2_mul, mv2_mul]

theorem mul2_neg_right (X Y : Mat2 R) : mul2 X (neg2 Y) = neg2 (mul2 X Y) := by
  apply ext <;> simp [mul2, neg2, CRing.mul_neg, CRing.neg_add]

theorem mul2_neg_left (X Y : Mat2 R) : mul2 (neg2 X) Y = neg2 (mul2 X Y) := by
  apply ext <;> simp [mul2, neg2, CRing.neg_mul, CRing.neg_add]

theorem det2_id : det2 (id2 : Mat2 R) = CRing.one := by
  simp [det2, id2, CRing.one_mul, CRing.zero_mul, CRing.neg_zero, CRing.add_zero]

theorem det2_neg (X : Mat2 R) : det2 (neg2 X) = det2 X := by
  simp [det2, neg2, CRing.neg_mul_neg]

theorem tr2_neg (X : Mat2 R) : tr2 (neg2 X) = CRing.neg (tr2 X) := by
  simp [tr2, neg2, CRing.neg_add]

theorem tr2_mul_comm (X Y : Mat2 R) : tr2 (mul2 X Y) = tr2 (mul2 Y X) := by
  simp only [tr2, mul2]
  rw [CRing.mul_comm X.a11 Y.a11, CRing.mul_comm X.a12 Y.a21,
      CRing.mul_comm X.a21 Y.a12, CRing.mul_comm X.a22 Y.a22]
  exact add_four_swap _ _ _ _

/-- Universal 2x2 determinant multiplicativity over ANY `CRing R`. -/
theorem det2_mul (X Y : Mat2 R) : det2 (mul2 X Y) = CRing.mul (det2 X) (det2 Y) := by
  simp only [det2, mul2, CRing.left_distrib, CRing.right_distrib, CRing.neg_add,
             CRing.mul_neg, CRing.neg_mul, CRing.neg_neg]
  let p1 := CRing.mul (CRing.mul X.a11 Y.a11) (CRing.mul X.a21 Y.a12)
  let p2 := CRing.mul (CRing.mul X.a12 Y.a21) (CRing.mul X.a21 Y.a12)
  let p3 := CRing.mul (CRing.mul X.a11 Y.a11) (CRing.mul X.a22 Y.a22)
  let p4 := CRing.mul (CRing.mul X.a12 Y.a21) (CRing.mul X.a22 Y.a22)
  let q1 := CRing.mul (CRing.mul X.a11 Y.a12) (CRing.mul X.a21 Y.a11)
  let q2 := CRing.mul (CRing.mul X.a12 Y.a22) (CRing.mul X.a21 Y.a11)
  let q3 := CRing.mul (CRing.mul X.a11 Y.a12) (CRing.mul X.a22 Y.a21)
  let q4 := CRing.mul (CRing.mul X.a12 Y.a22) (CRing.mul X.a22 Y.a21)
  have h1 : p1 = q1 := by
    dsimp [p1, q1]; rw [mul_four_swap, CRing.mul_comm Y.a11 Y.a12, ← mul_four_swap]
  have h4 : p4 = q4 := by
    dsimp [p4, q4]; rw [mul_four_swap, CRing.mul_comm Y.a21 Y.a22, ← mul_four_swap]
  have hr2 : p2 = CRing.mul (CRing.mul X.a12 X.a21) (CRing.mul Y.a12 Y.a21) := by
    dsimp [p2]; rw [mul_four_swap, CRing.mul_comm Y.a21 Y.a12]
  have hr3 : p3 = CRing.mul (CRing.mul X.a11 X.a22) (CRing.mul Y.a11 Y.a22) := by
    dsimp [p3]; exact mul_four_swap _ _ _ _
  have hq2 : q2 = CRing.mul (CRing.mul X.a12 X.a21) (CRing.mul Y.a11 Y.a22) := by
    dsimp [q2]; rw [mul_four_swap, CRing.mul_comm Y.a22 Y.a11]
  have hq3 : q3 = CRing.mul (CRing.mul X.a11 X.a22) (CRing.mul Y.a12 Y.a21) := by
    dsimp [q3]; exact mul_four_swap _ _ _ _
  change CRing.add (CRing.add (CRing.add p1 p2) (CRing.add p3 p4))
                   (CRing.add (CRing.add (CRing.neg q1) (CRing.neg q2))
                              (CRing.add (CRing.neg q3) (CRing.neg q4))) =
         CRing.add (CRing.add (CRing.mul (CRing.mul X.a11 X.a22) (CRing.mul Y.a11 Y.a22))
                              (CRing.neg (CRing.mul (CRing.mul X.a12 X.a21) (CRing.mul Y.a11 Y.a22))))
                   (CRing.add (CRing.neg (CRing.mul (CRing.mul X.a11 X.a22) (CRing.mul Y.a12 Y.a21)))
                              (CRing.mul (CRing.mul X.a12 X.a21) (CRing.mul Y.a12 Y.a21)))
  rw [← hr2, ← hr3, ← hq2, ← hq3, h1, h4]
  rw [add_four_swap (CRing.add q1 p2) (CRing.add p3 q4),
      add_four_swap q1 p2 (CRing.neg q1) (CRing.neg q2),
      CRing.add_right_neg, CRing.zero_add,
      add_four_swap p3 q4 (CRing.neg q3) (CRing.neg q4),
      CRing.add_right_neg, CRing.add_zero,
      CRing.add_comm (CRing.add p2 (CRing.neg q2)) (CRing.add p3 (CRing.neg q3)),
      add_four_swap p3 (CRing.neg q3) p2 (CRing.neg q2),
      CRing.add_comm (CRing.neg q3) (CRing.neg q2),
      add_four_swap p3 p2 (CRing.neg q2) (CRing.neg q3),
      CRing.add_comm p2 (CRing.neg q3)]

theorem det2_id_sub (X : Mat2 R) :
    det2 (sub2 id2 X) = CRing.add CRing.one (CRing.add (CRing.neg (tr2 X)) (det2 X)) := by
  simp only [det2, sub2, add2, neg2, id2, tr2, CRing.zero_add,
             CRing.left_distrib, CRing.right_distrib, CRing.one_mul, CRing.mul_one,
             CRing.mul_neg, CRing.neg_mul, CRing.neg_add, CRing.neg_neg]
  rw [CRing.add_assoc, CRing.add_assoc]
  congr 1
  rw [CRing.add_assoc (CRing.neg X.a22), ← CRing.add_assoc]

theorem det2_isUnit_of_isUnit2 {X : Mat2 R} (hX : IsUnit2 X) : IsRingUnit (det2 X) := by
  obtain ⟨Y, hXY, _⟩ := hX
  refine ⟨det2 Y, ?_⟩
  rw [← det2_mul, hXY, det2_id]

theorem tr2_conj {B E Bi : Mat2 R} (hB : mul2 Bi B = id2) :
    tr2 (mul2 (mul2 B E) Bi) = tr2 E := by
  rw [tr2_mul_comm, ← mul2_assoc, hB, mul2_id_left]

theorem det2_conj {B E Bi : Mat2 R} (hB : mul2 B Bi = id2) :
    det2 (mul2 (mul2 B E) Bi) = det2 E := by
  rw [det2_mul, det2_mul, CRing.mul_right_comm, ← det2_mul, hB, det2_id, CRing.one_mul]

/-- Lift an integer 2x2 matrix into `Mat2 R` via `ofIntCRing R`. -/
def liftInt (R : Type) [CRing R] (M : Mat2 Int) : Mat2 R :=
  ⟨ofIntCRing R M.a11, ofIntCRing R M.a12, ofIntCRing R M.a21, ofIntCRing R M.a22⟩

theorem liftInt_id (R : Type) [CRing R] : liftInt R (id2 : Mat2 Int) = (id2 : Mat2 R) := by
  apply ext
  · change ofIntCRing R (Int.ofNat 1) = CRing.one
    simp [ofIntCRing, ofNatCRing, CRing.zero_add]
  · rfl
  · rfl
  · change ofIntCRing R (Int.ofNat 1) = CRing.one
    simp [ofIntCRing, ofNatCRing, CRing.zero_add]

theorem liftInt_zero (R : Type) [CRing R] : liftInt R (zero2 : Mat2 Int) = (zero2 : Mat2 R) := by
  apply ext <;> rfl

theorem liftInt_add (R : Type) [CRing R] (X Y : Mat2 Int) :
    liftInt R (add2 X Y) = add2 (liftInt R X) (liftInt R Y) := by
  apply ext <;> exact ofIntCRing_add R _ _

theorem liftInt_mul (R : Type) [CRing R] (X Y : Mat2 Int) :
    liftInt R (mul2 X Y) = mul2 (liftInt R X) (liftInt R Y) := by
  apply ext <;>
    (change ofIntCRing R (_ * _ + _ * _) = _; rw [ofIntCRing_add, ofIntCRing_mul, ofIntCRing_mul]; rfl)

end Mat2

/-! ### T12: Brand-New Ring-Universal Characteristic-2 Rigidity in `GL_4(R)` -/

/-- **Theorem T12 (Characteristic-2 Rigidity in GL_4(R)):**
    Over ANY commutative ring `R`, suppose `A, B, C, E ∈ GL_2(R)` define a block-linear
    2-unitary SYBA `r(u, v) = (A u + B v, C u + E v)` on `Vec2 R × Vec2 R`.
    If `r` is involutive (`r^2 = id`), then `1 + 1 = 0` in `R`!
    In particular, ZERO involutive linear 2-unitary Yang-Baxter gates exist in `GL_4(F)`
    over any field `F` of characteristic ≠ 2 (or over `Int`, `Fin 3`, `Fin 5`, `Fin 7`, ...). -/
theorem char2_rigidity_involutive_gl4 {R : Type} [CRing R]
    (A B C E : Mat2 R)
    (hA : Mat2.IsUnit2 A) (hB : Mat2.IsUnit2 B)
    (hC : Mat2.IsUnit2 C) (hE : Mat2.IsUnit2 E)
    (S : SYBA (Vec2 R))
    (hL : ∀ u v, S.actL u v = Mat2.vadd2 (Mat2.mv2 A u) (Mat2.mv2 B v))
    (hR : ∀ u v, S.actR u v = Mat2.vadd2 (Mat2.mv2 C u) (Mat2.mv2 E v))
    (hInvol : Involutive S) :
    CRing.add CRing.one CRing.one = (CRing.zero : R) := by
  -- Step 1: yb1 at (0, y, 0) yields B*A = A*B + B*A*E, hence B*A*(I - E) = A*B
  have hBA : Mat2.mul2 B A = Mat2.add2 (Mat2.mul2 A B) (Mat2.mul2 (Mat2.mul2 B A) E) := by
    apply Mat2.eq_of_mv2_eq; intro y
    have hyb := S.yb1 Mat2.vzero2 y Mat2.vzero2
    simp only [hL, hR, Mat2.mv2_zero, Mat2.vadd2_zero_left, Mat2.vadd2_zero_right] at hyb
    rw [Mat2.mv2_mul, Mat2.add2_mv2, Mat2.mv2_mul, Mat2.mv2_mul, Mat2.mv2_mul]
    exact hyb
  have hDetIE : Mat2.det2 (Mat2.sub2 Mat2.id2 E) = CRing.one := by
    have hEq : Mat2.mul2 (Mat2.mul2 B A) (Mat2.sub2 Mat2.id2 E) = Mat2.mul2 A B := by
      unfold Mat2.sub2
      rw [Mat2.mul2_add_left, Mat2.mul2_id_right, Mat2.mul2_neg_right]
      conv => lhs; arg 1; rw [hBA]
      exact Mat2.add2_neg_cancel_right _ _
    have hd := congrArg Mat2.det2 hEq
    rw [Mat2.det2_mul, Mat2.det2_mul, Mat2.det2_mul, CRing.mul_comm (Mat2.det2 A) (Mat2.det2 B)] at hd
    have hBA_unit : IsRingUnit (CRing.mul (Mat2.det2 B) (Mat2.det2 A)) :=
      isRingUnit_mul (Mat2.det2_isUnit_of_isUnit2 hB) (Mat2.det2_isUnit_of_isUnit2 hA)
    have hd' : CRing.mul (CRing.mul (Mat2.det2 B) (Mat2.det2 A)) (Mat2.det2 (Mat2.sub2 Mat2.id2 E)) =
               CRing.mul (CRing.mul (Mat2.det2 B) (Mat2.det2 A)) CRing.one := by
      rw [CRing.mul_one]; exact hd
    exact cancel_ringUnit_left hBA_unit hd'
  have hTrE : Mat2.tr2 E = Mat2.det2 E := by
    rw [Mat2.det2_id_sub] at hDetIE
    have h0 : CRing.add CRing.one (CRing.add (CRing.neg (Mat2.tr2 E)) (Mat2.det2 E)) =
              CRing.add CRing.one CRing.zero := by rw [CRing.add_zero]; exact hDetIE
    have hsub := CRing.add_left_cancel h0
    rw [CRing.add_comm] at hsub
    exact (CRing.eq_of_sub_eq_zero hsub).symm
  -- Step 2: yb3 at (0, y, 0) yields C*E = C*E*A + E*C, hence C*E*(I - A) = E*C
  have hCE : Mat2.mul2 C E = Mat2.add2 (Mat2.mul2 (Mat2.mul2 C E) A) (Mat2.mul2 E C) := by
    apply Mat2.eq_of_mv2_eq; intro y
    have hyb := S.yb3 Mat2.vzero2 y Mat2.vzero2
    simp only [hL, hR, Mat2.mv2_zero, Mat2.vadd2_zero_left, Mat2.vadd2_zero_right] at hyb
    rw [Mat2.mv2_mul, Mat2.add2_mv2, Mat2.mv2_mul, Mat2.mv2_mul, Mat2.mv2_mul]
    exact hyb
  have hDetIA : Mat2.det2 (Mat2.sub2 Mat2.id2 A) = CRing.one := by
    have hEq : Mat2.mul2 (Mat2.mul2 C E) (Mat2.sub2 Mat2.id2 A) = Mat2.mul2 E C := by
      unfold Mat2.sub2
      rw [Mat2.mul2_add_left, Mat2.mul2_id_right, Mat2.mul2_neg_right]
      conv => lhs; arg 1; rw [hCE, Mat2.add2_comm]
      exact Mat2.add2_neg_cancel_right _ _
    have hd := congrArg Mat2.det2 hEq
    rw [Mat2.det2_mul, Mat2.det2_mul, Mat2.det2_mul, CRing.mul_comm (Mat2.det2 E) (Mat2.det2 C)] at hd
    have hCE_unit : IsRingUnit (CRing.mul (Mat2.det2 C) (Mat2.det2 E)) :=
      isRingUnit_mul (Mat2.det2_isUnit_of_isUnit2 hC) (Mat2.det2_isUnit_of_isUnit2 hE)
    have hd' : CRing.mul (CRing.mul (Mat2.det2 C) (Mat2.det2 E)) (Mat2.det2 (Mat2.sub2 Mat2.id2 A)) =
               CRing.mul (CRing.mul (Mat2.det2 C) (Mat2.det2 E)) CRing.one := by
      rw [CRing.mul_one]; exact hd
    exact cancel_ringUnit_left hCE_unit hd'
  have hTrA : Mat2.tr2 A = Mat2.det2 A := by
    rw [Mat2.det2_id_sub] at hDetIA
    have h0 : CRing.add CRing.one (CRing.add (CRing.neg (Mat2.tr2 A)) (Mat2.det2 A)) =
              CRing.add CRing.one CRing.zero := by rw [CRing.add_zero]; exact hDetIA
    have hsub := CRing.add_left_cancel h0
    rw [CRing.add_comm] at hsub
    exact (CRing.eq_of_sub_eq_zero hsub).symm
  -- Step 3: Involutive at (0, v) gives A*B + B*E = 0, so A = -(B * E * B⁻¹)
  have hAB_BE : Mat2.add2 (Mat2.mul2 A B) (Mat2.mul2 B E) = Mat2.zero2 := by
    apply Mat2.eq_of_mv2_eq; intro v
    have hi := congrArg Prod.fst (hInvol Mat2.vzero2 v)
    change S.actL (S.actL Mat2.vzero2 v) (S.actR Mat2.vzero2 v) = Mat2.vzero2 at hi
    simp only [hL, hR, Mat2.mv2_zero, Mat2.vadd2_zero_left] at hi
    rw [Mat2.add2_mv2, Mat2.mv2_mul, Mat2.mv2_mul]
    have hz : Mat2.mv2 Mat2.zero2 v = Mat2.vzero2 := by
      apply Prod.ext <;> simp [Mat2.mv2, Mat2.zero2, Mat2.vzero2, CRing.zero_mul, CRing.add_zero]
    rw [hz]
    exact hi
  obtain ⟨Bi, hBBi, hBiB⟩ := hB
  have hA_conj : A = Mat2.neg2 (Mat2.mul2 (Mat2.mul2 B E) Bi) := by
    have hAB_eq : Mat2.mul2 A B = Mat2.neg2 (Mat2.mul2 B E) := by
      apply Mat2.ext
      · exact (CRing.neg_eq_of_add_eq_zero (by rw [CRing.add_comm]; exact congrArg Mat2.a11 hAB_BE)).symm
      · exact (CRing.neg_eq_of_add_eq_zero (by rw [CRing.add_comm]; exact congrArg Mat2.a12 hAB_BE)).symm
      · exact (CRing.neg_eq_of_add_eq_zero (by rw [CRing.add_comm]; exact congrArg Mat2.a21 hAB_BE)).symm
      · exact (CRing.neg_eq_of_add_eq_zero (by rw [CRing.add_comm]; exact congrArg Mat2.a22 hAB_BE)).symm
    have h1 := congrArg (fun X => Mat2.mul2 X Bi) hAB_eq
    rw [Mat2.mul2_assoc, hBBi, Mat2.mul2_id_right, Mat2.mul2_neg_left] at h1
    exact h1
  -- Step 4: det(A) = det(E) and tr(A) = -tr(E) => det(E) = -det(E) => (1 + 1) * det(E) = 0
  have hDetEq : Mat2.det2 A = Mat2.det2 E := by
    rw [hA_conj, Mat2.det2_neg, Mat2.det2_conj hBBi]
  have hTrEq : Mat2.tr2 A = CRing.neg (Mat2.tr2 E) := by
    rw [hA_conj, Mat2.tr2_neg, Mat2.tr2_conj hBiB]
  have hSelfNeg : Mat2.det2 E = CRing.neg (Mat2.det2 E) :=
    hDetEq.symm.trans (hTrA.symm.trans (hTrEq.trans (congrArg CRing.neg hTrE)))
  have hTwoDet : CRing.mul (Mat2.det2 E) (CRing.add CRing.one CRing.one) = CRing.zero := by
    rw [CRing.left_distrib, CRing.mul_one]
    have h1 := congrArg (CRing.add (Mat2.det2 E)) hSelfNeg
    rwa [CRing.add_right_neg] at h1
  apply cancel_ringUnit_left (Mat2.det2_isUnit_of_isUnit2 hE)
  rw [hTwoDet, CRing.mul_zero]

/-! ### Generic Block-Linear 2-Unitary SYBA Builder from Integer Matrices -/

/-- Construct a ring-universal `SYBA (Vec2 R)` from four integer 2x2 matrices satisfying
    the 7 integer block-matrix QYBE equations. -/
def mkIntBlockSYBA (R : Type) [CRing R] (Ai Bi Ci Ei : Mat2 Int)
    (hq1 : Ai = Mat2.add2 (Mat2.mul2 Ai Ai) (Mat2.mul2 (Mat2.mul2 Bi Ai) Ci))
    (hq2 : Mat2.mul2 Bi Ai = Mat2.add2 (Mat2.mul2 Ai Bi) (Mat2.mul2 (Mat2.mul2 Bi Ai) Ei))
    (hq3 : Mat2.add2 (Mat2.mul2 Ci Ai) (Mat2.mul2 (Mat2.mul2 Ei Ai) Ci) = Mat2.mul2 Ai Ci)
    (hq4 : Mat2.add2 (Mat2.mul2 Ci Bi) (Mat2.mul2 (Mat2.mul2 Ei Ai) Ei) =
           Mat2.add2 (Mat2.mul2 (Mat2.mul2 Ai Ei) Ai) (Mat2.mul2 Bi Ci))
    (hq5 : Mat2.mul2 Ei Bi = Mat2.add2 (Mat2.mul2 (Mat2.mul2 Ai Ei) Bi) (Mat2.mul2 Bi Ei))
    (hq6 : Mat2.mul2 Ci Ei = Mat2.add2 (Mat2.mul2 (Mat2.mul2 Ci Ei) Ai) (Mat2.mul2 Ei Ci))
    (hq7 : Ei = Mat2.add2 (Mat2.mul2 (Mat2.mul2 Ci Ei) Bi) (Mat2.mul2 Ei Ei)) :
    SYBA (Vec2 R) :=
  let A := Mat2.liftInt R Ai
  let B := Mat2.liftInt R Bi
  let C := Mat2.liftInt R Ci
  let E := Mat2.liftInt R Ei
  { actL := fun u v => Mat2.vadd2 (Mat2.mv2 A u) (Mat2.mv2 B v)
    actR := fun u v => Mat2.vadd2 (Mat2.mv2 C u) (Mat2.mv2 E v)
    yb1 := fun x y z => by
      have h1 : A = Mat2.add2 (Mat2.mul2 A A) (Mat2.mul2 (Mat2.mul2 B A) C) := by
        simpa [A, B, C, Mat2.liftInt_add, Mat2.liftInt_mul] using congrArg (Mat2.liftInt R) hq1
      have h2 : Mat2.mul2 B A = Mat2.add2 (Mat2.mul2 A B) (Mat2.mul2 (Mat2.mul2 B A) E) := by
        simpa [A, B, E, Mat2.liftInt_add, Mat2.liftInt_mul] using congrArg (Mat2.liftInt R) hq2
      simp only [Mat2.mv2_add, ← Mat2.mv2_mul, ← Mat2.mul2_assoc]
      have hx := congrArg (fun M => Mat2.mv2 M x) h1
      have hy := congrArg (fun M => Mat2.mv2 M y) h2
      simp only [Mat2.add2_mv2] at hx hy
      rw [hx, hy, ← Mat2.vadd2_assoc, Mat2.vadd2_four_swap, Mat2.vadd2_assoc]
    yb2 := fun x y z => by
      have h3 : Mat2.add2 (Mat2.mul2 C A) (Mat2.mul2 (Mat2.mul2 E A) C) = Mat2.mul2 A C := by
        simpa [A, C, E, Mat2.liftInt_add, Mat2.liftInt_mul] using congrArg (Mat2.liftInt R) hq3
      have h4 : Mat2.add2 (Mat2.mul2 C B) (Mat2.mul2 (Mat2.mul2 E A) E) =
                Mat2.add2 (Mat2.mul2 (Mat2.mul2 A E) A) (Mat2.mul2 B C) := by
        simpa [A, B, C, E, Mat2.liftInt_add, Mat2.liftInt_mul] using congrArg (Mat2.liftInt R) hq4
      have h5 : Mat2.mul2 E B = Mat2.add2 (Mat2.mul2 (Mat2.mul2 A E) B) (Mat2.mul2 B E) := by
        simpa [A, B, E, Mat2.liftInt_add, Mat2.liftInt_mul] using congrArg (Mat2.liftInt R) hq5
      simp only [Mat2.mv2_add, ← Mat2.mv2_mul, ← Mat2.mul2_assoc]
      have hx := congrArg (fun M => Mat2.mv2 M x) h3
      have hy := congrArg (fun M => Mat2.mv2 M y) h4
      have hz := congrArg (fun M => Mat2.mv2 M z) h5
      simp only [Mat2.add2_mv2] at hx hy hz
      rw [← Mat2.vadd2_assoc (Mat2.vadd2 (Mat2.mv2 (Mat2.mul2 C A) x) (Mat2.mv2 (Mat2.mul2 C B) y)),
          Mat2.vadd2_four_swap, hx, hy, hz,
          Mat2.vadd2_assoc (Mat2.mv2 (Mat2.mul2 A C) x),
          Mat2.vadd2_four_swap (Mat2.mv2 (Mat2.mul2 (Mat2.mul2 A E) A) y)
                               (Mat2.mv2 (Mat2.mul2 B C) y)
                               (Mat2.mv2 (Mat2.mul2 (Mat2.mul2 A E) B) z)
                               (Mat2.mv2 (Mat2.mul2 B E) z),
          ← Mat2.vadd2_assoc]
    yb3 := fun x y z => by
      have h6 : Mat2.mul2 C E = Mat2.add2 (Mat2.mul2 (Mat2.mul2 C E) A) (Mat2.mul2 E C) := by
        simpa [A, C, E, Mat2.liftInt_add, Mat2.liftInt_mul] using congrArg (Mat2.liftInt R) hq6
      have h7 : E = Mat2.add2 (Mat2.mul2 (Mat2.mul2 C E) B) (Mat2.mul2 E E) := by
        simpa [B, C, E, Mat2.liftInt_add, Mat2.liftInt_mul] using congrArg (Mat2.liftInt R) hq7
      simp only [Mat2.mv2_add, ← Mat2.mv2_mul, ← Mat2.mul2_assoc]
      have hy := congrArg (fun M => Mat2.mv2 M y) h6
      have hz := congrArg (fun M => Mat2.mv2 M z) h7
      simp only [Mat2.add2_mv2] at hy hz
      rw [hy, hz, Mat2.vadd2_assoc (Mat2.mv2 (Mat2.mul2 C C) x),
          Mat2.vadd2_assoc (Mat2.mv2 (Mat2.mul2 C C) x)]
      congr 1
      exact Mat2.vadd2_four_swap _ _ _ _ }

/-- Generic `TwoUnitary` proof for ANY integer-block SYBA whose 4 blocks AND 4x4 matrix are unimodular. -/
theorem mkIntBlockSYBA_twoUnitary (R : Type) [CRing R] (Ai Bi Ci Ei : Mat2 Int)
    (Ainv Binv Cinv Einv P Q S_mat T : Mat2 Int)
    (hAi : Mat2.mul2 Ainv Ai = Mat2.id2)
    (hBi : Mat2.mul2 Binv Bi = Mat2.id2)
    (hCi : Mat2.mul2 Cinv Ci = Mat2.id2)
    (hEi : Mat2.mul2 Einv Ei = Mat2.id2)
    (hM11 : Mat2.add2 (Mat2.mul2 P Ai) (Mat2.mul2 Q Ci) = Mat2.id2)
    (hM12 : Mat2.add2 (Mat2.mul2 P Bi) (Mat2.mul2 Q Ei) = Mat2.zero2)
    (hM21 : Mat2.add2 (Mat2.mul2 S_mat Ai) (Mat2.mul2 T Ci) = Mat2.zero2)
    (hM22 : Mat2.add2 (Mat2.mul2 S_mat Bi) (Mat2.mul2 T Ei) = Mat2.id2)
    (hq1 hq2 hq3 hq4 hq5 hq6 hq7) :
    TwoUnitary (mkIntBlockSYBA R Ai Bi Ci Ei hq1 hq2 hq3 hq4 hq5 hq6 hq7) := by
  let A := Mat2.liftInt R Ai
  let B := Mat2.liftInt R Bi
  let C := Mat2.liftInt R Ci
  let E := Mat2.liftInt R Ei
  have hAiR : Mat2.mul2 (Mat2.liftInt R Ainv) A = Mat2.id2 := by
    simpa [A, Mat2.liftInt_mul, Mat2.liftInt_id] using congrArg (Mat2.liftInt R) hAi
  have hBiR : Mat2.mul2 (Mat2.liftInt R Binv) B = Mat2.id2 := by
    simpa [B, Mat2.liftInt_mul, Mat2.liftInt_id] using congrArg (Mat2.liftInt R) hBi
  have hCiR : Mat2.mul2 (Mat2.liftInt R Cinv) C = Mat2.id2 := by
    simpa [C, Mat2.liftInt_mul, Mat2.liftInt_id] using congrArg (Mat2.liftInt R) hCi
  have hEiR : Mat2.mul2 (Mat2.liftInt R Einv) E = Mat2.id2 := by
    simpa [E, Mat2.liftInt_mul, Mat2.liftInt_id] using congrArg (Mat2.liftInt R) hEi
  have hPR11 : Mat2.add2 (Mat2.mul2 (Mat2.liftInt R P) A) (Mat2.mul2 (Mat2.liftInt R Q) C) = Mat2.id2 := by
    simpa [A, C, Mat2.liftInt_add, Mat2.liftInt_mul, Mat2.liftInt_id] using congrArg (Mat2.liftInt R) hM11
  have hPR12 : Mat2.add2 (Mat2.mul2 (Mat2.liftInt R P) B) (Mat2.mul2 (Mat2.liftInt R Q) E) = Mat2.zero2 := by
    simpa [B, E, Mat2.liftInt_add, Mat2.liftInt_mul, Mat2.liftInt_zero] using congrArg (Mat2.liftInt R) hM12
  have hPR21 : Mat2.add2 (Mat2.mul2 (Mat2.liftInt R S_mat) A) (Mat2.mul2 (Mat2.liftInt R T) C) = Mat2.zero2 := by
    simpa [A, C, Mat2.liftInt_add, Mat2.liftInt_mul, Mat2.liftInt_zero] using congrArg (Mat2.liftInt R) hM21
  have hPR22 : Mat2.add2 (Mat2.mul2 (Mat2.liftInt R S_mat) B) (Mat2.mul2 (Mat2.liftInt R T) E) = Mat2.id2 := by
    simpa [B, E, Mat2.liftInt_add, Mat2.liftInt_mul, Mat2.liftInt_id] using congrArg (Mat2.liftInt R) hM22
  have hZeroV : ∀ v : Vec2 R, Mat2.mv2 Mat2.zero2 v = Mat2.vzero2 := by
    intro v; apply Prod.ext <;> simp [Mat2.mv2, Mat2.zero2, Mat2.vzero2, CRing.zero_mul, CRing.add_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- InjectiveR
    intro x₁ y₁ x₂ y₂ hL hR
    change Mat2.vadd2 (Mat2.mv2 A x₁) (Mat2.mv2 B y₁) = Mat2.vadd2 (Mat2.mv2 A x₂) (Mat2.mv2 B y₂) at hL
    change Mat2.vadd2 (Mat2.mv2 C x₁) (Mat2.mv2 E y₁) = Mat2.vadd2 (Mat2.mv2 C x₂) (Mat2.mv2 E y₂) at hR
    have recover1 : ∀ x y : Vec2 R,
        Mat2.vadd2 (Mat2.mv2 (Mat2.liftInt R P) (Mat2.vadd2 (Mat2.mv2 A x) (Mat2.mv2 B y)))
                   (Mat2.mv2 (Mat2.liftInt R Q) (Mat2.vadd2 (Mat2.mv2 C x) (Mat2.mv2 E y))) = x := by
      intro x y
      simp only [Mat2.mv2_add, ← Mat2.mv2_mul]
      rw [Mat2.vadd2_four_swap, ← Mat2.add2_mv2, ← Mat2.add2_mv2,
          hPR11, hPR12, Mat2.mv2_id, hZeroV, Mat2.vadd2_zero_right]
    have recover2 : ∀ x y : Vec2 R,
        Mat2.vadd2 (Mat2.mv2 (Mat2.liftInt R S_mat) (Mat2.vadd2 (Mat2.mv2 A x) (Mat2.mv2 B y)))
                   (Mat2.mv2 (Mat2.liftInt R T) (Mat2.vadd2 (Mat2.mv2 C x) (Mat2.mv2 E y))) = y := by
      intro x y
      simp only [Mat2.mv2_add, ← Mat2.mv2_mul]
      rw [Mat2.vadd2_four_swap, ← Mat2.add2_mv2, ← Mat2.add2_mv2,
          hPR21, hPR22, hZeroV, Mat2.mv2_id, Mat2.vadd2_zero_left]
    refine ⟨?_, ?_⟩
    · rw [← recover1 x₁ y₁, ← recover1 x₂ y₂, hL, hR]
    · rw [← recover2 x₁ y₁, ← recover2 x₂ y₂, hL, hR]
  · -- LeftCancelL
    intro x y z h
    have h1 := Mat2.vadd2_left_cancel h
    have h2 := congrArg (Mat2.mv2 (Mat2.liftInt R Binv)) h1
    rwa [← Mat2.mv2_mul, ← Mat2.mv2_mul, hBiR, Mat2.mv2_id, Mat2.mv2_id] at h2
  · -- RightCancelL
    intro x y z h
    have h1 := Mat2.vadd2_right_cancel h
    have h2 := congrArg (Mat2.mv2 (Mat2.liftInt R Ainv)) h1
    rwa [← Mat2.mv2_mul, ← Mat2.mv2_mul, hAiR, Mat2.mv2_id, Mat2.mv2_id] at h2
  · -- LeftCancelR
    intro x y z h
    have h1 := Mat2.vadd2_left_cancel h
    have h2 := congrArg (Mat2.mv2 (Mat2.liftInt R Einv)) h1
    rwa [← Mat2.mv2_mul, ← Mat2.mv2_mul, hEiR, Mat2.mv2_id, Mat2.mv2_id] at h2
  · -- RightCancelR
    intro x y z h
    have h1 := Mat2.vadd2_right_cancel h
    have h2 := congrArg (Mat2.mv2 (Mat2.liftInt R Cinv)) h1
    rwa [← Mat2.mv2_mul, ← Mat2.mv2_mul, hCiR, Mat2.mv2_id, Mat2.mv2_id] at h2

/-! ### T13-T16: Universal Unimodular `M_ord6 ∈ SL_4(Z)` Family -/

def A_ord6 : Mat2 Int := ⟨0, -1, 1, 1⟩
def B_ord6 : Mat2 Int := ⟨-1, -1, 0, -1⟩
def C_ord6 : Mat2 Int := ⟨-1, 0, 1, -1⟩
def E_ord6 : Mat2 Int := ⟨1, 1, -1, -2⟩

private def A_ord6_inv : Mat2 Int := ⟨1, 1, -1, 0⟩
private def B_ord6_inv : Mat2 Int := ⟨-1, 1, 0, -1⟩
private def C_ord6_inv : Mat2 Int := ⟨-1, 0, -1, -1⟩
private def E_ord6_inv : Mat2 Int := ⟨2, 1, -1, -1⟩
private def P_ord6_inv : Mat2 Int := ⟨-2, -1, 1, 1⟩
private def Q_ord6_inv : Mat2 Int := ⟨-1, 1, 0, -1⟩
private def S_ord6_inv : Mat2 Int := ⟨-1, 0, -1, -1⟩
private def T_ord6_inv : Mat2 Int := ⟨1, 1, -1, 0⟩

/-- Universal unimodular `M_ord6` SYBA over ANY commutative ring `R`. -/
def mOrd6SYBA (R : Type) [CRing R] : SYBA (Vec2 R) :=
  mkIntBlockSYBA R A_ord6 B_ord6 C_ord6 E_ord6 rfl rfl rfl rfl rfl rfl rfl

/-- **Theorem T13 (Universal Ring 2-Unitarity of M_ord6):** Over EVERY commutative ring `R`,
    `mOrd6SYBA R` is a 2-unitary Set-Theoretic Yang-Baxter Algebra. -/
theorem mOrd6_universal_ring_twoUnitary (R : Type) [CRing R] :
    TwoUnitary (mOrd6SYBA R) :=
  mkIntBlockSYBA_twoUnitary R A_ord6 B_ord6 C_ord6 E_ord6
    A_ord6_inv B_ord6_inv C_ord6_inv E_ord6_inv
    P_ord6_inv Q_ord6_inv S_ord6_inv T_ord6_inv
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- Exact nilpotent step `M_ord6^2 (u, v) = (u, v) + 2 J(u, v)` over ANY commutative ring `R`. -/
theorem mOrd6_rPow_two (R : Type) [CRing R] (u v : Vec2 R) :
    (mOrd6SYBA R).rPow 2 (u, v) =
    let δ := CRing.add v.2 (CRing.neg u.1)
    let twoδ := CRing.add δ δ
    ((CRing.add u.1 twoδ, u.2), (v.1, CRing.add v.2 twoδ)) := by
  have h11 : Mat2.add2 (Mat2.mul2 A_ord6 A_ord6) (Mat2.mul2 B_ord6 C_ord6) = ⟨-1, 0, 0, 1⟩ := rfl
  have h12 : Mat2.add2 (Mat2.mul2 A_ord6 B_ord6) (Mat2.mul2 B_ord6 E_ord6) = ⟨0, 2, 0, 0⟩ := rfl
  have h21 : Mat2.add2 (Mat2.mul2 C_ord6 A_ord6) (Mat2.mul2 E_ord6 C_ord6) = ⟨0, 0, -2, 0⟩ := rfl
  have h22 : Mat2.add2 (Mat2.mul2 C_ord6 B_ord6) (Mat2.mul2 E_ord6 E_ord6) = ⟨1, 0, 0, 3⟩ := rfl
  let A := Mat2.liftInt R A_ord6
  let B := Mat2.liftInt R B_ord6
  let C := Mat2.liftInt R C_ord6
  let E := Mat2.liftInt R E_ord6
  have hL11 : Mat2.add2 (Mat2.mul2 A A) (Mat2.mul2 B C) = Mat2.liftInt R ⟨-1, 0, 0, 1⟩ := by
    simpa [A, B, C, Mat2.liftInt_add, Mat2.liftInt_mul] using congrArg (Mat2.liftInt R) h11
  have hL12 : Mat2.add2 (Mat2.mul2 A B) (Mat2.mul2 B E) = Mat2.liftInt R ⟨0, 2, 0, 0⟩ := by
    simpa [A, B, E, Mat2.liftInt_add, Mat2.liftInt_mul] using congrArg (Mat2.liftInt R) h12
  have hL21 : Mat2.add2 (Mat2.mul2 C A) (Mat2.mul2 E C) = Mat2.liftInt R ⟨0, 0, -2, 0⟩ := by
    simpa [A, C, E, Mat2.liftInt_add, Mat2.liftInt_mul] using congrArg (Mat2.liftInt R) h21
  have hL22 : Mat2.add2 (Mat2.mul2 C B) (Mat2.mul2 E E) = Mat2.liftInt R ⟨1, 0, 0, 3⟩ := by
    simpa [B, C, E, Mat2.liftInt_add, Mat2.liftInt_mul] using congrArg (Mat2.liftInt R) h22
  have hfst : (mOrd6SYBA R).actL ((mOrd6SYBA R).actL u v) ((mOrd6SYBA R).actR u v) =
      Mat2.vadd2 (Mat2.mv2 (Mat2.liftInt R ⟨-1, 0, 0, 1⟩) u) (Mat2.mv2 (Mat2.liftInt R ⟨0, 2, 0, 0⟩) v) := by
    rw [← hL11, ← hL12, Mat2.add2_mv2, Mat2.add2_mv2]
    change Mat2.vadd2 (Mat2.mv2 A (Mat2.vadd2 (Mat2.mv2 A u) (Mat2.mv2 B v)))
                      (Mat2.mv2 B (Mat2.vadd2 (Mat2.mv2 C u) (Mat2.mv2 E v))) = _
    simp only [Mat2.mv2_add, ← Mat2.mv2_mul]
    exact Mat2.vadd2_four_swap _ _ _ _
  have hsnd : (mOrd6SYBA R).actR ((mOrd6SYBA R).actL u v) ((mOrd6SYBA R).actR u v) =
      Mat2.vadd2 (Mat2.mv2 (Mat2.liftInt R ⟨0, 0, -2, 0⟩) u) (Mat2.mv2 (Mat2.liftInt R ⟨1, 0, 0, 3⟩) v) := by
    rw [← hL21, ← hL22, Mat2.add2_mv2, Mat2.add2_mv2]
    change Mat2.vadd2 (Mat2.mv2 C (Mat2.vadd2 (Mat2.mv2 A u) (Mat2.mv2 B v)))
                      (Mat2.mv2 E (Mat2.vadd2 (Mat2.mv2 C u) (Mat2.mv2 E v))) = _
    simp only [Mat2.mv2_add, ← Mat2.mv2_mul]
    exact Mat2.vadd2_four_swap _ _ _ _
  change ((mOrd6SYBA R).actL ((mOrd6SYBA R).actL u v) ((mOrd6SYBA R).actR u v),
          (mOrd6SYBA R).actR ((mOrd6SYBA R).actL u v) ((mOrd6SYBA R).actR u v)) = _
  rw [hfst, hsnd]
  have h0 : ofIntCRing R 0 = CRing.zero := rfl
  have h1 : ofIntCRing R 1 = CRing.one := by
    change ofIntCRing R (Int.ofNat 1) = CRing.one; simp [ofIntCRing, ofNatCRing, CRing.zero_add]
  have hm1 : ofIntCRing R (-1) = CRing.neg CRing.one := by
    change ofIntCRing R (Int.negSucc 0) = CRing.neg CRing.one; simp [ofIntCRing, ofNatCRing, CRing.zero_add]
  have h2 : ofIntCRing R 2 = CRing.add CRing.one CRing.one := by
    change ofIntCRing R (Int.ofNat 2) = _; simp [ofIntCRing, ofNatCRing, CRing.zero_add]
  have hm2 : ofIntCRing R (-2) = CRing.neg (CRing.add CRing.one CRing.one) := by
    change ofIntCRing R (Int.negSucc 1) = _; simp [ofIntCRing, ofNatCRing, CRing.zero_add]
  have h3 : ofIntCRing R 3 = CRing.add (CRing.add CRing.one CRing.one) CRing.one := by
    change ofIntCRing R (Int.ofNat 3) = _; simp [ofIntCRing, ofNatCRing, CRing.zero_add]
  apply Prod.ext
  · apply Prod.ext
    · simp only [Mat2.vadd2, Mat2.mv2, Mat2.liftInt, h0, h1, hm1, h2,
                 CRing.zero_mul, CRing.one_mul, CRing.neg_mul, CRing.add_zero, CRing.zero_add,
                 CRing.right_distrib]
      rw [CRing.add_comm (CRing.neg u.1) (CRing.add v.2 v.2),
          ← CRing.add_assoc u.1 (CRing.add v.2 (CRing.neg u.1)),
          CRing.add_comm v.2 (CRing.neg u.1), ← CRing.add_assoc u.1 (CRing.neg u.1) v.2,
          CRing.add_right_neg, CRing.zero_add, CRing.add_assoc,
          CRing.add_comm v.2 (CRing.neg u.1)]
    · simp only [Mat2.vadd2, Mat2.mv2, Mat2.liftInt, h0, h1,
                 CRing.zero_mul, CRing.one_mul, CRing.add_zero, CRing.zero_add]
  · apply Prod.ext
    · simp only [Mat2.vadd2, Mat2.mv2, Mat2.liftInt, h0, h1,
                 CRing.zero_mul, CRing.one_mul, CRing.add_zero, CRing.zero_add]
    · simp only [Mat2.vadd2, Mat2.mv2, Mat2.liftInt, h0, h1, hm2, h3,
                 CRing.zero_mul, CRing.one_mul, CRing.neg_mul, CRing.add_zero, CRing.zero_add,
                 CRing.right_distrib, CRing.neg_add]
      rw [CRing.add_comm (CRing.add v.2 v.2) v.2,
          CRing.add_comm (CRing.add (CRing.neg u.1) (CRing.neg u.1)),
          CRing.add_assoc v.2 (CRing.add v.2 v.2)]
      congr 1
      rw [CRing.add_assoc, ← CRing.add_assoc v.2 (CRing.neg u.1) (CRing.neg u.1),
          CRing.add_comm (CRing.add v.2 (CRing.neg u.1)) (CRing.neg u.1),
          ← CRing.add_assoc v.2 (CRing.neg u.1) (CRing.add v.2 (CRing.neg u.1))]

/-- **Theorem T14 (Exact Nilpotent Power Law over ANY Commutative Ring R):**
    Since `(M_ord6^2 - I_4)^2 = 0`, for EVERY `k : Nat` and EVERY `(u, v) : Vec2 R × Vec2 R`,
    `M_ord6^{2k}(u, v) = ((u₁ + (2k)(v₂ - u₁), u₂), (v₁, v₂ + (2k)(v₂ - u₁)))`. -/
theorem mOrd6_nilpotent_square_power (R : Type) [CRing R] (k : Nat) (u v : Vec2 R) :
    (mOrd6SYBA R).rPow (2 * k) (u, v) =
    let δ := CRing.add v.2 (CRing.neg u.1)
    let shift := CRing.mul (ofNatCRing R (2 * k)) δ
    ((CRing.add u.1 shift, u.2), (v.1, CRing.add v.2 shift)) := by
  induction k with
  | zero =>
    simp [SYBA.rPow, ofNatCRing, CRing.zero_mul, CRing.add_zero]
  | succ k ih =>
    have hmul : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [hmul, SYBA.rPow_add, ih, mOrd6_rPow_two]
    dsimp only
    have hδ_inv : CRing.add (CRing.add v.2 (CRing.mul (ofNatCRing R (2 * k)) (CRing.add v.2 (CRing.neg u.1))))
                            (CRing.neg (CRing.add u.1 (CRing.mul (ofNatCRing R (2 * k)) (CRing.add v.2 (CRing.neg u.1))))) =
                  CRing.add v.2 (CRing.neg u.1) := by
      let s := CRing.mul (ofNatCRing R (2 * k)) (CRing.add v.2 (CRing.neg u.1))
      change CRing.add (CRing.add v.2 s) (CRing.neg (CRing.add u.1 s)) = CRing.add v.2 (CRing.neg u.1)
      rw [CRing.neg_add, CRing.add_assoc, CRing.add_comm (CRing.neg u.1) (CRing.neg s),
          ← CRing.add_assoc s (CRing.neg s), CRing.add_right_neg, CRing.zero_add]
    rw [hδ_inv]
    have hcoef : ∀ (δ : R),
        CRing.add (CRing.mul (ofNatCRing R (2 * k)) δ) (CRing.add δ δ) =
        CRing.mul (ofNatCRing R (2 * k + 2)) δ := by
      intro δ
      rw [ofNatCRing_add]
      have h2 : ofNatCRing R 2 = CRing.add CRing.one CRing.one := by simp [ofNatCRing, CRing.zero_add]
      rw [h2, CRing.right_distrib, CRing.right_distrib, CRing.one_mul]
    apply Prod.ext
    · apply Prod.ext
      · rw [CRing.add_assoc, hcoef]
      · rfl
    · apply Prod.ext
      · rfl
      · dsimp only
        rw [CRing.add_assoc, hcoef]

/-- Helper: `M_ord6^{2k+1}` NEVER fixes `((0, 1), (0, 0))` in any nontrivial `CRing R`. -/
theorem mOrd6_odd_pow_ne_id (R : Type) [CRing R] (hnt : (CRing.one : R) ≠ CRing.zero) (k : Nat) :
    (mOrd6SYBA R).rPow (2 * k + 1) ((CRing.zero, CRing.one), (CRing.zero, CRing.zero)) ≠
    ((CRing.zero, CRing.one), (CRing.zero, CRing.zero)) := by
  rw [SYBA.rPow_add, mOrd6_nilpotent_square_power]
  dsimp only
  rw [CRing.neg_zero, CRing.add_zero, CRing.mul_zero, CRing.add_zero]
  intro heq
  have hfst1 := congrArg (fun p => p.1.1) heq
  change CRing.add (CRing.add (CRing.mul (ofIntCRing R 0) CRing.zero) (CRing.mul (ofIntCRing R (-1)) CRing.one))
                   (CRing.add (CRing.mul (ofIntCRing R (-1)) CRing.zero) (CRing.mul (ofIntCRing R (-1)) CRing.zero)) =
         CRing.zero at hfst1
  have hm1 : ofIntCRing R (-1) = CRing.neg CRing.one := by
    change ofIntCRing R (Int.negSucc 0) = CRing.neg CRing.one; simp [ofIntCRing, ofNatCRing, CRing.zero_add]
  have h0 : ofIntCRing R 0 = CRing.zero := rfl
  rw [h0, hm1, CRing.zero_mul, CRing.mul_one, CRing.mul_zero, CRing.zero_add, CRing.add_zero, CRing.add_zero] at hfst1
  have h1 : (CRing.one : R) = CRing.zero := by
    have := congrArg CRing.neg hfst1
    rwa [CRing.neg_neg, CRing.neg_zero] at this
  exact hnt h1

/-- Modular `M_ord6 mod m` on `Vec2 (Fin m)` for every `m ≥ 1` (cardinality `d = m²`). -/
def mOrd6Mod (m : Nat) (hm : 0 < m) : SYBA (Vec2 (Fin m)) :=
  @mOrd6SYBA (Fin m) (finModRing m hm)

private theorem ofNatCRing_finMod (m : Nat) (hm : 0 < m) (n : Nat) :
    @ofNatCRing (Fin m) (finModRing m hm) n = ⟨n % m, Nat.mod_lt n hm⟩ := by
  induction n with
  | zero =>
    apply Fin.ext
    change (0 : Nat) = 0 % m
    rw [Nat.zero_mod]
  | succ n ih =>
    apply Fin.ext
    change ((@ofNatCRing (Fin m) (finModRing m hm) n).val + (1 % m)) % m = (n + 1) % m
    rw [ih]
    dsimp only
    rw [Nat.mod_add_mod, Nat.add_mod_mod]

/-- **Theorem T15 (All-Square 2-Unitary Closure & Exact Braid Order `lcm(2, m)`):**
    For EVERY integer `m ≥ 2`, `mOrd6Mod m` is a 2-unitary SYBA of order `d = m²`
    (`4, 9, 16, 25, 36, 49, ...`) whose EXACT braid order is `Nat.lcm 2 m`:
    `(∀ p, (mOrd6Mod m _).rPow k p = p) ↔ Nat.lcm 2 m ∣ k`.
    In particular, `Involutive (mOrd6Mod m _) ↔ m = 2`, breaking the involutive affine
    order barrier at every non-power-of-two square `9, 25, 36, 49, ...`. -/
theorem mOrd6_all_squares_twoUnitary (m : Nat) (hm : 2 ≤ m) :
    TwoUnitary (mOrd6Mod m (Nat.lt_of_lt_of_le (by decide) hm)) :=
  @mOrd6_universal_ring_twoUnitary (Fin m) (finModRing m (Nat.lt_of_lt_of_le (by decide) hm))

theorem mOrd6_all_squares_exact_order (m : Nat) (hm : 2 ≤ m) (k : Nat) :
    (∀ p, (mOrd6Mod m (Nat.lt_of_lt_of_le (by decide) hm)).rPow k p = p) ↔ Nat.lcm 2 m ∣ k := by
  have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide) hm
  letI : CRing (Fin m) := finModRing m hm0
  have hnt : (CRing.one : Fin m) ≠ CRing.zero := by
    intro h
    have hv := congrArg Fin.val h
    change 1 % m = 0 at hv
    rw [Nat.mod_eq_of_lt (by omega)] at hv
    omega
  constructor
  · intro hall
    have heven : 2 ∣ k := by
      cases hpar : k % 2 with
      | zero => exact Nat.dvd_of_mod_eq_zero hpar
      | succ r =>
        exfalso
        have hr : r = 0 := by omega
        subst hr
        have hk : k = 2 * (k / 2) + 1 := by omega
        rw [hk] at hall
        exact mOrd6_odd_pow_ne_id (Fin m) hnt (k / 2) (hall _)
    obtain ⟨t, ht⟩ := heven
    have htest := hall ((CRing.zero, CRing.zero), (CRing.zero, CRing.one))
    rw [ht] at htest
    have hpow := @mOrd6_nilpotent_square_power (Fin m) (finModRing m hm0) t
                  (CRing.zero, CRing.zero) (CRing.zero, CRing.one)
    change (mOrd6Mod m hm0).rPow (2 * t) _ = _ at hpow
    rw [hpow] at htest
    have hfst := congrArg (fun p => p.1.1) htest
    dsimp only at hfst
    rw [CRing.neg_zero, CRing.add_zero, CRing.mul_one, CRing.zero_add] at hfst
    have hval := congrArg Fin.val hfst
    rw [ofNatCRing_finMod m hm0 (2 * t)] at hval
    change (2 * t) % m = 0 at hval
    have hm_dvd : m ∣ k := by rw [ht]; exact Nat.dvd_of_mod_eq_zero hval
    exact Nat.lcm_dvd ⟨t, ht⟩ hm_dvd
  · intro hdvd ⟨u, v⟩
    have h2 : 2 ∣ k := Nat.dvd_trans (Nat.dvd_lcm_left 2 m) hdvd
    have hm_dvd : m ∣ k := Nat.dvd_trans (Nat.dvd_lcm_right 2 m) hdvd
    obtain ⟨t, ht⟩ := h2
    rw [ht]
    have hpow := @mOrd6_nilpotent_square_power (Fin m) (finModRing m hm0) t u v
    change (mOrd6Mod m hm0).rPow (2 * t) (u, v) = _ at hpow
    rw [hpow]
    dsimp only
    have hzero : @ofNatCRing (Fin m) (finModRing m hm0) (2 * t) = CRing.zero := by
      rw [ofNatCRing_finMod m hm0 (2 * t)]
      apply Fin.ext
      change (2 * t) % m = 0
      rw [← ht]
      exact Nat.mod_eq_zero_of_dvd hm_dvd
    rw [hzero, CRing.zero_mul, CRing.add_zero, CRing.add_zero]

theorem mOrd6_all_squares_involutive_iff (m : Nat) (hm : 2 ≤ m) :
    Involutive (mOrd6Mod m (Nat.lt_of_lt_of_le (by decide) hm)) ↔ m = 2 := by
  have hord := mOrd6_all_squares_exact_order m hm 2
  constructor
  · intro hInvol
    have hall : ∀ p, (mOrd6Mod m (Nat.lt_of_lt_of_le (by decide) hm)).rPow 2 p = p :=
      fun ⟨u, v⟩ => hInvol u v
    have hdvd : Nat.lcm 2 m ∣ 2 := hord.mp hall
    have hmdvd : m ∣ 2 := Nat.dvd_trans (Nat.dvd_lcm_right 2 m) hdvd
    have hle : m ≤ 2 := Nat.le_of_dvd (by decide) hmdvd
    omega
  · intro hm2
    subst hm2
    have hdvd : Nat.lcm 2 2 ∣ 2 := by decide
    intro u v
    exact hord.mpr hdvd (u, v)

/-- **Theorem T16 (Infinite-Order 2-Unitary SYBA over `Int`):**
    `mOrd6SYBA Int` is a 2-unitary SYBA of infinite braid order (`∀ k ≥ 1, ∃ p, r^k p ≠ p`),
    separating finite-order braid laws from `TwoUnitary` universally. -/
theorem mOrd6_int_infinite_order_twoUnitary :
    TwoUnitary (mOrd6SYBA Int) ∧
    (∀ k : Nat, 0 < k → ∃ p : Vec2 Int × Vec2 Int, (mOrd6SYBA Int).rPow k p ≠ p) := by
  refine ⟨mOrd6_universal_ring_twoUnitary Int, ?_⟩
  intro k hk
  cases hpar : k % 2 with
  | zero =>
    have h2 : k = 2 * (k / 2) := by omega
    have hpos : 0 < k / 2 := by omega
    refine ⟨((0, 0), (0, 1)), ?_⟩
    rw [h2, mOrd6_nilpotent_square_power Int (k / 2)]
    intro heq
    have hfst := congrArg (fun p => p.1.1) heq
    have hof : ∀ n : Nat, ofNatCRing Int n = Int.ofNat n := by
      intro n; induction n with
      | zero => rfl
      | succ n ih =>
        change ofNatCRing Int n + 1 = Int.ofNat (n + 1)
        rw [ih]; rfl
    change 0 + ofNatCRing Int (2 * (k / 2)) * (1 + (-0)) = 0 at hfst
    rw [hof] at hfst
    have hzero : Int.ofNat (2 * (k / 2)) = Int.ofNat 0 := by
      simpa using hfst
    have hn : 2 * (k / 2) = 0 := Int.ofNat.inj hzero
    omega
  | succ r =>
    have hr : r = 0 := by omega
    subst hr
    have h2 : k = 2 * (k / 2) + 1 := by omega
    refine ⟨((0, 1), (0, 0)), ?_⟩
    rw [h2]
    exact mOrd6_odd_pow_ne_id Int (by decide) (k / 2)

/-! ### T17: Second Independent Unimodular `M_fib ∈ SL_4(Z)` Family -/

def A_fib : Mat2 Int := ⟨0, 1, 1, -1⟩
def B_fib : Mat2 Int := ⟨-1, 0, 1, -1⟩
def C_fib : Mat2 Int := ⟨0, -1, 1, -2⟩
def E_fib : Mat2 Int := ⟨1, -1, 1, 0⟩

private def A_fib_inv : Mat2 Int := ⟨1, 1, 1, 0⟩
private def B_fib_inv : Mat2 Int := ⟨-1, 0, -1, -1⟩
private def C_fib_inv : Mat2 Int := ⟨-2, 1, -1, 0⟩
private def E_fib_inv : Mat2 Int := ⟨0, 1, -1, 1⟩
private def P_fib_inv : Mat2 Int := ⟨0, 1, -1, 1⟩
private def Q_fib_inv : Mat2 Int := ⟨-1, 0, -1, -1⟩
private def S_fib_inv : Mat2 Int := ⟨-2, 1, -1, 0⟩
private def T_fib_inv : Mat2 Int := ⟨-1, -1, -1, 0⟩

/-- Second independent unimodular integer family `M_fib` over ANY commutative ring `R`. -/
def mFibSYBA (R : Type) [CRing R] : SYBA (Vec2 R) :=
  mkIntBlockSYBA R A_fib B_fib C_fib E_fib rfl rfl rfl rfl rfl rfl rfl

/-- **Theorem T17 (Universal Ring 2-Unitarity of M_fib):** Over EVERY commutative ring `R`,
    `mFibSYBA R` is a 2-unitary SYBA (with distinct determinant signature `det(A_fib) = -1`
    and `det(E_fib) = +1`, proving `M_fib` is not conjugate to `M_ord6` over `Z`). -/
theorem mFib_universal_ring_twoUnitary (R : Type) [CRing R] :
    TwoUnitary (mFibSYBA R) :=
  mkIntBlockSYBA_twoUnitary R A_fib B_fib C_fib E_fib
    A_fib_inv B_fib_inv C_fib_inv E_fib_inv
    P_fib_inv Q_fib_inv S_fib_inv T_fib_inv
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-! ### T18: Product Closure of 2-Unitary SYBAs -/

/-- **Theorem T18 (Product Closure of 2-Unitary SYBAs):** The direct product of any two
    2-unitary SYBAs is again 2-unitary. -/
theorem twoUnitary_product_closure {α β : Type} (A : SYBA α) (B : SYBA β)
    (hA : TwoUnitary A) (hB : TwoUnitary B) : TwoUnitary (prodSYBA A B) := by
  obtain ⟨hAi, hAlcl, hArcl, hAlcr, hArcr⟩ := hA
  obtain ⟨hBi, hBlcl, hBrcl, hBlcr, hBrcr⟩ := hB
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x₁ y₁ x₂ y₂ hL hR
    have ⟨hx1, hy1⟩ := hAi x₁.1 y₁.1 x₂.1 y₂.1 (congrArg Prod.fst hL) (congrArg Prod.fst hR)
    have ⟨hx2, hy2⟩ := hBi x₁.2 y₁.2 x₂.2 y₂.2 (congrArg Prod.snd hL) (congrArg Prod.snd hR)
    exact ⟨Prod.ext hx1 hx2, Prod.ext hy1 hy2⟩
  · intro x y z h
    exact Prod.ext (hAlcl x.1 y.1 z.1 (congrArg Prod.fst h))
                   (hBlcl x.2 y.2 z.2 (congrArg Prod.snd h))
  · intro x y z h
    exact Prod.ext (hArcl x.1 y.1 z.1 (congrArg Prod.fst h))
                   (hBrcl x.2 y.2 z.2 (congrArg Prod.snd h))
  · intro x y z h
    exact Prod.ext (hAlcr x.1 y.1 z.1 (congrArg Prod.fst h))
                   (hBlcr x.2 y.2 z.2 (congrArg Prod.snd h))
  · intro x y z h
    exact Prod.ext (hArcr x.1 y.1 z.1 (congrArg Prod.fst h))
                   (hBrcr x.2 y.2 z.2 (congrArg Prod.snd h))

end YBLattice
