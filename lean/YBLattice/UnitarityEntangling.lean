/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue

Deep Frontier Module 1: Dual-Unitarity, 2-Unitarity, Exact Quartic Entangling-Power
Rectangle Obstruction (I_EP = Tr((P_r^Γ† P_r^Γ)^2)), Universal Square-Free 2-Unitary
Collapse (Theorems C1-C4), Self-Dual Associativity, Steiner Cubic Braid, and Mirror Duality.
Zero Mathlib, zero sorry, zero native_decide; axioms strictly <= [propext, Classical.choice, Quot.sound].
-/
module

public import YBLattice.Laws

@[expose] public section

namespace YBLattice

/-! ### Constructive Finite Pigeonhole Helper -/

private theorem mem_of_filter_nonempty {α : Type} {p : α → Bool} {l : List α} {x : α}
    (hx : x ∈ l.filter p) : x ∈ l ∧ p x = true :=
  List.mem_filter.mp hx

private theorem length_erase_lt_of_mem {n : Nat} {l : List (Fin n)} {a : Fin n}
    (h : a ∈ l) : (l.erase a).length + 1 = l.length := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    simp only [List.erase_cons]
    by_cases hxa : x == a
    · simp [hxa]
    · simp only [hxa, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have hne : x ≠ a := fun heq => hxa (by simp [heq])
      have hmem : a ∈ xs := by
        cases h with
        | head => exact absurd rfl hne
        | tail _ h' => exact h'
      have := ih hmem
      omega

private theorem mem_erase_of_ne {n : Nat} {l : List (Fin n)} {a b : Fin n}
    (hb : b ∈ l) (hne : b ≠ a) : b ∈ l.erase a := by
  induction l with
  | nil => cases hb
  | cons x xs ih =>
    simp only [List.erase_cons]
    by_cases hxa : x == a
    · simp only [hxa, ↓reduceIte]
      have heq : x = a := eq_of_beq hxa
      cases hb with
      | head => exact absurd heq hne
      | tail _ h' => exact h'
    · simp only [hxa, Bool.false_eq_true, ↓reduceIte]
      cases hb with
      | head => exact List.Mem.head _
      | tail _ h' => exact List.Mem.tail _ (ih h')

private theorem nodup_length_le_of_subset {n : Nat} :
    ∀ (l₁ l₂ : List (Fin n)), l₁.Nodup → (∀ x, x ∈ l₁ → x ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: xs, l₂, hnd, hsub => by
    have hnd_xs : xs.Nodup := (List.nodup_cons.mp hnd).2
    have hnot : a ∉ xs := (List.nodup_cons.mp hnd).1
    have ha_in : a ∈ l₂ := hsub a (List.Mem.head _)
    have hsub' : ∀ x, x ∈ xs → x ∈ l₂.erase a := by
      intro x hx
      have hne : x ≠ a := fun heq => hnot (heq ▸ hx)
      exact mem_erase_of_ne (hsub x (List.Mem.tail _ hx)) hne
    have hle := nodup_length_le_of_subset xs (l₂.erase a) hnd_xs hsub'
    have her := length_erase_lt_of_mem ha_in
    simp only [List.length_cons]
    omega

/-- Constructive finite pigeonhole on `Fin n`: every injective map `Fin n → Fin n` is surjective. -/
theorem fin_surjective_of_injective {n : Nat} (f : Fin n → Fin n)
    (hinj : ∀ x y : Fin n, f x = f y → x = y) : ∀ y : Fin n, ∃ x : Fin n, f x = y := by
  intro y
  let img := (List.finRange n).map f
  have hnd_img : img.Nodup := by
    have hnd_r : (List.finRange n).Nodup := List.nodup_finRange n
    exact List.Pairwise.map f (fun a b hne hfeq => hne (hinj a b hfeq)) hnd_r
  have hlen_img : img.length = n := by
    simp [img, List.length_finRange]
  have hy_mem : y ∈ img := by
    by_cases hm : y ∈ img
    · exact hm
    · exfalso
      have hnd_cons : (y :: img).Nodup := List.nodup_cons.mpr ⟨hm, hnd_img⟩
      have hsub : ∀ z, z ∈ y :: img → z ∈ List.finRange n := fun z _ => List.mem_finRange z
      have hle := nodup_length_le_of_subset (y :: img) (List.finRange n) hnd_cons hsub
      rw [List.length_cons, hlen_img, List.length_finRange] at hle
      omega
  obtain ⟨x, _, hx⟩ := List.mem_map.mp hy_mem
  exact ⟨x, hx⟩

/-- Constructive bijection of pairs on `Fin n × Fin n` from injectivity. -/
theorem fin_pair_surjective_of_injective {n : Nat} (g : Fin n × Fin n → Fin n × Fin n)
    (hinj : ∀ p q, g p = g q → p = q) : ∀ target, ∃ p, g p = target := by
  intro target
  cases n with
  | zero => exact Fin.elim0 target.1
  | succ m =>
    let enc : Fin (m + 1) × Fin (m + 1) → Fin ((m + 1) * (m + 1)) := fun p =>
      ⟨p.1.val * (m + 1) + p.2.val, by
        have h1 : p.1.val < m + 1 := p.1.isLt
        have h2 : p.2.val < m + 1 := p.2.isLt
        have h3 : (p.1.val + 1) * (m + 1) ≤ (m + 1) * (m + 1) :=
          Nat.mul_le_mul_right (m + 1) h1
        rw [Nat.add_mul, Nat.one_mul] at h3
        omega⟩
    let dec : Fin ((m + 1) * (m + 1)) → Fin (m + 1) × Fin (m + 1) := fun k =>
      (⟨k.val / (m + 1), Nat.div_lt_of_lt_mul k.isLt⟩,
       ⟨k.val % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩)
    have hdec_enc : ∀ p, dec (enc p) = p := by
      intro ⟨a, b⟩
      apply Prod.ext
      · apply Fin.ext; dsimp [dec, enc]
        rw [Nat.mul_comm a.val (m + 1), Nat.mul_add_div (Nat.succ_pos m),
            Nat.div_eq_of_lt b.isLt, Nat.add_zero]
      · apply Fin.ext; dsimp [dec, enc]
        rw [Nat.mul_comm a.val (m + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
    have henc_dec : ∀ k, enc (dec k) = k := by
      intro k
      apply Fin.ext; dsimp [enc, dec]
      have := Nat.div_add_mod k.val (m + 1)
      rw [Nat.mul_comm] at this
      exact this
    let f : Fin ((m + 1) * (m + 1)) → Fin ((m + 1) * (m + 1)) := fun k => enc (g (dec k))
    have hfinj : ∀ k₁ k₂, f k₁ = f k₂ → k₁ = k₂ := by
      intro k₁ k₂ h
      have h1 : g (dec k₁) = g (dec k₂) := by
        have := congrArg dec h
        rwa [hdec_enc, hdec_enc] at this
      have h2 := hinj _ _ h1
      have := congrArg enc h2
      rwa [henc_dec, henc_dec] at this
    obtain ⟨k, hk⟩ := fin_surjective_of_injective f hfinj (enc target)
    refine ⟨dec k, ?_⟩
    have := congrArg dec hk
    rwa [hdec_enc, hdec_enc] at this

/-! ### T01 & T02: Exact Dual-Unitary and 2-Unitary Quantum-Algebra Equivalences -/

/-- A finite permutation gate `P_r` is unitary iff `r : Fin n × Fin n → Fin n × Fin n` is bijective. -/
def IsUnitaryGate {n : Nat} (A : FinSYBA n) : Prop :=
  (∀ p q, A.rMap p = A.rMap q → p = q) ∧ (∀ target, ∃ p, A.rMap p = target)

/-- The realigned operator `P_r^R` (`(P_r^R)_{(a,c),(b,d)} = δ_{c,a▷b} δ_{d,a◁b}`) is a unitary
    permutation matrix iff each row `(a, c)` has a unique `(b, d)` and each column `(b, d)` has a
    unique `(a, c)`. -/
def IsRealignedUnitary {n : Nat} (A : FinSYBA n) : Prop :=
  (∀ a c : Fin n, ∃ b : Fin n, A.actL a b = c ∧ ∀ b' : Fin n, A.actL a b' = c → b' = b) ∧
  (∀ b d : Fin n, ∃ a : Fin n, A.actR a b = d ∧ ∀ a' : Fin n, A.actR a' b = d → a' = a)

/-- The partially transposed operator `P_r^Γ` (`(P_r^Γ)_{(c,b),(a,d)} = δ_{c,a▷b} δ_{d,a◁b}`) is
    a unitary permutation matrix iff each row `(c, b)` has a unique `(a, d)` and each column `(a, d)`
    has a unique `(c, b)`. -/
def IsPartialTransposeUnitary {n : Nat} (A : FinSYBA n) : Prop :=
  (∀ c b : Fin n, ∃ a : Fin n, A.actL a b = c ∧ ∀ a' : Fin n, A.actL a' b = c → a' = a) ∧
  (∀ a d : Fin n, ∃ b : Fin n, A.actR a b = d ∧ ∀ b' : Fin n, A.actR a b' = d → b' = b)

/-- **Theorem T01 (Dual-Unitary Equivalence):** A finite SYBA permutation gate `P_r` is dual-unitary
    (`P_r` unitary and `P_r^R` unitary) if and only if `A` satisfies `DualUnitary A`
    (`InjectiveR ∧ LeftCancelL ∧ RightCancelR`). -/
theorem dualUnitary_iff_nonDegenerate_fin {n : Nat} (A : FinSYBA n) :
    (IsUnitaryGate A ∧ IsRealignedUnitary A) ↔ DualUnitary A := by
  constructor
  · rintro ⟨⟨hinj, _⟩, hrow, hcol⟩
    refine ⟨?_, ?_, ?_⟩
    · intro x₁ y₁ x₂ y₂ hL hR
      have hp : A.rMap (x₁, y₁) = A.rMap (x₂, y₂) := Prod.ext hL hR
      have heq := hinj (x₁, y₁) (x₂, y₂) hp
      exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
    · intro x y z hyz
      obtain ⟨b, _, huniq⟩ := hrow x (A.actL x z)
      exact (huniq y hyz).trans (huniq z rfl).symm
    · intro x y z hxz
      obtain ⟨a, _, huniq⟩ := hcol z (A.actR y z)
      exact (huniq x hxz).trans (huniq y rfl).symm
  · rintro ⟨hinjR, hLCL, hRCR⟩
    have hrInj : ∀ p q, A.rMap p = A.rMap q → p = q := by
      intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ hp
      have h1 : A.actL x₁ y₁ = A.actL x₂ y₂ := congrArg Prod.fst hp
      have h2 : A.actR x₁ y₁ = A.actR x₂ y₂ := congrArg Prod.snd hp
      obtain ⟨hx, hy⟩ := hinjR x₁ y₁ x₂ y₂ h1 h2
      exact Prod.ext hx hy
    refine ⟨⟨hrInj, fin_pair_surjective_of_injective A.rMap hrInj⟩, ?_, ?_⟩
    · intro a c
      obtain ⟨b, hb⟩ := fin_surjective_of_injective (fun y => A.actL a y) (fun y z h => hLCL a y z h) c
      exact ⟨b, hb, fun b' hb' => hLCL a b' b (hb'.trans hb.symm)⟩
    · intro b d
      obtain ⟨a, ha⟩ := fin_surjective_of_injective (fun x => A.actR x b) (fun x y h => hRCR x y b h) d
      exact ⟨a, ha, fun a' ha' => hRCR a' a b (ha'.trans ha.symm)⟩

/-- **Theorem T02 (2-Unitary / Perfect-Tensor AME(4,d) Equivalence):** A finite SYBA permutation
    gate `P_r` is 2-unitary (`P_r`, `P_r^R`, and `P_r^Γ` all unitary) if and only if `A` satisfies
    `TwoUnitary A` (`InjectiveR ∧ BiLatin`, i.e., orthogonal Latin squares). -/
theorem twoUnitary_iff_biLatin_unitary_fin {n : Nat} (A : FinSYBA n) :
    (IsUnitaryGate A ∧ IsRealignedUnitary A ∧ IsPartialTransposeUnitary A) ↔ TwoUnitary A := by
  constructor
  · rintro ⟨hU, hR, hPT_row, hPT_col⟩
    have hDU := (dualUnitary_iff_nonDegenerate_fin A).mp ⟨hU, hR⟩
    refine ⟨hDU.1, hDU.2.1, ?_, ?_, hDU.2.2⟩
    · intro x y z hxz
      obtain ⟨a, _, huniq⟩ := hPT_row (A.actL y z) z
      exact (huniq x hxz).trans (huniq y rfl).symm
    · intro x y z hyz
      obtain ⟨b, _, huniq⟩ := hPT_col x (A.actR x z)
      exact (huniq y hyz).trans (huniq z rfl).symm
  · rintro ⟨hinjR, hLCL, hRCL, hLCR, hRCR⟩
    have ⟨hU, hR⟩ := (dualUnitary_iff_nonDegenerate_fin A).mpr ⟨hinjR, hLCL, hRCR⟩
    refine ⟨hU, hR, ?_, ?_⟩
    · intro c b
      obtain ⟨a, ha⟩ := fin_surjective_of_injective (fun x => A.actL x b) (fun x y h => hRCL x y b h) c
      exact ⟨a, ha, fun a' ha' => hRCL a' a b (ha'.trans ha.symm)⟩
    · intro a d
      obtain ⟨b, hb⟩ := fin_surjective_of_injective (fun y => A.actR a y) (fun y z h => hLCR a y z h) d
      exact ⟨b, hb, fun b' hb' => hLCR a b' b (hb'.trans hb.symm)⟩

/-! ### T03: Exact Quartic Entangling-Power Rectangle Obstruction Formula -/

/-- Universal (arbitrary-type) equivalence between maximal entangling rectangle rigidity
    and `RightCancelL ∧ LeftCancelR`. -/
theorem maxEntangleRect_iff_rightCancelL_leftCancelR {α : Type} (A : SYBA α) :
    MaxEntangleRect A ↔ (RightCancelL A ∧ LeftCancelR A) := by
  constructor
  · intro hM
    refine ⟨?_, ?_⟩
    · intro x y z hxz
      exact (hM x y z z hxz hxz rfl rfl).1
    · intro x y z hyz
      exact (hM x x y z rfl rfl hyz hyz).2
  · rintro ⟨hRCL, hLCR⟩ a₁ a₂ b₁ b₂ h1 _ h3 _
    exact ⟨hRCL a₁ a₂ b₁ h1, hLCR a₁ b₁ b₂ h3⟩

/-- Boolean indicator of an entangling obstruction rectangle `(a₁, a₂, b₁, b₂)`. -/
def isEntanglingRect {n : Nat} (A : FinSYBA n) (a₁ a₂ b₁ b₂ : Fin n) : Bool :=
  (A.actL a₁ b₁ == A.actL a₂ b₁) &&
  (A.actL a₁ b₂ == A.actL a₂ b₂) &&
  (A.actR a₁ b₁ == A.actR a₁ b₂) &&
  (A.actR a₂ b₁ == A.actR a₂ b₂)

private theorem foldl_add_shift {α : Type} (l : List α) (f : α → Nat) (init : Nat) :
    l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + f x), ih (f x), Nat.add_assoc]

private theorem foldl_add_ge_diag {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x, x ∈ l → f x ≥ g x) :
    l.foldl (fun acc x => acc + f x) 0 ≥ l.foldl (fun acc x => acc + g x) 0 := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_add_shift xs f (f x), foldl_add_shift xs g (g x)]
    have hx := h x (List.Mem.head _)
    have hxs := ih (fun y hy => h y (List.Mem.tail _ hy))
    omega

private theorem foldl_add_eq_iff {α : Type} (l : List α) (f g : α → Nat)
    (hge : ∀ x, x ∈ l → f x ≥ g x) :
    l.foldl (fun acc x => acc + f x) 0 = l.foldl (fun acc x => acc + g x) 0 ↔
    ∀ x, x ∈ l → f x = g x := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_add_shift xs f (f x), foldl_add_shift xs g (g x)]
    have hx := hge x (List.Mem.head _)
    have hxs_ge := foldl_add_ge_diag xs f g (fun y hy => hge y (List.Mem.tail _ hy))
    constructor
    · intro heq y hy
      have hfx : f x = g x := by omega
      have hrest : xs.foldl (fun acc z => acc + f z) 0 = xs.foldl (fun acc z => acc + g z) 0 := by omega
      cases hy with
      | head => exact hfx
      | tail _ hy' => exact (ih (fun z hz => hge z (List.Mem.tail _ hz))).mp hrest y hy'
    · intro hall
      have hfx := hall x (List.Mem.head _)
      have hrest := (ih (fun z hz => hge z (List.Mem.tail _ hz))).mpr (fun z hz => hall z (List.Mem.tail _ hz))
      omega

private theorem foldl_const {α : Type} (l : List α) (c : Nat) :
    l.foldl (fun acc _ => acc + c) 0 = l.length * c := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add, List.length_cons]
    rw [foldl_add_shift xs (fun _ => c) c, ih, Nat.add_mul, Nat.one_mul, Nat.add_comm]

private theorem foldl_ite_eq_add {α : Type} (l : List α) (p : α → Bool) (init : Nat) :
    l.foldl (fun acc x => if p x then acc + 1 else acc) init =
    l.foldl (fun acc x => acc + if p x then 1 else 0) init := by
  induction l generalizing init with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    cases p x <;> simp [ih]

/-- Step-wise explicit 4-fold sum decomposition of `entanglingRectCount`. -/
theorem entanglingRectCount_eq_sum {n : Nat} (A : FinSYBA n) :
    entanglingRectCount A =
      (List.finRange n).foldl (fun acc a₁ => acc +
        (List.finRange n).foldl (fun acc2 a₂ => acc2 +
          (List.finRange n).foldl (fun acc3 b₁ => acc3 +
            (List.finRange n).foldl (fun acc4 b₂ => acc4 +
              if isEntanglingRect A a₁ a₂ b₁ b₂ then 1 else 0) 0) 0) 0) 0 := by
  unfold entanglingRectCount
  have step4 : ∀ a₁ a₂ b₁ init,
      (if (A.actL a₁ b₁ == A.actL a₂ b₁) then
        (List.finRange n).foldl (fun acc4 b₂ =>
          if (A.actL a₁ b₂ == A.actL a₂ b₂) &&
             (A.actR a₁ b₁ == A.actR a₁ b₂) &&
             (A.actR a₂ b₁ == A.actR a₂ b₂)
          then acc4 + 1 else acc4) init
      else init) =
      init + (List.finRange n).foldl (fun acc4 b₂ => acc4 +
        if isEntanglingRect A a₁ a₂ b₁ b₂ then 1 else 0) 0 := by
    intro a₁ a₂ b₁ init
    cases h1 : (A.actL a₁ b₁ == A.actL a₂ b₁)
    · simp only [Bool.false_eq_true, ↓reduceIte, isEntanglingRect, h1, Bool.false_and]
      have h0 : (List.finRange n).foldl (fun acc4 (_ : Fin n) => acc4 + 0) 0 = 0 := by
        rw [foldl_const, Nat.mul_zero]
      rw [h0, Nat.add_zero]
    · simp only [↓reduceIte, isEntanglingRect, h1, Bool.true_and]
      rw [foldl_ite_eq_add, foldl_add_shift]
  have step3 : ∀ a₁ a₂ init,
      (List.finRange n).foldl (fun acc3 b₁ =>
        if A.actL a₁ b₁ == A.actL a₂ b₁ then
          (List.finRange n).foldl (fun acc4 b₂ =>
            if (A.actL a₁ b₂ == A.actL a₂ b₂) &&
               (A.actR a₁ b₁ == A.actR a₁ b₂) &&
               (A.actR a₂ b₁ == A.actR a₂ b₂)
            then acc4 + 1 else acc4) acc3
        else acc3) init =
      init + (List.finRange n).foldl (fun acc3 b₁ => acc3 +
        (List.finRange n).foldl (fun acc4 b₂ => acc4 +
          if isEntanglingRect A a₁ a₂ b₁ b₂ then 1 else 0) 0) 0 := by
    intro a₁ a₂ init
    have hfun : ∀ acc3 b₁,
        (if A.actL a₁ b₁ == A.actL a₂ b₁ then
          (List.finRange n).foldl (fun acc4 b₂ =>
            if (A.actL a₁ b₂ == A.actL a₂ b₂) &&
               (A.actR a₁ b₁ == A.actR a₁ b₂) &&
               (A.actR a₂ b₁ == A.actR a₂ b₂)
            then acc4 + 1 else acc4) acc3
        else acc3) =
        acc3 + (List.finRange n).foldl (fun acc4 b₂ => acc4 +
          if isEntanglingRect A a₁ a₂ b₁ b₂ then 1 else 0) 0 := fun acc3 b₁ => step4 a₁ a₂ b₁ acc3
    have hrw : (List.finRange n).foldl (fun acc3 b₁ =>
        if A.actL a₁ b₁ == A.actL a₂ b₁ then
          (List.finRange n).foldl (fun acc4 b₂ =>
            if (A.actL a₁ b₂ == A.actL a₂ b₂) &&
               (A.actR a₁ b₁ == A.actR a₁ b₂) &&
               (A.actR a₂ b₁ == A.actR a₂ b₂)
            then acc4 + 1 else acc4) acc3
        else acc3) init =
        (List.finRange n).foldl (fun acc3 b₁ => acc3 +
          (List.finRange n).foldl (fun acc4 b₂ => acc4 +
            if isEntanglingRect A a₁ a₂ b₁ b₂ then 1 else 0) 0) init := by
      congr; funext acc3 b₁; exact hfun acc3 b₁
    rw [hrw, foldl_add_shift]
  have step2 : ∀ a₁ init,
      (List.finRange n).foldl (fun acc2 a₂ =>
        (List.finRange n).foldl (fun acc3 b₁ =>
          if A.actL a₁ b₁ == A.actL a₂ b₁ then
            (List.finRange n).foldl (fun acc4 b₂ =>
              if (A.actL a₁ b₂ == A.actL a₂ b₂) &&
                 (A.actR a₁ b₁ == A.actR a₁ b₂) &&
                 (A.actR a₂ b₁ == A.actR a₂ b₂)
              then acc4 + 1 else acc4) acc3
          else acc3) acc2) init =
      init + (List.finRange n).foldl (fun acc2 a₂ => acc2 +
        (List.finRange n).foldl (fun acc3 b₁ => acc3 +
          (List.finRange n).foldl (fun acc4 b₂ => acc4 +
            if isEntanglingRect A a₁ a₂ b₁ b₂ then 1 else 0) 0) 0) 0 := by
    intro a₁ init
    have hrw : (List.finRange n).foldl (fun acc2 a₂ =>
        (List.finRange n).foldl (fun acc3 b₁ =>
          if A.actL a₁ b₁ == A.actL a₂ b₁ then
            (List.finRange n).foldl (fun acc4 b₂ =>
              if (A.actL a₁ b₂ == A.actL a₂ b₂) &&
                 (A.actR a₁ b₁ == A.actR a₁ b₂) &&
                 (A.actR a₂ b₁ == A.actR a₂ b₂)
              then acc4 + 1 else acc4) acc3
          else acc3) acc2) init =
        (List.finRange n).foldl (fun acc2 a₂ => acc2 +
          (List.finRange n).foldl (fun acc3 b₁ => acc3 +
            (List.finRange n).foldl (fun acc4 b₂ => acc4 +
              if isEntanglingRect A a₁ a₂ b₁ b₂ then 1 else 0) 0) 0) init := by
      congr; funext acc2 a₂; exact step3 a₁ a₂ acc2
    rw [hrw, foldl_add_shift]
  have hrw1 : (List.finRange n).foldl (fun acc a₁ =>
      (List.finRange n).foldl (fun acc2 a₂ =>
        (List.finRange n).foldl (fun acc3 b₁ =>
          if A.actL a₁ b₁ == A.actL a₂ b₁ then
            (List.finRange n).foldl (fun acc4 b₂ =>
              if (A.actL a₁ b₂ == A.actL a₂ b₂) &&
                 (A.actR a₁ b₁ == A.actR a₁ b₂) &&
                 (A.actR a₂ b₁ == A.actR a₂ b₂)
              then acc4 + 1 else acc4) acc3
          else acc3) acc2) acc) 0 =
      (List.finRange n).foldl (fun acc a₁ => acc +
        (List.finRange n).foldl (fun acc2 a₂ => acc2 +
          (List.finRange n).foldl (fun acc3 b₁ => acc3 +
            (List.finRange n).foldl (fun acc4 b₂ => acc4 +
              if isEntanglingRect A a₁ a₂ b₁ b₂ then 1 else 0) 0) 0) 0) 0 := by
    congr; funext acc a₁; exact step2 a₁ acc
  exact hrw1

private theorem foldl_delta_finRange {n : Nat} (a : Fin n) :
    (List.finRange n).foldl (fun acc x => acc + if x == a then 1 else 0) 0 = 1 := by
  have hmem : a ∈ List.finRange n := List.mem_finRange a
  have hnd : (List.finRange n).Nodup := List.nodup_finRange n
  have aux : ∀ (l : List (Fin n)), l.Nodup →
      l.foldl (fun acc x => acc + if x == a then 1 else 0) 0 = if a ∈ l then 1 else 0 := by
    intro l hnod
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldl_cons, Nat.zero_add]
      rw [foldl_add_shift]
      have ⟨hnot, hxs⟩ := List.nodup_cons.mp hnod
      rw [ih hxs]
      by_cases hxa : x = a
      · subst hxa
        simp [hnot]
      · have hbeq : (x == a) = false := beq_false_of_ne hxa
        have hmem_iff : (a ∈ x :: xs) ↔ (a ∈ xs) := by
          constructor
          · intro hm; cases hm with
            | head => exact absurd rfl hxa
            | tail _ h' => exact h'
          · intro hm; exact List.Mem.tail _ hm
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        by_cases hm : a ∈ xs
        · have hm' : a ∈ x :: xs := hmem_iff.mpr hm
          simp [hm, hm']
        · have hm' : a ∉ x :: xs := fun h => hm (hmem_iff.mp h)
          simp [hm, hm']
  rw [aux (List.finRange n) hnd]
  simp [hmem]

/-- **Theorem T03a (Exact Entangling-Power Extremality):** For EVERY finite SYBA `A : FinSYBA n`,
    the quartic partial-transpose trace invariant `I_EP(A) = entanglingRectCount A` attains its
    universal lower bound `n²` (maximal entangling power `e_p = 1`) if and only if `MaxEntangleRect A`
    (equivalently, `RightCancelL A ∧ LeftCancelR A`). -/
theorem entanglingRectCount_eq_sq_iff {n : Nat} (A : FinSYBA n) :
    entanglingRectCount A = n * n ↔ MaxEntangleRect A := by
  rw [entanglingRectCount_eq_sum]
  let g4 (a₁ a₂ b₁ b₂ : Fin n) : Nat := if (a₁ == a₂) && (b₁ == b₂) then 1 else 0
  let f4 (a₁ a₂ b₁ b₂ : Fin n) : Nat := if isEntanglingRect A a₁ a₂ b₁ b₂ then 1 else 0
  have hge4 : ∀ a₁ a₂ b₁ b₂, f4 a₁ a₂ b₁ b₂ ≥ g4 a₁ a₂ b₁ b₂ := by
    intro a₁ a₂ b₁ b₂
    dsimp [f4, g4]
    cases h1 : (a₁ == a₂) <;> cases h2 : (b₁ == b₂)
    · simp
    · simp
    · simp
    · have ha : a₁ = a₂ := eq_of_beq h1
      have hb : b₁ = b₂ := eq_of_beq h2
      subst ha; subst hb
      simp [isEntanglingRect]
  have hsum_g :
      (List.finRange n).foldl (fun acc a₁ => acc +
        (List.finRange n).foldl (fun acc2 a₂ => acc2 +
          (List.finRange n).foldl (fun acc3 b₁ => acc3 +
            (List.finRange n).foldl (fun acc4 b₂ => acc4 + g4 a₁ a₂ b₁ b₂) 0) 0) 0) 0 = n * n := by
    have inner3 : ∀ a₁ a₂ b₁,
        (List.finRange n).foldl (fun acc4 b₂ => acc4 + g4 a₁ a₂ b₁ b₂) 0 =
        if a₁ == a₂ then 1 else 0 := by
      intro a₁ a₂ b₁
      dsimp [g4]
      cases ha : (a₁ == a₂)
      · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        rw [foldl_const, Nat.mul_zero]
      · simp only [Bool.true_and, ↓reduceIte]
        have : ∀ acc4 b₂, acc4 + (if (b₁ == b₂) = true then 1 else 0) =
                          acc4 + (if (b₂ == b₁) = true then 1 else 0) := by
          intro acc4 b₂
          by_cases h : b₁ = b₂
          · subst h; simp
          · have h1 : (b₁ == b₂) = false := beq_false_of_ne h
            have h2 : (b₂ == b₁) = false := beq_false_of_ne (Ne.symm h)
            simp [h1, h2]
        have hrw : (List.finRange n).foldl (fun acc4 b₂ => acc4 + if (b₁ == b₂) = true then 1 else 0) 0 =
                   (List.finRange n).foldl (fun acc4 b₂ => acc4 + if (b₂ == b₁) = true then 1 else 0) 0 := by
          congr; funext acc4 b₂; exact this acc4 b₂
        rw [hrw]
        exact foldl_delta_finRange b₁
    have inner2 : ∀ a₁ a₂,
        (List.finRange n).foldl (fun acc3 b₁ => acc3 +
          (List.finRange n).foldl (fun acc4 b₂ => acc4 + g4 a₁ a₂ b₁ b₂) 0) 0 =
        if a₁ == a₂ then n else 0 := by
      intro a₁ a₂
      have hrw : (List.finRange n).foldl (fun acc3 b₁ => acc3 +
          (List.finRange n).foldl (fun acc4 b₂ => acc4 + g4 a₁ a₂ b₁ b₂) 0) 0 =
          (List.finRange n).foldl (fun acc3 (_ : Fin n) => acc3 + if a₁ == a₂ then 1 else 0) 0 := by
        congr; funext acc3 b₁; rw [inner3]
      rw [hrw, foldl_const, List.length_finRange]
      cases (a₁ == a₂) <;> simp
    have inner1 : ∀ a₁,
        (List.finRange n).foldl (fun acc2 a₂ => acc2 +
          (List.finRange n).foldl (fun acc3 b₁ => acc3 +
            (List.finRange n).foldl (fun acc4 b₂ => acc4 + g4 a₁ a₂ b₁ b₂) 0) 0) 0 = n := by
      intro a₁
      have hrw : (List.finRange n).foldl (fun acc2 a₂ => acc2 +
          (List.finRange n).foldl (fun acc3 b₁ => acc3 +
            (List.finRange n).foldl (fun acc4 b₂ => acc4 + g4 a₁ a₂ b₁ b₂) 0) 0) 0 =
          (List.finRange n).foldl (fun acc2 a₂ => acc2 + if a₂ == a₁ then n else 0) 0 := by
        congr; funext acc2 a₂
        rw [inner2]
        by_cases h : a₁ = a₂
        · subst h; simp
        · have h1 : (a₁ == a₂) = false := beq_false_of_ne h
          have h2 : (a₂ == a₁) = false := beq_false_of_ne (Ne.symm h)
          simp [h1, h2]
      rw [hrw]
      have hscale : ∀ (l : List (Fin n)),
          l.foldl (fun acc x => acc + if x == a₁ then n else 0) 0 =
          (l.foldl (fun acc x => acc + if x == a₁ then 1 else 0) 0) * n := by
        intro l
        induction l with
        | nil => simp
        | cons x xs ih =>
          simp only [List.foldl_cons, Nat.zero_add]
          rw [foldl_add_shift xs (fun y => if y == a₁ then n else 0),
              foldl_add_shift xs (fun y => if y == a₁ then 1 else 0),
              ih, Nat.add_mul]
          cases (x == a₁) <;> simp
      rw [hscale, foldl_delta_finRange, Nat.one_mul]
    have hrw0 : (List.finRange n).foldl (fun acc a₁ => acc +
        (List.finRange n).foldl (fun acc2 a₂ => acc2 +
          (List.finRange n).foldl (fun acc3 b₁ => acc3 +
            (List.finRange n).foldl (fun acc4 b₂ => acc4 + g4 a₁ a₂ b₁ b₂) 0) 0) 0) 0 =
        (List.finRange n).foldl (fun acc (_ : Fin n) => acc + n) 0 := by
      congr; funext acc a₁; rw [inner1]
    rw [hrw0, foldl_const, List.length_finRange]
  rw [← hsum_g]
  have hge3 : ∀ a₁ a₂ b₁,
      (List.finRange n).foldl (fun acc4 b₂ => acc4 + f4 a₁ a₂ b₁ b₂) 0 ≥
      (List.finRange n).foldl (fun acc4 b₂ => acc4 + g4 a₁ a₂ b₁ b₂) 0 :=
    fun a₁ a₂ b₁ => foldl_add_ge_diag _ _ _ (fun b₂ _ => hge4 a₁ a₂ b₁ b₂)
  have hge2 : ∀ a₁ a₂,
      (List.finRange n).foldl (fun acc3 b₁ => acc3 +
        (List.finRange n).foldl (fun acc4 b₂ => acc4 + f4 a₁ a₂ b₁ b₂) 0) 0 ≥
      (List.finRange n).foldl (fun acc3 b₁ => acc3 +
        (List.finRange n).foldl (fun acc4 b₂ => acc4 + g4 a₁ a₂ b₁ b₂) 0) 0 :=
    fun a₁ a₂ => foldl_add_ge_diag _ _ _ (fun b₁ _ => hge3 a₁ a₂ b₁)
  have hge1 : ∀ a₁,
      (List.finRange n).foldl (fun acc2 a₂ => acc2 +
        (List.finRange n).foldl (fun acc3 b₁ => acc3 +
          (List.finRange n).foldl (fun acc4 b₂ => acc4 + f4 a₁ a₂ b₁ b₂) 0) 0) 0 ≥
      (List.finRange n).foldl (fun acc2 a₂ => acc2 +
        (List.finRange n).foldl (fun acc3 b₁ => acc3 +
          (List.finRange n).foldl (fun acc4 b₂ => acc4 + g4 a₁ a₂ b₁ b₂) 0) 0) 0 :=
    fun a₁ => foldl_add_ge_diag _ _ _ (fun a₂ _ => hge2 a₁ a₂)
  rw [foldl_add_eq_iff _ _ _ (fun a₁ _ => hge1 a₁)]
  constructor
  · intro hall a₁ a₂ b₁ b₂ h1 h2 h3 h4
    have h1' := (foldl_add_eq_iff _ _ _ (fun a₂ _ => hge2 a₁ a₂)).mp (hall a₁ (List.mem_finRange a₁)) a₂ (List.mem_finRange a₂)
    have h2' := (foldl_add_eq_iff _ _ _ (fun b₁ _ => hge3 a₁ a₂ b₁)).mp h1' b₁ (List.mem_finRange b₁)
    have h3' := (foldl_add_eq_iff _ _ _ (fun b₂ _ => hge4 a₁ a₂ b₁ b₂)).mp h2' b₂ (List.mem_finRange b₂)
    have hrect : isEntanglingRect A a₁ a₂ b₁ b₂ = true := by
      simp [isEntanglingRect, h1, h2, h3, h4]
    dsimp [f4, g4] at h3'
    rw [hrect] at h3'
    simp only [↓reduceIte] at h3'
    cases ha : (a₁ == a₂) <;> cases hb : (b₁ == b₂)
    · simp [ha, hb] at h3'
    · simp [ha, hb] at h3'
    · simp [ha, hb] at h3'
    · exact ⟨eq_of_beq ha, eq_of_beq hb⟩
  · intro hMax a₁ _
    rw [foldl_add_eq_iff _ _ _ (fun a₂ _ => hge2 a₁ a₂)]
    intro a₂ _
    rw [foldl_add_eq_iff _ _ _ (fun b₁ _ => hge3 a₁ a₂ b₁)]
    intro b₁ _
    rw [foldl_add_eq_iff _ _ _ (fun b₂ _ => hge4 a₁ a₂ b₁ b₂)]
    intro b₂ _
    dsimp [f4, g4]
    cases hrect : isEntanglingRect A a₁ a₂ b₁ b₂
    · cases ha : (a₁ == a₂) <;> cases hb : (b₁ == b₂)
      · rfl
      · rfl
      · rfl
      · have h1 := eq_of_beq ha; have h2 := eq_of_beq hb
        subst h1; subst h2
        simp [isEntanglingRect] at hrect
    · simp only [isEntanglingRect, Bool.and_eq_true, beq_iff_eq] at hrect
      obtain ⟨ha, hb⟩ := hMax a₁ a₂ b₁ b₂ hrect.1.1.1 hrect.1.1.2 hrect.1.2 hrect.2
      subst ha; subst hb
      simp

/-- **Theorem T03b (Zero Entangling Power for Lyubashenko Solutions):** Every finite Lyubashenko
    SYBA satisfies `I_EP(A) = n^4` (exact vanishing entangling power `e_p = 0`). -/
theorem lyubashenko_entanglingRectCount {n : Nat} (A : FinSYBA n) (hLyub : Lyubashenko A) :
    entanglingRectCount A = n * (n * (n * n)) := by
  rw [entanglingRectCount_eq_sum]
  have hall : ∀ a₁ a₂ b₁ b₂ : Fin n, isEntanglingRect A a₁ a₂ b₁ b₂ = true := by
    intro a₁ a₂ b₁ b₂
    simp only [isEntanglingRect, Bool.and_eq_true, beq_iff_eq]
    exact ⟨⟨⟨hLyub.1 a₁ a₂ b₁, hLyub.1 a₁ a₂ b₂⟩, hLyub.2 a₁ b₁ b₂⟩, hLyub.2 a₂ b₁ b₂⟩
  have hrw : ∀ a₁ a₂ b₁,
      (List.finRange n).foldl (fun acc4 b₂ => acc4 + if isEntanglingRect A a₁ a₂ b₁ b₂ then 1 else 0) 0 = n := by
    intro a₁ a₂ b₁
    have h1 : (List.finRange n).foldl (fun acc4 b₂ => acc4 + if isEntanglingRect A a₁ a₂ b₁ b₂ then 1 else 0) 0 =
              (List.finRange n).foldl (fun acc4 (_ : Fin n) => acc4 + 1) 0 := by
      congr; funext acc4 b₂; rw [hall a₁ a₂ b₁ b₂]; rfl
    rw [h1, foldl_const, List.length_finRange, Nat.mul_one]
  have h2 : ∀ a₁ a₂,
      (List.finRange n).foldl (fun acc3 b₁ => acc3 +
        (List.finRange n).foldl (fun acc4 b₂ => acc4 + if isEntanglingRect A a₁ a₂ b₁ b₂ then 1 else 0) 0) 0 = n * n := by
    intro a₁ a₂
    have : (List.finRange n).foldl (fun acc3 b₁ => acc3 +
        (List.finRange n).foldl (fun acc4 b₂ => acc4 + if isEntanglingRect A a₁ a₂ b₁ b₂ then 1 else 0) 0) 0 =
        (List.finRange n).foldl (fun acc3 (_ : Fin n) => acc3 + n) 0 := by
      congr; funext acc3 b₁; rw [hrw]
    rw [this, foldl_const, List.length_finRange]
  have h3 : ∀ a₁,
      (List.finRange n).foldl (fun acc2 a₂ => acc2 +
        (List.finRange n).foldl (fun acc3 b₁ => acc3 +
          (List.finRange n).foldl (fun acc4 b₂ => acc4 + if isEntanglingRect A a₁ a₂ b₁ b₂ then 1 else 0) 0) 0) 0 = n * (n * n) := by
    intro a₁
    have : (List.finRange n).foldl (fun acc2 a₂ => acc2 +
        (List.finRange n).foldl (fun acc3 b₁ => acc3 +
          (List.finRange n).foldl (fun acc4 b₂ => acc4 + if isEntanglingRect A a₁ a₂ b₁ b₂ then 1 else 0) 0) 0) 0 =
        (List.finRange n).foldl (fun acc2 (_ : Fin n) => acc2 + n * n) 0 := by
      congr; funext acc2 a₂; rw [h2]
    rw [this, foldl_const, List.length_finRange]
  have h4 : (List.finRange n).foldl (fun acc a₁ => acc +
      (List.finRange n).foldl (fun acc2 a₂ => acc2 +
        (List.finRange n).foldl (fun acc3 b₁ => acc3 +
          (List.finRange n).foldl (fun acc4 b₂ => acc4 + if isEntanglingRect A a₁ a₂ b₁ b₂ then 1 else 0) 0) 0) 0) 0 =
      (List.finRange n).foldl (fun acc (_ : Fin n) => acc + n * (n * n)) 0 := by
    congr; funext acc a₁; rw [h3]
  rw [h4, foldl_const, List.length_finRange]

/-! ### T04-T10: Universal Collapse & Structural Equivalence Theorems (Arbitrary Type α) -/

/-- **Theorem T04a (Universal Left-Latin Idempotent Quandle Collapse, Theorem C3):**
    Over ANY type `α` (finite or infinite), every left-idempotent, left-Latin SYBA collapses
    to a Latin quandle (`x ◁ y = x` and left self-distributivity). -/
theorem squareFree_leftLatin_quandle_collapse {α : Type} (A : SYBA α)
    (h : LeftIdemLeftLatin A) : LatinQuandle A := by
  obtain ⟨hIdem, hLCL, hRCL⟩ := h
  have hProj : ∀ x y : α, A.actR x y = x := by
    intro x y
    have hyb := A.yb1 x y y
    rw [hIdem y] at hyb
    have h1 : A.actL (A.actL x y) (A.actL x y) = A.actL (A.actL x y) (A.actL (A.actR x y) y) := by
      rw [hIdem (A.actL x y)]
      exact hyb
    have h2 : A.actL x y = A.actL (A.actR x y) y := hLCL _ _ _ h1
    exact (hRCL x (A.actR x y) y h2).symm
  exact ⟨hProj, hLCL, hIdem, hRCL⟩

/-- **Theorem T04b (Mirror Right-Latin Idempotent Quandle Collapse):**
    Over ANY type `α`, every right-idempotent, right-Latin SYBA collapses to a right quandle
    (`x ▷ y = y`). -/
theorem squareFree_rightLatin_quandle_collapse {α : Type} (A : SYBA α)
    (h : RightIdemRightLatin A) : RightQuandleLaw A := by
  obtain ⟨hIdem, hLCR, hRCR⟩ := h
  have hProj : ∀ x y : α, A.actL x y = y := by
    intro x y
    have hyb := A.yb3 x x y
    rw [hIdem x] at hyb
    have h1 : A.actR (A.actR x y) (A.actR x y) = A.actR (A.actR x (A.actL x y)) (A.actR x y) := by
      rw [hIdem (A.actR x y)]
      exact hyb
    have h2 : A.actR x y = A.actR x (A.actL x y) := hRCR _ _ _ h1
    exact (hLCR x y (A.actL x y) h2).symm
  exact ⟨hProj, hRCR, hIdem⟩

/-- **Theorem T05a (Sharp Universal Collapse):** Left-idempotency + Left-Latin + `LeftCancelR`
    already forces triviality (`|X| ≤ 1`) over ANY type `α`. -/
theorem leftIdem_leftLatin_leftCancelR_trivial {α : Type} (A : SYBA α)
    (h1 : LeftIdemLeftLatin A) (hLCR : LeftCancelR A) : TrivialSYBA A := by
  have hProj := (squareFree_leftLatin_quandle_collapse A h1).1
  intro x y
  have hEq : A.actR x x = A.actR x y := by rw [hProj x x, hProj x y]
  exact hLCR x x y hEq

/-- **Theorem T05b (Universal Square-Free 2-Unitary Impossibility, Corollary C4):**
    Over ANY type `α` (finite or infinite), NO non-trivial square-free 2-unitary Yang-Baxter
    algebra exists (`SqFreeTwoUnitary A → ∀ x y, x = y`). -/
theorem squareFree_twoUnitary_trivial_collapse {α : Type} (A : SYBA α)
    (h : SqFreeTwoUnitary A) : TrivialSYBA A := by
  obtain ⟨hLIdem, _, _, hLCL, hRCL, hLCR, _⟩ := h
  exact leftIdem_leftLatin_leftCancelR_trivial A ⟨hLIdem, hLCL, hRCL⟩ hLCR

/-- **Theorem T06 (Bi-Latin / Cancellation Implies Irretractability):**
    Over ANY type `α`, either `RightCancelL A` or `LeftCancelR A` forces `Irretractable A`
    (hence every `TwoUnitary` SYBA has trivial retract equivalence `Ret(X, r) ≅ (X, r)`). -/
theorem rightCancelL_implies_irretractable {α : Type} (A : SYBA α)
    (h : RightCancelL A) : Irretractable A := by
  intro x y hL _
  exact h x y x (hL x)

theorem leftCancelR_implies_irretractable {α : Type} (A : SYBA α)
    (h : LeftCancelR A) : Irretractable A := by
  intro x y _ hR
  exact h x x y (hR x)

theorem twoUnitary_implies_irretractable {α : Type} (A : SYBA α)
    (h : TwoUnitary A) : Irretractable A :=
  rightCancelL_implies_irretractable A h.2.2.1

/-- **Theorem T07 (Self-Dual Operations Force Full Associativity):**
    Over ANY type `α`, if `x ▷ y = x ◁ y` for all `x, y`, then `BothAssoc A ∧ CrossAssoc A`. -/
theorem selfDualOps_implies_bothAssoc_crossAssoc {α : Type} (A : SYBA α)
    (h : SelfDualOps A) : BothAssoc A ∧ CrossAssoc A := by
  have hAssocL : AssocL A := by
    intro x y z
    have h1 := A.yb1 x y z
    have h2 := A.yb2 x y z
    have h3 := A.yb3 x y z
    -- Rewrite all actR into actL via h
    have h1' : A.actL x (A.actL y z) = A.actL (A.actL x y) (A.actL (A.actL x y) z) := by
      rw [← h x y] at h1; exact h1
    have h2' : A.actL (A.actL x y) (A.actL (A.actL x y) z) = A.actL (A.actL x (A.actL y z)) (A.actL y z) := by
      rw [← h x y, ← h (A.actL x y), ← h x (A.actL y z), ← h y z] at h2; exact h2
    have h3' : A.actL (A.actL x y) z = A.actL (A.actL x (A.actL y z)) (A.actL y z) := by
      rw [← h x y, ← h (A.actL x y) z, ← h x (A.actL y z), ← h y z, ← h (A.actL x (A.actL y z))] at h3
      exact h3
    exact h3'.trans (h2'.symm.trans h1'.symm)
  have hAssocR : AssocR A := by
    intro x y z
    rw [← h x y, ← h (A.actL x y) z, ← h y z, ← h x (A.actL y z)]
    exact hAssocL x y z
  have hCross : CrossAssoc A := by
    intro x y z
    rw [← h (A.actL x y) z, ← h y z]
    exact hAssocL x y z
  exact ⟨⟨hAssocL, hAssocR⟩, hCross⟩

/-- **Theorem T08 (Steiner Quasigroup Collapse & Exact Cubic Braid):**
    Over ANY type `α`, `SteinerL A` (`CommutativeL ∧ LeftIdem ∧ LeftActionInv`) forces
    `LatinQuandle A`, `KeiLaw A`, and exact `CubicBraid A` (`r^3(x, y) = (x, y)`). -/
theorem steinerL_implies_quandle_and_cubicBraid {α : Type} (A : SYBA α)
    (h : SteinerL A) : LatinQuandle A ∧ KeiLaw A ∧ CubicBraid A := by
  obtain ⟨hComm, hIdem, hInv⟩ := h
  have hLCL : LeftCancelL A := by
    intro x y z hyz
    have := congrArg (A.actL x) hyz
    rwa [hInv x y, hInv x z] at this
  have hRCL : RightCancelL A := by
    intro x y z hxz
    rw [hComm x z, hComm y z] at hxz
    exact hLCL z x y hxz
  have hLQ : LatinQuandle A := squareFree_leftLatin_quandle_collapse A ⟨hIdem, hLCL, hRCL⟩
  have hProj : RightProjR A := hLQ.1
  have hKei : KeiLaw A := ⟨hProj, hIdem, hInv⟩
  have hCubic : CubicBraid A := by
    intro x y
    change (A.actL (A.actL (A.actL x y) (A.actR x y)) (A.actR (A.actL x y) (A.actR x y)),
            A.actR (A.actL (A.actL x y) (A.actR x y)) (A.actR (A.actL x y) (A.actR x y))) = (x, y)
    rw [hProj x y, hProj (A.actL x y) x, hProj (A.actL (A.actL x y) x) (A.actL x y)]
    have hstep1 : A.actL (A.actL x y) x = y := by
      rw [hComm (A.actL x y) x, hInv x y]
    rw [hstep1]
    have hstep2 : A.actL y (A.actL x y) = x := by
      rw [hComm x y, hInv y x]
    exact Prod.ext hstep2 rfl
  exact ⟨hLQ, hKei, hCubic⟩

/-- **Theorem T09 (Left Self-Distributivity Equivalence under Cancellation):**
    Over ANY type `α`, assuming `LeftCancelL A`, `LeftSelfDist A ↔ CrossActInvL A`. -/
theorem ld_cancel_iff_crossActInvL {α : Type} (A : SYBA α) (hLCL : LeftCancelL A) :
    LeftSelfDist A ↔ CrossActInvL A := by
  constructor
  · intro hLSD x y z
    have h1 := A.yb1 x y z
    rw [hLSD x y z] at h1
    exact (hLCL (A.actL x y) (A.actL x z) (A.actL (A.actR x y) z) h1).symm
  · intro hCAI x y z
    have h1 := A.yb1 x y z
    rw [hCAI x y z] at h1
    exact h1

/-- **Theorem T10 (Mirror Duality Preservation):** Mirror reversal preserves `TwoUnitary` and
    `Involutive` over ANY type `α`. -/
theorem mirrorSYBA_preserves_twoUnitary {α : Type} (A : SYBA α) :
    TwoUnitary A ↔ TwoUnitary (mirrorSYBA A) := by
  constructor
  · rintro ⟨hinj, hLCL, hRCL, hLCR, hRCR⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x₁ y₁ x₂ y₂ hL hR
      have ⟨hy, hx⟩ := hinj y₁ x₁ y₂ x₂ hR hL
      exact ⟨hx, hy⟩
    · intro x y z h; exact hRCR y z x h
    · intro x y z h; exact hLCR z x y h
    · intro x y z h; exact hRCL y z x h
    · intro x y z h; exact hLCL z x y h
  · rintro ⟨hinj, hLCL, hRCL, hLCR, hRCR⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x₁ y₁ x₂ y₂ hL hR
      have ⟨hy, hx⟩ := hinj y₁ x₁ y₂ x₂ hR hL
      exact ⟨hx, hy⟩
    · intro x y z h; exact hRCR y z x h
    · intro x y z h; exact hLCR z x y h
    · intro x y z h; exact hRCL y z x h
    · intro x y z h; exact hLCL z x y h

theorem mirrorSYBA_preserves_involutive {α : Type} (A : SYBA α) :
    Involutive A ↔ Involutive (mirrorSYBA A) := by
  constructor
  · intro h x y
    have hxy := h y x
    have h1 := congrArg Prod.fst hxy
    have h2 := congrArg Prod.snd hxy
    exact Prod.ext h2 h1
  · intro h x y
    have hxy := h y x
    have h1 := congrArg Prod.fst hxy
    have h2 := congrArg Prod.snd hxy
    exact Prod.ext h2 h1

end YBLattice
