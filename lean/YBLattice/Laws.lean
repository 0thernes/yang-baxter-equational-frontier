/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue

Canonical 144-Law Catalog for Set-Theoretic Quantum Yang-Baxter Algebras (SYBA).
Every Law000..Law143 is polymorphic over arbitrary types alpha and decidable on FinSYBA n.
-/
module

public import YBLattice.Basic

@[expose] public section

namespace YBLattice

/-- Universal implication between two SYBA laws across all types α. -/
def LawImplies (P Q : ∀ {α : Type}, SYBA α → Prop) : Prop :=
  ∀ {α : Type} (A : SYBA α), P A → Q A

/-- Transitivity of universal SYBA law implication. -/
theorem lawImplies_trans {P Q R : ∀ {α : Type}, SYBA α → Prop}
    (h1 : LawImplies P Q) (h2 : LawImplies Q R) : LawImplies P R :=
  fun A hP => h2 A (h1 A hP)

/-- Separation of two SYBA laws by any concrete witness (finite or infinite). -/
theorem not_lawImplies_of_witness {P Q : ∀ {α : Type}, SYBA α → Prop}
    {α : Type} (A : SYBA α) (hP : P A) (hnotQ : ¬ Q A) : ¬ LawImplies P Q :=
  fun hImp => hnotQ (hImp A hP)

/-- L000 (TrivialSYBA, family F0_BraidOrder): \forall x,y,\; x = y. -/
abbrev L000 {α : Type} (_ : SYBA α) : Prop :=
  ∀ x y : α, x = y

abbrev TrivialSYBA {α : Type} (A : SYBA α) : Prop := L000 A

/-- L001 (IdMap, family F0_BraidOrder): \forall x,y,\; x \triangleright y = x \land x \triangleleft y = y. -/
abbrev L001 {α : Type} (A : SYBA α) : Prop :=
  ∀ x y : α, A.actL x y = x ∧ A.actR x y = y

abbrev IdMap {α : Type} (A : SYBA α) : Prop := L001 A

/-- L002 (SwapMap, family F0_BraidOrder): \forall x,y,\; x \triangleright y = y \land x \triangleleft y = x. -/
abbrev L002 {α : Type} (A : SYBA α) : Prop :=
  ∀ x y : α, A.actL x y = y ∧ A.actR x y = x

abbrev SwapMap {α : Type} (A : SYBA α) : Prop := L002 A

/-- L003 (Involutive, family F0_BraidOrder): \forall x,y,\; r^2(x,y) = (x,y). -/
abbrev L003 {α : Type} (A : SYBA α) : Prop :=
  ∀ x y : α, A.rPow 2 (x, y) = (x, y)

abbrev Involutive {α : Type} (A : SYBA α) : Prop := L003 A

/-- L004 (CubicBraid, family F0_BraidOrder): \forall x,y,\; r^3(x,y) = (x,y). -/
abbrev L004 {α : Type} (A : SYBA α) : Prop :=
  ∀ x y : α, A.rPow 3 (x, y) = (x, y)

abbrev CubicBraid {α : Type} (A : SYBA α) : Prop := L004 A

/-- L005 (QuarticBraid, family F0_BraidOrder): \forall x,y,\; r^4(x,y) = (x,y). -/
abbrev L005 {α : Type} (A : SYBA α) : Prop :=
  ∀ x y : α, A.rPow 4 (x, y) = (x, y)

abbrev QuarticBraid {α : Type} (A : SYBA α) : Prop := L005 A

/-- L006 (SexticBraid, family F0_BraidOrder): \forall x,y,\; r^6(x,y) = (x,y). -/
abbrev L006 {α : Type} (A : SYBA α) : Prop :=
  ∀ x y : α, A.rPow 6 (x, y) = (x, y)

abbrev SexticBraid {α : Type} (A : SYBA α) : Prop := L006 A

/-- L007 (IdempotentR, family F0_BraidOrder): \forall x,y,\; r^2(x,y) = r(x,y). -/
abbrev L007 {α : Type} (A : SYBA α) : Prop :=
  ∀ x y : α, A.rPow 2 (x, y) = A.rMap (x, y)

abbrev IdempotentR {α : Type} (A : SYBA α) : Prop := L007 A

/-- L008 (DualSymmetric, family F0_BraidOrder): \forall x,y,\; x \triangleright y = y \triangleleft x. -/
abbrev L008 {α : Type} (A : SYBA α) : Prop :=
  ∀ x y : α, A.actL x y = A.actR y x

abbrev DualSymmetric {α : Type} (A : SYBA α) : Prop := L008 A

/-- L009 (CommutativeL, family F0_BraidOrder): \forall x,y,\; x \triangleright y = y \triangleright x. -/
abbrev L009 {α : Type} (A : SYBA α) : Prop :=
  ∀ x y : α, A.actL x y = A.actL y x

abbrev CommutativeL {α : Type} (A : SYBA α) : Prop := L009 A

/-- L010 (CommutativeR, family F0_BraidOrder): \forall x,y,\; x \triangleleft y = y \triangleleft x. -/
abbrev L010 {α : Type} (A : SYBA α) : Prop :=
  ∀ x y : α, A.actR x y = A.actR y x

abbrev CommutativeR {α : Type} (A : SYBA α) : Prop := L010 A

/-- L011 (BothCommutative, family F0_BraidOrder): \mathrm{CommutativeL} \land \mathrm{CommutativeR}. -/
abbrev L011 {α : Type} (A : SYBA α) : Prop :=
  (∀ x y : α, A.actL x y = A.actL y x) ∧ (∀ x y : α, A.actR x y = A.actR y x)

abbrev BothCommutative {α : Type} (A : SYBA α) : Prop := L011 A

/-- L012 (LeftCancelL, family F1_Unitarity): \forall x,y,z,\; x\triangleright y = x\triangleright z \Rightarrow y=z. -/
abbrev L012 {α : Type} (A : SYBA α) : Prop :=
  ∀ x y z : α, A.actL x y = A.actL x z → y = z

abbrev LeftCancelL {α : Type} (A : SYBA α) : Prop := L012 A

/-- L013 (RightCancelL, family F1_Unitarity): \forall x,y,z,\; x\triangleright z = y\triangleright z \Rightarrow x=y. -/
abbrev L013 {α : Type} (A : SYBA α) : Prop :=
  ∀ x y z : α, A.actL x z = A.actL y z → x = y

abbrev RightCancelL {α : Type} (A : SYBA α) : Prop := L013 A

/-- L014 (LeftCancelR, family F1_Unitarity): \forall x,y,z,\; x\triangleleft y = x\triangleleft z \Rightarrow y=z. -/
abbrev L014 {α : Type} (A : SYBA α) : Prop :=
  ∀ x y z : α, A.actR x y = A.actR x z → y = z

abbrev LeftCancelR {α : Type} (A : SYBA α) : Prop := L014 A

/-- L015 (RightCancelR, family F1_Unitarity): \forall x,y,z,\; x\triangleleft z = y\triangleleft z \Rightarrow x=y. -/
abbrev L015 {α : Type} (A : SYBA α) : Prop :=
  ∀ x y z : α, A.actR x z = A.actR y z → x = y

abbrev RightCancelR {α : Type} (A : SYBA α) : Prop := L015 A

/-- L016 (NonDegenerate, family F1_Unitarity): \mathrm{LeftCancelL} \land \mathrm{RightCancelR}. -/
abbrev L016 {α : Type} (A : SYBA α) : Prop :=
  (∀ x y z : α, A.actL x y = A.actL x z → y = z) ∧ (∀ x y z : α, A.actR x z = A.actR y z → x = y)

abbrev NonDegenerate {α : Type} (A : SYBA α) : Prop := L016 A

/-- L017 (LeftLatin, family F1_Unitarity): \mathrm{LeftCancelL} \land \mathrm{RightCancelL}. -/
abbrev L017 {α : Type} (A : SYBA α) : Prop :=
  (∀ x y z : α, A.actL x y = A.actL x z → y = z) ∧ (∀ x y z : α, A.actL x z = A.actL y z → x = y)

abbrev LeftLatin {α : Type} (A : SYBA α) : Prop := L017 A

/-- L018 (RightLatin, family F1_Unitarity): \mathrm{LeftCancelR} \land \mathrm{RightCancelR}. -/
abbrev L018 {α : Type} (A : SYBA α) : Prop :=
  (∀ x y z : α, A.actR x y = A.actR x z → y = z) ∧ (∀ x y z : α, A.actR x z = A.actR y z → x = y)

abbrev RightLatin {α : Type} (A : SYBA α) : Prop := L018 A

/-- L019 (BiLatin, family F1_Unitarity): \mathrm{LeftLatin} \land \mathrm{RightLatin}. -/
abbrev L019 {α : Type} (A : SYBA α) : Prop :=
  (∀ x y z : α, A.actL x y = A.actL x z → y = z) ∧ (∀ x y z : α, A.actL x z = A.actL y z → x = y) ∧ (∀ x y z : α, A.actR x y = A.actR x z → y = z) ∧ (∀ x y z : α, A.actR x z = A.actR y z → x = y)

abbrev BiLatin {α : Type} (A : SYBA α) : Prop := L019 A

/-- L020 (InjectiveR, family F1_Unitarity): \forall x_1,y_1,x_2,y_2,\; r(x_1,y_1)=r(x_2,y_2) \Rightarrow x_1=x_2 \land y_1=y_2. -/
abbrev L020 {α : Type} (A : SYBA α) : Prop :=
  ∀ x₁ y₁ x₂ y₂ : α, A.actL x₁ y₁ = A.actL x₂ y₂ → A.actR x₁ y₁ = A.actR x₂ y₂ → x₁ = x₂ ∧ y₁ = y₂

abbrev InjectiveR {α : Type} (A : SYBA α) : Prop := L020 A

/-- L021 (DualUnitary, family F1_Unitarity): \mathrm{InjectiveR} \land \mathrm{NonDegenerate}. -/
abbrev L021 {α : Type} (A : SYBA α) : Prop :=
  (∀ x₁ y₁ x₂ y₂ : α, A.actL x₁ y₁ = A.actL x₂ y₂ → A.actR x₁ y₁ = A.actR x₂ y₂ → x₁ = x₂ ∧ y₁ = y₂) ∧ (∀ x y z : α, A.actL x y = A.actL x z → y = z) ∧ (∀ x y z : α, A.actR x z = A.actR y z → x = y)

abbrev DualUnitary {α : Type} (A : SYBA α) : Prop := L021 A

/-- L022 (TwoUnitary, family F1_Unitarity): \mathrm{InjectiveR} \land \mathrm{BiLatin}. -/
abbrev L022 {α : Type} (A : SYBA α) : Prop :=
  (∀ x₁ y₁ x₂ y₂ : α, A.actL x₁ y₁ = A.actL x₂ y₂ → A.actR x₁ y₁ = A.actR x₂ y₂ → x₁ = x₂ ∧ y₁ = y₂) ∧ (∀ x y z : α, A.actL x y = A.actL x z → y = z) ∧ (∀ x y z : α, A.actL x z = A.actL y z → x = y) ∧ (∀ x y z : α, A.actR x y = A.actR x z → y = z) ∧ (∀ x y z : α, A.actR x z = A.actR y z → x = y)

abbrev TwoUnitary {α : Type} (A : SYBA α) : Prop := L022 A

/-- L023 (InvolTwoUnitary, family F1_Unitarity): \mathrm{Involutive} \land \mathrm{TwoUnitary}. -/
abbrev L023 {α : Type} (A : SYBA α) : Prop :=
  (∀ x y : α, A.rPow 2 (x, y) = (x, y)) ∧ (∀ x₁ y₁ x₂ y₂ : α, A.actL x₁ y₁ = A.actL x₂ y₂ → A.actR x₁ y₁ = A.actR x₂ y₂ → x₁ = x₂ ∧ y₁ = y₂) ∧ (∀ x y z : α, A.actL x y = A.actL x z → y = z) ∧ (∀ x y z : α, A.actL x z = A.actL y z → x = y) ∧ (∀ x y z : α, A.actR x y = A.actR x z → y = z) ∧ (∀ x y z : α, A.actR x z = A.actR y z → x = y)

abbrev InvolTwoUnitary {α : Type} (A : SYBA α) : Prop := L023 A

/-- L024 (LeftIdem, family F2_Diagonal): \forall x,\; x\triangleright x = x. -/
abbrev L024 {α : Type} (A : SYBA α) : Prop :=
  ∀ x : α, A.actL x x = x

abbrev LeftIdem {α : Type} (A : SYBA α) : Prop := L024 A

/-- L025 (RightIdem, family F2_Diagonal): \forall x,\; x\triangleleft x = x. -/
abbrev L025 {α : Type} (A : SYBA α) : Prop :=
  ∀ x : α, A.actR x x = x

abbrev RightIdem {α : Type} (A : SYBA α) : Prop := L025 A

/-- L026 (SquareFree, family F2_Diagonal): \mathrm{LeftIdem} \land \mathrm{RightIdem}. -/
abbrev L026 {α : Type} (A : SYBA α) : Prop :=
  (∀ x : α, A.actL x x = x) ∧ (∀ x : α, A.actR x x = x)

abbrev SquareFree {α : Type} (A : SYBA α) : Prop := L026 A

/-- L027 (DiagEqual, family F2_Diagonal): \forall x,\; x\triangleright x = x\triangleleft x. -/
abbrev L027 {α : Type} (A : SYBA α) : Prop :=
  ∀ x : α, A.actL x x = A.actR x x

abbrev DiagEqual {α : Type} (A : SYBA α) : Prop := L027 A

/-- L028 (DiagLInvol, family F2_Diagonal): \forall x,\; (x\triangleright x)\triangleright(x\triangleright x) = x. -/
abbrev L028 {α : Type} (A : SYBA α) : Prop :=
  ∀ x : α, A.actL (A.actL x x) (A.actL x x) = x

abbrev DiagLInvol {α : Type} (A : SYBA α) : Prop := L028 A

/-- L029 (DiagRInvol, family F2_Diagonal): \forall x,\; (x\triangleleft x)\triangleleft(x\triangleleft x) = x. -/
abbrev L029 {α : Type} (A : SYBA α) : Prop :=
  ∀ x : α, A.actR (A.actR x x) (A.actR x x) = x

abbrev DiagRInvol {α : Type} (A : SYBA α) : Prop := L029 A

/-- L030 (DiagLIdem, family F2_Diagonal): \forall x,\; (x\triangleright x)\triangleright(x\triangleright x) = x\triangleright x. -/
abbrev L030 {α : Type} (A : SYBA α) : Prop :=
  ∀ x : α, A.actL (A.actL x x) (A.actL x x) = A.actL x x

abbrev DiagLIdem {α : Type} (A : SYBA α) : Prop := L030 A

/-- L031 (DiagRIdem, family F2_Diagonal): \forall x,\; (x\triangleleft x)\triangleleft(x\triangleleft x) = x\triangleleft x. -/
abbrev L031 {α : Type} (A : SYBA α) : Prop :=
  ∀ x : α, A.actR (A.actR x x) (A.actR x x) = A.actR x x

abbrev DiagRIdem {α : Type} (A : SYBA α) : Prop := L031 A

/-- L032 (DiagLInj, family F2_Diagonal): \forall x,y,\; x\triangleright x = y\triangleright y \Rightarrow x=y. -/
abbrev L032 {α : Type} (A : SYBA α) : Prop :=
  ∀ x y : α, A.actL x x = A.actL y y → x = y

abbrev DiagLInj {α : Type} (A : SYBA α) : Prop := L032 A

/-- L033 (DiagRInj, family F2_Diagonal): \forall x,y,\; x\triangleleft x = y\triangleleft y \Rightarrow x=y. -/
abbrev L033 {α : Type} (A : SYBA α) : Prop :=
  ∀ x y : α, A.actR x x = A.actR y y → x = y

abbrev DiagRInj {α : Type} (A : SYBA α) : Prop := L033 A

/-- L034 (DiagLConst, family F2_Diagonal): \forall x,y,\; x\triangleright x = y\triangleright y. -/
abbrev L034 {α : Type} (A : SYBA α) : Prop :=
  ∀ x y : α, A.actL x x = A.actL y y

abbrev DiagLConst {α : Type} (A : SYBA α) : Prop := L034 A

/-- L035 (DiagRConst, family F2_Diagonal): \forall x,y,\; x\triangleleft x = y\triangleleft y. -/
abbrev L035 {α : Type} (A : SYBA α) : Prop :=
  ∀ x y : α, A.actR x x = A.actR y y

abbrev DiagRConst {α : Type} (A : SYBA α) : Prop := L035 A

/-- L036 (LeftSelfDist, family F3_SelfDist): \forall x,y,z,\; x\triangleright(y\triangleright z) = (x\triangleright y)\triangleright(x\triangleright z). -/
abbrev L036 {α : Type} (A : SYBA α) : Prop :=
  ∀ x y z : α, A.actL x (A.actL y z) = A.actL (A.actL x y) (A.actL x z)

abbrev LeftSelfDist {α : Type} (A : SYBA α) : Prop := L036 A

/-- L037 (RightSelfDistL, family F3_SelfDist): \forall x,y,z,\; (x\triangleright y)\triangleright z = (x\triangleright z)\triangleright(y\triangleright z). -/
abbrev L037 {α : Type} (A : SYBA α) : Prop :=
  ∀ x y z : α, A.actL (A.actL x y) z = A.actL (A.actL x z) (A.actL y z)

abbrev RightSelfDistL {α : Type} (A : SYBA α) : Prop := L037 A

/-- L038 (LeftSelfDistR, family F3_SelfDist): \forall x,y,z,\; x\triangleleft(y\triangleleft z) = (x\triangleleft y)\triangleleft(x\triangleleft z). -/
abbrev L038 {α : Type} (A : SYBA α) : Prop :=
  ∀ x y z : α, A.actR x (A.actR y z) = A.actR (A.actR x y) (A.actR x z)

abbrev LeftSelfDistR {α : Type} (A : SYBA α) : Prop := L038 A

/-- L039 (RightSelfDistR, family F3_SelfDist): \forall x,y,z,\; (x\triangleleft y)\triangleleft z = (x\triangleleft z)\triangleleft(y\triangleleft z). -/
abbrev L039 {α : Type} (A : SYBA α) : Prop :=
  ∀ x y z : α, A.actR (A.actR x y) z = A.actR (A.actR x z) (A.actR y z)

abbrev RightSelfDistR {α : Type} (A : SYBA α) : Prop := L039 A

/-- L040 (RightProjR, family F3_SelfDist): \forall x,y,\; x\triangleleft y = x. -/
abbrev L040 {α : Type} (A : SYBA α) : Prop :=
  ∀ x y : α, A.actR x y = x

abbrev RightProjR {α : Type} (A : SYBA α) : Prop := L040 A

/-- L041 (LeftProjL, family F3_SelfDist): \forall x,y,\; x\triangleright y = y. -/
abbrev L041 {α : Type} (A : SYBA α) : Prop :=
  ∀ x y : α, A.actL x y = y

abbrev LeftProjL {α : Type} (A : SYBA α) : Prop := L041 A

/-- L042 (RackLaw, family F3_SelfDist): \mathrm{RightProjR} \land \mathrm{LeftCancelL}. -/
abbrev L042 {α : Type} (A : SYBA α) : Prop :=
  (∀ x y : α, A.actR x y = x) ∧ (∀ x y z : α, A.actL x y = A.actL x z → y = z)

abbrev RackLaw {α : Type} (A : SYBA α) : Prop := L042 A

/-- L043 (QuandleLaw, family F3_SelfDist): \mathrm{RackLaw} \land \mathrm{LeftIdem}. -/
abbrev L043 {α : Type} (A : SYBA α) : Prop :=
  (∀ x y : α, A.actR x y = x) ∧ (∀ x y z : α, A.actL x y = A.actL x z → y = z) ∧ (∀ x : α, A.actL x x = x)

abbrev QuandleLaw {α : Type} (A : SYBA α) : Prop := L043 A

/-- L044 (KeiLaw, family F3_SelfDist): \mathrm{RightProjR} \land \mathrm{LeftIdem} \land \mathrm{LeftActionInv}. -/
abbrev L044 {α : Type} (A : SYBA α) : Prop :=
  (∀ x y : α, A.actR x y = x) ∧ (∀ x : α, A.actL x x = x) ∧ (∀ x y : α, A.actL x (A.actL x y) = y)

abbrev KeiLaw {α : Type} (A : SYBA α) : Prop := L044 A

/-- L045 (LatinQuandle, family F3_SelfDist): \mathrm{QuandleLaw} \land \mathrm{RightCancelL}. -/
abbrev L045 {α : Type} (A : SYBA α) : Prop :=
  (∀ x y : α, A.actR x y = x) ∧ (∀ x y z : α, A.actL x y = A.actL x z → y = z) ∧ (∀ x : α, A.actL x x = x) ∧ (∀ x y z : α, A.actL x z = A.actL y z → x = y)

abbrev LatinQuandle {α : Type} (A : SYBA α) : Prop := L045 A

/-- L046 (RightRackLaw, family F3_SelfDist): \mathrm{LeftProjL} \land \mathrm{RightCancelR}. -/
abbrev L046 {α : Type} (A : SYBA α) : Prop :=
  (∀ x y : α, A.actL x y = y) ∧ (∀ x y z : α, A.actR x z = A.actR y z → x = y)

abbrev RightRackLaw {α : Type} (A : SYBA α) : Prop := L046 A

/-- L047 (RightQuandleLaw, family F3_SelfDist): \mathrm{RightRackLaw} \land \mathrm{RightIdem}. -/
abbrev L047 {α : Type} (A : SYBA α) : Prop :=
  (∀ x y : α, A.actL x y = y) ∧ (∀ x y z : α, A.actR x z = A.actR y z → x = y) ∧ (∀ x : α, A.actR x x = x)

abbrev RightQuandleLaw {α : Type} (A : SYBA α) : Prop := L047 A

/-- L048 (LeftLyubashenko, family F4_Lyubashenko): \forall x,y,z,\; x\triangleright z = y\triangleright z. -/
abbrev L048 {α : Type} (A : SYBA α) : Prop :=
  ∀ x y z : α, A.actL x z = A.actL y z

abbrev LeftLyubashenko {α : Type} (A : SYBA α) : Prop := L048 A

/-- L049 (RightLyubashenko, family F4_Lyubashenko): \forall x,y,z,\; x\triangleleft y = x\triangleleft z. -/
abbrev L049 {α : Type} (A : SYBA α) : Prop :=
  ∀ x y z : α, A.actR x y = A.actR x z

abbrev RightLyubashenko {α : Type} (A : SYBA α) : Prop := L049 A

/-- L050 (Lyubashenko, family F4_Lyubashenko): \mathrm{LeftLyubashenko} \land \mathrm{RightLyubashenko}. -/
abbrev L050 {α : Type} (A : SYBA α) : Prop :=
  (∀ x y z : α, A.actL x z = A.actL y z) ∧ (∀ x y z : α, A.actR x y = A.actR x z)

abbrev Lyubashenko {α : Type} (A : SYBA α) : Prop := L050 A

/-- L051 (InvolLyubashenko, family F4_Lyubashenko): \mathrm{Lyubashenko} \land \mathrm{Involutive}. -/
abbrev L051 {α : Type} (A : SYBA α) : Prop :=
  (∀ x y z : α, A.actL x z = A.actL y z) ∧ (∀ x y z : α, A.actR x y = A.actR x z) ∧ (∀ x y : α, A.rPow 2 (x, y) = (x, y))

abbrev InvolLyubashenko {α : Type} (A : SYBA α) : Prop := L051 A

/-- L052 (LeftCommutingAct, family F4_Lyubashenko): \forall x,y,z,\; x\triangleright(y\triangleright z) = y\triangleright(x\triangleright z). -/
abbrev L052 {α : Type} (A : SYBA α) : Prop :=
  ∀ x y z : α, A.actL x (A.actL y z) = A.actL y (A.actL x z)

abbrev LeftCommutingAct {α : Type} (A : SYBA α) : Prop := L052 A

/-- L053 (RightCommutingAct, family F4_Lyubashenko): \forall x,y,z,\; (z\triangleleft y)\triangleleft x = (z\triangleleft x)\triangleleft y. -/
abbrev L053 {α : Type} (A : SYBA α) : Prop :=
  ∀ x y z : α, A.actR (A.actR z y) x = A.actR (A.actR z x) y

abbrev RightCommutingAct {α : Type} (A : SYBA α) : Prop := L053 A

/-- L054 (BiCommutingAct, family F4_Lyubashenko): \mathrm{LeftCommutingAct} \land \mathrm{RightCommutingAct}. -/
abbrev L054 {α : Type} (A : SYBA α) : Prop :=
  (∀ x y z : α, A.actL x (A.actL y z) = A.actL y (A.actL x z)) ∧ (∀ x y z : α, A.actR (A.actR z y) x = A.actR (A.actR z x) y)

abbrev BiCommutingAct {α : Type} (A : SYBA α) : Prop := L054 A

/-- L055 (LeftActionInv, family F4_Lyubashenko): \forall x,y,\; x\triangleright(x\triangleright y) = y. -/
abbrev L055 {α : Type} (A : SYBA α) : Prop :=
  ∀ x y : α, A.actL x (A.actL x y) = y

abbrev LeftActionInv {α : Type} (A : SYBA α) : Prop := L055 A

/-- L056 (RightActionInv, family F4_Lyubashenko): \forall x,y,\; (x\triangleleft y)\triangleleft y = x. -/
abbrev L056 {α : Type} (A : SYBA α) : Prop :=
  ∀ x y : α, A.actR (A.actR x y) y = x

abbrev RightActionInv {α : Type} (A : SYBA α) : Prop := L056 A

/-- L057 (BiActionInv, family F4_Lyubashenko): \mathrm{LeftActionInv} \land \mathrm{RightActionInv}. -/
abbrev L057 {α : Type} (A : SYBA α) : Prop :=
  (∀ x y : α, A.actL x (A.actL x y) = y) ∧ (∀ x y : α, A.actR (A.actR x y) y = x)

abbrev BiActionInv {α : Type} (A : SYBA α) : Prop := L057 A

/-- L058 (LeftActionOrd3, family F4_Lyubashenko): \forall x,y,\; x\triangleright(x\triangleright(x\triangleright y)) = y. -/
abbrev L058 {α : Type} (A : SYBA α) : Prop :=
  ∀ x y : α, A.actL x (A.actL x (A.actL x y)) = y

abbrev LeftActionOrd3 {α : Type} (A : SYBA α) : Prop := L058 A

/-- L059 (RightActionOrd3, family F4_Lyubashenko): \forall x,y,\; ((x\triangleleft y)\triangleleft y)\triangleleft y = x. -/
abbrev L059 {α : Type} (A : SYBA α) : Prop :=
  ∀ x y : α, A.actR (A.actR (A.actR x y) y) y = x

abbrev RightActionOrd3 {α : Type} (A : SYBA α) : Prop := L059 A

/-- L060 (GI_L1_Left, family F5_Retract): \forall x,y,z,\; (x\triangleright y)\triangleright z = y\triangleright z. -/
abbrev L060 {α : Type} (A : SYBA α) : Prop :=
  ∀ x y z : α, A.actL (A.actL x y) z = A.actL y z

abbrev GI_L1_Left {α : Type} (A : SYBA α) : Prop := L060 A

/-- L061 (GI_L1_Right, family F5_Retract): \forall x,y,z,\; z\triangleleft(x\triangleleft y) = z\triangleleft x. -/
abbrev L061 {α : Type} (A : SYBA α) : Prop :=
  ∀ x y z : α, A.actR z (A.actR x y) = A.actR z x

abbrev GI_L1_Right {α : Type} (A : SYBA α) : Prop := L061 A

/-- L062 (GI_StrongL1, family F5_Retract): \mathrm{GI\_L1\_Left} \land \mathrm{GI\_L1\_Right}. -/
abbrev L062 {α : Type} (A : SYBA α) : Prop :=
  (∀ x y z : α, A.actL (A.actL x y) z = A.actL y z) ∧ (∀ x y z : α, A.actR z (A.actR x y) = A.actR z x)

abbrev GI_StrongL1 {α : Type} (A : SYBA α) : Prop := L062 A

/-- L063 (CyclicLeft, family F5_Retract): \forall x,y,z,\; (x\triangleright y)\triangleright(x\triangleright z) = (y\triangleright x)\triangleright(y\triangleright z). -/
abbrev L063 {α : Type} (A : SYBA α) : Prop :=
  ∀ x y z : α, A.actL (A.actL x y) (A.actL x z) = A.actL (A.actL y x) (A.actL y z)

abbrev CyclicLeft {α : Type} (A : SYBA α) : Prop := L063 A

/-- L064 (CyclicRight, family F5_Retract): \forall x,y,z,\; (z\triangleleft x)\triangleleft(y\triangleleft x) = (z\triangleleft y)\triangleleft(x\triangleleft y). -/
abbrev L064 {α : Type} (A : SYBA α) : Prop :=
  ∀ x y z : α, A.actR (A.actR z x) (A.actR y x) = A.actR (A.actR z y) (A.actR x y)

abbrev CyclicRight {α : Type} (A : SYBA α) : Prop := L064 A

/-- L065 (BiCyclic, family F5_Retract): \mathrm{CyclicLeft} \land \mathrm{CyclicRight}. -/
abbrev L065 {α : Type} (A : SYBA α) : Prop :=
  (∀ x y z : α, A.actL (A.actL x y) (A.actL x z) = A.actL (A.actL y x) (A.actL y z)) ∧ (∀ x y z : α, A.actR (A.actR z x) (A.actR y x) = A.actR (A.actR z y) (A.actR x y))

abbrev BiCyclic {α : Type} (A : SYBA α) : Prop := L065 A

/-- L066 (LeftFaithful, family F5_Retract): \forall x,y,\; (\forall z,\; x\triangleright z = y\triangleright z) \Rightarrow x=y. -/
abbrev L066 {α : Type} (A : SYBA α) : Prop :=
  ∀ x y : α, (∀ z : α, A.actL x z = A.actL y z) → x = y

abbrev LeftFaithful {α : Type} (A : SYBA α) : Prop := L066 A

/-- L067 (RightFaithful, family F5_Retract): \forall x,y,\; (\forall z,\; z\triangleleft x = z\triangleleft y) \Rightarrow x=y. -/
abbrev L067 {α : Type} (A : SYBA α) : Prop :=
  ∀ x y : α, (∀ z : α, A.actR z x = A.actR z y) → x = y

abbrev RightFaithful {α : Type} (A : SYBA α) : Prop := L067 A

/-- L068 (Irretractable, family F5_Retract): \forall x,y,\; (\forall z, x\triangleright z=y\triangleright z) \land (\forall z, z\triangleleft x=z\triangleleft y) \Rightarrow x=y. -/
abbrev L068 {α : Type} (A : SYBA α) : Prop :=
  ∀ x y : α, (∀ z : α, A.actL x z = A.actL y z) → (∀ z : α, A.actR z x = A.actR z y) → x = y

abbrev Irretractable {α : Type} (A : SYBA α) : Prop := L068 A

/-- L069 (LeftOrbitInv, family F5_Retract): \forall x,y,z,\; (x\triangleright y)\triangleright z = x\triangleright z. -/
abbrev L069 {α : Type} (A : SYBA α) : Prop :=
  ∀ x y z : α, A.actL (A.actL x y) z = A.actL x z

abbrev LeftOrbitInv {α : Type} (A : SYBA α) : Prop := L069 A

/-- L070 (RightOrbitInv, family F5_Retract): \forall x,y,z,\; z\triangleleft(x\triangleleft y) = z\triangleleft y. -/
abbrev L070 {α : Type} (A : SYBA α) : Prop :=
  ∀ x y z : α, A.actR z (A.actR x y) = A.actR z y

abbrev RightOrbitInv {α : Type} (A : SYBA α) : Prop := L070 A

/-- L071 (CrossActInvL, family F5_Retract): \forall x,y,z,\; (x\triangleleft y)\triangleright z = x\triangleright z. -/
abbrev L071 {α : Type} (A : SYBA α) : Prop :=
  ∀ x y z : α, A.actL (A.actR x y) z = A.actL x z

abbrev CrossActInvL {α : Type} (A : SYBA α) : Prop := L071 A

/-- L072 (AssocL, family F6_Medial): \forall x,y,z,\; (x\triangleright y)\triangleright z = x\triangleright(y\triangleright z). -/
abbrev L072 {α : Type} (A : SYBA α) : Prop :=
  ∀ x y z : α, A.actL (A.actL x y) z = A.actL x (A.actL y z)

abbrev AssocL {α : Type} (A : SYBA α) : Prop := L072 A

/-- L073 (AssocR, family F6_Medial): \forall x,y,z,\; (x\triangleleft y)\triangleleft z = x\triangleleft(y\triangleleft z). -/
abbrev L073 {α : Type} (A : SYBA α) : Prop :=
  ∀ x y z : α, A.actR (A.actR x y) z = A.actR x (A.actR y z)

abbrev AssocR {α : Type} (A : SYBA α) : Prop := L073 A

/-- L074 (BothAssoc, family F6_Medial): \mathrm{AssocL} \land \mathrm{AssocR}. -/
abbrev L074 {α : Type} (A : SYBA α) : Prop :=
  (∀ x y z : α, A.actL (A.actL x y) z = A.actL x (A.actL y z)) ∧ (∀ x y z : α, A.actR (A.actR x y) z = A.actR x (A.actR y z))

abbrev BothAssoc {α : Type} (A : SYBA α) : Prop := L074 A

/-- L075 (MedialL, family F6_Medial): \forall w,x,y,z,\; (w\triangleright x)\triangleright(y\triangleright z) = (w\triangleright y)\triangleright(x\triangleright z). -/
abbrev L075 {α : Type} (A : SYBA α) : Prop :=
  ∀ w x y z : α, A.actL (A.actL w x) (A.actL y z) = A.actL (A.actL w y) (A.actL x z)

abbrev MedialL {α : Type} (A : SYBA α) : Prop := L075 A

/-- L076 (MedialR, family F6_Medial): \forall w,x,y,z,\; (w\triangleleft x)\triangleleft(y\triangleleft z) = (w\triangleleft y)\triangleleft(x\triangleleft z). -/
abbrev L076 {α : Type} (A : SYBA α) : Prop :=
  ∀ w x y z : α, A.actR (A.actR w x) (A.actR y z) = A.actR (A.actR w y) (A.actR x z)

abbrev MedialR {α : Type} (A : SYBA α) : Prop := L076 A

/-- L077 (BothMedial, family F6_Medial): \mathrm{MedialL} \land \mathrm{MedialR}. -/
abbrev L077 {α : Type} (A : SYBA α) : Prop :=
  (∀ w x y z : α, A.actL (A.actL w x) (A.actL y z) = A.actL (A.actL w y) (A.actL x z)) ∧ (∀ w x y z : α, A.actR (A.actR w x) (A.actR y z) = A.actR (A.actR w y) (A.actR x z))

abbrev BothMedial {α : Type} (A : SYBA α) : Prop := L077 A

/-- L078 (CrossMedial, family F6_Medial): \forall w,x,y,z,\; (w\triangleright x)\triangleleft(y\triangleright z) = (w\triangleleft y)\triangleright(x\triangleleft z). -/
abbrev L078 {α : Type} (A : SYBA α) : Prop :=
  ∀ w x y z : α, A.actR (A.actL w x) (A.actL y z) = A.actL (A.actR w y) (A.actR x z)

abbrev CrossMedial {α : Type} (A : SYBA α) : Prop := L078 A

/-- L079 (LeftAltL, family F6_Medial): \forall x,y,\; x\triangleright(x\triangleright y) = (x\triangleright x)\triangleright y. -/
abbrev L079 {α : Type} (A : SYBA α) : Prop :=
  ∀ x y : α, A.actL x (A.actL x y) = A.actL (A.actL x x) y

abbrev LeftAltL {α : Type} (A : SYBA α) : Prop := L079 A

/-- L080 (RightAltL, family F6_Medial): \forall x,y,\; (x\triangleright y)\triangleright y = x\triangleright(y\triangleright y). -/
abbrev L080 {α : Type} (A : SYBA α) : Prop :=
  ∀ x y : α, A.actL (A.actL x y) y = A.actL x (A.actL y y)

abbrev RightAltL {α : Type} (A : SYBA α) : Prop := L080 A

/-- L081 (FlexibleL, family F6_Medial): \forall x,y,\; x\triangleright(y\triangleright x) = (x\triangleright y)\triangleright x. -/
abbrev L081 {α : Type} (A : SYBA α) : Prop :=
  ∀ x y : α, A.actL x (A.actL y x) = A.actL (A.actL x y) x

abbrev FlexibleL {α : Type} (A : SYBA α) : Prop := L081 A

/-- L082 (FlexibleR, family F6_Medial): \forall x,y,\; x\triangleleft(y\triangleleft x) = (x\triangleleft y)\triangleleft x. -/
abbrev L082 {α : Type} (A : SYBA α) : Prop :=
  ∀ x y : α, A.actR x (A.actR y x) = A.actR (A.actR x y) x

abbrev FlexibleR {α : Type} (A : SYBA α) : Prop := L082 A

/-- L083 (SelfDualOps, family F6_Medial): \forall x,y,\; x\triangleright y = x\triangleleft y. -/
abbrev L083 {α : Type} (A : SYBA α) : Prop :=
  ∀ x y : α, A.actL x y = A.actR x y

abbrev SelfDualOps {α : Type} (A : SYBA α) : Prop := L083 A

/-- L084 (LeftAbsorbLR, family F7_Cross): \forall x,y,\; x\triangleright(x\triangleleft y) = x. -/
abbrev L084 {α : Type} (A : SYBA α) : Prop :=
  ∀ x y : α, A.actL x (A.actR x y) = x

abbrev LeftAbsorbLR {α : Type} (A : SYBA α) : Prop := L084 A

/-- L085 (RightAbsorbRL, family F7_Cross): \forall x,y,\; (x\triangleright y)\triangleleft y = y. -/
abbrev L085 {α : Type} (A : SYBA α) : Prop :=
  ∀ x y : α, A.actR (A.actL x y) y = y

abbrev RightAbsorbRL {α : Type} (A : SYBA α) : Prop := L085 A

/-- L086 (SwapAbsorbLR, family F7_Cross): \forall x,y,\; (x\triangleright y)\triangleleft x = y. -/
abbrev L086 {α : Type} (A : SYBA α) : Prop :=
  ∀ x y : α, A.actR (A.actL x y) x = y

abbrev SwapAbsorbLR {α : Type} (A : SYBA α) : Prop := L086 A

/-- L087 (SwapAbsorbRL, family F7_Cross): \forall x,y,\; y\triangleright(x\triangleleft y) = x. -/
abbrev L087 {α : Type} (A : SYBA α) : Prop :=
  ∀ x y : α, A.actL y (A.actR x y) = x

abbrev SwapAbsorbRL {α : Type} (A : SYBA α) : Prop := L087 A

/-- L088 (CrossDistLR, family F7_Cross): \forall x,y,z,\; x\triangleright(y\triangleleft z) = (x\triangleright y)\triangleleft(x\triangleright z). -/
abbrev L088 {α : Type} (A : SYBA α) : Prop :=
  ∀ x y z : α, A.actL x (A.actR y z) = A.actR (A.actL x y) (A.actL x z)

abbrev CrossDistLR {α : Type} (A : SYBA α) : Prop := L088 A

/-- L089 (CrossDistRL, family F7_Cross): \forall x,y,z,\; (x\triangleright y)\triangleleft z = (x\triangleleft z)\triangleright(y\triangleleft z). -/
abbrev L089 {α : Type} (A : SYBA α) : Prop :=
  ∀ x y z : α, A.actR (A.actL x y) z = A.actL (A.actR x z) (A.actR y z)

abbrev CrossDistRL {α : Type} (A : SYBA α) : Prop := L089 A

/-- L090 (BiHomomorphic, family F7_Cross): \mathrm{CrossDistLR} \land \mathrm{CrossDistRL}. -/
abbrev L090 {α : Type} (A : SYBA α) : Prop :=
  (∀ x y z : α, A.actL x (A.actR y z) = A.actR (A.actL x y) (A.actL x z)) ∧ (∀ x y z : α, A.actR (A.actL x y) z = A.actL (A.actR x z) (A.actR y z))

abbrev BiHomomorphic {α : Type} (A : SYBA α) : Prop := L090 A

/-- L091 (CrossAssoc, family F7_Cross): \forall x,y,z,\; (x\triangleright y)\triangleleft z = x\triangleright(y\triangleleft z). -/
abbrev L091 {α : Type} (A : SYBA α) : Prop :=
  ∀ x y z : α, A.actR (A.actL x y) z = A.actL x (A.actR y z)

abbrev CrossAssoc {α : Type} (A : SYBA α) : Prop := L091 A

/-- L092 (CrossCommute, family F7_Cross): \forall x,y,z,\; (x\triangleright y)\triangleleft z = (x\triangleleft z)\triangleright y. -/
abbrev L092 {α : Type} (A : SYBA α) : Prop :=
  ∀ x y z : α, A.actR (A.actL x y) z = A.actL (A.actR x z) y

abbrev CrossCommute {α : Type} (A : SYBA α) : Prop := L092 A

/-- L093 (FlipInvL, family F7_Cross): \forall x,y,\; (x\triangleleft y)\triangleright(x\triangleright y) = y. -/
abbrev L093 {α : Type} (A : SYBA α) : Prop :=
  ∀ x y : α, A.actL (A.actR x y) (A.actL x y) = y

abbrev FlipInvL {α : Type} (A : SYBA α) : Prop := L093 A

/-- L094 (FlipInvR, family F7_Cross): \forall x,y,\; (x\triangleleft y)\triangleleft(x\triangleright y) = x. -/
abbrev L094 {α : Type} (A : SYBA α) : Prop :=
  ∀ x y : α, A.actR (A.actR x y) (A.actL x y) = x

abbrev FlipInvR {α : Type} (A : SYBA α) : Prop := L094 A

/-- L095 (FlippedInvol, family F7_Cross): \mathrm{FlipInvL} \land \mathrm{FlipInvR}. -/
abbrev L095 {α : Type} (A : SYBA α) : Prop :=
  (∀ x y : α, A.actL (A.actR x y) (A.actL x y) = y) ∧ (∀ x y : α, A.actR (A.actR x y) (A.actL x y) = x)

abbrev FlippedInvol {α : Type} (A : SYBA α) : Prop := L095 A

/-- L096 (ConstL, family F8_ProjDiag): \forall x,y,z,w,\; x\triangleright y = z\triangleright w. -/
abbrev L096 {α : Type} (A : SYBA α) : Prop :=
  ∀ x y z w : α, A.actL x y = A.actL z w

abbrev ConstL {α : Type} (A : SYBA α) : Prop := L096 A

/-- L097 (ConstR, family F8_ProjDiag): \forall x,y,z,w,\; x\triangleleft y = z\triangleleft w. -/
abbrev L097 {α : Type} (A : SYBA α) : Prop :=
  ∀ x y z w : α, A.actR x y = A.actR z w

abbrev ConstR {α : Type} (A : SYBA α) : Prop := L097 A

/-- L098 (LeftProj_L, family F8_ProjDiag): \forall x,y,\; x\triangleright y = x. -/
abbrev L098 {α : Type} (A : SYBA α) : Prop :=
  ∀ x y : α, A.actL x y = x

abbrev LeftProj_L {α : Type} (A : SYBA α) : Prop := L098 A

/-- L099 (RightProj_R, family F8_ProjDiag): \forall x,y,\; x\triangleleft y = y. -/
abbrev L099 {α : Type} (A : SYBA α) : Prop :=
  ∀ x y : α, A.actR x y = y

abbrev RightProj_R {α : Type} (A : SYBA α) : Prop := L099 A

/-- L100 (LeftIdemAct, family F8_ProjDiag): \forall x,y,\; x\triangleright(x\triangleright y) = x\triangleright y. -/
abbrev L100 {α : Type} (A : SYBA α) : Prop :=
  ∀ x y : α, A.actL x (A.actL x y) = A.actL x y

abbrev LeftIdemAct {α : Type} (A : SYBA α) : Prop := L100 A

/-- L101 (RightIdemAct, family F8_ProjDiag): \forall x,y,\; (x\triangleleft y)\triangleleft y = x\triangleleft y. -/
abbrev L101 {α : Type} (A : SYBA α) : Prop :=
  ∀ x y : α, A.actR (A.actR x y) y = A.actR x y

abbrev RightIdemAct {α : Type} (A : SYBA α) : Prop := L101 A

/-- L102 (LeftDiagActId, family F8_ProjDiag): \forall x,y,\; (x\triangleright x)\triangleright y = y. -/
abbrev L102 {α : Type} (A : SYBA α) : Prop :=
  ∀ x y : α, A.actL (A.actL x x) y = y

abbrev LeftDiagActId {α : Type} (A : SYBA α) : Prop := L102 A

/-- L103 (RightDiagActId, family F8_ProjDiag): \forall x,y,\; x\triangleleft(y\triangleleft y) = x. -/
abbrev L103 {α : Type} (A : SYBA α) : Prop :=
  ∀ x y : α, A.actR x (A.actR y y) = x

abbrev RightDiagActId {α : Type} (A : SYBA α) : Prop := L103 A

/-- L104 (LeftDiagFixed, family F8_ProjDiag): \forall x,y,\; x\triangleright(y\triangleright y) = y\triangleright y. -/
abbrev L104 {α : Type} (A : SYBA α) : Prop :=
  ∀ x y : α, A.actL x (A.actL y y) = A.actL y y

abbrev LeftDiagFixed {α : Type} (A : SYBA α) : Prop := L104 A

/-- L105 (RightDiagFixed, family F8_ProjDiag): \forall x,y,\; (x\triangleleft x)\triangleleft y = x\triangleleft x. -/
abbrev L105 {α : Type} (A : SYBA α) : Prop :=
  ∀ x y : α, A.actR (A.actR x x) y = A.actR x x

abbrev RightDiagFixed {α : Type} (A : SYBA α) : Prop := L105 A

/-- L106 (DiagCommuteL, family F8_ProjDiag): \forall x,y,\; (x\triangleright y)\triangleright(x\triangleright y) = x\triangleright(y\triangleright y). -/
abbrev L106 {α : Type} (A : SYBA α) : Prop :=
  ∀ x y : α, A.actL (A.actL x y) (A.actL x y) = A.actL x (A.actL y y)

abbrev DiagCommuteL {α : Type} (A : SYBA α) : Prop := L106 A

/-- L107 (DiagCommuteR, family F8_ProjDiag): \forall x,y,\; (x\triangleleft y)\triangleleft(x\triangleleft y) = (x\triangleleft x)\triangleleft y. -/
abbrev L107 {α : Type} (A : SYBA α) : Prop :=
  ∀ x y : α, A.actR (A.actR x y) (A.actR x y) = A.actR (A.actR x x) y

abbrev DiagCommuteR {α : Type} (A : SYBA α) : Prop := L107 A

/-- L108 (MaxEntangleRect, family F9_Entangle): \forall a_1,a_2,b_1,b_2,\; \mathrm{Rect}(a_1,a_2,b_1,b_2) \Rightarrow a_1=a_2 \land b_1=b_2. -/
abbrev L108 {α : Type} (A : SYBA α) : Prop :=
  ∀ a₁ a₂ b₁ b₂ : α, A.actL a₁ b₁ = A.actL a₂ b₁ → A.actL a₁ b₂ = A.actL a₂ b₂ → A.actR a₁ b₁ = A.actR a₁ b₂ → A.actR a₂ b₁ = A.actR a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂

abbrev MaxEntangleRect {α : Type} (A : SYBA α) : Prop := L108 A

/-- L109 (WeakRectRigid, family F9_Entangle): \forall a_1,a_2,b_1,b_2,\; \mathrm{Rect}(a_1,a_2,b_1,b_2) \Rightarrow a_1=a_2 \lor b_1=b_2. -/
abbrev L109 {α : Type} (A : SYBA α) : Prop :=
  ∀ a₁ a₂ b₁ b₂ : α, A.actL a₁ b₁ = A.actL a₂ b₁ → A.actL a₁ b₂ = A.actL a₂ b₂ → A.actR a₁ b₁ = A.actR a₁ b₂ → A.actR a₂ b₁ = A.actR a₂ b₂ → a₁ = a₂ ∨ b₁ = b₂

abbrev WeakRectRigid {α : Type} (A : SYBA α) : Prop := L109 A

/-- L110 (BraidSqLeft, family F9_Entangle): \forall x,y,\; (x\triangleright y)\triangleright(x\triangleleft y) = x. -/
abbrev L110 {α : Type} (A : SYBA α) : Prop :=
  ∀ x y : α, (A.rPow 2 (x, y)).1 = x

abbrev BraidSqLeft {α : Type} (A : SYBA α) : Prop := L110 A

/-- L111 (BraidSqRight, family F9_Entangle): \forall x,y,\; (x\triangleright y)\triangleleft(x\triangleleft y) = y. -/
abbrev L111 {α : Type} (A : SYBA α) : Prop :=
  ∀ x y : α, (A.rPow 2 (x, y)).2 = y

abbrev BraidSqRight {α : Type} (A : SYBA α) : Prop := L111 A

/-- L112 (CubicLeft, family F9_Entangle): \forall x,y,\; \mathrm{fst}(r^3(x,y)) = x. -/
abbrev L112 {α : Type} (A : SYBA α) : Prop :=
  ∀ x y : α, (A.rPow 3 (x, y)).1 = x

abbrev CubicLeft {α : Type} (A : SYBA α) : Prop := L112 A

/-- L113 (CubicRight, family F9_Entangle): \forall x,y,\; \mathrm{snd}(r^3(x,y)) = y. -/
abbrev L113 {α : Type} (A : SYBA α) : Prop :=
  ∀ x y : α, (A.rPow 3 (x, y)).2 = y

abbrev CubicRight {α : Type} (A : SYBA α) : Prop := L113 A

/-- L114 (InvolNonDegen, family F9_Entangle): \mathrm{Involutive} \land \mathrm{NonDegenerate}. -/
abbrev L114 {α : Type} (A : SYBA α) : Prop :=
  (∀ x y : α, A.rPow 2 (x, y) = (x, y)) ∧ (∀ x y z : α, A.actL x y = A.actL x z → y = z) ∧ (∀ x y z : α, A.actR x z = A.actR y z → x = y)

abbrev InvolNonDegen {α : Type} (A : SYBA α) : Prop := L114 A

/-- L115 (InvolSqFreeND, family F9_Entangle): \mathrm{Involutive} \land \mathrm{SquareFree} \land \mathrm{NonDegenerate}. -/
abbrev L115 {α : Type} (A : SYBA α) : Prop :=
  (∀ x y : α, A.rPow 2 (x, y) = (x, y)) ∧ (∀ x : α, A.actL x x = x) ∧ (∀ x : α, A.actR x x = x) ∧ (∀ x y z : α, A.actL x y = A.actL x z → y = z) ∧ (∀ x y z : α, A.actR x z = A.actR y z → x = y)

abbrev InvolSqFreeND {α : Type} (A : SYBA α) : Prop := L115 A

/-- L116 (InvolSqFreeIrret, family F9_Entangle): \mathrm{InvolSqFreeND} \land \mathrm{Irretractable}. -/
abbrev L116 {α : Type} (A : SYBA α) : Prop :=
  (∀ x y : α, A.rPow 2 (x, y) = (x, y)) ∧ (∀ x : α, A.actL x x = x) ∧ (∀ x : α, A.actR x x = x) ∧ (∀ x y z : α, A.actL x y = A.actL x z → y = z) ∧ (∀ x y z : α, A.actR x z = A.actR y z → x = y) ∧ (∀ x y : α, (∀ z : α, A.actL x z = A.actL y z) → (∀ z : α, A.actR z x = A.actR z y) → x = y)

abbrev InvolSqFreeIrret {α : Type} (A : SYBA α) : Prop := L116 A

/-- L117 (QuarticDualUnitary, family F9_Entangle): \mathrm{DualUnitary} \land \mathrm{QuarticBraid}. -/
abbrev L117 {α : Type} (A : SYBA α) : Prop :=
  (∀ x₁ y₁ x₂ y₂ : α, A.actL x₁ y₁ = A.actL x₂ y₂ → A.actR x₁ y₁ = A.actR x₂ y₂ → x₁ = x₂ ∧ y₁ = y₂) ∧ (∀ x y z : α, A.actL x y = A.actL x z → y = z) ∧ (∀ x y z : α, A.actR x z = A.actR y z → x = y) ∧ (∀ x y : α, A.rPow 4 (x, y) = (x, y))

abbrev QuarticDualUnitary {α : Type} (A : SYBA α) : Prop := L117 A

/-- L118 (SexticTwoUnitary, family F9_Entangle): \mathrm{TwoUnitary} \land \mathrm{SexticBraid}. -/
abbrev L118 {α : Type} (A : SYBA α) : Prop :=
  (∀ x₁ y₁ x₂ y₂ : α, A.actL x₁ y₁ = A.actL x₂ y₂ → A.actR x₁ y₁ = A.actR x₂ y₂ → x₁ = x₂ ∧ y₁ = y₂) ∧ (∀ x y z : α, A.actL x y = A.actL x z → y = z) ∧ (∀ x y z : α, A.actL x z = A.actL y z → x = y) ∧ (∀ x y z : α, A.actR x y = A.actR x z → y = z) ∧ (∀ x y z : α, A.actR x z = A.actR y z → x = y) ∧ (∀ x y : α, A.rPow 6 (x, y) = (x, y))

abbrev SexticTwoUnitary {α : Type} (A : SYBA α) : Prop := L118 A

/-- L119 (QuarticTwoUnitary, family F9_Entangle): \mathrm{TwoUnitary} \land \mathrm{QuarticBraid}. -/
abbrev L119 {α : Type} (A : SYBA α) : Prop :=
  (∀ x₁ y₁ x₂ y₂ : α, A.actL x₁ y₁ = A.actL x₂ y₂ → A.actR x₁ y₁ = A.actR x₂ y₂ → x₁ = x₂ ∧ y₁ = y₂) ∧ (∀ x y z : α, A.actL x y = A.actL x z → y = z) ∧ (∀ x y z : α, A.actL x z = A.actL y z → x = y) ∧ (∀ x y z : α, A.actR x y = A.actR x z → y = z) ∧ (∀ x y z : α, A.actR x z = A.actR y z → x = y) ∧ (∀ x y : α, A.rPow 4 (x, y) = (x, y))

abbrev QuarticTwoUnitary {α : Type} (A : SYBA α) : Prop := L119 A

/-- L120 (LeftIdemLeftLatin, family F10_Collapse): \mathrm{LeftIdem} \land \mathrm{LeftLatin}. -/
abbrev L120 {α : Type} (A : SYBA α) : Prop :=
  (∀ x : α, A.actL x x = x) ∧ (∀ x y z : α, A.actL x y = A.actL x z → y = z) ∧ (∀ x y z : α, A.actL x z = A.actL y z → x = y)

abbrev LeftIdemLeftLatin {α : Type} (A : SYBA α) : Prop := L120 A

/-- L121 (RightIdemRightLatin, family F10_Collapse): \mathrm{RightIdem} \land \mathrm{RightLatin}. -/
abbrev L121 {α : Type} (A : SYBA α) : Prop :=
  (∀ x : α, A.actR x x = x) ∧ (∀ x y z : α, A.actR x y = A.actR x z → y = z) ∧ (∀ x y z : α, A.actR x z = A.actR y z → x = y)

abbrev RightIdemRightLatin {α : Type} (A : SYBA α) : Prop := L121 A

/-- L122 (SqFreeTwoUnitary, family F10_Collapse): \mathrm{SquareFree} \land \mathrm{TwoUnitary}. -/
abbrev L122 {α : Type} (A : SYBA α) : Prop :=
  (∀ x : α, A.actL x x = x) ∧ (∀ x : α, A.actR x x = x) ∧ (∀ x₁ y₁ x₂ y₂ : α, A.actL x₁ y₁ = A.actL x₂ y₂ → A.actR x₁ y₁ = A.actR x₂ y₂ → x₁ = x₂ ∧ y₁ = y₂) ∧ (∀ x y z : α, A.actL x y = A.actL x z → y = z) ∧ (∀ x y z : α, A.actL x z = A.actL y z → x = y) ∧ (∀ x y z : α, A.actR x y = A.actR x z → y = z) ∧ (∀ x y z : α, A.actR x z = A.actR y z → x = y)

abbrev SqFreeTwoUnitary {α : Type} (A : SYBA α) : Prop := L122 A

/-- L123 (DualSymInvol, family F10_Collapse): \mathrm{DualSymmetric} \land \mathrm{Involutive}. -/
abbrev L123 {α : Type} (A : SYBA α) : Prop :=
  (∀ x y : α, A.actL x y = A.actR y x) ∧ (∀ x y : α, A.rPow 2 (x, y) = (x, y))

abbrev DualSymInvol {α : Type} (A : SYBA α) : Prop := L123 A

/-- L124 (DualSymNonDegen, family F10_Collapse): \mathrm{DualSymmetric} \land \mathrm{NonDegenerate}. -/
abbrev L124 {α : Type} (A : SYBA α) : Prop :=
  (∀ x y : α, A.actL x y = A.actR y x) ∧ (∀ x y z : α, A.actL x y = A.actL x z → y = z) ∧ (∀ x y z : α, A.actR x z = A.actR y z → x = y)

abbrev DualSymNonDegen {α : Type} (A : SYBA α) : Prop := L124 A

/-- L125 (DualSymTwoUnitary, family F10_Collapse): \mathrm{DualSymmetric} \land \mathrm{TwoUnitary}. -/
abbrev L125 {α : Type} (A : SYBA α) : Prop :=
  (∀ x y : α, A.actL x y = A.actR y x) ∧ (∀ x₁ y₁ x₂ y₂ : α, A.actL x₁ y₁ = A.actL x₂ y₂ → A.actR x₁ y₁ = A.actR x₂ y₂ → x₁ = x₂ ∧ y₁ = y₂) ∧ (∀ x y z : α, A.actL x y = A.actL x z → y = z) ∧ (∀ x y z : α, A.actL x z = A.actL y z → x = y) ∧ (∀ x y z : α, A.actR x y = A.actR x z → y = z) ∧ (∀ x y z : α, A.actR x z = A.actR y z → x = y)

abbrev DualSymTwoUnitary {α : Type} (A : SYBA α) : Prop := L125 A

/-- L126 (CommLNonDegen, family F10_Collapse): \mathrm{CommutativeL} \land \mathrm{NonDegenerate}. -/
abbrev L126 {α : Type} (A : SYBA α) : Prop :=
  (∀ x y : α, A.actL x y = A.actL y x) ∧ (∀ x y z : α, A.actL x y = A.actL x z → y = z) ∧ (∀ x y z : α, A.actR x z = A.actR y z → x = y)

abbrev CommLNonDegen {α : Type} (A : SYBA α) : Prop := L126 A

/-- L127 (AssocLNonDegen, family F10_Collapse): \mathrm{AssocL} \land \mathrm{NonDegenerate}. -/
abbrev L127 {α : Type} (A : SYBA α) : Prop :=
  (∀ x y z : α, A.actL (A.actL x y) z = A.actL x (A.actL y z)) ∧ (∀ x y z : α, A.actL x y = A.actL x z → y = z) ∧ (∀ x y z : α, A.actR x z = A.actR y z → x = y)

abbrev AssocLNonDegen {α : Type} (A : SYBA α) : Prop := L127 A

/-- L128 (MedialNonDegen, family F10_Collapse): \mathrm{BothMedial} \land \mathrm{NonDegenerate}. -/
abbrev L128 {α : Type} (A : SYBA α) : Prop :=
  (∀ w x y z : α, A.actL (A.actL w x) (A.actL y z) = A.actL (A.actL w y) (A.actL x z)) ∧ (∀ w x y z : α, A.actR (A.actR w x) (A.actR y z) = A.actR (A.actR w y) (A.actR x z)) ∧ (∀ x y z : α, A.actL x y = A.actL x z → y = z) ∧ (∀ x y z : α, A.actR x z = A.actR y z → x = y)

abbrev MedialNonDegen {α : Type} (A : SYBA α) : Prop := L128 A

/-- L129 (CyclicInvolND, family F10_Collapse): \mathrm{CyclicLeft} \land \mathrm{InvolNonDegen}. -/
abbrev L129 {α : Type} (A : SYBA α) : Prop :=
  (∀ x y z : α, A.actL (A.actL x y) (A.actL x z) = A.actL (A.actL y x) (A.actL y z)) ∧ (∀ x y : α, A.rPow 2 (x, y) = (x, y)) ∧ (∀ x y z : α, A.actL x y = A.actL x z → y = z) ∧ (∀ x y z : α, A.actR x z = A.actR y z → x = y)

abbrev CyclicInvolND {α : Type} (A : SYBA α) : Prop := L129 A

/-- L130 (BiCyclicInvol2U, family F10_Collapse): \mathrm{BiCyclic} \land \mathrm{InvolTwoUnitary}. -/
abbrev L130 {α : Type} (A : SYBA α) : Prop :=
  (∀ x y z : α, A.actL (A.actL x y) (A.actL x z) = A.actL (A.actL y x) (A.actL y z)) ∧ (∀ x y z : α, A.actR (A.actR z x) (A.actR y x) = A.actR (A.actR z y) (A.actR x y)) ∧ (∀ x y : α, A.rPow 2 (x, y) = (x, y)) ∧ (∀ x₁ y₁ x₂ y₂ : α, A.actL x₁ y₁ = A.actL x₂ y₂ → A.actR x₁ y₁ = A.actR x₂ y₂ → x₁ = x₂ ∧ y₁ = y₂) ∧ (∀ x y z : α, A.actL x y = A.actL x z → y = z) ∧ (∀ x y z : α, A.actL x z = A.actL y z → x = y) ∧ (∀ x y z : α, A.actR x y = A.actR x z → y = z) ∧ (∀ x y z : α, A.actR x z = A.actR y z → x = y)

abbrev BiCyclicInvol2U {α : Type} (A : SYBA α) : Prop := L130 A

/-- L131 (RackPeriod2, family F10_Collapse): \mathrm{RightProjR} \land \mathrm{LeftActionInv}. -/
abbrev L131 {α : Type} (A : SYBA α) : Prop :=
  (∀ x y : α, A.actR x y = x) ∧ (∀ x y : α, A.actL x (A.actL x y) = y)

abbrev RackPeriod2 {α : Type} (A : SYBA α) : Prop := L131 A

/-- L132 (RackPeriod4, family F11_LaverSteiner): \mathrm{RightProjR} \land (\forall x,y,\; \lambda_x^4(y)=y). -/
abbrev L132 {α : Type} (A : SYBA α) : Prop :=
  (∀ x y : α, A.actR x y = x) ∧ (∀ x y : α, A.actL x (A.actL x (A.actL x (A.actL x y))) = y)

abbrev RackPeriod4 {α : Type} (A : SYBA α) : Prop := L132 A

/-- L133 (LD_Idem, family F11_LaverSteiner): \mathrm{LeftSelfDist} \land \mathrm{LeftIdem}. -/
abbrev L133 {α : Type} (A : SYBA α) : Prop :=
  (∀ x y z : α, A.actL x (A.actL y z) = A.actL (A.actL x y) (A.actL x z)) ∧ (∀ x : α, A.actL x x = x)

abbrev LD_Idem {α : Type} (A : SYBA α) : Prop := L133 A

/-- L134 (LD_Cancel, family F11_LaverSteiner): \mathrm{LeftSelfDist} \land \mathrm{LeftCancelL}. -/
abbrev L134 {α : Type} (A : SYBA α) : Prop :=
  (∀ x y z : α, A.actL x (A.actL y z) = A.actL (A.actL x y) (A.actL x z)) ∧ (∀ x y z : α, A.actL x y = A.actL x z → y = z)

abbrev LD_Cancel {α : Type} (A : SYBA α) : Prop := L134 A

/-- L135 (BiSelfDist, family F11_LaverSteiner): \mathrm{LeftSelfDist} \land \mathrm{RightSelfDistR}. -/
abbrev L135 {α : Type} (A : SYBA α) : Prop :=
  (∀ x y z : α, A.actL x (A.actL y z) = A.actL (A.actL x y) (A.actL x z)) ∧ (∀ x y z : α, A.actR (A.actR x y) z = A.actR (A.actR x z) (A.actR y z))

abbrev BiSelfDist {α : Type} (A : SYBA α) : Prop := L135 A

/-- L136 (AllFourSelfDist, family F11_LaverSteiner): \mathrm{LSD}_L \land \mathrm{RSD}_L \land \mathrm{LSD}_R \land \mathrm{RSD}_R. -/
abbrev L136 {α : Type} (A : SYBA α) : Prop :=
  (∀ x y z : α, A.actL x (A.actL y z) = A.actL (A.actL x y) (A.actL x z)) ∧ (∀ x y z : α, A.actL (A.actL x y) z = A.actL (A.actL x z) (A.actL y z)) ∧ (∀ x y z : α, A.actR x (A.actR y z) = A.actR (A.actR x y) (A.actR x z)) ∧ (∀ x y z : α, A.actR (A.actR x y) z = A.actR (A.actR x z) (A.actR y z))

abbrev AllFourSelfDist {α : Type} (A : SYBA α) : Prop := L136 A

/-- L137 (LeftTriIdem, family F11_LaverSteiner): \forall x,y,\; (x\triangleright y)\triangleright y = x\triangleright y. -/
abbrev L137 {α : Type} (A : SYBA α) : Prop :=
  ∀ x y : α, A.actL (A.actL x y) y = A.actL x y

abbrev LeftTriIdem {α : Type} (A : SYBA α) : Prop := L137 A

/-- L138 (RightTriIdem, family F11_LaverSteiner): \forall x,y,\; x\triangleleft(x\triangleleft y) = x\triangleleft y. -/
abbrev L138 {α : Type} (A : SYBA α) : Prop :=
  ∀ x y : α, A.actR x (A.actR x y) = A.actR x y

abbrev RightTriIdem {α : Type} (A : SYBA α) : Prop := L138 A

/-- L139 (SwapPairEq, family F11_LaverSteiner): \forall x,y,\; (x\triangleright y)\triangleright(y\triangleleft x) = x. -/
abbrev L139 {α : Type} (A : SYBA α) : Prop :=
  ∀ x y : α, A.actL (A.actL x y) (A.actR y x) = x

abbrev SwapPairEq {α : Type} (A : SYBA α) : Prop := L139 A

/-- L140 (SemiSymL, family F11_LaverSteiner): \forall x,y,\; x\triangleright(y\triangleright x) = y. -/
abbrev L140 {α : Type} (A : SYBA α) : Prop :=
  ∀ x y : α, A.actL x (A.actL y x) = y

abbrev SemiSymL {α : Type} (A : SYBA α) : Prop := L140 A

/-- L141 (SemiSymR, family F11_LaverSteiner): \forall x,y,\; (x\triangleleft y)\triangleleft x = y. -/
abbrev L141 {α : Type} (A : SYBA α) : Prop :=
  ∀ x y : α, A.actR (A.actR x y) x = y

abbrev SemiSymR {α : Type} (A : SYBA α) : Prop := L141 A

/-- L142 (SteinerL, family F11_LaverSteiner): \mathrm{CommutativeL} \land \mathrm{LeftIdem} \land \mathrm{LeftActionInv}. -/
abbrev L142 {α : Type} (A : SYBA α) : Prop :=
  (∀ x y : α, A.actL x y = A.actL y x) ∧ (∀ x : α, A.actL x x = x) ∧ (∀ x y : α, A.actL x (A.actL x y) = y)

abbrev SteinerL {α : Type} (A : SYBA α) : Prop := L142 A

/-- L143 (AnySYBA, family F11_LaverSteiner): \top. -/
abbrev L143 {α : Type} (_ : SYBA α) : Prop :=
  True

abbrev AnySYBA {α : Type} (A : SYBA α) : Prop := L143 A

end YBLattice
