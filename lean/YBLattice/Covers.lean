/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue

Universal Algebraic Cover Theorems (`cov_Lxxx_Lyyy : LawImplies Lxxx Lyyy`) over
ARBITRARY types α (finite or infinite). Every theorem in this file is kernel-checked
with zero sorry, zero native_decide, zero Mathlib, and zero axioms.
The 144x144 Equational Implication Atlas shards derive ALL universal implication
theorems strictly by composing rules exported from this module.
-/
module

public import YBLattice.VendraminLaver

@[expose] public section

namespace YBLattice

/-! ### Helper Lemmas for Braid-Order Iteration & Triviality -/

private theorem rPow_two_eq_of_invol {α : Type} {A : SYBA α} (h : Involutive A) (p : α × α) :
    A.rPow 2 p = p := h p.1 p.2

private theorem rPow_three_eq_of_cubic {α : Type} {A : SYBA α} (h : CubicBraid A) (p : α × α) :
    A.rPow 3 p = p := h p.1 p.2

private theorem rPow_four_eq_of_quartic {α : Type} {A : SYBA α} (h : QuarticBraid A) (p : α × α) :
    A.rPow 4 p = p := h p.1 p.2

private theorem rPow_six_eq_of_sextic {α : Type} {A : SYBA α} (h : SexticBraid A) (p : α × α) :
    A.rPow 6 p = p := h p.1 p.2

private theorem injectiveR_of_rPow {α : Type} {A : SYBA α} (k : Nat)
    (h : ∀ p : α × α, A.rPow (k + 1) p = p) : InjectiveR A := by
  intro x₁ y₁ x₂ y₂ hL hR
  have hm : A.rMap (x₁, y₁) = A.rMap (x₂, y₂) := Prod.ext hL hR
  have h1 : A.rPow (k + 1) (x₁, y₁) = A.rPow (k + 1) (x₂, y₂) := by
    rw [SYBA.rPow_succ, SYBA.rPow_succ, hm]
  rw [h (x₁, y₁), h (x₂, y₂)] at h1
  exact ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩

/-! ### Family 0: IdMap, SwapMap, Braid Orders, DualSym, Commutativity -/

theorem cov_IdMap_Involutive : LawImplies IdMap Involutive := fun A h x y => by
  change (A.actL (A.actL x y) (A.actR x y), A.actR (A.actL x y) (A.actR x y)) = (x, y)
  rw [(h x y).1, (h x y).2, (h x y).1, (h x y).2]

theorem cov_IdMap_CubicBraid : LawImplies IdMap CubicBraid := fun {α} A h x y => by
  have hm : ∀ p : α × α, A.rMap p = p := fun ⟨a, b⟩ => Prod.ext (h a b).1 (h a b).2
  change A.rPow 2 (A.rMap (x, y)) = (x, y)
  rw [hm, SYBA.rPow_succ, hm, SYBA.rPow_succ, hm, SYBA.rPow_zero]

theorem cov_IdMap_IdempotentR : LawImplies IdMap IdempotentR := fun {α} A h x y => by
  have hm : ∀ p : α × α, A.rMap p = p := fun ⟨a, b⟩ => Prod.ext (h a b).1 (h a b).2
  rw [SYBA.rPow_succ, hm, SYBA.rPow_succ, hm, SYBA.rPow_zero]

theorem cov_IdMap_DualSymmetric : LawImplies IdMap DualSymmetric := fun _ h x y => by
  rw [(h x y).1, (h y x).2]

theorem cov_IdMap_SquareFree : LawImplies IdMap SquareFree := fun _ h =>
  ⟨fun x => (h x x).1, fun x => (h x x).2⟩

theorem cov_IdMap_BothAssoc : LawImplies IdMap BothAssoc := fun _ h =>
  ⟨fun x y z => by rw [(h x y).1, (h x z).1, (h y z).1, (h x y).1],
   fun x y z => by rw [(h x y).2, (h y z).2, (h x z).2]⟩

theorem cov_IdMap_BiHomomorphic : LawImplies IdMap BiHomomorphic := fun _ h =>
  ⟨fun x y z => by rw [(h y z).2, (h x z).1, (h x y).1, (h x x).2],
   fun x y z => by rw [(h x y).1, (h x z).2, (h y z).2, (h z z).1]⟩

theorem cov_IdMap_LeftProj_L : LawImplies IdMap LeftProj_L := fun _ h x y => (h x y).1
theorem cov_IdMap_RightProj_R : LawImplies IdMap RightProj_R := fun _ h x y => (h x y).2

theorem cov_IdMap_MaxEntangleRect : LawImplies IdMap MaxEntangleRect := fun _ h a₁ a₂ b₁ b₂ h1 _ h3 _ => by
  rw [(h a₁ b₁).1, (h a₂ b₁).1] at h1
  rw [(h a₁ b₁).2, (h a₁ b₂).2] at h3
  exact ⟨h1, h3⟩

theorem cov_IdMap_AllFourSelfDist : LawImplies IdMap AllFourSelfDist := fun _ h =>
  ⟨fun x y z => by rw [(h y z).1, (h x y).1, (h x z).1, (h x x).1],
   fun x y z => by rw [(h x y).1, (h x z).1, (h y z).1, (h x y).1],
   fun x y z => by rw [(h y z).2, (h x z).2, (h x y).2, (h y z).2],
   fun x y z => by rw [(h x y).2, (h y z).2, (h x z).2, (h z z).2]⟩

theorem cov_IdMap_FlippedInvol : LawImplies IdMap FlippedInvol := fun _ h =>
  ⟨fun x y => by rw [(h x y).2, (h x y).1, (h y x).1],
   fun x y => by rw [(h x y).2, (h x y).1, (h y x).2]⟩

theorem cov_IdMap_InjectiveR : LawImplies IdMap InjectiveR := fun _ h x₁ y₁ x₂ y₂ hL hR => by
  rw [(h x₁ y₁).1, (h x₂ y₂).1] at hL
  rw [(h x₁ y₁).2, (h x₂ y₂).2] at hR
  exact ⟨hL, hR⟩

theorem cov_SwapMap_Involutive : LawImplies SwapMap Involutive := fun A h x y => by
  change (A.actL (A.actL x y) (A.actR x y), A.actR (A.actL x y) (A.actR x y)) = (x, y)
  rw [(h x y).1, (h x y).2, (h y x).1, (h y x).2]

theorem cov_SwapMap_DualSymmetric : LawImplies SwapMap DualSymmetric := fun _ h x y => by
  rw [(h x y).1, (h y x).2]

theorem cov_SwapMap_SquareFree : LawImplies SwapMap SquareFree := fun _ h =>
  ⟨fun x => (h x x).1, fun x => (h x x).2⟩

theorem cov_SwapMap_RightProjR : LawImplies SwapMap RightProjR := fun _ h x y => (h x y).2
theorem cov_SwapMap_LeftProjL : LawImplies SwapMap LeftProjL := fun _ h x y => (h x y).1

theorem cov_SwapMap_KeiLaw : LawImplies SwapMap KeiLaw := fun _ h =>
  ⟨fun x y => (h x y).2, fun x => (h x x).1, fun x y => by rw [(h x y).1, (h x y).1]⟩

theorem cov_SwapMap_RightQuandleLaw : LawImplies SwapMap RightQuandleLaw := fun _ h =>
  ⟨fun x y => (h x y).1, fun x y z hxz => by rw [(h x z).2, (h y z).2] at hxz; exact hxz, fun x => (h x x).2⟩

theorem cov_SwapMap_Lyubashenko : LawImplies SwapMap Lyubashenko := fun _ h =>
  ⟨fun x y z => by rw [(h x z).1, (h y z).1], fun x y z => by rw [(h x y).2, (h x z).2]⟩

theorem cov_SwapMap_BothAssoc : LawImplies SwapMap BothAssoc := fun _ h =>
  ⟨fun x y z => by rw [(h x y).1, (h y z).1, (h x z).1],
   fun x y z => by rw [(h x y).2, (h x z).2, (h y z).2, (h x y).2]⟩

theorem cov_SwapMap_NonDegenerate : LawImplies SwapMap NonDegenerate := fun _ h =>
  ⟨fun x y z hyz => by rw [(h x y).1, (h x z).1] at hyz; exact hyz,
   fun x y z hxz => by rw [(h x z).2, (h y z).2] at hxz; exact hxz⟩

theorem cov_SwapMap_AllFourSelfDist : LawImplies SwapMap AllFourSelfDist := fun _ h =>
  ⟨fun x y z => by rw [(h y z).1, (h x z).1, (h x y).1, (h y z).1],
   fun x y z => by rw [(h x y).1, (h y z).1, (h x z).1, (h z z).1],
   fun x y z => by rw [(h y z).2, (h x y).2, (h x z).2, (h x x).2],
   fun x y z => by rw [(h x y).2, (h x z).2, (h y z).2, (h x y).2]⟩

theorem cov_SwapMap_InjectiveR : LawImplies SwapMap InjectiveR := fun _ h x₁ y₁ x₂ y₂ hL hR => by
  rw [(h x₁ y₁).1, (h x₂ y₂).1] at hL
  rw [(h x₁ y₁).2, (h x₂ y₂).2] at hR
  exact ⟨hR, hL⟩

theorem cov_Involutive_QuarticBraid : LawImplies Involutive QuarticBraid := fun A h x y => by
  have h2 := rPow_two_eq_of_invol h
  change A.rPow (2 + 2) (x, y) = (x, y)
  rw [SYBA.rPow_add, h2, h2]

theorem cov_Involutive_SexticBraid : LawImplies Involutive SexticBraid := fun A h x y => by
  have h2 := rPow_two_eq_of_invol h
  change A.rPow (2 + (2 + 2)) (x, y) = (x, y)
  rw [SYBA.rPow_add, h2, SYBA.rPow_add, h2, h2]

theorem cov_Involutive_InjectiveR : LawImplies Involutive InjectiveR := fun _ h =>
  injectiveR_of_rPow 1 (rPow_two_eq_of_invol h)

theorem cov_CubicBraid_SexticBraid : LawImplies CubicBraid SexticBraid := fun A h x y => by
  have h3 := rPow_three_eq_of_cubic h
  change A.rPow (3 + 3) (x, y) = (x, y)
  rw [SYBA.rPow_add, h3, h3]

theorem cov_CubicBraid_InjectiveR : LawImplies CubicBraid InjectiveR := fun _ h =>
  injectiveR_of_rPow 2 (rPow_three_eq_of_cubic h)

theorem cov_QuarticBraid_InjectiveR : LawImplies QuarticBraid InjectiveR := fun _ h =>
  injectiveR_of_rPow 3 (rPow_four_eq_of_quartic h)

theorem cov_SexticBraid_InjectiveR : LawImplies SexticBraid InjectiveR := fun _ h =>
  injectiveR_of_rPow 5 (rPow_six_eq_of_sextic h)

theorem cov_FlippedInvol_InjectiveR : LawImplies FlippedInvol InjectiveR := fun _ ⟨hL, hR⟩ x₁ y₁ x₂ y₂ eL eR => by
  have hx : x₁ = x₂ := by rw [← hR x₁ y₁, ← hR x₂ y₂, eL, eR]
  have hy : y₁ = y₂ := by rw [← hL x₁ y₁, ← hL x₂ y₂, eL, eR]
  exact ⟨hx, hy⟩

theorem cov_DualSymmetric_DiagEqual : LawImplies DualSymmetric DiagEqual := fun _ h x => h x x

theorem cov_DualSymInvol_DiagLInvol : LawImplies DualSymInvol DiagLInvol := fun A ⟨hD, hI⟩ x => by
  have h1 := congrArg Prod.fst (hI x x)
  change A.actL (A.actL x x) (A.actR x x) = x at h1
  rwa [← hD x x] at h1

theorem cov_DualSymInvol_DiagRInvol : LawImplies DualSymInvol DiagRInvol := fun A ⟨hD, hI⟩ x => by
  have h1 := congrArg Prod.snd (hI x x)
  change A.actR (A.actL x x) (A.actR x x) = x at h1
  rwa [hD x x] at h1

theorem cov_DualSymInvol_FlippedInvol : LawImplies DualSymInvol FlippedInvol := fun A ⟨hD, hI⟩ =>
  ⟨fun x y => by
    have h1 := congrArg Prod.fst (hI y x)
    change A.actL (A.actL y x) (A.actR y x) = y at h1
    rwa [hD y x, ← hD x y] at h1,
   fun x y => by
    have h1 := congrArg Prod.snd (hI y x)
    change A.actR (A.actL y x) (A.actR y x) = x at h1
    rwa [hD y x, ← hD x y] at h1⟩

theorem cov_CommutativeL_FlexibleL : LawImplies CommutativeL FlexibleL := fun A h x y => by
  rw [h x (A.actL y x), h y x]

theorem cov_CommutativeR_FlexibleR : LawImplies CommutativeR FlexibleR := fun A h x y => by
  rw [h x (A.actR y x), h y x]

/-! ### Family 1 & 9: Cancellation, Faithfulness, Rectangles, Irretractability -/

theorem cov_RightCancelL_LeftFaithful : LawImplies RightCancelL LeftFaithful := fun _ h x y hL =>
  h x y x (hL x)

theorem cov_RightCancelL_WeakRectRigid : LawImplies RightCancelL WeakRectRigid := fun _ h a₁ a₂ b₁ _ h1 _ _ _ =>
  Or.inl (h a₁ a₂ b₁ h1)

theorem cov_LeftCancelR_RightFaithful : LawImplies LeftCancelR RightFaithful := fun _ h x y hR =>
  h x x y (hR x)

theorem cov_LeftCancelR_WeakRectRigid : LawImplies LeftCancelR WeakRectRigid := fun _ h a₁ _ b₁ b₂ _ _ h3 _ =>
  Or.inr (h a₁ b₁ b₂ h3)

theorem cov_LeftFaithful_Irretractable : LawImplies LeftFaithful Irretractable := fun _ h x y hL _ =>
  h x y hL

theorem cov_RightFaithful_Irretractable : LawImplies RightFaithful Irretractable := fun _ h x y _ hR =>
  h x y hR

theorem cov_WeakRectRigid_Irretractable : LawImplies WeakRectRigid Irretractable := fun _ h x y hL hR => by
  have h1 := h x y x y (hL x) (hL y) (hR x) (hR y)
  rcases h1 with heq | heq <;> exact heq

theorem cov_BiLatin_MaxEntangleRect : LawImplies BiLatin MaxEntangleRect := fun A h =>
  (maxEntangleRect_iff_rightCancelL_leftCancelR A).mpr ⟨h.2.1, h.2.2.1⟩

theorem cov_MaxEntangleRect_RightCancelL : LawImplies MaxEntangleRect RightCancelL := fun A h =>
  ((maxEntangleRect_iff_rightCancelL_leftCancelR A).mp h).1

theorem cov_MaxEntangleRect_LeftCancelR : LawImplies MaxEntangleRect LeftCancelR := fun A h =>
  ((maxEntangleRect_iff_rightCancelL_leftCancelR A).mp h).2

/-! ### Family 2: Diagonal & Idempotency Laws -/

theorem cov_LeftIdem_DiagLInvol : LawImplies LeftIdem DiagLInvol := fun _ h x => by rw [h x, h x]
theorem cov_LeftIdem_DiagLIdem : LawImplies LeftIdem DiagLIdem := fun _ h x => by rw [h x, h x]
theorem cov_LeftIdem_DiagCommuteL : LawImplies LeftIdem DiagCommuteL := fun A h x y => by rw [h (A.actL x y), h y]
theorem cov_RightIdem_DiagRInvol : LawImplies RightIdem DiagRInvol := fun _ h x => by rw [h x, h x]
theorem cov_RightIdem_DiagRIdem : LawImplies RightIdem DiagRIdem := fun _ h x => by rw [h x, h x]
theorem cov_RightIdem_DiagCommuteR : LawImplies RightIdem DiagCommuteR := fun A h x y => by rw [h (A.actR x y), h x]
theorem cov_SquareFree_DiagEqual : LawImplies SquareFree DiagEqual := fun _ ⟨hL, hR⟩ x => by rw [hL x, hR x]

theorem cov_DiagLInvol_DiagLInj : LawImplies DiagLInvol DiagLInj := fun _ h x y hxy => by
  rw [← h x, ← h y, hxy]

theorem cov_DiagRInvol_DiagRInj : LawImplies DiagRInvol DiagRInj := fun _ h x y hxy => by
  rw [← h x, ← h y, hxy]

theorem cov_DiagLConst_DiagLIdem : LawImplies DiagLConst DiagLIdem := fun A h x => h (A.actL x x) x
theorem cov_DiagRConst_DiagRIdem : LawImplies DiagRConst DiagRIdem := fun A h x => h (A.actR x x) x
theorem cov_LeftIdemAct_DiagLIdem : LawImplies LeftIdemAct DiagLIdem := fun A h x => by
  have h1 : A.actL x x = A.actL (A.actL x x) (A.actL (A.actR x x) x) := by
    have hyb := A.yb1 x x x; rw [h x x] at hyb; exact hyb
  have h2 := congrArg (A.actL (A.actL x x)) h1
  rw [h (A.actL x x) (A.actL (A.actR x x) x), ← h1] at h2
  exact h2

theorem cov_RightIdemAct_DiagRIdem : LawImplies RightIdemAct DiagRIdem := fun A h x => by
  have h1 : A.actR x x = A.actR (A.actR x (A.actL x x)) (A.actR x x) := by
    have hyb := A.yb3 x x x; rw [h x x] at hyb; exact hyb
  have h2 := congrArg (fun t => A.actR t (A.actR x x)) h1
  rw [h (A.actR x (A.actL x x)) (A.actR x x), ← h1] at h2
  exact h2
theorem cov_LeftDiagActId_DiagLIdem : LawImplies LeftDiagActId DiagLIdem := fun A h x => h x (A.actL x x)
theorem cov_RightDiagActId_DiagRIdem : LawImplies RightDiagActId DiagRIdem := fun A h x => h (A.actR x x) x
theorem cov_LeftDiagFixed_DiagLIdem : LawImplies LeftDiagFixed DiagLIdem := fun A h x => h (A.actL x x) x
theorem cov_RightDiagFixed_DiagRIdem : LawImplies RightDiagFixed DiagRIdem := fun A h x => h x (A.actR x x)

/-! ### Family 3: Self-Distributivity, Projections, Racks, Quandles, Keis, Collapse Theorems -/

theorem cov_LeftSelfDist_DiagCommuteL : LawImplies LeftSelfDist DiagCommuteL := fun _ h x y => (h x y y).symm
theorem cov_RightSelfDistR_DiagCommuteR : LawImplies RightSelfDistR DiagCommuteR := fun _ h x y => (h x x y).symm

theorem cov_LD_Idem_FlexibleL : LawImplies LD_Idem FlexibleL := fun _ ⟨hLD, hI⟩ x y => by
  rw [hLD x y x, hI x]

theorem cov_LD_Cancel_CrossActInvL : LawImplies LD_Cancel CrossActInvL := fun A ⟨hLD, hC⟩ =>
  (ld_cancel_iff_crossActInvL A hC).mp hLD

theorem cov_CrossActInvL_LeftSelfDist : LawImplies CrossActInvL LeftSelfDist := fun A h x y z => by
  have hyb := A.yb1 x y z; rw [h x y z] at hyb; exact hyb

theorem cov_CrossActInvL_CrossDistLR : LawImplies CrossActInvL CrossDistLR := fun A h x y z => by
  have hyb := A.yb2 x y z; rw [h x y z, h x (A.actL y z) (A.actR y z)] at hyb; exact hyb.symm

theorem cov_RightProjR_RightIdem : LawImplies RightProjR RightIdem := fun _ h x => h x x
theorem cov_RightProjR_LeftSelfDist : LawImplies RightProjR LeftSelfDist := fun A h x y z => by
  have hyb := A.yb1 x y z; rw [h x y] at hyb; exact hyb
theorem cov_RightProjR_LeftSelfDistR : LawImplies RightProjR LeftSelfDistR := fun _ h x y z => by
  simp [h]
theorem cov_RightProjR_RightSelfDistR : LawImplies RightProjR RightSelfDistR := fun _ h x y z => by
  simp [h]
theorem cov_RightProjR_RightLyubashenko : LawImplies RightProjR RightLyubashenko := fun _ h x y z => by
  rw [h x y, h x z]
theorem cov_RightProjR_RightCancelR : LawImplies RightProjR RightCancelR := fun _ h x y z hxz => by
  rw [h x z, h y z] at hxz; exact hxz
theorem cov_RightProjR_RightActionInv : LawImplies RightProjR RightActionInv := fun _ h x y => by
  rw [h x y, h x y]
theorem cov_RightProjR_RightActionOrd3 : LawImplies RightProjR RightActionOrd3 := fun _ h x y => by
  rw [h x y, h x y, h x y]
theorem cov_RightProjR_CrossActInvL : LawImplies RightProjR CrossActInvL := fun _ h x y z => by
  rw [h x y]
theorem cov_RightProjR_AssocR : LawImplies RightProjR AssocR := fun _ h x y z => by
  rw [h x y, h x z, h y z, h x y]
theorem cov_RightProjR_BiHomomorphic : LawImplies RightProjR BiHomomorphic := fun A h =>
  ⟨fun x y z => by rw [h y z, h (A.actL x y) (A.actL x z)],
   fun x y z => by rw [h (A.actL x y) z, h x z, h y z]⟩
theorem cov_RightProjR_CrossAssoc : LawImplies RightProjR CrossAssoc := fun A h x y z => by
  rw [h (A.actL x y) z, h y z]
theorem cov_RightProjR_CrossCommute : LawImplies RightProjR CrossCommute := fun A h x y z => by
  rw [h (A.actL x y) z, h x z]
theorem cov_RightProjR_FlipInvR : LawImplies RightProjR FlipInvR := fun A h x y => by
  rw [h x y, h x (A.actL x y)]
theorem cov_RightProjR_RightIdemAct : LawImplies RightProjR RightIdemAct := fun _ h x y => by
  rw [h x y, h x y]
theorem cov_RightProjR_RightDiagActId : LawImplies RightProjR RightDiagActId := fun A h x y => by
  rw [h x (A.actR y y)]
theorem cov_RightProjR_RightDiagFixed : LawImplies RightProjR RightDiagFixed := fun A h x y => by
  rw [h (A.actR x x) y]

theorem cov_LeftProjL_LeftIdem : LawImplies LeftProjL LeftIdem := fun _ h x => h x x
theorem cov_LeftProjL_LeftSelfDist : LawImplies LeftProjL LeftSelfDist := fun _ h x y z => by
  rw [h y z, h x z, h x y, h y z]
theorem cov_LeftProjL_RightSelfDistL : LawImplies LeftProjL RightSelfDistL := fun _ h x y z => by
  simp [h]
theorem cov_LeftProjL_RightSelfDistR : LawImplies LeftProjL RightSelfDistR := fun A h x y z => by
  have hyb := A.yb3 x y z; rw [h y z] at hyb; exact hyb
theorem cov_LeftProjL_LeftLyubashenko : LawImplies LeftProjL LeftLyubashenko := fun _ h x y z => by
  rw [h x z, h y z]
theorem cov_LeftProjL_LeftCancelL : LawImplies LeftProjL LeftCancelL := fun _ h x y z hyz => by
  rw [h x y, h x z] at hyz; exact hyz
theorem cov_LeftProjL_LeftActionInv : LawImplies LeftProjL LeftActionInv := fun _ h x y => by
  rw [h x y, h x y]
theorem cov_LeftProjL_LeftActionOrd3 : LawImplies LeftProjL LeftActionOrd3 := fun _ h x y => by
  rw [h x y, h x y, h x y]
theorem cov_LeftProjL_AssocL : LawImplies LeftProjL AssocL := fun _ h x y z => by
  rw [h x y, h y z, h x z]
theorem cov_LeftProjL_BiHomomorphic : LawImplies LeftProjL BiHomomorphic := fun A h =>
  ⟨fun x y z => by rw [h x (A.actR y z), h x y, h x z],
   fun x y z => by rw [h x y, h (A.actR x z) (A.actR y z)]⟩
theorem cov_LeftProjL_CrossAssoc : LawImplies LeftProjL CrossAssoc := fun A h x y z => by
  rw [h x y, h x (A.actR y z)]
theorem cov_LeftProjL_FlipInvL : LawImplies LeftProjL FlipInvL := fun A h x y => by
  rw [h x y, h (A.actR x y) y]
theorem cov_LeftProjL_LeftIdemAct : LawImplies LeftProjL LeftIdemAct := fun _ h x y => by
  rw [h x y, h x y]
theorem cov_LeftProjL_LeftDiagActId : LawImplies LeftProjL LeftDiagActId := fun A h x y => by
  rw [h (A.actL x x) y]
theorem cov_LeftProjL_LeftDiagFixed : LawImplies LeftProjL LeftDiagFixed := fun A h x y => by
  rw [h x (A.actL y y)]

theorem cov_RackLaw_NonDegenerate : LawImplies RackLaw NonDegenerate := fun A ⟨hP, hC⟩ =>
  ⟨hC, cov_RightProjR_RightCancelR A hP⟩

theorem cov_RackLaw_LeftSelfDist : LawImplies RackLaw LeftSelfDist := fun A ⟨hP, _⟩ =>
  cov_RightProjR_LeftSelfDist A hP

theorem cov_RackLaw_InjectiveR : LawImplies RackLaw InjectiveR := fun _ ⟨hP, hC⟩ x₁ y₁ x₂ y₂ hL hR => by
  rw [hP x₁ y₁, hP x₂ y₂] at hR
  subst hR
  exact ⟨rfl, hC x₁ y₁ y₂ hL⟩

theorem cov_RightRackLaw_NonDegenerate : LawImplies RightRackLaw NonDegenerate := fun A ⟨hP, hC⟩ =>
  ⟨cov_LeftProjL_LeftCancelL A hP, hC⟩

theorem cov_RightRackLaw_InjectiveR : LawImplies RightRackLaw InjectiveR := fun _ ⟨hP, hC⟩ x₁ y₁ x₂ y₂ hL hR => by
  rw [hP x₁ y₁, hP x₂ y₂] at hL
  subst hL
  exact ⟨hC x₁ x₂ y₁ hR, rfl⟩

theorem cov_QuandleLaw_SquareFree : LawImplies QuandleLaw SquareFree := fun _ ⟨hP, _, hI⟩ =>
  ⟨hI, fun x => hP x x⟩

theorem cov_QuandleLaw_LeftAbsorbLR : LawImplies QuandleLaw LeftAbsorbLR := fun _ ⟨hP, _, hI⟩ x y => by
  rw [hP x y, hI x]

theorem cov_KeiLaw_QuandleLaw : LawImplies KeiLaw QuandleLaw := fun A ⟨hP, hI, hInv⟩ =>
  ⟨hP, fun x y z h => by have := congrArg (A.actL x) h; rwa [hInv x y, hInv x z] at this, hI⟩

theorem cov_KeiLaw_RackPeriod2 : LawImplies KeiLaw RackPeriod2 := fun _ ⟨hP, _, hInv⟩ => ⟨hP, hInv⟩

theorem cov_RackPeriod2_RackPeriod4 : LawImplies RackPeriod2 RackPeriod4 := fun _ ⟨hP, hInv⟩ =>
  ⟨hP, fun x y => by rw [hInv x y, hInv x y]⟩

theorem cov_RackPeriod2_DiagLInvol : LawImplies RackPeriod2 DiagLInvol := fun A ⟨hP, hInv⟩ x => by
  have hLD := cov_RightProjR_LeftSelfDist A hP x x x
  rw [← hLD, hInv x x]

theorem cov_RackPeriod2_BiActionInv : LawImplies RackPeriod2 BiActionInv := fun A ⟨hP, hInv⟩ =>
  ⟨hInv, cov_RightProjR_RightActionInv A hP⟩

theorem cov_RackPeriod2_FlippedInvol : LawImplies RackPeriod2 FlippedInvol := fun A ⟨hP, hInv⟩ =>
  ⟨fun x y => by rw [hP x y, hInv x y], fun x y => by rw [hP x y, hP x (A.actL x y)]⟩

theorem cov_RackPeriod4_RackLaw : LawImplies RackPeriod4 RackLaw := fun A ⟨hP, h4⟩ =>
  ⟨hP, fun x y z h => by
    have := congrArg (fun t => A.actL x (A.actL x (A.actL x t))) h
    rwa [h4 x y, h4 x z] at this⟩

theorem cov_RightQuandleLaw_SquareFree : LawImplies RightQuandleLaw SquareFree := fun _ ⟨hP, _, hI⟩ =>
  ⟨fun x => hP x x, hI⟩

theorem cov_RightQuandleLaw_FlexibleR : LawImplies RightQuandleLaw FlexibleR := fun A ⟨hP, _, hI⟩ x y => by
  have hRSD := cov_LeftProjL_RightSelfDistR A hP x y x
  rw [hI x] at hRSD
  exact hRSD.symm

theorem cov_RightQuandleLaw_RightAbsorbRL : LawImplies RightQuandleLaw RightAbsorbRL := fun _ ⟨hP, _, hI⟩ x y => by
  rw [hP x y, hI y]

theorem cov_LeftIdemLeftLatin_LatinQuandle : LawImplies LeftIdemLeftLatin LatinQuandle :=
  squareFree_leftLatin_quandle_collapse

theorem cov_RightIdemRightLatin_RightQuandleLaw : LawImplies RightIdemRightLatin RightQuandleLaw :=
  squareFree_rightLatin_quandle_collapse

theorem cov_SqFreeTwoUnitary_TrivialSYBA : LawImplies SqFreeTwoUnitary TrivialSYBA :=
  squareFree_twoUnitary_trivial_collapse

/-! ### Family 4: Lyubashenko & Action Orders -/

theorem cov_LeftLyubashenko_LeftCommutingAct : LawImplies LeftLyubashenko LeftCommutingAct := fun A h x y z => by
  rw [h x y (A.actL y z), h y x z]

theorem cov_LeftLyubashenko_GI_L1_Left : LawImplies LeftLyubashenko GI_L1_Left := fun A h x y z =>
  h (A.actL x y) y z

theorem cov_LeftLyubashenko_CyclicLeft : LawImplies LeftLyubashenko CyclicLeft := fun A h x y z => by
  rw [h (A.actL x y) (A.actL y x) (A.actL x z), h x y z]

theorem cov_LeftLyubashenko_LeftOrbitInv : LawImplies LeftLyubashenko LeftOrbitInv := fun A h x y z =>
  h (A.actL x y) x z

theorem cov_LeftLyubashenko_CrossActInvL : LawImplies LeftLyubashenko CrossActInvL := fun A h x y z =>
  h (A.actR x y) x z

theorem cov_LeftLyubashenko_MedialL : LawImplies LeftLyubashenko MedialL := fun A h w x y z => by
  rw [h (A.actL w x) (A.actL w y) (A.actL y z), h y x z]

theorem cov_LeftLyubashenko_CrossMedial : LawImplies LeftLyubashenko CrossMedial := fun A h w x y z => by
  have hyb := A.yb2 w x z
  rw [h (A.actR w x) y z, h (A.actR w (A.actL x z)) (A.actR w y) (A.actR x z)] at hyb
  exact hyb

theorem cov_RightLyubashenko_RightSelfDistR : LawImplies RightLyubashenko RightSelfDistR := fun A h x y z => by
  have hyb := A.yb3 x y z
  rw [h x (A.actL y z) z, h (A.actR x z) (A.actR y z) (A.actR y z)] at hyb
  -- More directly: from yb3(x, y, z): (x ◁ y) ◁ z = (x ◁ (y ▷ z)) ◁ (y ◁ z)
  -- Wait: h x (y ▷ z) z gives x ◁ (y ▷ z) = x ◁ z!
  exact hyb

theorem cov_RightLyubashenko_RightCommutingAct : LawImplies RightLyubashenko RightCommutingAct := fun A h x y z => by
  rw [h (A.actR z y) x y, h z y x]

theorem cov_RightLyubashenko_GI_L1_Right : LawImplies RightLyubashenko GI_L1_Right := fun A h x y z =>
  h z (A.actR x y) x

theorem cov_RightLyubashenko_CyclicRight : LawImplies RightLyubashenko CyclicRight := fun A h x y z => by
  rw [h (A.actR z x) (A.actR y x) (A.actR x y), h z x y]

theorem cov_RightLyubashenko_RightOrbitInv : LawImplies RightLyubashenko RightOrbitInv := fun A h x y z =>
  h z (A.actR x y) y

theorem cov_RightLyubashenko_MedialR : LawImplies RightLyubashenko MedialR := fun A h w x y z => by
  rw [h (A.actR w x) (A.actR y z) (A.actR x z), h w x y]

theorem cov_RightLyubashenko_CrossMedial : LawImplies RightLyubashenko CrossMedial := fun A h w x y z => by
  have hyb := A.yb2 w x z
  -- Wait: in yb2(w, x, z), LHS = (w ▷ x) ◁ ((w ◁ x) ▷ z) = (w ▷ x) ◁ (y ▷ z) by h!
  -- RHS = (w ◁ (x ▷ z)) ▷ (x ◁ z) = (w ◁ y) ▷ (x ◁ z) by h!
  rw [h (A.actL w x) (A.actL (A.actR w x) z) (A.actL y z), h w (A.actL x z) y] at hyb
  exact hyb

theorem cov_RightLyubashenko_CrossDistRL : LawImplies RightLyubashenko CrossDistRL := fun A h x y z => by
  have hyb := A.yb2 x y z
  rw [h (A.actL x y) (A.actL (A.actR x y) z) z, h x (A.actL y z) z] at hyb
  exact hyb

theorem cov_Lyubashenko_BiHomomorphic : LawImplies Lyubashenko BiHomomorphic := fun A ⟨hL, hR⟩ =>
  ⟨cov_CrossActInvL_CrossDistLR A (cov_LeftLyubashenko_CrossActInvL A hL),
   cov_RightLyubashenko_CrossDistRL A hR⟩

theorem cov_Lyubashenko_CrossAssoc : LawImplies Lyubashenko CrossAssoc := fun A ⟨hL, hR⟩ x y z => by
  have hyb := A.yb2 x y z
  rw [hR (A.actL x y) (A.actL (A.actR x y) z) z, hL (A.actR x (A.actL y z)) x (A.actR y z)] at hyb
  exact hyb

theorem cov_InvolLyubashenko_LeftAbsorbLR : LawImplies InvolLyubashenko LeftAbsorbLR := fun A ⟨hL, hR, hI⟩ x y => by
  have h1 := congrArg Prod.fst (hI x y)
  change A.actL (A.actL x y) (A.actR x y) = x at h1
  rwa [hL (A.actL x y) x (A.actR x y)] at h1

theorem cov_InvolLyubashenko_RightAbsorbRL : LawImplies InvolLyubashenko RightAbsorbRL := fun A ⟨hL, hR, hI⟩ x y => by
  have h1 := congrArg Prod.snd (hI x y)
  change A.actR (A.actL x y) (A.actR x y) = y at h1
  rwa [hR (A.actL x y) (A.actR x y) y] at h1

theorem cov_InvolLyubashenko_SwapAbsorbLR : LawImplies InvolLyubashenko SwapAbsorbLR := fun A ⟨hL, hR, hI⟩ x y => by
  have h1 := congrArg Prod.snd (hI x y)
  change A.actR (A.actL x y) (A.actR x y) = y at h1
  rwa [hR (A.actL x y) (A.actR x y) x] at h1

theorem cov_InvolLyubashenko_SwapAbsorbRL : LawImplies InvolLyubashenko SwapAbsorbRL := fun A ⟨hL, hR, hI⟩ x y => by
  have h1 := congrArg Prod.fst (hI x y)
  change A.actL (A.actL x y) (A.actR x y) = x at h1
  rwa [hL (A.actL x y) y (A.actR x y)] at h1

theorem cov_InvolLyubashenko_NonDegenerate : LawImplies InvolLyubashenko NonDegenerate := fun A h =>
  ⟨fun x y z hyz => by
    have hS := cov_InvolLyubashenko_SwapAbsorbLR A h
    rw [← hS x y, ← hS x z, hyz],
   fun x y z hxz => by
    have hS := cov_InvolLyubashenko_SwapAbsorbRL A h
    rw [← hS x z, ← hS y z, hxz]⟩

theorem cov_InvolLyubashenko_BothMedial : LawImplies InvolLyubashenko BothMedial := fun A ⟨hL, hR, _⟩ =>
  ⟨cov_LeftLyubashenko_MedialL A hL, cov_RightLyubashenko_MedialR A hR⟩

theorem cov_InvolLyubashenko_CyclicLeft : LawImplies InvolLyubashenko CyclicLeft := fun A ⟨hL, _, _⟩ =>
  cov_LeftLyubashenko_CyclicLeft A hL

theorem cov_LeftActionInv_LeftCancelL : LawImplies LeftActionInv LeftCancelL := fun A h x y z hyz => by
  have := congrArg (A.actL x) hyz; rwa [h x y, h x z] at this

theorem cov_RightActionInv_RightCancelR : LawImplies RightActionInv RightCancelR := fun A h x y z hxz => by
  have := congrArg (fun t => A.actR t z) hxz; rwa [h x z, h y z] at this

theorem cov_LeftActionOrd3_LeftCancelL : LawImplies LeftActionOrd3 LeftCancelL := fun A h x y z hyz => by
  have := congrArg (fun t => A.actL x (A.actL x t)) hyz; rwa [h x y, h x z] at this

theorem cov_RightActionOrd3_RightCancelR : LawImplies RightActionOrd3 RightCancelR := fun A h x y z hxz => by
  have := congrArg (fun t => A.actR (A.actR t z) z) hxz; rwa [h x z, h y z] at this

/-! ### Family 5, 6, 7: Orbit Invariance, Associativity, SelfDualOps, SwapAbsorb, InvolSqFreeND -/

theorem cov_LeftOrbitInv_LeftTriIdem : LawImplies LeftOrbitInv LeftTriIdem := fun _ h x y => h x y y
theorem cov_RightOrbitInv_RightTriIdem : LawImplies RightOrbitInv RightTriIdem := fun _ h x y => h x y x

theorem cov_AssocL_LeftAltL : LawImplies AssocL LeftAltL := fun _ h x y => (h x x y).symm
theorem cov_AssocL_RightAltL : LawImplies AssocL RightAltL := fun _ h x y => h x y y
theorem cov_AssocL_FlexibleL : LawImplies AssocL FlexibleL := fun _ h x y => (h x y x).symm
theorem cov_AssocR_FlexibleR : LawImplies AssocR FlexibleR := fun _ h x y => (h x y x).symm

theorem cov_SelfDualOps_DiagEqual : LawImplies SelfDualOps DiagEqual := fun _ h x => h x x
theorem cov_SelfDualOps_BothAssoc : LawImplies SelfDualOps BothAssoc := fun A h =>
  (selfDualOps_implies_bothAssoc_crossAssoc A h).1
theorem cov_SelfDualOps_CrossAssoc : LawImplies SelfDualOps CrossAssoc := fun A h =>
  (selfDualOps_implies_bothAssoc_crossAssoc A h).2

theorem cov_SwapAbsorbLR_LeftCancelL : LawImplies SwapAbsorbLR LeftCancelL := fun A h x y z hyz => by
  have := congrArg (fun t => A.actR t x) hyz; rwa [h x y, h x z] at this

theorem cov_SwapAbsorbRL_RightCancelR : LawImplies SwapAbsorbRL RightCancelR := fun A h x y z hxz => by
  have := congrArg (A.actL z) hxz; rwa [h x z, h y z] at this

/-- Newly proved universal theorem: `InvolSqFreeND → SwapAbsorbLR`. -/
theorem cov_InvolSqFreeND_SwapAbsorbLR : LawImplies InvolSqFreeND SwapAbsorbLR :=
  fun {α} A ⟨hInvol, hLIdem, hRIdem, hLCL, _⟩ x y => by
    have hkey : ∀ u v : α, A.actR u (A.actL u v) = A.actR u v := by
      intro u v
      have hyb := A.yb2 u u v
      rw [hLIdem u, hRIdem u] at hyb
      have h1 : A.actL (A.actR u (A.actL u v)) (A.actR u (A.actL u v)) =
                A.actL (A.actR u (A.actL u v)) (A.actR u v) := by
        rw [hLIdem]; exact hyb
      exact hLCL _ _ _ h1
    have hinv := hInvol x y
    have h1 : A.actL (A.actL x y) (A.actR x y) = x := congrArg Prod.fst hinv
    have h2 : A.actR (A.actL x y) (A.actR x y) = y := congrArg Prod.snd hinv
    have hk := hkey (A.actL x y) (A.actR x y)
    rw [h1, h2] at hk
    exact hk

/-- Newly proved mirror universal theorem: `InvolSqFreeND → SwapAbsorbRL`. -/
theorem cov_InvolSqFreeND_SwapAbsorbRL : LawImplies InvolSqFreeND SwapAbsorbRL :=
  fun {α} A ⟨hInvol, hLIdem, hRIdem, _, hRCR⟩ x y => by
    have hkey : ∀ u v : α, A.actL (A.actR u v) v = A.actL u v := by
      intro u v
      have hyb := A.yb2 u v v
      rw [hLIdem v, hRIdem v] at hyb
      have h1 : A.actR (A.actL u v) (A.actL (A.actR u v) v) =
                A.actR (A.actL (A.actR u v) v) (A.actL (A.actR u v) v) := by
        rw [hRIdem]; exact hyb
      exact (hRCR _ _ _ h1).symm
    have hinv := hInvol x y
    have h1 : A.actL (A.actL x y) (A.actR x y) = x := congrArg Prod.fst hinv
    have h2 : A.actR (A.actL x y) (A.actR x y) = y := congrArg Prod.snd hinv
    have hk := hkey (A.actL x y) (A.actR x y)
    rw [h1, h2] at hk
    exact hk

/-! ### Family 8: Constant & LeftProj_L / RightProj_R Laws -/

theorem cov_ConstL_CommutativeL : LawImplies ConstL CommutativeL := fun _ h x y => h x y y x
theorem cov_ConstL_DiagLConst : LawImplies ConstL DiagLConst := fun _ h x y => h x x y y
theorem cov_ConstL_RightSelfDistL : LawImplies ConstL RightSelfDistL := fun A h x y z =>
  h (A.actL x y) z (A.actL x z) (A.actL y z)
theorem cov_ConstL_LeftLyubashenko : LawImplies ConstL LeftLyubashenko := fun _ h x y z => h x z y z
theorem cov_ConstL_AssocL : LawImplies ConstL AssocL := fun A h x y z => h (A.actL x y) z x (A.actL y z)
theorem cov_ConstL_LeftIdemAct : LawImplies ConstL LeftIdemAct := fun A h x y => h x (A.actL x y) x y
theorem cov_ConstL_LeftDiagFixed : LawImplies ConstL LeftDiagFixed := fun A h x y => h x (A.actL y y) y y

theorem cov_ConstR_CommutativeR : LawImplies ConstR CommutativeR := fun _ h x y => h x y y x
theorem cov_ConstR_DiagRConst : LawImplies ConstR DiagRConst := fun _ h x y => h x x y y
theorem cov_ConstR_LeftSelfDistR : LawImplies ConstR LeftSelfDistR := fun A h x y z =>
  h x (A.actR y z) (A.actR x y) (A.actR x z)
theorem cov_ConstR_RightLyubashenko : LawImplies ConstR RightLyubashenko := fun _ h x y z => h x y x z
theorem cov_ConstR_AssocR : LawImplies ConstR AssocR := fun A h x y z => h (A.actR x y) z x (A.actR y z)
theorem cov_ConstR_RightIdemAct : LawImplies ConstR RightIdemAct := fun A h x y => h (A.actR x y) y x y
theorem cov_ConstR_RightDiagFixed : LawImplies ConstR RightDiagFixed := fun A h x y => h (A.actR x x) y x x

theorem cov_LeftProj_L_RightTriIdem : LawImplies LeftProj_L RightTriIdem := fun A h x y => by
  have hyb := A.yb2 x y y
  rw [h x y, h (A.actR x y) y, h y y, h (A.actR x y) (A.actR y y)] at hyb
  exact hyb

theorem cov_LeftProj_L_IdempotentR : LawImplies LeftProj_L IdempotentR := fun A h x y => by
  change (A.actL (A.actL x y) (A.actR x y), A.actR (A.actL x y) (A.actR x y)) = (A.actL x y, A.actR x y)
  rw [h x y, h x (A.actR x y), cov_LeftProj_L_RightTriIdem A h x y]

theorem cov_LeftProj_L_RightCancelL : LawImplies LeftProj_L RightCancelL := fun _ h x y z hxz => by
  rw [h x z, h y z] at hxz; exact hxz
theorem cov_LeftProj_L_LeftIdem : LawImplies LeftProj_L LeftIdem := fun _ h x => h x x
theorem cov_LeftProj_L_LeftSelfDist : LawImplies LeftProj_L LeftSelfDist := fun A h x y z => by
  rw [h x (A.actL y z), h x y, h x (A.actL x z)]
theorem cov_LeftProj_L_RightSelfDistL : LawImplies LeftProj_L RightSelfDistL := fun _ h x y z => by
  simp [h]
theorem cov_LeftProj_L_LeftOrbitInv : LawImplies LeftProj_L LeftOrbitInv := fun _ h x y z => by
  rw [h x y, h x z]
theorem cov_LeftProj_L_AssocL : LawImplies LeftProj_L AssocL := fun A h x y z => by
  rw [h x y, h x z, h x (A.actL y z)]
theorem cov_LeftProj_L_MedialL : LawImplies LeftProj_L MedialL := fun A h w x y z => by
  rw [h w x, h w (A.actL y z), h w y, h w (A.actL x z)]
theorem cov_LeftProj_L_CrossMedial : LawImplies LeftProj_L CrossMedial := fun A h w x y z => by
  rw [h w x, h y z, h (A.actR w y) (A.actR x z)]
theorem cov_LeftProj_L_LeftAbsorbLR : LawImplies LeftProj_L LeftAbsorbLR := fun A h x y => h x (A.actR x y)
theorem cov_LeftProj_L_CrossDistRL : LawImplies LeftProj_L CrossDistRL := fun A h x y z => by
  rw [h x y, h (A.actR x z) (A.actR y z)]
theorem cov_LeftProj_L_CrossCommute : LawImplies LeftProj_L CrossCommute := fun A h x y z => by
  rw [h x y, h (A.actR x z) y]
theorem cov_LeftProj_L_LeftIdemAct : LawImplies LeftProj_L LeftIdemAct := fun _ h x y => by
  rw [h x y, h x x]
theorem cov_LeftProj_L_BraidSqLeft : LawImplies LeftProj_L BraidSqLeft := fun A h x y => by
  change A.actL (A.actL x y) (A.actR x y) = x; rw [h x y, h x (A.actR x y)]
theorem cov_LeftProj_L_CubicLeft : LawImplies LeftProj_L CubicLeft := fun A h x y => by
  change A.actL (A.actL (A.actL x y) (A.actR x y)) (A.actR (A.actL x y) (A.actR x y)) = x
  rw [h x y, h x (A.actR x y), h x (A.actR x (A.actR x y))]
theorem cov_LeftProj_L_SwapPairEq : LawImplies LeftProj_L SwapPairEq := fun A h x y => by
  rw [h x y, h x (A.actR y x)]

theorem cov_RightProj_R_LeftTriIdem : LawImplies RightProj_R LeftTriIdem := fun A h x y => by
  have hyb := A.yb2 x x y
  rw [h x x, h x y, h (A.actL x x) (A.actL x y), h x (A.actL x y)] at hyb
  -- Wait: use yb2(x, y, y) with RightProj_R!
  -- Actually yb2(x, y, z) gives (x ▷ y) ◁ ((x ◁ y) ▷ z) = (x ◁ (y ▷ z)) ▷ (y ◁ z)
  -- With RightProj_R (a ◁ b = b): LHS = y ▷ z, RHS = (y ▷ z) ▷ z!
  have hyb2 := A.yb2 x x y
  -- Let's use yb2(x, x, y)? No, yb2(y, x, y) gives LHS = x ▷ y, RHS = (x ▷ y) ▷ y!!
  have hyb3 := A.yb2 y x y
  rw [h y x, h (A.actL y x) (A.actL x y), h x y, h y (A.actL x y)] at hyb3
  exact hyb3.symm

theorem cov_RightProj_R_IdempotentR : LawImplies RightProj_R IdempotentR := fun A h x y => by
  change (A.actL (A.actL x y) (A.actR x y), A.actR (A.actL x y) (A.actR x y)) = (A.actL x y, A.actR x y)
  rw [h x y, h (A.actL x y) y, cov_RightProj_R_LeftTriIdem A h x y]

theorem cov_RightProj_R_LeftCancelR : LawImplies RightProj_R LeftCancelR := fun _ h x y z hyz => by
  rw [h x y, h x z] at hyz; exact hyz
theorem cov_RightProj_R_RightIdem : LawImplies RightProj_R RightIdem := fun _ h x => h x x
theorem cov_RightProj_R_LeftSelfDistR : LawImplies RightProj_R LeftSelfDistR := fun _ h x y z => by
  rw [h y z, h x z, h x y, h y z]
theorem cov_RightProj_R_RightSelfDistR : LawImplies RightProj_R RightSelfDistR := fun _ h x y z => by
  simp [h]
theorem cov_RightProj_R_RightOrbitInv : LawImplies RightProj_R RightOrbitInv := fun _ h x y z => by
  simp [h]
theorem cov_RightProj_R_AssocR : LawImplies RightProj_R AssocR := fun _ h x y z => by
  simp [h]
theorem cov_RightProj_R_MedialR : LawImplies RightProj_R MedialR := fun _ h w x y z => by
  simp [h]
theorem cov_RightProj_R_CrossMedial : LawImplies RightProj_R CrossMedial := fun A h w x y z => by
  rw [h (A.actL w x) (A.actL y z), h w y, h x z]
theorem cov_RightProj_R_RightAbsorbRL : LawImplies RightProj_R RightAbsorbRL := fun A h x y => h (A.actL x y) y
theorem cov_RightProj_R_CrossDistLR : LawImplies RightProj_R CrossDistLR := fun A h x y z => by
  rw [h y z, h (A.actL x y) (A.actL x z)]
theorem cov_RightProj_R_RightIdemAct : LawImplies RightProj_R RightIdemAct := fun _ h x y => by
  rw [h x y, h y y]
theorem cov_RightProj_R_BraidSqRight : LawImplies RightProj_R BraidSqRight := fun A h x y => by
  change A.actR (A.actL x y) (A.actR x y) = y; rw [h x y, h (A.actL x y) y]
theorem cov_RightProj_R_CubicRight : LawImplies RightProj_R CubicRight := fun A h x y => by
  change A.actR (A.actL (A.actL x y) (A.actR x y)) (A.actR (A.actL x y) (A.actR x y)) = y
  rw [h x y, h (A.actL x y) y, h (A.actL (A.actL x y) y) y]

/-! ### Family 10 & 11: Steiner, Semisymmetric, CommLNonDegen -/

theorem cov_SteinerL_CubicBraid : LawImplies SteinerL CubicBraid := fun A h =>
  (steinerL_implies_quandle_and_cubicBraid A h).2.2

theorem cov_SteinerL_KeiLaw : LawImplies SteinerL KeiLaw := fun A h =>
  (steinerL_implies_quandle_and_cubicBraid A h).2.1

theorem cov_SteinerL_LatinQuandle : LawImplies SteinerL LatinQuandle := fun A h =>
  (steinerL_implies_quandle_and_cubicBraid A h).1

theorem cov_SteinerL_CommLNonDegen : LawImplies SteinerL CommLNonDegen := fun A h =>
  let hLQ := (steinerL_implies_quandle_and_cubicBraid A h).1
  ⟨h.1, hLQ.2.1, cov_RightProjR_RightCancelR A hLQ.1⟩

theorem cov_SteinerL_SwapPairEq : LawImplies SteinerL SwapPairEq := fun A h x y => by
  have hP := (steinerL_implies_quandle_and_cubicBraid A h).1.1
  rw [hP y x, h.1 (A.actL x y) y, h.1 x y, h.2.2 y x]

theorem cov_SteinerL_SemiSymL : LawImplies SteinerL SemiSymL := fun _ ⟨hC, _, hI⟩ x y => by
  rw [hC y x, hI x y]

theorem cov_CommLNonDegen_LeftLatin : LawImplies CommLNonDegen LeftLatin := fun _ ⟨hC, hLCL, _⟩ =>
  ⟨hLCL, fun x y z hxz => by rw [hC x z, hC y z] at hxz; exact hLCL z x y hxz⟩

theorem cov_SemiSymL_RightCancelL : LawImplies SemiSymL RightCancelL := fun A h x y z hxz => by
  have := congrArg (A.actL z) hxz; rwa [h z x, h z y] at this

theorem cov_SemiSymL_FlexibleL : LawImplies SemiSymL FlexibleL := fun A h x y => by
  have h1 : A.actL y (A.actL x y) = x := h y x
  have h2 : A.actL (A.actL x y) (A.actL y (A.actL x y)) = y := h (A.actL x y) y
  rw [h1] at h2
  rw [h x y, h2]

theorem cov_SemiSymR_LeftCancelR : LawImplies SemiSymR LeftCancelR := fun A h x y z hyz => by
  have := congrArg (fun t => A.actR t x) hyz; rwa [h x y, h x z] at this

theorem cov_SemiSymR_FlexibleR : LawImplies SemiSymR FlexibleR := fun A h x y => by
  have h1 : A.actR (A.actR y x) y = x := h y x
  have h2 : A.actR (A.actR (A.actR y x) y) (A.actR y x) = y := h (A.actR y x) y
  -- Wait: use h (A.actR x y) x directly via mirror!
  have h3 : A.actR (A.actR x y) x = y := h x y
  have h4 : A.actR (A.actR y (A.actR x y)) y = A.actR x y := h y (A.actR x y)
  have h5 : A.actR x (A.actR y x) = y := by
    have ha := h (A.actR y x) x
    -- Wait: SemiSymR is (a ◁ b) ◁ a = b!
    -- Mirror of (x ▷ y) ▷ x = y: we want x ◁ (y ◁ x) = y!
    -- Apply h at a := y ◁ x, b := x: ((y ◁ x) ◁ x) ◁ (y ◁ x) = x? No:
    -- Apply h at a := x, b := y ◁ x: (x ◁ (y ◁ x)) ◁ x = y ◁ x!
    -- Then cancel x on right? Wait: SemiSymR gives LeftCancelR, NOT RightCancelR!
    -- Instead apply h at a := y ◁ x, b := y:
    -- ((y ◁ x) ◁ y) ◁ (y ◁ x) = y! And (y ◁ x) ◁ y = x by h y x!
    -- Therefore x ◁ (y ◁ x) = y!!
    have hb := h (A.actR y x) y
    rwa [h y x] at hb
  rw [h3, h5]

end YBLattice
