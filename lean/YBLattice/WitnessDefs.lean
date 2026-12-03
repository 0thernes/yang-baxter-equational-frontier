/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue

Minimal Separating Witness Bank (77 kernel-checked FinSYBA counterexamples
of orders [2, 3, 4, 5, 6, 8, 9]) separating 18413 ordered SYBA law pairs.
-/
module

public import YBLattice.ImplicationCore

@[expose] public section

namespace YBLattice

/-- Witness W00 (all_n2_12_10, order 2). -/
def W00L (x y : Fin 2) : Fin 2 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | _ => ⟨0, by decide⟩
  | _ => match y.val with
    | 0 => ⟨1, by decide⟩
    | _ => ⟨1, by decide⟩
def W00R (x y : Fin 2) : Fin 2 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | _ => ⟨1, by decide⟩
  | _ => match y.val with
    | 0 => ⟨0, by decide⟩
    | _ => ⟨1, by decide⟩
def W00 : FinSYBA 2 := mkFinSYBA W00L W00R (by decide)

/-- Witness W01 (all_n2_5_12, order 2). -/
def W01L (x y : Fin 2) : Fin 2 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨1, by decide⟩
    | _ => ⟨0, by decide⟩
  | _ => match y.val with
    | 0 => ⟨1, by decide⟩
    | _ => ⟨0, by decide⟩
def W01R (x y : Fin 2) : Fin 2 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | _ => ⟨0, by decide⟩
  | _ => match y.val with
    | 0 => ⟨1, by decide⟩
    | _ => ⟨1, by decide⟩
def W01 : FinSYBA 2 := mkFinSYBA W01L W01R (by decide)

/-- Witness W02 (all_n2_0_6, order 2). -/
def W02L (x y : Fin 2) : Fin 2 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | _ => ⟨0, by decide⟩
  | _ => match y.val with
    | 0 => ⟨0, by decide⟩
    | _ => ⟨0, by decide⟩
def W02R (x y : Fin 2) : Fin 2 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | _ => ⟨1, by decide⟩
  | _ => match y.val with
    | 0 => ⟨1, by decide⟩
    | _ => ⟨0, by decide⟩
def W02 : FinSYBA 2 := mkFinSYBA W02L W02R (by decide)

/-- Witness W03 (all_n2_6_0, order 2). -/
def W03L (x y : Fin 2) : Fin 2 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | _ => ⟨1, by decide⟩
  | _ => match y.val with
    | 0 => ⟨1, by decide⟩
    | _ => ⟨0, by decide⟩
def W03R (x y : Fin 2) : Fin 2 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | _ => ⟨0, by decide⟩
  | _ => match y.val with
    | 0 => ⟨0, by decide⟩
    | _ => ⟨0, by decide⟩
def W03 : FinSYBA 2 := mkFinSYBA W03L W03R (by decide)

/-- Witness W04 (all_n2_5_3, order 2). -/
def W04L (x y : Fin 2) : Fin 2 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨1, by decide⟩
    | _ => ⟨0, by decide⟩
  | _ => match y.val with
    | 0 => ⟨1, by decide⟩
    | _ => ⟨0, by decide⟩
def W04R (x y : Fin 2) : Fin 2 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨1, by decide⟩
    | _ => ⟨1, by decide⟩
  | _ => match y.val with
    | 0 => ⟨0, by decide⟩
    | _ => ⟨0, by decide⟩
def W04 : FinSYBA 2 := mkFinSYBA W04L W04R (by decide)

/-- Witness W05 (all_n2_10_4, order 2). -/
def W05L (x y : Fin 2) : Fin 2 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | _ => ⟨1, by decide⟩
  | _ => match y.val with
    | 0 => ⟨0, by decide⟩
    | _ => ⟨1, by decide⟩
def W05R (x y : Fin 2) : Fin 2 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | _ => ⟨0, by decide⟩
  | _ => match y.val with
    | 0 => ⟨1, by decide⟩
    | _ => ⟨0, by decide⟩
def W05 : FinSYBA 2 := mkFinSYBA W05L W05R (by decide)

/-- Witness W06 (all_n2_10_12, order 2). -/
def W06L (x y : Fin 2) : Fin 2 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | _ => ⟨1, by decide⟩
  | _ => match y.val with
    | 0 => ⟨0, by decide⟩
    | _ => ⟨1, by decide⟩
def W06R (x y : Fin 2) : Fin 2 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | _ => ⟨0, by decide⟩
  | _ => match y.val with
    | 0 => ⟨1, by decide⟩
    | _ => ⟨1, by decide⟩
def W06 : FinSYBA 2 := mkFinSYBA W06L W06R (by decide)

/-- Witness W07 (all_n2_2_12, order 2). -/
def W07L (x y : Fin 2) : Fin 2 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | _ => ⟨1, by decide⟩
  | _ => match y.val with
    | 0 => ⟨0, by decide⟩
    | _ => ⟨0, by decide⟩
def W07R (x y : Fin 2) : Fin 2 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | _ => ⟨0, by decide⟩
  | _ => match y.val with
    | 0 => ⟨1, by decide⟩
    | _ => ⟨1, by decide⟩
def W07 : FinSYBA 2 := mkFinSYBA W07L W07R (by decide)

/-- Witness W08 (all_n2_10_10, order 2). -/
def W08L (x y : Fin 2) : Fin 2 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | _ => ⟨1, by decide⟩
  | _ => match y.val with
    | 0 => ⟨0, by decide⟩
    | _ => ⟨1, by decide⟩
def W08R (x y : Fin 2) : Fin 2 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | _ => ⟨1, by decide⟩
  | _ => match y.val with
    | 0 => ⟨0, by decide⟩
    | _ => ⟨1, by decide⟩
def W08 : FinSYBA 2 := mkFinSYBA W08L W08R (by decide)

/-- Witness W09 (aff_rack_n3_a2_c0, order 3). -/
def W09L (x y : Fin 3) : Fin 3 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨2, by decide⟩
    | _ => ⟨1, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨1, by decide⟩
    | _ => ⟨0, by decide⟩
  | _ => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨0, by decide⟩
    | _ => ⟨2, by decide⟩
def W09R (x y : Fin 3) : Fin 3 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨0, by decide⟩
    | _ => ⟨0, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨1, by decide⟩
    | _ => ⟨1, by decide⟩
  | _ => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨2, by decide⟩
    | _ => ⟨2, by decide⟩
def W09 : FinSYBA 3 := mkFinSYBA W09L W09R (by decide)

/-- Witness W10 (sat_n4_L023_not_L030, order 4). -/
def W10L (x y : Fin 4) : Fin 4 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨3, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨2, by decide⟩
    | _ => ⟨0, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨3, by decide⟩
    | 2 => ⟨0, by decide⟩
    | _ => ⟨2, by decide⟩
  | 2 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨2, by decide⟩
    | 2 => ⟨1, by decide⟩
    | _ => ⟨3, by decide⟩
  | _ => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨0, by decide⟩
    | 2 => ⟨3, by decide⟩
    | _ => ⟨1, by decide⟩
def W10R (x y : Fin 4) : Fin 4 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨2, by decide⟩
    | 2 => ⟨0, by decide⟩
    | _ => ⟨3, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨3, by decide⟩
    | 2 => ⟨1, by decide⟩
    | _ => ⟨2, by decide⟩
  | 2 => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨3, by decide⟩
    | _ => ⟨0, by decide⟩
  | _ => match y.val with
    | 0 => ⟨3, by decide⟩
    | 1 => ⟨0, by decide⟩
    | 2 => ⟨2, by decide⟩
    | _ => ⟨1, by decide⟩
def W10 : FinSYBA 4 := mkFinSYBA W10L W10R (by decide)

/-- Witness W11 (all_n2_0_0, order 2). -/
def W11L (x y : Fin 2) : Fin 2 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | _ => ⟨0, by decide⟩
  | _ => match y.val with
    | 0 => ⟨0, by decide⟩
    | _ => ⟨0, by decide⟩
def W11R (x y : Fin 2) : Fin 2 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | _ => ⟨0, by decide⟩
  | _ => match y.val with
    | 0 => ⟨0, by decide⟩
    | _ => ⟨0, by decide⟩
def W11 : FinSYBA 2 := mkFinSYBA W11L W11R (by decide)

/-- Witness W12 (all_n2_12_3, order 2). -/
def W12L (x y : Fin 2) : Fin 2 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | _ => ⟨0, by decide⟩
  | _ => match y.val with
    | 0 => ⟨1, by decide⟩
    | _ => ⟨1, by decide⟩
def W12R (x y : Fin 2) : Fin 2 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨1, by decide⟩
    | _ => ⟨1, by decide⟩
  | _ => match y.val with
    | 0 => ⟨0, by decide⟩
    | _ => ⟨0, by decide⟩
def W12 : FinSYBA 2 := mkFinSYBA W12L W12R (by decide)

/-- Witness W13 (all_n2_10_3, order 2). -/
def W13L (x y : Fin 2) : Fin 2 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | _ => ⟨1, by decide⟩
  | _ => match y.val with
    | 0 => ⟨0, by decide⟩
    | _ => ⟨1, by decide⟩
def W13R (x y : Fin 2) : Fin 2 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨1, by decide⟩
    | _ => ⟨1, by decide⟩
  | _ => match y.val with
    | 0 => ⟨0, by decide⟩
    | _ => ⟨0, by decide⟩
def W13 : FinSYBA 2 := mkFinSYBA W13L W13R (by decide)

/-- Witness W14 (all_n2_8_14, order 2). -/
def W14L (x y : Fin 2) : Fin 2 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | _ => ⟨0, by decide⟩
  | _ => match y.val with
    | 0 => ⟨0, by decide⟩
    | _ => ⟨1, by decide⟩
def W14R (x y : Fin 2) : Fin 2 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | _ => ⟨1, by decide⟩
  | _ => match y.val with
    | 0 => ⟨1, by decide⟩
    | _ => ⟨1, by decide⟩
def W14 : FinSYBA 2 := mkFinSYBA W14L W14R (by decide)

/-- Witness W15 (aff_rack_n3_a2_c0_mir, order 3). -/
def W15L (x y : Fin 3) : Fin 3 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | _ => ⟨2, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | _ => ⟨2, by decide⟩
  | _ => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | _ => ⟨2, by decide⟩
def W15R (x y : Fin 3) : Fin 3 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨2, by decide⟩
    | _ => ⟨1, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨1, by decide⟩
    | _ => ⟨0, by decide⟩
  | _ => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨0, by decide⟩
    | _ => ⟨2, by decide⟩
def W15 : FinSYBA 3 := mkFinSYBA W15L W15R (by decide)

/-- Witness W16 (all_n2_5_10, order 2). -/
def W16L (x y : Fin 2) : Fin 2 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨1, by decide⟩
    | _ => ⟨0, by decide⟩
  | _ => match y.val with
    | 0 => ⟨1, by decide⟩
    | _ => ⟨0, by decide⟩
def W16R (x y : Fin 2) : Fin 2 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | _ => ⟨1, by decide⟩
  | _ => match y.val with
    | 0 => ⟨0, by decide⟩
    | _ => ⟨1, by decide⟩
def W16 : FinSYBA 2 := mkFinSYBA W16L W16R (by decide)

/-- Witness W17 (sat_n3_L059_not_L071, order 3). -/
def W17L (x y : Fin 3) : Fin 3 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨0, by decide⟩
    | _ => ⟨2, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨2, by decide⟩
    | _ => ⟨1, by decide⟩
  | _ => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨1, by decide⟩
    | _ => ⟨0, by decide⟩
def W17R (x y : Fin 3) : Fin 3 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨1, by decide⟩
    | _ => ⟨1, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨2, by decide⟩
    | _ => ⟨2, by decide⟩
  | _ => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨0, by decide⟩
    | _ => ⟨0, by decide⟩
def W17 : FinSYBA 3 := mkFinSYBA W17L W17R (by decide)

/-- Witness W18 (all_n2_12_0, order 2). -/
def W18L (x y : Fin 2) : Fin 2 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | _ => ⟨0, by decide⟩
  | _ => match y.val with
    | 0 => ⟨1, by decide⟩
    | _ => ⟨1, by decide⟩
def W18R (x y : Fin 2) : Fin 2 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | _ => ⟨0, by decide⟩
  | _ => match y.val with
    | 0 => ⟨0, by decide⟩
    | _ => ⟨0, by decide⟩
def W18 : FinSYBA 2 := mkFinSYBA W18L W18R (by decide)

/-- Witness W19 (lyub_n3_15_19, order 3). -/
def W19L (x y : Fin 3) : Fin 3 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨2, by decide⟩
    | _ => ⟨0, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨2, by decide⟩
    | _ => ⟨0, by decide⟩
  | _ => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨2, by decide⟩
    | _ => ⟨0, by decide⟩
def W19R (x y : Fin 3) : Fin 3 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨2, by decide⟩
    | _ => ⟨2, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨0, by decide⟩
    | _ => ⟨0, by decide⟩
  | _ => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨1, by decide⟩
    | _ => ⟨1, by decide⟩
def W19 : FinSYBA 3 := mkFinSYBA W19L W19R (by decide)

/-- Witness W20 (sat_n3_L139_not_L077, order 3). -/
def W20L (x y : Fin 3) : Fin 3 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | _ => ⟨1, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | _ => ⟨1, by decide⟩
  | _ => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨2, by decide⟩
    | _ => ⟨2, by decide⟩
def W20R (x y : Fin 3) : Fin 3 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | _ => ⟨2, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | _ => ⟨2, by decide⟩
  | _ => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | _ => ⟨2, by decide⟩
def W20 : FinSYBA 3 := mkFinSYBA W20L W20R (by decide)

/-- Witness W21 (lin_n3_0212, order 3). -/
def W21L (x y : Fin 3) : Fin 3 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨2, by decide⟩
    | _ => ⟨1, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨2, by decide⟩
    | _ => ⟨1, by decide⟩
  | _ => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨2, by decide⟩
    | _ => ⟨1, by decide⟩
def W21R (x y : Fin 3) : Fin 3 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨2, by decide⟩
    | _ => ⟨1, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨0, by decide⟩
    | _ => ⟨2, by decide⟩
  | _ => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨1, by decide⟩
    | _ => ⟨0, by decide⟩
def W21 : FinSYBA 3 := mkFinSYBA W21L W21R (by decide)

/-- Witness W22 (all_n2_0_10, order 2). -/
def W22L (x y : Fin 2) : Fin 2 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | _ => ⟨0, by decide⟩
  | _ => match y.val with
    | 0 => ⟨0, by decide⟩
    | _ => ⟨0, by decide⟩
def W22R (x y : Fin 2) : Fin 2 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | _ => ⟨1, by decide⟩
  | _ => match y.val with
    | 0 => ⟨0, by decide⟩
    | _ => ⟨1, by decide⟩
def W22 : FinSYBA 2 := mkFinSYBA W22L W22R (by decide)

/-- Witness W23 (lin_n4_2332, order 4). -/
def W23L (x y : Fin 4) : Fin 4 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨3, by decide⟩
    | 2 => ⟨2, by decide⟩
    | _ => ⟨1, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨0, by decide⟩
    | _ => ⟨3, by decide⟩
  | 2 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨3, by decide⟩
    | 2 => ⟨2, by decide⟩
    | _ => ⟨1, by decide⟩
  | _ => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨0, by decide⟩
    | _ => ⟨3, by decide⟩
def W23R (x y : Fin 4) : Fin 4 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨2, by decide⟩
    | 2 => ⟨0, by decide⟩
    | _ => ⟨2, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨3, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨3, by decide⟩
    | _ => ⟨1, by decide⟩
  | 2 => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨0, by decide⟩
    | 2 => ⟨2, by decide⟩
    | _ => ⟨0, by decide⟩
  | _ => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨3, by decide⟩
    | 2 => ⟨1, by decide⟩
    | _ => ⟨3, by decide⟩
def W23 : FinSYBA 4 := mkFinSYBA W23L W23R (by decide)

/-- Witness W24 (lin_n3_2120, order 3). -/
def W24L (x y : Fin 3) : Fin 3 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | _ => ⟨2, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨0, by decide⟩
    | _ => ⟨1, by decide⟩
  | _ => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨2, by decide⟩
    | _ => ⟨0, by decide⟩
def W24R (x y : Fin 3) : Fin 3 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨0, by decide⟩
    | _ => ⟨0, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨2, by decide⟩
    | _ => ⟨2, by decide⟩
  | _ => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨1, by decide⟩
    | _ => ⟨1, by decide⟩
def W24 : FinSYBA 3 := mkFinSYBA W24L W24R (by decide)

/-- Witness W25 (sat_n3_L011_not_L007, order 3). -/
def W25L (x y : Fin 3) : Fin 3 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨2, by decide⟩
    | _ => ⟨2, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨2, by decide⟩
    | _ => ⟨2, by decide⟩
  | _ => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨2, by decide⟩
    | _ => ⟨2, by decide⟩
def W25R (x y : Fin 3) : Fin 3 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨2, by decide⟩
    | _ => ⟨2, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨2, by decide⟩
    | _ => ⟨2, by decide⟩
  | _ => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨2, by decide⟩
    | _ => ⟨2, by decide⟩
def W25 : FinSYBA 3 := mkFinSYBA W25L W25R (by decide)

/-- Witness W26 (sat_n4_L086_not_L129, order 4). -/
def W26L (x y : Fin 4) : Fin 4 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨2, by decide⟩
    | 2 => ⟨3, by decide⟩
    | _ => ⟨0, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨3, by decide⟩
    | 1 => ⟨0, by decide⟩
    | 2 => ⟨1, by decide⟩
    | _ => ⟨2, by decide⟩
  | 2 => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨2, by decide⟩
    | 2 => ⟨3, by decide⟩
    | _ => ⟨0, by decide⟩
  | _ => match y.val with
    | 0 => ⟨3, by decide⟩
    | 1 => ⟨0, by decide⟩
    | 2 => ⟨1, by decide⟩
    | _ => ⟨2, by decide⟩
def W26R (x y : Fin 4) : Fin 4 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨3, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨3, by decide⟩
    | _ => ⟨1, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨2, by decide⟩
    | 2 => ⟨0, by decide⟩
    | _ => ⟨2, by decide⟩
  | 2 => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨3, by decide⟩
    | 2 => ⟨1, by decide⟩
    | _ => ⟨3, by decide⟩
  | _ => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨0, by decide⟩
    | 2 => ⟨2, by decide⟩
    | _ => ⟨0, by decide⟩
def W26 : FinSYBA 4 := mkFinSYBA W26L W26R (by decide)

/-- Witness W27 (sat_n4_L123_not_L106, order 4). -/
def W27L (x y : Fin 4) : Fin 4 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨0, by decide⟩
    | _ => ⟨1, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨0, by decide⟩
    | _ => ⟨1, by decide⟩
  | 2 => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨3, by decide⟩
    | 2 => ⟨3, by decide⟩
    | _ => ⟨2, by decide⟩
  | _ => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨3, by decide⟩
    | 2 => ⟨3, by decide⟩
    | _ => ⟨2, by decide⟩
def W27R (x y : Fin 4) : Fin 4 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨0, by decide⟩
    | 2 => ⟨2, by decide⟩
    | _ => ⟨2, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨3, by decide⟩
    | _ => ⟨3, by decide⟩
  | 2 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨0, by decide⟩
    | 2 => ⟨3, by decide⟩
    | _ => ⟨3, by decide⟩
  | _ => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨2, by decide⟩
    | _ => ⟨2, by decide⟩
def W27 : FinSYBA 4 := mkFinSYBA W27L W27R (by decide)

/-- Witness W28 (sat_n4_L083_not_L106, order 4). -/
def W28L (x y : Fin 4) : Fin 4 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨3, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨2, by decide⟩
    | _ => ⟨3, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨2, by decide⟩
    | _ => ⟨3, by decide⟩
  | 2 => match y.val with
    | 0 => ⟨3, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨2, by decide⟩
    | _ => ⟨3, by decide⟩
  | _ => match y.val with
    | 0 => ⟨3, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨2, by decide⟩
    | _ => ⟨3, by decide⟩
def W28R (x y : Fin 4) : Fin 4 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨3, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨2, by decide⟩
    | _ => ⟨3, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨2, by decide⟩
    | _ => ⟨3, by decide⟩
  | 2 => match y.val with
    | 0 => ⟨3, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨2, by decide⟩
    | _ => ⟨3, by decide⟩
  | _ => match y.val with
    | 0 => ⟨3, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨2, by decide⟩
    | _ => ⟨3, by decide⟩
def W28 : FinSYBA 4 := mkFinSYBA W28L W28R (by decide)

/-- Witness W29 (lyub_n3_15_15, order 3). -/
def W29L (x y : Fin 3) : Fin 3 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨2, by decide⟩
    | _ => ⟨0, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨2, by decide⟩
    | _ => ⟨0, by decide⟩
  | _ => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨2, by decide⟩
    | _ => ⟨0, by decide⟩
def W29R (x y : Fin 3) : Fin 3 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨1, by decide⟩
    | _ => ⟨1, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨2, by decide⟩
    | _ => ⟨2, by decide⟩
  | _ => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨0, by decide⟩
    | _ => ⟨0, by decide⟩
def W29 : FinSYBA 3 := mkFinSYBA W29L W29R (by decide)

/-- Witness W30 (sat_n4_L140_not_L009, order 4). -/
def W30L (x y : Fin 4) : Fin 4 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨3, by decide⟩
    | 2 => ⟨1, by decide⟩
    | _ => ⟨2, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨3, by decide⟩
    | _ => ⟨0, by decide⟩
  | 2 => match y.val with
    | 0 => ⟨3, by decide⟩
    | 1 => ⟨0, by decide⟩
    | 2 => ⟨2, by decide⟩
    | _ => ⟨1, by decide⟩
  | _ => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨2, by decide⟩
    | 2 => ⟨0, by decide⟩
    | _ => ⟨3, by decide⟩
def W30R (x y : Fin 4) : Fin 4 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨0, by decide⟩
    | 2 => ⟨0, by decide⟩
    | _ => ⟨0, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨1, by decide⟩
    | _ => ⟨1, by decide⟩
  | 2 => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨2, by decide⟩
    | 2 => ⟨2, by decide⟩
    | _ => ⟨2, by decide⟩
  | _ => match y.val with
    | 0 => ⟨3, by decide⟩
    | 1 => ⟨3, by decide⟩
    | 2 => ⟨3, by decide⟩
    | _ => ⟨3, by decide⟩
def W30 : FinSYBA 4 := mkFinSYBA W30L W30R (by decide)

/-- Witness W31 (sat_n3_L058_not_L089, order 3). -/
def W31L (x y : Fin 3) : Fin 3 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨2, by decide⟩
    | _ => ⟨0, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨2, by decide⟩
    | _ => ⟨0, by decide⟩
  | _ => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨2, by decide⟩
    | _ => ⟨0, by decide⟩
def W31R (x y : Fin 3) : Fin 3 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨0, by decide⟩
    | _ => ⟨2, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨2, by decide⟩
    | _ => ⟨1, by decide⟩
  | _ => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨1, by decide⟩
    | _ => ⟨0, by decide⟩
def W31 : FinSYBA 3 := mkFinSYBA W31L W31R (by decide)

/-- Witness W32 (sat_n4_L129_not_L086, order 4). -/
def W32L (x y : Fin 4) : Fin 4 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨0, by decide⟩
    | 2 => ⟨3, by decide⟩
    | _ => ⟨2, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨3, by decide⟩
    | 2 => ⟨0, by decide⟩
    | _ => ⟨1, by decide⟩
  | 2 => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨3, by decide⟩
    | 2 => ⟨0, by decide⟩
    | _ => ⟨1, by decide⟩
  | _ => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨0, by decide⟩
    | 2 => ⟨3, by decide⟩
    | _ => ⟨2, by decide⟩
def W32R (x y : Fin 4) : Fin 4 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨1, by decide⟩
    | _ => ⟨2, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨3, by decide⟩
    | 1 => ⟨0, by decide⟩
    | 2 => ⟨0, by decide⟩
    | _ => ⟨3, by decide⟩
  | 2 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨3, by decide⟩
    | 2 => ⟨3, by decide⟩
    | _ => ⟨0, by decide⟩
  | _ => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨2, by decide⟩
    | 2 => ⟨2, by decide⟩
    | _ => ⟨1, by decide⟩
def W32 : FinSYBA 4 := mkFinSYBA W32L W32R (by decide)

/-- Witness W33 (sat_n3_L035_not_L075, order 3). -/
def W33L (x y : Fin 3) : Fin 3 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨0, by decide⟩
    | _ => ⟨2, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | _ => ⟨2, by decide⟩
  | _ => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | _ => ⟨2, by decide⟩
def W33R (x y : Fin 3) : Fin 3 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨2, by decide⟩
    | _ => ⟨0, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨2, by decide⟩
    | _ => ⟨1, by decide⟩
  | _ => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨2, by decide⟩
    | _ => ⟨2, by decide⟩
def W33 : FinSYBA 3 := mkFinSYBA W33L W33R (by decide)

/-- Witness W34 (sat_n3_L092_not_L078, order 3). -/
def W34L (x y : Fin 3) : Fin 3 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨0, by decide⟩
    | _ => ⟨2, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨1, by decide⟩
    | _ => ⟨2, by decide⟩
  | _ => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨2, by decide⟩
    | _ => ⟨2, by decide⟩
def W34R (x y : Fin 3) : Fin 3 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨1, by decide⟩
    | _ => ⟨2, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨1, by decide⟩
    | _ => ⟨2, by decide⟩
  | _ => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨2, by decide⟩
    | _ => ⟨2, by decide⟩
def W34 : FinSYBA 3 := mkFinSYBA W34L W34R (by decide)

/-- Witness W35 (sat_n4_L042_not_L128, order 4). -/
def W35L (x y : Fin 4) : Fin 4 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨2, by decide⟩
    | _ => ⟨3, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨3, by decide⟩
    | _ => ⟨2, by decide⟩
  | 2 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨3, by decide⟩
    | 2 => ⟨2, by decide⟩
    | _ => ⟨1, by decide⟩
  | _ => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨2, by decide⟩
    | 2 => ⟨1, by decide⟩
    | _ => ⟨3, by decide⟩
def W35R (x y : Fin 4) : Fin 4 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨0, by decide⟩
    | 2 => ⟨0, by decide⟩
    | _ => ⟨0, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨1, by decide⟩
    | _ => ⟨1, by decide⟩
  | 2 => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨2, by decide⟩
    | 2 => ⟨2, by decide⟩
    | _ => ⟨2, by decide⟩
  | _ => match y.val with
    | 0 => ⟨3, by decide⟩
    | 1 => ⟨3, by decide⟩
    | 2 => ⟨3, by decide⟩
    | _ => ⟨3, by decide⟩
def W35 : FinSYBA 4 := mkFinSYBA W35L W35R (by decide)

/-- Witness W36 (vendramin_d8_sqfree_irret, order 8). -/
abbrev W36 : FinSYBA 8 := vendramin8

/-- Witness W37 (aff_rack_n3_a1_c1_mir, order 3). -/
def W37L (x y : Fin 3) : Fin 3 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | _ => ⟨2, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | _ => ⟨2, by decide⟩
  | _ => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | _ => ⟨2, by decide⟩
def W37R (x y : Fin 3) : Fin 3 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨1, by decide⟩
    | _ => ⟨1, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨2, by decide⟩
    | _ => ⟨2, by decide⟩
  | _ => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨0, by decide⟩
    | _ => ⟨0, by decide⟩
def W37 : FinSYBA 3 := mkFinSYBA W37L W37R (by decide)

/-- Witness W38 (sat_n3_L034_not_L076, order 3). -/
def W38L (x y : Fin 3) : Fin 3 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨2, by decide⟩
    | _ => ⟨2, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨2, by decide⟩
    | _ => ⟨2, by decide⟩
  | _ => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨2, by decide⟩
    | _ => ⟨2, by decide⟩
def W38R (x y : Fin 3) : Fin 3 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨1, by decide⟩
    | _ => ⟨1, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨0, by decide⟩
    | _ => ⟨0, by decide⟩
  | _ => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | _ => ⟨2, by decide⟩
def W38 : FinSYBA 3 := mkFinSYBA W38L W38R (by decide)

/-- Witness W39 (sat_n4_L139_not_L089, order 4). -/
def W39L (x y : Fin 4) : Fin 4 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨0, by decide⟩
    | 2 => ⟨0, by decide⟩
    | _ => ⟨0, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨1, by decide⟩
    | _ => ⟨1, by decide⟩
  | 2 => match y.val with
    | 0 => ⟨3, by decide⟩
    | 1 => ⟨2, by decide⟩
    | 2 => ⟨2, by decide⟩
    | _ => ⟨2, by decide⟩
  | _ => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨3, by decide⟩
    | 2 => ⟨3, by decide⟩
    | _ => ⟨3, by decide⟩
def W39R (x y : Fin 4) : Fin 4 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨0, by decide⟩
    | 2 => ⟨0, by decide⟩
    | _ => ⟨0, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨3, by decide⟩
    | 2 => ⟨3, by decide⟩
    | _ => ⟨3, by decide⟩
  | 2 => match y.val with
    | 0 => ⟨3, by decide⟩
    | 1 => ⟨3, by decide⟩
    | 2 => ⟨3, by decide⟩
    | _ => ⟨3, by decide⟩
  | _ => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨2, by decide⟩
    | 2 => ⟨2, by decide⟩
    | _ => ⟨2, by decide⟩
def W39 : FinSYBA 4 := mkFinSYBA W39L W39R (by decide)

/-- Witness W40 (lyub_n3_1_0, order 3). -/
def W40L (x y : Fin 3) : Fin 3 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨0, by decide⟩
    | _ => ⟨1, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨0, by decide⟩
    | _ => ⟨1, by decide⟩
  | _ => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨0, by decide⟩
    | _ => ⟨1, by decide⟩
def W40R (x y : Fin 3) : Fin 3 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨0, by decide⟩
    | _ => ⟨0, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨0, by decide⟩
    | _ => ⟨0, by decide⟩
  | _ => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨0, by decide⟩
    | _ => ⟨0, by decide⟩
def W40 : FinSYBA 3 := mkFinSYBA W40L W40R (by decide)

/-- Witness W41 (gl2_f3_3, order 9). -/
def W41L (x y : Fin 9) : Fin 9 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨2, by decide⟩
    | 2 => ⟨1, by decide⟩
    | 3 => ⟨5, by decide⟩
    | 4 => ⟨4, by decide⟩
    | 5 => ⟨3, by decide⟩
    | 6 => ⟨7, by decide⟩
    | 7 => ⟨6, by decide⟩
    | _ => ⟨8, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨5, by decide⟩
    | 1 => ⟨4, by decide⟩
    | 2 => ⟨3, by decide⟩
    | 3 => ⟨7, by decide⟩
    | 4 => ⟨6, by decide⟩
    | 5 => ⟨8, by decide⟩
    | 6 => ⟨0, by decide⟩
    | 7 => ⟨2, by decide⟩
    | _ => ⟨1, by decide⟩
  | 2 => match y.val with
    | 0 => ⟨7, by decide⟩
    | 1 => ⟨6, by decide⟩
    | 2 => ⟨8, by decide⟩
    | 3 => ⟨0, by decide⟩
    | 4 => ⟨2, by decide⟩
    | 5 => ⟨1, by decide⟩
    | 6 => ⟨5, by decide⟩
    | 7 => ⟨4, by decide⟩
    | _ => ⟨3, by decide⟩
  | 3 => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨0, by decide⟩
    | 2 => ⟨2, by decide⟩
    | 3 => ⟨3, by decide⟩
    | 4 => ⟨5, by decide⟩
    | 5 => ⟨4, by decide⟩
    | 6 => ⟨8, by decide⟩
    | 7 => ⟨7, by decide⟩
    | _ => ⟨6, by decide⟩
  | 4 => match y.val with
    | 0 => ⟨3, by decide⟩
    | 1 => ⟨5, by decide⟩
    | 2 => ⟨4, by decide⟩
    | 3 => ⟨8, by decide⟩
    | 4 => ⟨7, by decide⟩
    | 5 => ⟨6, by decide⟩
    | 6 => ⟨1, by decide⟩
    | 7 => ⟨0, by decide⟩
    | _ => ⟨2, by decide⟩
  | 5 => match y.val with
    | 0 => ⟨8, by decide⟩
    | 1 => ⟨7, by decide⟩
    | 2 => ⟨6, by decide⟩
    | 3 => ⟨1, by decide⟩
    | 4 => ⟨0, by decide⟩
    | 5 => ⟨2, by decide⟩
    | 6 => ⟨3, by decide⟩
    | 7 => ⟨5, by decide⟩
    | _ => ⟨4, by decide⟩
  | 6 => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨0, by decide⟩
    | 3 => ⟨4, by decide⟩
    | 4 => ⟨3, by decide⟩
    | 5 => ⟨5, by decide⟩
    | 6 => ⟨6, by decide⟩
    | 7 => ⟨8, by decide⟩
    | _ => ⟨7, by decide⟩
  | 7 => match y.val with
    | 0 => ⟨4, by decide⟩
    | 1 => ⟨3, by decide⟩
    | 2 => ⟨5, by decide⟩
    | 3 => ⟨6, by decide⟩
    | 4 => ⟨8, by decide⟩
    | 5 => ⟨7, by decide⟩
    | 6 => ⟨2, by decide⟩
    | 7 => ⟨1, by decide⟩
    | _ => ⟨0, by decide⟩
  | _ => match y.val with
    | 0 => ⟨6, by decide⟩
    | 1 => ⟨8, by decide⟩
    | 2 => ⟨7, by decide⟩
    | 3 => ⟨2, by decide⟩
    | 4 => ⟨1, by decide⟩
    | 5 => ⟨0, by decide⟩
    | 6 => ⟨4, by decide⟩
    | 7 => ⟨3, by decide⟩
    | _ => ⟨5, by decide⟩
def W41R (x y : Fin 9) : Fin 9 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨5, by decide⟩
    | 2 => ⟨7, by decide⟩
    | 3 => ⟨1, by decide⟩
    | 4 => ⟨3, by decide⟩
    | 5 => ⟨8, by decide⟩
    | 6 => ⟨2, by decide⟩
    | 7 => ⟨4, by decide⟩
    | _ => ⟨6, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨4, by decide⟩
    | 2 => ⟨6, by decide⟩
    | 3 => ⟨0, by decide⟩
    | 4 => ⟨5, by decide⟩
    | 5 => ⟨7, by decide⟩
    | 6 => ⟨1, by decide⟩
    | 7 => ⟨3, by decide⟩
    | _ => ⟨8, by decide⟩
  | 2 => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨3, by decide⟩
    | 2 => ⟨8, by decide⟩
    | 3 => ⟨2, by decide⟩
    | 4 => ⟨4, by decide⟩
    | 5 => ⟨6, by decide⟩
    | 6 => ⟨0, by decide⟩
    | 7 => ⟨5, by decide⟩
    | _ => ⟨7, by decide⟩
  | 3 => match y.val with
    | 0 => ⟨5, by decide⟩
    | 1 => ⟨7, by decide⟩
    | 2 => ⟨0, by decide⟩
    | 3 => ⟨3, by decide⟩
    | 4 => ⟨8, by decide⟩
    | 5 => ⟨1, by decide⟩
    | 6 => ⟨4, by decide⟩
    | 7 => ⟨6, by decide⟩
    | _ => ⟨2, by decide⟩
  | 4 => match y.val with
    | 0 => ⟨4, by decide⟩
    | 1 => ⟨6, by decide⟩
    | 2 => ⟨2, by decide⟩
    | 3 => ⟨5, by decide⟩
    | 4 => ⟨7, by decide⟩
    | 5 => ⟨0, by decide⟩
    | 6 => ⟨3, by decide⟩
    | 7 => ⟨8, by decide⟩
    | _ => ⟨1, by decide⟩
  | 5 => match y.val with
    | 0 => ⟨3, by decide⟩
    | 1 => ⟨8, by decide⟩
    | 2 => ⟨1, by decide⟩
    | 3 => ⟨4, by decide⟩
    | 4 => ⟨6, by decide⟩
    | 5 => ⟨2, by decide⟩
    | 6 => ⟨5, by decide⟩
    | 7 => ⟨7, by decide⟩
    | _ => ⟨0, by decide⟩
  | 6 => match y.val with
    | 0 => ⟨7, by decide⟩
    | 1 => ⟨0, by decide⟩
    | 2 => ⟨5, by decide⟩
    | 3 => ⟨8, by decide⟩
    | 4 => ⟨1, by decide⟩
    | 5 => ⟨3, by decide⟩
    | 6 => ⟨6, by decide⟩
    | 7 => ⟨2, by decide⟩
    | _ => ⟨4, by decide⟩
  | 7 => match y.val with
    | 0 => ⟨6, by decide⟩
    | 1 => ⟨2, by decide⟩
    | 2 => ⟨4, by decide⟩
    | 3 => ⟨7, by decide⟩
    | 4 => ⟨0, by decide⟩
    | 5 => ⟨5, by decide⟩
    | 6 => ⟨8, by decide⟩
    | 7 => ⟨1, by decide⟩
    | _ => ⟨3, by decide⟩
  | _ => match y.val with
    | 0 => ⟨8, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨3, by decide⟩
    | 3 => ⟨6, by decide⟩
    | 4 => ⟨2, by decide⟩
    | 5 => ⟨4, by decide⟩
    | 6 => ⟨7, by decide⟩
    | 7 => ⟨0, by decide⟩
    | _ => ⟨5, by decide⟩
def W41 : FinSYBA 9 := mkFinSYBA W41L W41R (by decide)

/-- Witness W42 (sat_d4_SelfDualOps_not_DiagCommuteR, order 4). -/
def W42L (x y : Fin 4) : Fin 4 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨3, by decide⟩
    | 2 => ⟨2, by decide⟩
    | _ => ⟨2, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨1, by decide⟩
    | _ => ⟨1, by decide⟩
  | 2 => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨2, by decide⟩
    | 2 => ⟨2, by decide⟩
    | _ => ⟨2, by decide⟩
  | _ => match y.val with
    | 0 => ⟨3, by decide⟩
    | 1 => ⟨3, by decide⟩
    | 2 => ⟨3, by decide⟩
    | _ => ⟨3, by decide⟩
def W42R (x y : Fin 4) : Fin 4 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨3, by decide⟩
    | 2 => ⟨2, by decide⟩
    | _ => ⟨2, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨1, by decide⟩
    | _ => ⟨1, by decide⟩
  | 2 => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨2, by decide⟩
    | 2 => ⟨2, by decide⟩
    | _ => ⟨2, by decide⟩
  | _ => match y.val with
    | 0 => ⟨3, by decide⟩
    | 1 => ⟨3, by decide⟩
    | 2 => ⟨3, by decide⟩
    | _ => ⟨3, by decide⟩
def W42 : FinSYBA 4 := mkFinSYBA W42L W42R (by decide)

/-- Witness W43 (sat_n4_L141_not_L010, order 4). -/
def W43L (x y : Fin 4) : Fin 4 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨2, by decide⟩
    | _ => ⟨3, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨2, by decide⟩
    | _ => ⟨3, by decide⟩
  | 2 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨2, by decide⟩
    | _ => ⟨3, by decide⟩
  | _ => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨2, by decide⟩
    | _ => ⟨3, by decide⟩
def W43R (x y : Fin 4) : Fin 4 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨2, by decide⟩
    | 2 => ⟨3, by decide⟩
    | _ => ⟨1, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨3, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨0, by decide⟩
    | _ => ⟨2, by decide⟩
  | 2 => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨3, by decide⟩
    | 2 => ⟨2, by decide⟩
    | _ => ⟨0, by decide⟩
  | _ => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨0, by decide⟩
    | 2 => ⟨1, by decide⟩
    | _ => ⟨3, by decide⟩
def W43 : FinSYBA 4 := mkFinSYBA W43L W43R (by decide)

/-- Witness W44 (aff_rack_n5_a3_c0, order 5). -/
def W44L (x y : Fin 5) : Fin 5 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨3, by decide⟩
    | 2 => ⟨1, by decide⟩
    | 3 => ⟨4, by decide⟩
    | _ => ⟨2, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨3, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨4, by decide⟩
    | 3 => ⟨2, by decide⟩
    | _ => ⟨0, by decide⟩
  | 2 => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨4, by decide⟩
    | 2 => ⟨2, by decide⟩
    | 3 => ⟨0, by decide⟩
    | _ => ⟨3, by decide⟩
  | 3 => match y.val with
    | 0 => ⟨4, by decide⟩
    | 1 => ⟨2, by decide⟩
    | 2 => ⟨0, by decide⟩
    | 3 => ⟨3, by decide⟩
    | _ => ⟨1, by decide⟩
  | _ => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨0, by decide⟩
    | 2 => ⟨3, by decide⟩
    | 3 => ⟨1, by decide⟩
    | _ => ⟨4, by decide⟩
def W44R (x y : Fin 5) : Fin 5 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨0, by decide⟩
    | 2 => ⟨0, by decide⟩
    | 3 => ⟨0, by decide⟩
    | _ => ⟨0, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨1, by decide⟩
    | 3 => ⟨1, by decide⟩
    | _ => ⟨1, by decide⟩
  | 2 => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨2, by decide⟩
    | 2 => ⟨2, by decide⟩
    | 3 => ⟨2, by decide⟩
    | _ => ⟨2, by decide⟩
  | 3 => match y.val with
    | 0 => ⟨3, by decide⟩
    | 1 => ⟨3, by decide⟩
    | 2 => ⟨3, by decide⟩
    | 3 => ⟨3, by decide⟩
    | _ => ⟨3, by decide⟩
  | _ => match y.val with
    | 0 => ⟨4, by decide⟩
    | 1 => ⟨4, by decide⟩
    | 2 => ⟨4, by decide⟩
    | 3 => ⟨4, by decide⟩
    | _ => ⟨4, by decide⟩
def W44 : FinSYBA 5 := mkFinSYBA W44L W44R (by decide)

/-- Witness W45 (sat_n4_L059_not_L076, order 4). -/
def W45L (x y : Fin 4) : Fin 4 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨2, by decide⟩
    | 2 => ⟨2, by decide⟩
    | _ => ⟨2, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨2, by decide⟩
    | 2 => ⟨2, by decide⟩
    | _ => ⟨2, by decide⟩
  | 2 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨2, by decide⟩
    | _ => ⟨3, by decide⟩
  | _ => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨2, by decide⟩
    | 2 => ⟨2, by decide⟩
    | _ => ⟨2, by decide⟩
def W45R (x y : Fin 4) : Fin 4 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨0, by decide⟩
    | _ => ⟨3, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨3, by decide⟩
    | 2 => ⟨1, by decide⟩
    | _ => ⟨0, by decide⟩
  | 2 => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨2, by decide⟩
    | 2 => ⟨2, by decide⟩
    | _ => ⟨2, by decide⟩
  | _ => match y.val with
    | 0 => ⟨3, by decide⟩
    | 1 => ⟨0, by decide⟩
    | 2 => ⟨3, by decide⟩
    | _ => ⟨1, by decide⟩
def W45 : FinSYBA 4 := mkFinSYBA W45L W45R (by decide)

/-- Witness W46 (sat_n3_L099_not_L135, order 3). -/
def W46L (x y : Fin 3) : Fin 3 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨0, by decide⟩
    | _ => ⟨2, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨2, by decide⟩
    | _ => ⟨2, by decide⟩
  | _ => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨2, by decide⟩
    | _ => ⟨2, by decide⟩
def W46R (x y : Fin 3) : Fin 3 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | _ => ⟨2, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | _ => ⟨2, by decide⟩
  | _ => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | _ => ⟨2, by decide⟩
def W46 : FinSYBA 3 := mkFinSYBA W46L W46R (by decide)

/-- Witness W47 (sat_n4_L115_not_L057, order 4). -/
def W47L (x y : Fin 4) : Fin 4 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨2, by decide⟩
    | _ => ⟨3, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨2, by decide⟩
    | _ => ⟨3, by decide⟩
  | 2 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨2, by decide⟩
    | _ => ⟨3, by decide⟩
  | _ => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨2, by decide⟩
    | 2 => ⟨0, by decide⟩
    | _ => ⟨3, by decide⟩
def W47R (x y : Fin 4) : Fin 4 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨0, by decide⟩
    | 2 => ⟨0, by decide⟩
    | _ => ⟨2, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨1, by decide⟩
    | _ => ⟨0, by decide⟩
  | 2 => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨2, by decide⟩
    | 2 => ⟨2, by decide⟩
    | _ => ⟨1, by decide⟩
  | _ => match y.val with
    | 0 => ⟨3, by decide⟩
    | 1 => ⟨3, by decide⟩
    | 2 => ⟨3, by decide⟩
    | _ => ⟨3, by decide⟩
def W47 : FinSYBA 4 := mkFinSYBA W47L W47R (by decide)

/-- Witness W48 (all_n2_0_12, order 2). -/
def W48L (x y : Fin 2) : Fin 2 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | _ => ⟨0, by decide⟩
  | _ => match y.val with
    | 0 => ⟨0, by decide⟩
    | _ => ⟨0, by decide⟩
def W48R (x y : Fin 2) : Fin 2 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | _ => ⟨0, by decide⟩
  | _ => match y.val with
    | 0 => ⟨1, by decide⟩
    | _ => ⟨1, by decide⟩
def W48 : FinSYBA 2 := mkFinSYBA W48L W48R (by decide)

/-- Witness W49 (all_n2_0_14, order 2). -/
def W49L (x y : Fin 2) : Fin 2 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | _ => ⟨0, by decide⟩
  | _ => match y.val with
    | 0 => ⟨0, by decide⟩
    | _ => ⟨0, by decide⟩
def W49R (x y : Fin 2) : Fin 2 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | _ => ⟨1, by decide⟩
  | _ => match y.val with
    | 0 => ⟨1, by decide⟩
    | _ => ⟨1, by decide⟩
def W49 : FinSYBA 2 := mkFinSYBA W49L W49R (by decide)

/-- Witness W50 (all_n2_12_8, order 2). -/
def W50L (x y : Fin 2) : Fin 2 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | _ => ⟨0, by decide⟩
  | _ => match y.val with
    | 0 => ⟨1, by decide⟩
    | _ => ⟨1, by decide⟩
def W50R (x y : Fin 2) : Fin 2 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | _ => ⟨0, by decide⟩
  | _ => match y.val with
    | 0 => ⟨0, by decide⟩
    | _ => ⟨1, by decide⟩
def W50 : FinSYBA 2 := mkFinSYBA W50L W50R (by decide)

/-- Witness W51 (sat_n4_L062_not_L090, order 4). -/
def W51L (x y : Fin 4) : Fin 4 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨1, by decide⟩
    | _ => ⟨3, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨1, by decide⟩
    | _ => ⟨3, by decide⟩
  | 2 => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨1, by decide⟩
    | _ => ⟨3, by decide⟩
  | _ => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨0, by decide⟩
    | _ => ⟨3, by decide⟩
def W51R (x y : Fin 4) : Fin 4 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨1, by decide⟩
    | _ => ⟨1, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨1, by decide⟩
    | _ => ⟨1, by decide⟩
  | 2 => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨2, by decide⟩
    | 2 => ⟨2, by decide⟩
    | _ => ⟨2, by decide⟩
  | _ => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨0, by decide⟩
    | _ => ⟨1, by decide⟩
def W51 : FinSYBA 4 := mkFinSYBA W51L W51R (by decide)

/-- Witness W52 (sat_n4_L084_not_L076, order 4). -/
def W52L (x y : Fin 4) : Fin 4 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨0, by decide⟩
    | 2 => ⟨0, by decide⟩
    | _ => ⟨0, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨1, by decide⟩
    | _ => ⟨1, by decide⟩
  | 2 => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨2, by decide⟩
    | 2 => ⟨2, by decide⟩
    | _ => ⟨2, by decide⟩
  | _ => match y.val with
    | 0 => ⟨3, by decide⟩
    | 1 => ⟨3, by decide⟩
    | 2 => ⟨3, by decide⟩
    | _ => ⟨3, by decide⟩
def W52R (x y : Fin 4) : Fin 4 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨2, by decide⟩
    | 2 => ⟨2, by decide⟩
    | _ => ⟨2, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨2, by decide⟩
    | _ => ⟨1, by decide⟩
  | 2 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨3, by decide⟩
    | 2 => ⟨2, by decide⟩
    | _ => ⟨3, by decide⟩
  | _ => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨2, by decide⟩
    | _ => ⟨1, by decide⟩
def W52 : FinSYBA 4 := mkFinSYBA W52L W52R (by decide)

/-- Witness W53 (sat_n3_L008_not_L106, order 3). -/
def W53L (x y : Fin 3) : Fin 3 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨0, by decide⟩
    | _ => ⟨0, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨2, by decide⟩
    | _ => ⟨2, by decide⟩
  | _ => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨2, by decide⟩
    | _ => ⟨2, by decide⟩
def W53R (x y : Fin 3) : Fin 3 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | _ => ⟨2, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨2, by decide⟩
    | _ => ⟨2, by decide⟩
  | _ => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨2, by decide⟩
    | _ => ⟨2, by decide⟩
def W53 : FinSYBA 3 := mkFinSYBA W53L W53R (by decide)

/-- Witness W54 (sat_n4_L097_not_L077, order 4). -/
def W54L (x y : Fin 4) : Fin 4 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨1, by decide⟩
    | _ => ⟨1, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨3, by decide⟩
    | 1 => ⟨3, by decide⟩
    | 2 => ⟨1, by decide⟩
    | _ => ⟨3, by decide⟩
  | 2 => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨2, by decide⟩
    | 2 => ⟨2, by decide⟩
    | _ => ⟨2, by decide⟩
  | _ => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨3, by decide⟩
    | _ => ⟨1, by decide⟩
def W54R (x y : Fin 4) : Fin 4 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨2, by decide⟩
    | 2 => ⟨2, by decide⟩
    | _ => ⟨2, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨2, by decide⟩
    | 2 => ⟨2, by decide⟩
    | _ => ⟨2, by decide⟩
  | 2 => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨2, by decide⟩
    | 2 => ⟨2, by decide⟩
    | _ => ⟨2, by decide⟩
  | _ => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨2, by decide⟩
    | 2 => ⟨2, by decide⟩
    | _ => ⟨2, by decide⟩
def W54 : FinSYBA 4 := mkFinSYBA W54L W54R (by decide)

/-- Witness W55 (conj_quandle_S3_mir, order 6). -/
def W55L (x y : Fin 6) : Fin 6 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨2, by decide⟩
    | 3 => ⟨3, by decide⟩
    | 4 => ⟨4, by decide⟩
    | _ => ⟨5, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨2, by decide⟩
    | 3 => ⟨3, by decide⟩
    | 4 => ⟨4, by decide⟩
    | _ => ⟨5, by decide⟩
  | 2 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨2, by decide⟩
    | 3 => ⟨3, by decide⟩
    | 4 => ⟨4, by decide⟩
    | _ => ⟨5, by decide⟩
  | 3 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨2, by decide⟩
    | 3 => ⟨3, by decide⟩
    | 4 => ⟨4, by decide⟩
    | _ => ⟨5, by decide⟩
  | 4 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨2, by decide⟩
    | 3 => ⟨3, by decide⟩
    | 4 => ⟨4, by decide⟩
    | _ => ⟨5, by decide⟩
  | _ => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨2, by decide⟩
    | 3 => ⟨3, by decide⟩
    | 4 => ⟨4, by decide⟩
    | _ => ⟨5, by decide⟩
def W55R (x y : Fin 6) : Fin 6 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨0, by decide⟩
    | 2 => ⟨0, by decide⟩
    | 3 => ⟨0, by decide⟩
    | 4 => ⟨0, by decide⟩
    | _ => ⟨0, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨5, by decide⟩
    | 3 => ⟨5, by decide⟩
    | 4 => ⟨2, by decide⟩
    | _ => ⟨2, by decide⟩
  | 2 => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨5, by decide⟩
    | 2 => ⟨2, by decide⟩
    | 3 => ⟨1, by decide⟩
    | 4 => ⟨5, by decide⟩
    | _ => ⟨1, by decide⟩
  | 3 => match y.val with
    | 0 => ⟨3, by decide⟩
    | 1 => ⟨4, by decide⟩
    | 2 => ⟨4, by decide⟩
    | 3 => ⟨3, by decide⟩
    | 4 => ⟨3, by decide⟩
    | _ => ⟨4, by decide⟩
  | 4 => match y.val with
    | 0 => ⟨4, by decide⟩
    | 1 => ⟨3, by decide⟩
    | 2 => ⟨3, by decide⟩
    | 3 => ⟨4, by decide⟩
    | 4 => ⟨4, by decide⟩
    | _ => ⟨3, by decide⟩
  | _ => match y.val with
    | 0 => ⟨5, by decide⟩
    | 1 => ⟨2, by decide⟩
    | 2 => ⟨1, by decide⟩
    | 3 => ⟨2, by decide⟩
    | 4 => ⟨1, by decide⟩
    | _ => ⟨5, by decide⟩
def W55 : FinSYBA 6 := mkFinSYBA W55L W55R (by decide)

/-- Witness W56 (sat_n4_L126_not_L027, order 4). -/
def W56L (x y : Fin 4) : Fin 4 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨2, by decide⟩
    | 2 => ⟨3, by decide⟩
    | _ => ⟨1, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨0, by decide⟩
    | 2 => ⟨1, by decide⟩
    | _ => ⟨3, by decide⟩
  | 2 => match y.val with
    | 0 => ⟨3, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨0, by decide⟩
    | _ => ⟨2, by decide⟩
  | _ => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨3, by decide⟩
    | 2 => ⟨2, by decide⟩
    | _ => ⟨0, by decide⟩
def W56R (x y : Fin 4) : Fin 4 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨0, by decide⟩
    | 2 => ⟨0, by decide⟩
    | _ => ⟨0, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨2, by decide⟩
    | 2 => ⟨2, by decide⟩
    | _ => ⟨2, by decide⟩
  | 2 => match y.val with
    | 0 => ⟨3, by decide⟩
    | 1 => ⟨3, by decide⟩
    | 2 => ⟨3, by decide⟩
    | _ => ⟨3, by decide⟩
  | _ => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨1, by decide⟩
    | _ => ⟨1, by decide⟩
def W56 : FinSYBA 4 := mkFinSYBA W56L W56R (by decide)

/-- Witness W57 (aff_rack_n5_a2_c0_mir, order 5). -/
def W57L (x y : Fin 5) : Fin 5 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨2, by decide⟩
    | 3 => ⟨3, by decide⟩
    | _ => ⟨4, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨2, by decide⟩
    | 3 => ⟨3, by decide⟩
    | _ => ⟨4, by decide⟩
  | 2 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨2, by decide⟩
    | 3 => ⟨3, by decide⟩
    | _ => ⟨4, by decide⟩
  | 3 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨2, by decide⟩
    | 3 => ⟨3, by decide⟩
    | _ => ⟨4, by decide⟩
  | _ => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨2, by decide⟩
    | 3 => ⟨3, by decide⟩
    | _ => ⟨4, by decide⟩
def W57R (x y : Fin 5) : Fin 5 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨4, by decide⟩
    | 2 => ⟨3, by decide⟩
    | 3 => ⟨2, by decide⟩
    | _ => ⟨1, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨0, by decide⟩
    | 3 => ⟨4, by decide⟩
    | _ => ⟨3, by decide⟩
  | 2 => match y.val with
    | 0 => ⟨4, by decide⟩
    | 1 => ⟨3, by decide⟩
    | 2 => ⟨2, by decide⟩
    | 3 => ⟨1, by decide⟩
    | _ => ⟨0, by decide⟩
  | 3 => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨0, by decide⟩
    | 2 => ⟨4, by decide⟩
    | 3 => ⟨3, by decide⟩
    | _ => ⟨2, by decide⟩
  | _ => match y.val with
    | 0 => ⟨3, by decide⟩
    | 1 => ⟨2, by decide⟩
    | 2 => ⟨1, by decide⟩
    | 3 => ⟨0, by decide⟩
    | _ => ⟨4, by decide⟩
def W57 : FinSYBA 5 := mkFinSYBA W57L W57R (by decide)

/-- Witness W58 (aff_rack_n3_a1_c1, order 3). -/
def W58L (x y : Fin 3) : Fin 3 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨2, by decide⟩
    | _ => ⟨0, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨2, by decide⟩
    | _ => ⟨0, by decide⟩
  | _ => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨2, by decide⟩
    | _ => ⟨0, by decide⟩
def W58R (x y : Fin 3) : Fin 3 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨0, by decide⟩
    | _ => ⟨0, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨1, by decide⟩
    | _ => ⟨1, by decide⟩
  | _ => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨2, by decide⟩
    | _ => ⟨2, by decide⟩
def W58 : FinSYBA 3 := mkFinSYBA W58L W58R (by decide)

/-- Witness W59 (lin_n3_0021, order 3). -/
def W59L (x y : Fin 3) : Fin 3 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨0, by decide⟩
    | _ => ⟨0, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨0, by decide⟩
    | _ => ⟨0, by decide⟩
  | _ => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨0, by decide⟩
    | _ => ⟨0, by decide⟩
def W59R (x y : Fin 3) : Fin 3 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | _ => ⟨2, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨0, by decide⟩
    | _ => ⟨1, by decide⟩
  | _ => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨2, by decide⟩
    | _ => ⟨0, by decide⟩
def W59 : FinSYBA 3 := mkFinSYBA W59L W59R (by decide)

/-- Witness W60 (probe_n5_SwapAbsorbLR_not_QuarticBraid, order 5). -/
def W60L (x y : Fin 5) : Fin 5 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨0, by decide⟩
    | 2 => ⟨4, by decide⟩
    | 3 => ⟨3, by decide⟩
    | _ => ⟨2, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨0, by decide⟩
    | 2 => ⟨2, by decide⟩
    | 3 => ⟨4, by decide⟩
    | _ => ⟨3, by decide⟩
  | 2 => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨0, by decide⟩
    | 2 => ⟨3, by decide⟩
    | 3 => ⟨2, by decide⟩
    | _ => ⟨4, by decide⟩
  | 3 => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨0, by decide⟩
    | 2 => ⟨3, by decide⟩
    | 3 => ⟨2, by decide⟩
    | _ => ⟨4, by decide⟩
  | _ => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨0, by decide⟩
    | 2 => ⟨3, by decide⟩
    | 3 => ⟨2, by decide⟩
    | _ => ⟨4, by decide⟩
def W60R (x y : Fin 5) : Fin 5 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨1, by decide⟩
    | 3 => ⟨1, by decide⟩
    | _ => ⟨1, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨0, by decide⟩
    | 2 => ⟨0, by decide⟩
    | 3 => ⟨0, by decide⟩
    | _ => ⟨0, by decide⟩
  | 2 => match y.val with
    | 0 => ⟨4, by decide⟩
    | 1 => ⟨2, by decide⟩
    | 2 => ⟨3, by decide⟩
    | 3 => ⟨3, by decide⟩
    | _ => ⟨3, by decide⟩
  | 3 => match y.val with
    | 0 => ⟨3, by decide⟩
    | 1 => ⟨4, by decide⟩
    | 2 => ⟨2, by decide⟩
    | 3 => ⟨2, by decide⟩
    | _ => ⟨2, by decide⟩
  | _ => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨3, by decide⟩
    | 2 => ⟨4, by decide⟩
    | 3 => ⟨4, by decide⟩
    | _ => ⟨4, by decide⟩
def W60 : FinSYBA 5 := mkFinSYBA W60L W60R (by decide)

/-- Witness W61 (sat_n4_L058_not_L075, order 4). -/
def W61L (x y : Fin 4) : Fin 4 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨2, by decide⟩
    | _ => ⟨3, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨2, by decide⟩
    | 2 => ⟨0, by decide⟩
    | _ => ⟨3, by decide⟩
  | 2 => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨0, by decide⟩
    | 2 => ⟨1, by decide⟩
    | _ => ⟨3, by decide⟩
  | _ => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨0, by decide⟩
    | 2 => ⟨1, by decide⟩
    | _ => ⟨3, by decide⟩
def W61R (x y : Fin 4) : Fin 4 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨0, by decide⟩
    | 2 => ⟨0, by decide⟩
    | _ => ⟨0, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨0, by decide⟩
    | 2 => ⟨0, by decide⟩
    | _ => ⟨1, by decide⟩
  | 2 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨0, by decide⟩
    | 2 => ⟨0, by decide⟩
    | _ => ⟨2, by decide⟩
  | _ => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨0, by decide⟩
    | 2 => ⟨0, by decide⟩
    | _ => ⟨3, by decide⟩
def W61 : FinSYBA 4 := mkFinSYBA W61L W61R (by decide)

/-- Witness W62 (sat_n4_L102_not_L052, order 4). -/
def W62L (x y : Fin 4) : Fin 4 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨3, by decide⟩
    | 1 => ⟨3, by decide⟩
    | 2 => ⟨3, by decide⟩
    | _ => ⟨3, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨2, by decide⟩
    | _ => ⟨3, by decide⟩
  | 2 => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨1, by decide⟩
    | _ => ⟨1, by decide⟩
  | _ => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨2, by decide⟩
    | _ => ⟨3, by decide⟩
def W62R (x y : Fin 4) : Fin 4 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨0, by decide⟩
    | 2 => ⟨0, by decide⟩
    | _ => ⟨0, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨1, by decide⟩
    | _ => ⟨1, by decide⟩
  | 2 => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨2, by decide⟩
    | 2 => ⟨2, by decide⟩
    | _ => ⟨2, by decide⟩
  | _ => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨1, by decide⟩
    | _ => ⟨3, by decide⟩
def W62 : FinSYBA 4 := mkFinSYBA W62L W62R (by decide)

/-- Witness W63 (sat_n4_L134_not_L078, order 4). -/
def W63L (x y : Fin 4) : Fin 4 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨3, by decide⟩
    | _ => ⟨2, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨3, by decide⟩
    | _ => ⟨2, by decide⟩
  | 2 => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨0, by decide⟩
    | 2 => ⟨3, by decide⟩
    | _ => ⟨2, by decide⟩
  | _ => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨0, by decide⟩
    | 2 => ⟨3, by decide⟩
    | _ => ⟨2, by decide⟩
def W63R (x y : Fin 4) : Fin 4 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨1, by decide⟩
    | _ => ⟨1, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨0, by decide⟩
    | _ => ⟨0, by decide⟩
  | 2 => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨2, by decide⟩
    | 2 => ⟨3, by decide⟩
    | _ => ⟨3, by decide⟩
  | _ => match y.val with
    | 0 => ⟨3, by decide⟩
    | 1 => ⟨3, by decide⟩
    | 2 => ⟨2, by decide⟩
    | _ => ⟨2, by decide⟩
def W63 : FinSYBA 4 := mkFinSYBA W63L W63R (by decide)

/-- Witness W64 (two_unitary_d9_ord4, order 9). -/
abbrev W64 : FinSYBA 9 := twoUnitaryD9Ord4Fin

/-- Witness W65 (aff_rack_n4_a1_c1, order 4). -/
def W65L (x y : Fin 4) : Fin 4 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨2, by decide⟩
    | 2 => ⟨3, by decide⟩
    | _ => ⟨0, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨2, by decide⟩
    | 2 => ⟨3, by decide⟩
    | _ => ⟨0, by decide⟩
  | 2 => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨2, by decide⟩
    | 2 => ⟨3, by decide⟩
    | _ => ⟨0, by decide⟩
  | _ => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨2, by decide⟩
    | 2 => ⟨3, by decide⟩
    | _ => ⟨0, by decide⟩
def W65R (x y : Fin 4) : Fin 4 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨0, by decide⟩
    | 2 => ⟨0, by decide⟩
    | _ => ⟨0, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨1, by decide⟩
    | _ => ⟨1, by decide⟩
  | 2 => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨2, by decide⟩
    | 2 => ⟨2, by decide⟩
    | _ => ⟨2, by decide⟩
  | _ => match y.val with
    | 0 => ⟨3, by decide⟩
    | 1 => ⟨3, by decide⟩
    | 2 => ⟨3, by decide⟩
    | _ => ⟨3, by decide⟩
def W65 : FinSYBA 4 := mkFinSYBA W65L W65R (by decide)

/-- Witness W66 (aff_rack_n4_a3_c0, order 4). -/
def W66L (x y : Fin 4) : Fin 4 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨3, by decide⟩
    | 2 => ⟨2, by decide⟩
    | _ => ⟨1, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨0, by decide⟩
    | _ => ⟨3, by decide⟩
  | 2 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨3, by decide⟩
    | 2 => ⟨2, by decide⟩
    | _ => ⟨1, by decide⟩
  | _ => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨0, by decide⟩
    | _ => ⟨3, by decide⟩
def W66R (x y : Fin 4) : Fin 4 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨0, by decide⟩
    | 2 => ⟨0, by decide⟩
    | _ => ⟨0, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨1, by decide⟩
    | _ => ⟨1, by decide⟩
  | 2 => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨2, by decide⟩
    | 2 => ⟨2, by decide⟩
    | _ => ⟨2, by decide⟩
  | _ => match y.val with
    | 0 => ⟨3, by decide⟩
    | 1 => ⟨3, by decide⟩
    | 2 => ⟨3, by decide⟩
    | _ => ⟨3, by decide⟩
def W66 : FinSYBA 4 := mkFinSYBA W66L W66R (by decide)

/-- Witness W67 (lyub_n4_c4_c4, order 4). -/
def W67L (x y : Fin 4) : Fin 4 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨2, by decide⟩
    | 2 => ⟨3, by decide⟩
    | _ => ⟨0, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨2, by decide⟩
    | 2 => ⟨3, by decide⟩
    | _ => ⟨0, by decide⟩
  | 2 => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨2, by decide⟩
    | 2 => ⟨3, by decide⟩
    | _ => ⟨0, by decide⟩
  | _ => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨2, by decide⟩
    | 2 => ⟨3, by decide⟩
    | _ => ⟨0, by decide⟩
def W67R (x y : Fin 4) : Fin 4 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨1, by decide⟩
    | _ => ⟨1, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨2, by decide⟩
    | 2 => ⟨2, by decide⟩
    | _ => ⟨2, by decide⟩
  | 2 => match y.val with
    | 0 => ⟨3, by decide⟩
    | 1 => ⟨3, by decide⟩
    | 2 => ⟨3, by decide⟩
    | _ => ⟨3, by decide⟩
  | _ => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨0, by decide⟩
    | 2 => ⟨0, by decide⟩
    | _ => ⟨0, by decide⟩
def W67 : FinSYBA 4 := mkFinSYBA W67L W67R (by decide)

/-- Witness W68 (prod_all_n2_10_10_x_all_n2_12_0, order 4). -/
def W68L (x y : Fin 4) : Fin 4 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨0, by decide⟩
    | 2 => ⟨2, by decide⟩
    | _ => ⟨2, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨3, by decide⟩
    | _ => ⟨3, by decide⟩
  | 2 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨0, by decide⟩
    | 2 => ⟨2, by decide⟩
    | _ => ⟨2, by decide⟩
  | _ => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨3, by decide⟩
    | _ => ⟨3, by decide⟩
def W68R (x y : Fin 4) : Fin 4 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨0, by decide⟩
    | 2 => ⟨2, by decide⟩
    | _ => ⟨2, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨0, by decide⟩
    | 2 => ⟨2, by decide⟩
    | _ => ⟨2, by decide⟩
  | 2 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨0, by decide⟩
    | 2 => ⟨2, by decide⟩
    | _ => ⟨2, by decide⟩
  | _ => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨0, by decide⟩
    | 2 => ⟨2, by decide⟩
    | _ => ⟨2, by decide⟩
def W68 : FinSYBA 4 := mkFinSYBA W68L W68R (by decide)

/-- Witness W69 (sat_d4_GI_StrongL1_not_CrossMedial, order 4). -/
def W69L (x y : Fin 4) : Fin 4 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨1, by decide⟩
    | _ => ⟨3, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨2, by decide⟩
    | _ => ⟨3, by decide⟩
  | 2 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨2, by decide⟩
    | _ => ⟨3, by decide⟩
  | _ => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨1, by decide⟩
    | _ => ⟨3, by decide⟩
def W69R (x y : Fin 4) : Fin 4 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨0, by decide⟩
    | 2 => ⟨0, by decide⟩
    | _ => ⟨0, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨3, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨1, by decide⟩
    | _ => ⟨1, by decide⟩
  | 2 => match y.val with
    | 0 => ⟨3, by decide⟩
    | 1 => ⟨2, by decide⟩
    | 2 => ⟨2, by decide⟩
    | _ => ⟨2, by decide⟩
  | _ => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨3, by decide⟩
    | 2 => ⟨3, by decide⟩
    | _ => ⟨3, by decide⟩
def W69 : FinSYBA 4 := mkFinSYBA W69L W69R (by decide)

/-- Witness W70 (sat_n4_L009_not_L075, order 4). -/
def W70L (x y : Fin 4) : Fin 4 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨0, by decide⟩
    | 2 => ⟨2, by decide⟩
    | _ => ⟨2, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨3, by decide⟩
    | 2 => ⟨2, by decide⟩
    | _ => ⟨1, by decide⟩
  | 2 => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨2, by decide⟩
    | 2 => ⟨0, by decide⟩
    | _ => ⟨0, by decide⟩
  | _ => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨0, by decide⟩
    | _ => ⟨3, by decide⟩
def W70R (x y : Fin 4) : Fin 4 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨0, by decide⟩
    | _ => ⟨1, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨3, by decide⟩
    | 2 => ⟨0, by decide⟩
    | _ => ⟨3, by decide⟩
  | 2 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨0, by decide⟩
    | _ => ⟨1, by decide⟩
  | _ => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨3, by decide⟩
    | 2 => ⟨0, by decide⟩
    | _ => ⟨3, by decide⟩
def W70 : FinSYBA 4 := mkFinSYBA W70L W70R (by decide)

/-- Witness W71 (sat_n4_L010_not_L076, order 4). -/
def W71L (x y : Fin 4) : Fin 4 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨0, by decide⟩
    | _ => ⟨0, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨0, by decide⟩
    | _ => ⟨0, by decide⟩
  | 2 => match y.val with
    | 0 => ⟨3, by decide⟩
    | 1 => ⟨3, by decide⟩
    | 2 => ⟨3, by decide⟩
    | _ => ⟨3, by decide⟩
  | _ => match y.val with
    | 0 => ⟨3, by decide⟩
    | 1 => ⟨3, by decide⟩
    | 2 => ⟨3, by decide⟩
    | _ => ⟨3, by decide⟩
def W71R (x y : Fin 4) : Fin 4 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨0, by decide⟩
    | 2 => ⟨2, by decide⟩
    | _ => ⟨3, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨3, by decide⟩
    | _ => ⟨2, by decide⟩
  | 2 => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨3, by decide⟩
    | 2 => ⟨3, by decide⟩
    | _ => ⟨2, by decide⟩
  | _ => match y.val with
    | 0 => ⟨3, by decide⟩
    | 1 => ⟨2, by decide⟩
    | 2 => ⟨2, by decide⟩
    | _ => ⟨3, by decide⟩
def W71 : FinSYBA 4 := mkFinSYBA W71L W71R (by decide)

/-- Witness W72 (sat_n4_L103_not_L053, order 4). -/
def W72L (x y : Fin 4) : Fin 4 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨2, by decide⟩
    | _ => ⟨3, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨2, by decide⟩
    | _ => ⟨3, by decide⟩
  | 2 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨2, by decide⟩
    | _ => ⟨3, by decide⟩
  | _ => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨2, by decide⟩
    | _ => ⟨3, by decide⟩
def W72R (x y : Fin 4) : Fin 4 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨3, by decide⟩
    | 2 => ⟨0, by decide⟩
    | _ => ⟨0, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨3, by decide⟩
    | 2 => ⟨0, by decide⟩
    | _ => ⟨1, by decide⟩
  | 2 => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨3, by decide⟩
    | 2 => ⟨0, by decide⟩
    | _ => ⟨2, by decide⟩
  | _ => match y.val with
    | 0 => ⟨3, by decide⟩
    | 1 => ⟨3, by decide⟩
    | 2 => ⟨0, by decide⟩
    | _ => ⟨3, by decide⟩
def W72 : FinSYBA 4 := mkFinSYBA W72L W72R (by decide)

/-- Witness W73 (sat_n4_L103_not_L088, order 4). -/
def W73L (x y : Fin 4) : Fin 4 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨3, by decide⟩
    | 1 => ⟨2, by decide⟩
    | 2 => ⟨1, by decide⟩
    | _ => ⟨0, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨2, by decide⟩
    | _ => ⟨3, by decide⟩
  | 2 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨2, by decide⟩
    | _ => ⟨3, by decide⟩
  | _ => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨2, by decide⟩
    | _ => ⟨3, by decide⟩
def W73R (x y : Fin 4) : Fin 4 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨0, by decide⟩
    | 2 => ⟨0, by decide⟩
    | _ => ⟨1, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨1, by decide⟩
    | _ => ⟨1, by decide⟩
  | 2 => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨2, by decide⟩
    | 2 => ⟨2, by decide⟩
    | _ => ⟨2, by decide⟩
  | _ => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨3, by decide⟩
    | 2 => ⟨3, by decide⟩
    | _ => ⟨1, by decide⟩
def W73 : FinSYBA 4 := mkFinSYBA W73L W73R (by decide)

/-- Witness W74 (probe_n5_CommLNonDegen_not_RightActionOrd3, order 5). -/
def W74L (x y : Fin 5) : Fin 5 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨3, by decide⟩
    | 2 => ⟨1, by decide⟩
    | 3 => ⟨0, by decide⟩
    | _ => ⟨4, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨3, by decide⟩
    | 1 => ⟨0, by decide⟩
    | 2 => ⟨2, by decide⟩
    | 3 => ⟨4, by decide⟩
    | _ => ⟨1, by decide⟩
  | 2 => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨2, by decide⟩
    | 2 => ⟨4, by decide⟩
    | 3 => ⟨3, by decide⟩
    | _ => ⟨0, by decide⟩
  | 3 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨4, by decide⟩
    | 2 => ⟨3, by decide⟩
    | 3 => ⟨1, by decide⟩
    | _ => ⟨2, by decide⟩
  | _ => match y.val with
    | 0 => ⟨4, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨0, by decide⟩
    | 3 => ⟨2, by decide⟩
    | _ => ⟨3, by decide⟩
def W74R (x y : Fin 5) : Fin 5 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨3, by decide⟩
    | 1 => ⟨3, by decide⟩
    | 2 => ⟨3, by decide⟩
    | 3 => ⟨3, by decide⟩
    | _ => ⟨3, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨4, by decide⟩
    | 1 => ⟨4, by decide⟩
    | 2 => ⟨4, by decide⟩
    | 3 => ⟨4, by decide⟩
    | _ => ⟨4, by decide⟩
  | 2 => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨1, by decide⟩
    | 3 => ⟨1, by decide⟩
    | _ => ⟨1, by decide⟩
  | 3 => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨2, by decide⟩
    | 2 => ⟨2, by decide⟩
    | 3 => ⟨2, by decide⟩
    | _ => ⟨2, by decide⟩
  | _ => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨0, by decide⟩
    | 2 => ⟨0, by decide⟩
    | 3 => ⟨0, by decide⟩
    | _ => ⟨0, by decide⟩
def W74 : FinSYBA 5 := mkFinSYBA W74L W74R (by decide)

/-- Witness W75 (prod_all_n2_0_10_x_aff_rack_n3_a2_c0, order 6). -/
def W75L (x y : Fin 6) : Fin 6 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨2, by decide⟩
    | 2 => ⟨1, by decide⟩
    | 3 => ⟨0, by decide⟩
    | 4 => ⟨2, by decide⟩
    | _ => ⟨1, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨0, by decide⟩
    | 3 => ⟨2, by decide⟩
    | 4 => ⟨1, by decide⟩
    | _ => ⟨0, by decide⟩
  | 2 => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨0, by decide⟩
    | 2 => ⟨2, by decide⟩
    | 3 => ⟨1, by decide⟩
    | 4 => ⟨0, by decide⟩
    | _ => ⟨2, by decide⟩
  | 3 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨2, by decide⟩
    | 2 => ⟨1, by decide⟩
    | 3 => ⟨0, by decide⟩
    | 4 => ⟨2, by decide⟩
    | _ => ⟨1, by decide⟩
  | 4 => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨0, by decide⟩
    | 3 => ⟨2, by decide⟩
    | 4 => ⟨1, by decide⟩
    | _ => ⟨0, by decide⟩
  | _ => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨0, by decide⟩
    | 2 => ⟨2, by decide⟩
    | 3 => ⟨1, by decide⟩
    | 4 => ⟨0, by decide⟩
    | _ => ⟨2, by decide⟩
def W75R (x y : Fin 6) : Fin 6 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨0, by decide⟩
    | 2 => ⟨0, by decide⟩
    | 3 => ⟨3, by decide⟩
    | 4 => ⟨3, by decide⟩
    | _ => ⟨3, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨1, by decide⟩
    | 3 => ⟨4, by decide⟩
    | 4 => ⟨4, by decide⟩
    | _ => ⟨4, by decide⟩
  | 2 => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨2, by decide⟩
    | 2 => ⟨2, by decide⟩
    | 3 => ⟨5, by decide⟩
    | 4 => ⟨5, by decide⟩
    | _ => ⟨5, by decide⟩
  | 3 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨0, by decide⟩
    | 2 => ⟨0, by decide⟩
    | 3 => ⟨3, by decide⟩
    | 4 => ⟨3, by decide⟩
    | _ => ⟨3, by decide⟩
  | 4 => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨1, by decide⟩
    | 3 => ⟨4, by decide⟩
    | 4 => ⟨4, by decide⟩
    | _ => ⟨4, by decide⟩
  | _ => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨2, by decide⟩
    | 2 => ⟨2, by decide⟩
    | 3 => ⟨5, by decide⟩
    | 4 => ⟨5, by decide⟩
    | _ => ⟨5, by decide⟩
def W75 : FinSYBA 6 := mkFinSYBA W75L W75R (by decide)

/-- Witness W76 (prod_all_n2_12_0_x_aff_rack_n3_a2_c0_mir, order 6). -/
def W76L (x y : Fin 6) : Fin 6 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨2, by decide⟩
    | 3 => ⟨0, by decide⟩
    | 4 => ⟨1, by decide⟩
    | _ => ⟨2, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨2, by decide⟩
    | 3 => ⟨0, by decide⟩
    | 4 => ⟨1, by decide⟩
    | _ => ⟨2, by decide⟩
  | 2 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨2, by decide⟩
    | 3 => ⟨0, by decide⟩
    | 4 => ⟨1, by decide⟩
    | _ => ⟨2, by decide⟩
  | 3 => match y.val with
    | 0 => ⟨3, by decide⟩
    | 1 => ⟨4, by decide⟩
    | 2 => ⟨5, by decide⟩
    | 3 => ⟨3, by decide⟩
    | 4 => ⟨4, by decide⟩
    | _ => ⟨5, by decide⟩
  | 4 => match y.val with
    | 0 => ⟨3, by decide⟩
    | 1 => ⟨4, by decide⟩
    | 2 => ⟨5, by decide⟩
    | 3 => ⟨3, by decide⟩
    | 4 => ⟨4, by decide⟩
    | _ => ⟨5, by decide⟩
  | _ => match y.val with
    | 0 => ⟨3, by decide⟩
    | 1 => ⟨4, by decide⟩
    | 2 => ⟨5, by decide⟩
    | 3 => ⟨3, by decide⟩
    | 4 => ⟨4, by decide⟩
    | _ => ⟨5, by decide⟩
def W76R (x y : Fin 6) : Fin 6 :=
  match x.val with
  | 0 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨2, by decide⟩
    | 2 => ⟨1, by decide⟩
    | 3 => ⟨0, by decide⟩
    | 4 => ⟨2, by decide⟩
    | _ => ⟨1, by decide⟩
  | 1 => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨0, by decide⟩
    | 3 => ⟨2, by decide⟩
    | 4 => ⟨1, by decide⟩
    | _ => ⟨0, by decide⟩
  | 2 => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨0, by decide⟩
    | 2 => ⟨2, by decide⟩
    | 3 => ⟨1, by decide⟩
    | 4 => ⟨0, by decide⟩
    | _ => ⟨2, by decide⟩
  | 3 => match y.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨2, by decide⟩
    | 2 => ⟨1, by decide⟩
    | 3 => ⟨0, by decide⟩
    | 4 => ⟨2, by decide⟩
    | _ => ⟨1, by decide⟩
  | 4 => match y.val with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨0, by decide⟩
    | 3 => ⟨2, by decide⟩
    | 4 => ⟨1, by decide⟩
    | _ => ⟨0, by decide⟩
  | _ => match y.val with
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨0, by decide⟩
    | 2 => ⟨2, by decide⟩
    | 3 => ⟨1, by decide⟩
    | 4 => ⟨0, by decide⟩
    | _ => ⟨2, by decide⟩
def W76 : FinSYBA 6 := mkFinSYBA W76L W76R (by decide)

end YBLattice
