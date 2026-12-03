/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue

Kernel-checked positive satisfaction lemmas `holds_Wkk_Liii : Liii Wkk` for the minimal witness bank.
-/
module

public import YBLattice.WitnessDefs

@[expose] public section

namespace YBLattice

theorem holds_W00_L001 : L001 W00 := fun x y => ⟨all2_eq_of_bool (fun a b => W00.actL a b) (fun a _ => a) (by decide) x y, all2_eq_of_bool (fun a b => W00.actR a b) (fun _ b => b) (by decide) x y⟩
theorem holds_W00_L003 : L003 W00 := all2_eq_of_bool (fun x y => W00.rPow 2 (x, y)) (fun x y => (x, y)) (by decide)
theorem holds_W00_L005 : L005 W00 := all2_eq_of_bool (fun x y => W00.rPow 4 (x, y)) (fun x y => (x, y)) (by decide)
theorem holds_W00_L006 : L006 W00 := all2_eq_of_bool (fun x y => W00.rPow 6 (x, y)) (fun x y => (x, y)) (by decide)
theorem holds_W00_L007 : L007 W00 := all2_eq_of_bool (fun x y => W00.rPow 2 (x, y)) (fun x y => W00.rMap (x, y)) (by decide)
theorem holds_W00_L008 : L008 W00 := all2_eq_of_bool (fun x y => W00.actL x y) (fun x y => W00.actR y x) (by decide)
theorem holds_W00_L013 : L013 W00 := all3_imp_of_bool (fun x _ z => W00.actL x z) (fun _ y z => W00.actL y z) (fun x _ _ => x) (fun _ y _ => y) (by decide)
theorem holds_W00_L014 : L014 W00 := all3_imp_of_bool (fun x y _ => W00.actR x y) (fun x _ z => W00.actR x z) (fun _ y _ => y) (fun _ _ z => z) (by decide)
theorem holds_W00_L020 : L020 W00 := injectiveR_of_bool W00 (by decide)
theorem holds_W00_L024 : L024 W00 := all1_eq_of_bool (fun x => W00.actL x x) (fun x => x) (by decide)
theorem holds_W00_L025 : L025 W00 := all1_eq_of_bool (fun x => W00.actR x x) (fun x => x) (by decide)
theorem holds_W00_L027 : L027 W00 := all1_eq_of_bool (fun x => W00.actL x x) (fun x => W00.actR x x) (by decide)
theorem holds_W00_L028 : L028 W00 := all1_eq_of_bool (fun x => W00.actL (W00.actL x x) (W00.actL x x)) (fun x => x) (by decide)
theorem holds_W00_L029 : L029 W00 := all1_eq_of_bool (fun x => W00.actR (W00.actR x x) (W00.actR x x)) (fun x => x) (by decide)
theorem holds_W00_L030 : L030 W00 := all1_eq_of_bool (fun x => W00.actL (W00.actL x x) (W00.actL x x)) (fun x => W00.actL x x) (by decide)
theorem holds_W00_L031 : L031 W00 := all1_eq_of_bool (fun x => W00.actR (W00.actR x x) (W00.actR x x)) (fun x => W00.actR x x) (by decide)
theorem holds_W00_L032 : L032 W00 := all2_imp_of_bool (fun x => W00.actL x x) (by decide)
theorem holds_W00_L033 : L033 W00 := all2_imp_of_bool (fun x => W00.actR x x) (by decide)
theorem holds_W00_L036 : L036 W00 := all3_eq_of_bool (fun x y z => W00.actL x (W00.actL y z)) (fun x y z => W00.actL (W00.actL x y) (W00.actL x z)) (by decide)
theorem holds_W00_L037 : L037 W00 := all3_eq_of_bool (fun x y z => W00.actL (W00.actL x y) z) (fun x y z => W00.actL (W00.actL x z) (W00.actL y z)) (by decide)
theorem holds_W00_L038 : L038 W00 := all3_eq_of_bool (fun x y z => W00.actR x (W00.actR y z)) (fun x y z => W00.actR (W00.actR x y) (W00.actR x z)) (by decide)
theorem holds_W00_L039 : L039 W00 := all3_eq_of_bool (fun x y z => W00.actR (W00.actR x y) z) (fun x y z => W00.actR (W00.actR x z) (W00.actR y z)) (by decide)
theorem holds_W00_L066 : L066 W00 := leftFaithful_of_bool W00 (by decide)
theorem holds_W00_L067 : L067 W00 := rightFaithful_of_bool W00 (by decide)
theorem holds_W00_L068 : L068 W00 := irretractable_of_bool W00 (by decide)
theorem holds_W00_L069 : L069 W00 := all3_eq_of_bool (fun x y z => W00.actL (W00.actL x y) z) (fun x y z => W00.actL x z) (by decide)
theorem holds_W00_L070 : L070 W00 := all3_eq_of_bool (fun x y z => W00.actR z (W00.actR x y)) (fun x y z => W00.actR z y) (by decide)
theorem holds_W00_L072 : L072 W00 := all3_eq_of_bool (fun x y z => W00.actL (W00.actL x y) z) (fun x y z => W00.actL x (W00.actL y z)) (by decide)
theorem holds_W00_L073 : L073 W00 := all3_eq_of_bool (fun x y z => W00.actR (W00.actR x y) z) (fun x y z => W00.actR x (W00.actR y z)) (by decide)
theorem holds_W00_L075 : L075 W00 := all4_eq_of_bool (fun w x y z => W00.actL (W00.actL w x) (W00.actL y z)) (fun w x y z => W00.actL (W00.actL w y) (W00.actL x z)) (by decide)
theorem holds_W00_L076 : L076 W00 := all4_eq_of_bool (fun w x y z => W00.actR (W00.actR w x) (W00.actR y z)) (fun w x y z => W00.actR (W00.actR w y) (W00.actR x z)) (by decide)
theorem holds_W00_L078 : L078 W00 := all4_eq_of_bool (fun w x y z => W00.actR (W00.actL w x) (W00.actL y z)) (fun w x y z => W00.actL (W00.actR w y) (W00.actR x z)) (by decide)
theorem holds_W00_L079 : L079 W00 := all2_eq_of_bool (fun x y => W00.actL x (W00.actL x y)) (fun x y => W00.actL (W00.actL x x) y) (by decide)
theorem holds_W00_L080 : L080 W00 := all2_eq_of_bool (fun x y => W00.actL (W00.actL x y) y) (fun x y => W00.actL x (W00.actL y y)) (by decide)
theorem holds_W00_L081 : L081 W00 := all2_eq_of_bool (fun x y => W00.actL x (W00.actL y x)) (fun x y => W00.actL (W00.actL x y) x) (by decide)
theorem holds_W00_L082 : L082 W00 := all2_eq_of_bool (fun x y => W00.actR x (W00.actR y x)) (fun x y => W00.actR (W00.actR x y) x) (by decide)
theorem holds_W00_L084 : L084 W00 := all2_eq_of_bool (fun x y => W00.actL x (W00.actR x y)) (fun x y => x) (by decide)
theorem holds_W00_L085 : L085 W00 := all2_eq_of_bool (fun x y => W00.actR (W00.actL x y) y) (fun x y => y) (by decide)
theorem holds_W00_L088 : L088 W00 := all3_eq_of_bool (fun x y z => W00.actL x (W00.actR y z)) (fun x y z => W00.actR (W00.actL x y) (W00.actL x z)) (by decide)
theorem holds_W00_L089 : L089 W00 := all3_eq_of_bool (fun x y z => W00.actR (W00.actL x y) z) (fun x y z => W00.actL (W00.actR x z) (W00.actR y z)) (by decide)
theorem holds_W00_L092 : L092 W00 := all3_eq_of_bool (fun x y z => W00.actR (W00.actL x y) z) (fun x y z => W00.actL (W00.actR x z) y) (by decide)
theorem holds_W00_L093 : L093 W00 := all2_eq_of_bool (fun x y => W00.actL (W00.actR x y) (W00.actL x y)) (fun x y => y) (by decide)
theorem holds_W00_L094 : L094 W00 := all2_eq_of_bool (fun x y => W00.actR (W00.actR x y) (W00.actL x y)) (fun x y => x) (by decide)
theorem holds_W00_L098 : L098 W00 := all2_eq_of_bool (fun x y => W00.actL x y) (fun x y => x) (by decide)
theorem holds_W00_L099 : L099 W00 := all2_eq_of_bool (fun x y => W00.actR x y) (fun x y => y) (by decide)
theorem holds_W00_L100 : L100 W00 := all2_eq_of_bool (fun x y => W00.actL x (W00.actL x y)) (fun x y => W00.actL x y) (by decide)
theorem holds_W00_L101 : L101 W00 := all2_eq_of_bool (fun x y => W00.actR (W00.actR x y) y) (fun x y => W00.actR x y) (by decide)
theorem holds_W00_L106 : L106 W00 := all2_eq_of_bool (fun x y => W00.actL (W00.actL x y) (W00.actL x y)) (fun x y => W00.actL x (W00.actL y y)) (by decide)
theorem holds_W00_L107 : L107 W00 := all2_eq_of_bool (fun x y => W00.actR (W00.actR x y) (W00.actR x y)) (fun x y => W00.actR (W00.actR x x) y) (by decide)
theorem holds_W00_L108 : L108 W00 := (maxEntangleRect_iff_rightCancelL_leftCancelR W00).mpr ⟨all3_imp_of_bool (fun x _ z => W00.actL x z) (fun _ y z => W00.actL y z) (fun x _ _ => x) (fun _ y _ => y) (by decide), all3_imp_of_bool (fun x y _ => W00.actR x y) (fun x _ z => W00.actR x z) (fun _ y _ => y) (fun _ _ z => z) (by decide)⟩
theorem holds_W00_L109 : L109 W00 := weakRectRigid_of_bool W00 (by decide)
theorem holds_W00_L110 : L110 W00 := all2_eq_of_bool (fun x y => (W00.rPow 2 (x, y)).1) (fun x y => x) (by decide)
theorem holds_W00_L111 : L111 W00 := all2_eq_of_bool (fun x y => (W00.rPow 2 (x, y)).2) (fun x y => y) (by decide)
theorem holds_W00_L112 : L112 W00 := all2_eq_of_bool (fun x y => (W00.rPow 3 (x, y)).1) (fun x y => x) (by decide)
theorem holds_W00_L113 : L113 W00 := all2_eq_of_bool (fun x y => (W00.rPow 3 (x, y)).2) (fun x y => y) (by decide)
theorem holds_W00_L137 : L137 W00 := all2_eq_of_bool (fun x y => W00.actL (W00.actL x y) y) (fun x y => W00.actL x y) (by decide)
theorem holds_W00_L138 : L138 W00 := all2_eq_of_bool (fun x y => W00.actR x (W00.actR x y)) (fun x y => W00.actR x y) (by decide)
theorem holds_W00_L139 : L139 W00 := all2_eq_of_bool (fun x y => W00.actL (W00.actL x y) (W00.actR y x)) (fun x y => x) (by decide)
theorem holds_W00_L143 : L143 W00 := trivial
theorem holds_W00_L004 : L004 W00 := fun x y => Prod.ext (holds_W00_L112 x y) (holds_W00_L113 x y)
theorem holds_W00_L026 : L026 W00 := ⟨holds_W00_L024, holds_W00_L025⟩
theorem holds_W00_L074 : L074 W00 := ⟨holds_W00_L072, holds_W00_L073⟩
theorem holds_W00_L077 : L077 W00 := ⟨holds_W00_L075, holds_W00_L076⟩
theorem holds_W00_L090 : L090 W00 := ⟨holds_W00_L088, holds_W00_L089⟩
theorem holds_W00_L095 : L095 W00 := ⟨holds_W00_L093, holds_W00_L094⟩
theorem holds_W00_L123 : L123 W00 := ⟨holds_W00_L008, holds_W00_L003⟩
theorem holds_W00_L133 : L133 W00 := ⟨holds_W00_L036, holds_W00_L024⟩
theorem holds_W00_L135 : L135 W00 := ⟨holds_W00_L036, holds_W00_L039⟩
theorem holds_W00_L136 : L136 W00 := ⟨holds_W00_L036, holds_W00_L037, holds_W00_L038, holds_W00_L039⟩
theorem holds_W01_L005 : L005 W01 := all2_eq_of_bool (fun x y => W01.rPow 4 (x, y)) (fun x y => (x, y)) (by decide)
theorem holds_W01_L012 : L012 W01 := all3_imp_of_bool (fun x y _ => W01.actL x y) (fun x _ z => W01.actL x z) (fun _ y _ => y) (fun _ _ z => z) (by decide)
theorem holds_W01_L015 : L015 W01 := all3_imp_of_bool (fun x _ z => W01.actR x z) (fun _ y z => W01.actR y z) (fun x _ _ => x) (fun _ y _ => y) (by decide)
theorem holds_W01_L020 : L020 W01 := injectiveR_of_bool W01 (by decide)
theorem holds_W01_L025 : L025 W01 := all1_eq_of_bool (fun x => W01.actR x x) (fun x => x) (by decide)
theorem holds_W01_L028 : L028 W01 := all1_eq_of_bool (fun x => W01.actL (W01.actL x x) (W01.actL x x)) (fun x => x) (by decide)
theorem holds_W01_L029 : L029 W01 := all1_eq_of_bool (fun x => W01.actR (W01.actR x x) (W01.actR x x)) (fun x => x) (by decide)
theorem holds_W01_L031 : L031 W01 := all1_eq_of_bool (fun x => W01.actR (W01.actR x x) (W01.actR x x)) (fun x => W01.actR x x) (by decide)
theorem holds_W01_L032 : L032 W01 := all2_imp_of_bool (fun x => W01.actL x x) (by decide)
theorem holds_W01_L033 : L033 W01 := all2_imp_of_bool (fun x => W01.actR x x) (by decide)
theorem holds_W01_L036 : L036 W01 := all3_eq_of_bool (fun x y z => W01.actL x (W01.actL y z)) (fun x y z => W01.actL (W01.actL x y) (W01.actL x z)) (by decide)
theorem holds_W01_L038 : L038 W01 := all3_eq_of_bool (fun x y z => W01.actR x (W01.actR y z)) (fun x y z => W01.actR (W01.actR x y) (W01.actR x z)) (by decide)
theorem holds_W01_L039 : L039 W01 := all3_eq_of_bool (fun x y z => W01.actR (W01.actR x y) z) (fun x y z => W01.actR (W01.actR x z) (W01.actR y z)) (by decide)
theorem holds_W01_L040 : L040 W01 := all2_eq_of_bool (fun x y => W01.actR x y) (fun x y => x) (by decide)
theorem holds_W01_L048 : L048 W01 := all3_eq_of_bool (fun x y z => W01.actL x z) (fun x y z => W01.actL y z) (by decide)
theorem holds_W01_L049 : L049 W01 := all3_eq_of_bool (fun x y z => W01.actR x y) (fun x y z => W01.actR x z) (by decide)
theorem holds_W01_L052 : L052 W01 := all3_eq_of_bool (fun x y z => W01.actL x (W01.actL y z)) (fun x y z => W01.actL y (W01.actL x z)) (by decide)
theorem holds_W01_L053 : L053 W01 := all3_eq_of_bool (fun x y z => W01.actR (W01.actR z y) x) (fun x y z => W01.actR (W01.actR z x) y) (by decide)
theorem holds_W01_L055 : L055 W01 := all2_eq_of_bool (fun x y => W01.actL x (W01.actL x y)) (fun x y => y) (by decide)
theorem holds_W01_L056 : L056 W01 := all2_eq_of_bool (fun x y => W01.actR (W01.actR x y) y) (fun x y => x) (by decide)
theorem holds_W01_L059 : L059 W01 := all2_eq_of_bool (fun x y => W01.actR (W01.actR (W01.actR x y) y) y) (fun x y => x) (by decide)
theorem holds_W01_L060 : L060 W01 := all3_eq_of_bool (fun x y z => W01.actL (W01.actL x y) z) (fun x y z => W01.actL y z) (by decide)
theorem holds_W01_L061 : L061 W01 := all3_eq_of_bool (fun x y z => W01.actR z (W01.actR x y)) (fun x y z => W01.actR z x) (by decide)
theorem holds_W01_L063 : L063 W01 := all3_eq_of_bool (fun x y z => W01.actL (W01.actL x y) (W01.actL x z)) (fun x y z => W01.actL (W01.actL y x) (W01.actL y z)) (by decide)
theorem holds_W01_L064 : L064 W01 := all3_eq_of_bool (fun x y z => W01.actR (W01.actR z x) (W01.actR y x)) (fun x y z => W01.actR (W01.actR z y) (W01.actR x y)) (by decide)
theorem holds_W01_L069 : L069 W01 := all3_eq_of_bool (fun x y z => W01.actL (W01.actL x y) z) (fun x y z => W01.actL x z) (by decide)
theorem holds_W01_L070 : L070 W01 := all3_eq_of_bool (fun x y z => W01.actR z (W01.actR x y)) (fun x y z => W01.actR z y) (by decide)
theorem holds_W01_L071 : L071 W01 := all3_eq_of_bool (fun x y z => W01.actL (W01.actR x y) z) (fun x y z => W01.actL x z) (by decide)
theorem holds_W01_L073 : L073 W01 := all3_eq_of_bool (fun x y z => W01.actR (W01.actR x y) z) (fun x y z => W01.actR x (W01.actR y z)) (by decide)
theorem holds_W01_L075 : L075 W01 := all4_eq_of_bool (fun w x y z => W01.actL (W01.actL w x) (W01.actL y z)) (fun w x y z => W01.actL (W01.actL w y) (W01.actL x z)) (by decide)
theorem holds_W01_L076 : L076 W01 := all4_eq_of_bool (fun w x y z => W01.actR (W01.actR w x) (W01.actR y z)) (fun w x y z => W01.actR (W01.actR w y) (W01.actR x z)) (by decide)
theorem holds_W01_L078 : L078 W01 := all4_eq_of_bool (fun w x y z => W01.actR (W01.actL w x) (W01.actL y z)) (fun w x y z => W01.actL (W01.actR w y) (W01.actR x z)) (by decide)
theorem holds_W01_L082 : L082 W01 := all2_eq_of_bool (fun x y => W01.actR x (W01.actR y x)) (fun x y => W01.actR (W01.actR x y) x) (by decide)
theorem holds_W01_L088 : L088 W01 := all3_eq_of_bool (fun x y z => W01.actL x (W01.actR y z)) (fun x y z => W01.actR (W01.actL x y) (W01.actL x z)) (by decide)
theorem holds_W01_L089 : L089 W01 := all3_eq_of_bool (fun x y z => W01.actR (W01.actL x y) z) (fun x y z => W01.actL (W01.actR x z) (W01.actR y z)) (by decide)
theorem holds_W01_L091 : L091 W01 := all3_eq_of_bool (fun x y z => W01.actR (W01.actL x y) z) (fun x y z => W01.actL x (W01.actR y z)) (by decide)
theorem holds_W01_L092 : L092 W01 := all3_eq_of_bool (fun x y z => W01.actR (W01.actL x y) z) (fun x y z => W01.actL (W01.actR x z) y) (by decide)
theorem holds_W01_L093 : L093 W01 := all2_eq_of_bool (fun x y => W01.actL (W01.actR x y) (W01.actL x y)) (fun x y => y) (by decide)
theorem holds_W01_L094 : L094 W01 := all2_eq_of_bool (fun x y => W01.actR (W01.actR x y) (W01.actL x y)) (fun x y => x) (by decide)
theorem holds_W01_L101 : L101 W01 := all2_eq_of_bool (fun x y => W01.actR (W01.actR x y) y) (fun x y => W01.actR x y) (by decide)
theorem holds_W01_L103 : L103 W01 := all2_eq_of_bool (fun x y => W01.actR x (W01.actR y y)) (fun x y => x) (by decide)
theorem holds_W01_L105 : L105 W01 := all2_eq_of_bool (fun x y => W01.actR (W01.actR x x) y) (fun x y => W01.actR x x) (by decide)
theorem holds_W01_L106 : L106 W01 := all2_eq_of_bool (fun x y => W01.actL (W01.actL x y) (W01.actL x y)) (fun x y => W01.actL x (W01.actL y y)) (by decide)
theorem holds_W01_L107 : L107 W01 := all2_eq_of_bool (fun x y => W01.actR (W01.actR x y) (W01.actR x y)) (fun x y => W01.actR (W01.actR x x) y) (by decide)
theorem holds_W01_L132 : L132 W01 := ⟨all2_eq_of_bool (fun x y => W01.actR x y) (fun x _ => x) (by decide), all2_eq_of_bool (fun x y => W01.actL x (W01.actL x (W01.actL x (W01.actL x y)))) (fun _ y => y) (by decide)⟩
theorem holds_W01_L137 : L137 W01 := all2_eq_of_bool (fun x y => W01.actL (W01.actL x y) y) (fun x y => W01.actL x y) (by decide)
theorem holds_W01_L138 : L138 W01 := all2_eq_of_bool (fun x y => W01.actR x (W01.actR x y)) (fun x y => W01.actR x y) (by decide)
theorem holds_W01_L143 : L143 W01 := trivial
theorem holds_W01_L016 : L016 W01 := ⟨holds_W01_L012, holds_W01_L015⟩
theorem holds_W01_L021 : L021 W01 := ⟨holds_W01_L020, holds_W01_L012, holds_W01_L015⟩
theorem holds_W01_L042 : L042 W01 := ⟨holds_W01_L040, holds_W01_L012⟩
theorem holds_W01_L050 : L050 W01 := ⟨holds_W01_L048, holds_W01_L049⟩
theorem holds_W01_L054 : L054 W01 := ⟨holds_W01_L052, holds_W01_L053⟩
theorem holds_W01_L057 : L057 W01 := ⟨holds_W01_L055, holds_W01_L056⟩
theorem holds_W01_L062 : L062 W01 := ⟨holds_W01_L060, holds_W01_L061⟩
theorem holds_W01_L065 : L065 W01 := ⟨holds_W01_L063, holds_W01_L064⟩
theorem holds_W01_L077 : L077 W01 := ⟨holds_W01_L075, holds_W01_L076⟩
theorem holds_W01_L090 : L090 W01 := ⟨holds_W01_L088, holds_W01_L089⟩
theorem holds_W01_L095 : L095 W01 := ⟨holds_W01_L093, holds_W01_L094⟩
theorem holds_W01_L117 : L117 W01 := ⟨holds_W01_L020, holds_W01_L012, holds_W01_L015, holds_W01_L005⟩
theorem holds_W01_L128 : L128 W01 := ⟨holds_W01_L075, holds_W01_L076, holds_W01_L012, holds_W01_L015⟩
theorem holds_W01_L131 : L131 W01 := ⟨holds_W01_L040, holds_W01_L055⟩
theorem holds_W01_L134 : L134 W01 := ⟨holds_W01_L036, holds_W01_L012⟩
theorem holds_W01_L135 : L135 W01 := ⟨holds_W01_L036, holds_W01_L039⟩
theorem holds_W02_L007 : L007 W02 := all2_eq_of_bool (fun x y => W02.rPow 2 (x, y)) (fun x y => W02.rMap (x, y)) (by decide)
theorem holds_W02_L009 : L009 W02 := all2_eq_of_bool (fun x y => W02.actL x y) (fun x y => W02.actL y x) (by decide)
theorem holds_W02_L010 : L010 W02 := all2_eq_of_bool (fun x y => W02.actR x y) (fun x y => W02.actR y x) (by decide)
theorem holds_W02_L014 : L014 W02 := all3_imp_of_bool (fun x y _ => W02.actR x y) (fun x _ z => W02.actR x z) (fun _ y _ => y) (fun _ _ z => z) (by decide)
theorem holds_W02_L015 : L015 W02 := all3_imp_of_bool (fun x _ z => W02.actR x z) (fun _ y z => W02.actR y z) (fun x _ _ => x) (fun _ y _ => y) (by decide)
theorem holds_W02_L027 : L027 W02 := all1_eq_of_bool (fun x => W02.actL x x) (fun x => W02.actR x x) (by decide)
theorem holds_W02_L030 : L030 W02 := all1_eq_of_bool (fun x => W02.actL (W02.actL x x) (W02.actL x x)) (fun x => W02.actL x x) (by decide)
theorem holds_W02_L031 : L031 W02 := all1_eq_of_bool (fun x => W02.actR (W02.actR x x) (W02.actR x x)) (fun x => W02.actR x x) (by decide)
theorem holds_W02_L034 : L034 W02 := all2_eq_of_bool (fun x y => W02.actL x x) (fun x y => W02.actL y y) (by decide)
theorem holds_W02_L035 : L035 W02 := all2_eq_of_bool (fun x y => W02.actR x x) (fun x y => W02.actR y y) (by decide)
theorem holds_W02_L036 : L036 W02 := all3_eq_of_bool (fun x y z => W02.actL x (W02.actL y z)) (fun x y z => W02.actL (W02.actL x y) (W02.actL x z)) (by decide)
theorem holds_W02_L037 : L037 W02 := all3_eq_of_bool (fun x y z => W02.actL (W02.actL x y) z) (fun x y z => W02.actL (W02.actL x z) (W02.actL y z)) (by decide)
theorem holds_W02_L048 : L048 W02 := all3_eq_of_bool (fun x y z => W02.actL x z) (fun x y z => W02.actL y z) (by decide)
theorem holds_W02_L052 : L052 W02 := all3_eq_of_bool (fun x y z => W02.actL x (W02.actL y z)) (fun x y z => W02.actL y (W02.actL x z)) (by decide)
theorem holds_W02_L053 : L053 W02 := all3_eq_of_bool (fun x y z => W02.actR (W02.actR z y) x) (fun x y z => W02.actR (W02.actR z x) y) (by decide)
theorem holds_W02_L056 : L056 W02 := all2_eq_of_bool (fun x y => W02.actR (W02.actR x y) y) (fun x y => x) (by decide)
theorem holds_W02_L060 : L060 W02 := all3_eq_of_bool (fun x y z => W02.actL (W02.actL x y) z) (fun x y z => W02.actL y z) (by decide)
theorem holds_W02_L063 : L063 W02 := all3_eq_of_bool (fun x y z => W02.actL (W02.actL x y) (W02.actL x z)) (fun x y z => W02.actL (W02.actL y x) (W02.actL y z)) (by decide)
theorem holds_W02_L067 : L067 W02 := rightFaithful_of_bool W02 (by decide)
theorem holds_W02_L068 : L068 W02 := irretractable_of_bool W02 (by decide)
theorem holds_W02_L069 : L069 W02 := all3_eq_of_bool (fun x y z => W02.actL (W02.actL x y) z) (fun x y z => W02.actL x z) (by decide)
theorem holds_W02_L071 : L071 W02 := all3_eq_of_bool (fun x y z => W02.actL (W02.actR x y) z) (fun x y z => W02.actL x z) (by decide)
theorem holds_W02_L072 : L072 W02 := all3_eq_of_bool (fun x y z => W02.actL (W02.actL x y) z) (fun x y z => W02.actL x (W02.actL y z)) (by decide)
theorem holds_W02_L073 : L073 W02 := all3_eq_of_bool (fun x y z => W02.actR (W02.actR x y) z) (fun x y z => W02.actR x (W02.actR y z)) (by decide)
theorem holds_W02_L075 : L075 W02 := all4_eq_of_bool (fun w x y z => W02.actL (W02.actL w x) (W02.actL y z)) (fun w x y z => W02.actL (W02.actL w y) (W02.actL x z)) (by decide)
theorem holds_W02_L076 : L076 W02 := all4_eq_of_bool (fun w x y z => W02.actR (W02.actR w x) (W02.actR y z)) (fun w x y z => W02.actR (W02.actR w y) (W02.actR x z)) (by decide)
theorem holds_W02_L078 : L078 W02 := all4_eq_of_bool (fun w x y z => W02.actR (W02.actL w x) (W02.actL y z)) (fun w x y z => W02.actL (W02.actR w y) (W02.actR x z)) (by decide)
theorem holds_W02_L079 : L079 W02 := all2_eq_of_bool (fun x y => W02.actL x (W02.actL x y)) (fun x y => W02.actL (W02.actL x x) y) (by decide)
theorem holds_W02_L080 : L080 W02 := all2_eq_of_bool (fun x y => W02.actL (W02.actL x y) y) (fun x y => W02.actL x (W02.actL y y)) (by decide)
theorem holds_W02_L081 : L081 W02 := all2_eq_of_bool (fun x y => W02.actL x (W02.actL y x)) (fun x y => W02.actL (W02.actL x y) x) (by decide)
theorem holds_W02_L082 : L082 W02 := all2_eq_of_bool (fun x y => W02.actR x (W02.actR y x)) (fun x y => W02.actR (W02.actR x y) x) (by decide)
theorem holds_W02_L085 : L085 W02 := all2_eq_of_bool (fun x y => W02.actR (W02.actL x y) y) (fun x y => y) (by decide)
theorem holds_W02_L088 : L088 W02 := all3_eq_of_bool (fun x y z => W02.actL x (W02.actR y z)) (fun x y z => W02.actR (W02.actL x y) (W02.actL x z)) (by decide)
theorem holds_W02_L096 : L096 W02 := all4_eq_of_bool (fun x y z w => W02.actL x y) (fun x y z w => W02.actL z w) (by decide)
theorem holds_W02_L100 : L100 W02 := all2_eq_of_bool (fun x y => W02.actL x (W02.actL x y)) (fun x y => W02.actL x y) (by decide)
theorem holds_W02_L103 : L103 W02 := all2_eq_of_bool (fun x y => W02.actR x (W02.actR y y)) (fun x y => x) (by decide)
theorem holds_W02_L104 : L104 W02 := all2_eq_of_bool (fun x y => W02.actL x (W02.actL y y)) (fun x y => W02.actL y y) (by decide)
theorem holds_W02_L106 : L106 W02 := all2_eq_of_bool (fun x y => W02.actL (W02.actL x y) (W02.actL x y)) (fun x y => W02.actL x (W02.actL y y)) (by decide)
theorem holds_W02_L109 : L109 W02 := weakRectRigid_of_bool W02 (by decide)
theorem holds_W02_L137 : L137 W02 := all2_eq_of_bool (fun x y => W02.actL (W02.actL x y) y) (fun x y => W02.actL x y) (by decide)
theorem holds_W02_L141 : L141 W02 := all2_eq_of_bool (fun x y => W02.actR (W02.actR x y) x) (fun x y => y) (by decide)
theorem holds_W02_L143 : L143 W02 := trivial
theorem holds_W02_L011 : L011 W02 := ⟨holds_W02_L009, holds_W02_L010⟩
theorem holds_W02_L018 : L018 W02 := ⟨holds_W02_L014, holds_W02_L015⟩
theorem holds_W02_L054 : L054 W02 := ⟨holds_W02_L052, holds_W02_L053⟩
theorem holds_W02_L074 : L074 W02 := ⟨holds_W02_L072, holds_W02_L073⟩
theorem holds_W02_L077 : L077 W02 := ⟨holds_W02_L075, holds_W02_L076⟩
theorem holds_W03_L007 : L007 W03 := all2_eq_of_bool (fun x y => W03.rPow 2 (x, y)) (fun x y => W03.rMap (x, y)) (by decide)
theorem holds_W03_L009 : L009 W03 := all2_eq_of_bool (fun x y => W03.actL x y) (fun x y => W03.actL y x) (by decide)
theorem holds_W03_L010 : L010 W03 := all2_eq_of_bool (fun x y => W03.actR x y) (fun x y => W03.actR y x) (by decide)
theorem holds_W03_L012 : L012 W03 := all3_imp_of_bool (fun x y _ => W03.actL x y) (fun x _ z => W03.actL x z) (fun _ y _ => y) (fun _ _ z => z) (by decide)
theorem holds_W03_L013 : L013 W03 := all3_imp_of_bool (fun x _ z => W03.actL x z) (fun _ y z => W03.actL y z) (fun x _ _ => x) (fun _ y _ => y) (by decide)
theorem holds_W03_L027 : L027 W03 := all1_eq_of_bool (fun x => W03.actL x x) (fun x => W03.actR x x) (by decide)
theorem holds_W03_L030 : L030 W03 := all1_eq_of_bool (fun x => W03.actL (W03.actL x x) (W03.actL x x)) (fun x => W03.actL x x) (by decide)
theorem holds_W03_L031 : L031 W03 := all1_eq_of_bool (fun x => W03.actR (W03.actR x x) (W03.actR x x)) (fun x => W03.actR x x) (by decide)
theorem holds_W03_L034 : L034 W03 := all2_eq_of_bool (fun x y => W03.actL x x) (fun x y => W03.actL y y) (by decide)
theorem holds_W03_L035 : L035 W03 := all2_eq_of_bool (fun x y => W03.actR x x) (fun x y => W03.actR y y) (by decide)
theorem holds_W03_L038 : L038 W03 := all3_eq_of_bool (fun x y z => W03.actR x (W03.actR y z)) (fun x y z => W03.actR (W03.actR x y) (W03.actR x z)) (by decide)
theorem holds_W03_L039 : L039 W03 := all3_eq_of_bool (fun x y z => W03.actR (W03.actR x y) z) (fun x y z => W03.actR (W03.actR x z) (W03.actR y z)) (by decide)
theorem holds_W03_L049 : L049 W03 := all3_eq_of_bool (fun x y z => W03.actR x y) (fun x y z => W03.actR x z) (by decide)
theorem holds_W03_L052 : L052 W03 := all3_eq_of_bool (fun x y z => W03.actL x (W03.actL y z)) (fun x y z => W03.actL y (W03.actL x z)) (by decide)
theorem holds_W03_L053 : L053 W03 := all3_eq_of_bool (fun x y z => W03.actR (W03.actR z y) x) (fun x y z => W03.actR (W03.actR z x) y) (by decide)
theorem holds_W03_L055 : L055 W03 := all2_eq_of_bool (fun x y => W03.actL x (W03.actL x y)) (fun x y => y) (by decide)
theorem holds_W03_L061 : L061 W03 := all3_eq_of_bool (fun x y z => W03.actR z (W03.actR x y)) (fun x y z => W03.actR z x) (by decide)
theorem holds_W03_L064 : L064 W03 := all3_eq_of_bool (fun x y z => W03.actR (W03.actR z x) (W03.actR y x)) (fun x y z => W03.actR (W03.actR z y) (W03.actR x y)) (by decide)
theorem holds_W03_L066 : L066 W03 := leftFaithful_of_bool W03 (by decide)
theorem holds_W03_L068 : L068 W03 := irretractable_of_bool W03 (by decide)
theorem holds_W03_L070 : L070 W03 := all3_eq_of_bool (fun x y z => W03.actR z (W03.actR x y)) (fun x y z => W03.actR z y) (by decide)
theorem holds_W03_L072 : L072 W03 := all3_eq_of_bool (fun x y z => W03.actL (W03.actL x y) z) (fun x y z => W03.actL x (W03.actL y z)) (by decide)
theorem holds_W03_L073 : L073 W03 := all3_eq_of_bool (fun x y z => W03.actR (W03.actR x y) z) (fun x y z => W03.actR x (W03.actR y z)) (by decide)
theorem holds_W03_L075 : L075 W03 := all4_eq_of_bool (fun w x y z => W03.actL (W03.actL w x) (W03.actL y z)) (fun w x y z => W03.actL (W03.actL w y) (W03.actL x z)) (by decide)
theorem holds_W03_L076 : L076 W03 := all4_eq_of_bool (fun w x y z => W03.actR (W03.actR w x) (W03.actR y z)) (fun w x y z => W03.actR (W03.actR w y) (W03.actR x z)) (by decide)
theorem holds_W03_L078 : L078 W03 := all4_eq_of_bool (fun w x y z => W03.actR (W03.actL w x) (W03.actL y z)) (fun w x y z => W03.actL (W03.actR w y) (W03.actR x z)) (by decide)
theorem holds_W03_L079 : L079 W03 := all2_eq_of_bool (fun x y => W03.actL x (W03.actL x y)) (fun x y => W03.actL (W03.actL x x) y) (by decide)
theorem holds_W03_L080 : L080 W03 := all2_eq_of_bool (fun x y => W03.actL (W03.actL x y) y) (fun x y => W03.actL x (W03.actL y y)) (by decide)
theorem holds_W03_L081 : L081 W03 := all2_eq_of_bool (fun x y => W03.actL x (W03.actL y x)) (fun x y => W03.actL (W03.actL x y) x) (by decide)
theorem holds_W03_L082 : L082 W03 := all2_eq_of_bool (fun x y => W03.actR x (W03.actR y x)) (fun x y => W03.actR (W03.actR x y) x) (by decide)
theorem holds_W03_L084 : L084 W03 := all2_eq_of_bool (fun x y => W03.actL x (W03.actR x y)) (fun x y => x) (by decide)
theorem holds_W03_L089 : L089 W03 := all3_eq_of_bool (fun x y z => W03.actR (W03.actL x y) z) (fun x y z => W03.actL (W03.actR x z) (W03.actR y z)) (by decide)
theorem holds_W03_L097 : L097 W03 := all4_eq_of_bool (fun x y z w => W03.actR x y) (fun x y z w => W03.actR z w) (by decide)
theorem holds_W03_L101 : L101 W03 := all2_eq_of_bool (fun x y => W03.actR (W03.actR x y) y) (fun x y => W03.actR x y) (by decide)
theorem holds_W03_L102 : L102 W03 := all2_eq_of_bool (fun x y => W03.actL (W03.actL x x) y) (fun x y => y) (by decide)
theorem holds_W03_L105 : L105 W03 := all2_eq_of_bool (fun x y => W03.actR (W03.actR x x) y) (fun x y => W03.actR x x) (by decide)
theorem holds_W03_L107 : L107 W03 := all2_eq_of_bool (fun x y => W03.actR (W03.actR x y) (W03.actR x y)) (fun x y => W03.actR (W03.actR x x) y) (by decide)
theorem holds_W03_L109 : L109 W03 := weakRectRigid_of_bool W03 (by decide)
theorem holds_W03_L138 : L138 W03 := all2_eq_of_bool (fun x y => W03.actR x (W03.actR x y)) (fun x y => W03.actR x y) (by decide)
theorem holds_W03_L140 : L140 W03 := all2_eq_of_bool (fun x y => W03.actL x (W03.actL y x)) (fun x y => y) (by decide)
theorem holds_W03_L143 : L143 W03 := trivial
theorem holds_W03_L011 : L011 W03 := ⟨holds_W03_L009, holds_W03_L010⟩
theorem holds_W03_L017 : L017 W03 := ⟨holds_W03_L012, holds_W03_L013⟩
theorem holds_W03_L054 : L054 W03 := ⟨holds_W03_L052, holds_W03_L053⟩
theorem holds_W03_L074 : L074 W03 := ⟨holds_W03_L072, holds_W03_L073⟩
theorem holds_W03_L077 : L077 W03 := ⟨holds_W03_L075, holds_W03_L076⟩
theorem holds_W04_L003 : L003 W04 := all2_eq_of_bool (fun x y => W04.rPow 2 (x, y)) (fun x y => (x, y)) (by decide)
theorem holds_W04_L005 : L005 W04 := all2_eq_of_bool (fun x y => W04.rPow 4 (x, y)) (fun x y => (x, y)) (by decide)
theorem holds_W04_L006 : L006 W04 := all2_eq_of_bool (fun x y => W04.rPow 6 (x, y)) (fun x y => (x, y)) (by decide)
theorem holds_W04_L008 : L008 W04 := all2_eq_of_bool (fun x y => W04.actL x y) (fun x y => W04.actR y x) (by decide)
theorem holds_W04_L012 : L012 W04 := all3_imp_of_bool (fun x y _ => W04.actL x y) (fun x _ z => W04.actL x z) (fun _ y _ => y) (fun _ _ z => z) (by decide)
theorem holds_W04_L015 : L015 W04 := all3_imp_of_bool (fun x _ z => W04.actR x z) (fun _ y z => W04.actR y z) (fun x _ _ => x) (fun _ y _ => y) (by decide)
theorem holds_W04_L020 : L020 W04 := injectiveR_of_bool W04 (by decide)
theorem holds_W04_L027 : L027 W04 := all1_eq_of_bool (fun x => W04.actL x x) (fun x => W04.actR x x) (by decide)
theorem holds_W04_L028 : L028 W04 := all1_eq_of_bool (fun x => W04.actL (W04.actL x x) (W04.actL x x)) (fun x => x) (by decide)
theorem holds_W04_L029 : L029 W04 := all1_eq_of_bool (fun x => W04.actR (W04.actR x x) (W04.actR x x)) (fun x => x) (by decide)
theorem holds_W04_L032 : L032 W04 := all2_imp_of_bool (fun x => W04.actL x x) (by decide)
theorem holds_W04_L033 : L033 W04 := all2_imp_of_bool (fun x => W04.actR x x) (by decide)
theorem holds_W04_L036 : L036 W04 := all3_eq_of_bool (fun x y z => W04.actL x (W04.actL y z)) (fun x y z => W04.actL (W04.actL x y) (W04.actL x z)) (by decide)
theorem holds_W04_L039 : L039 W04 := all3_eq_of_bool (fun x y z => W04.actR (W04.actR x y) z) (fun x y z => W04.actR (W04.actR x z) (W04.actR y z)) (by decide)
theorem holds_W04_L048 : L048 W04 := all3_eq_of_bool (fun x y z => W04.actL x z) (fun x y z => W04.actL y z) (by decide)
theorem holds_W04_L049 : L049 W04 := all3_eq_of_bool (fun x y z => W04.actR x y) (fun x y z => W04.actR x z) (by decide)
theorem holds_W04_L052 : L052 W04 := all3_eq_of_bool (fun x y z => W04.actL x (W04.actL y z)) (fun x y z => W04.actL y (W04.actL x z)) (by decide)
theorem holds_W04_L053 : L053 W04 := all3_eq_of_bool (fun x y z => W04.actR (W04.actR z y) x) (fun x y z => W04.actR (W04.actR z x) y) (by decide)
theorem holds_W04_L055 : L055 W04 := all2_eq_of_bool (fun x y => W04.actL x (W04.actL x y)) (fun x y => y) (by decide)
theorem holds_W04_L056 : L056 W04 := all2_eq_of_bool (fun x y => W04.actR (W04.actR x y) y) (fun x y => x) (by decide)
theorem holds_W04_L060 : L060 W04 := all3_eq_of_bool (fun x y z => W04.actL (W04.actL x y) z) (fun x y z => W04.actL y z) (by decide)
theorem holds_W04_L061 : L061 W04 := all3_eq_of_bool (fun x y z => W04.actR z (W04.actR x y)) (fun x y z => W04.actR z x) (by decide)
theorem holds_W04_L063 : L063 W04 := all3_eq_of_bool (fun x y z => W04.actL (W04.actL x y) (W04.actL x z)) (fun x y z => W04.actL (W04.actL y x) (W04.actL y z)) (by decide)
theorem holds_W04_L064 : L064 W04 := all3_eq_of_bool (fun x y z => W04.actR (W04.actR z x) (W04.actR y x)) (fun x y z => W04.actR (W04.actR z y) (W04.actR x y)) (by decide)
theorem holds_W04_L069 : L069 W04 := all3_eq_of_bool (fun x y z => W04.actL (W04.actL x y) z) (fun x y z => W04.actL x z) (by decide)
theorem holds_W04_L070 : L070 W04 := all3_eq_of_bool (fun x y z => W04.actR z (W04.actR x y)) (fun x y z => W04.actR z y) (by decide)
theorem holds_W04_L071 : L071 W04 := all3_eq_of_bool (fun x y z => W04.actL (W04.actR x y) z) (fun x y z => W04.actL x z) (by decide)
theorem holds_W04_L075 : L075 W04 := all4_eq_of_bool (fun w x y z => W04.actL (W04.actL w x) (W04.actL y z)) (fun w x y z => W04.actL (W04.actL w y) (W04.actL x z)) (by decide)
theorem holds_W04_L076 : L076 W04 := all4_eq_of_bool (fun w x y z => W04.actR (W04.actR w x) (W04.actR y z)) (fun w x y z => W04.actR (W04.actR w y) (W04.actR x z)) (by decide)
theorem holds_W04_L078 : L078 W04 := all4_eq_of_bool (fun w x y z => W04.actR (W04.actL w x) (W04.actL y z)) (fun w x y z => W04.actL (W04.actR w y) (W04.actR x z)) (by decide)
theorem holds_W04_L084 : L084 W04 := all2_eq_of_bool (fun x y => W04.actL x (W04.actR x y)) (fun x y => x) (by decide)
theorem holds_W04_L085 : L085 W04 := all2_eq_of_bool (fun x y => W04.actR (W04.actL x y) y) (fun x y => y) (by decide)
theorem holds_W04_L086 : L086 W04 := all2_eq_of_bool (fun x y => W04.actR (W04.actL x y) x) (fun x y => y) (by decide)
theorem holds_W04_L087 : L087 W04 := all2_eq_of_bool (fun x y => W04.actL y (W04.actR x y)) (fun x y => x) (by decide)
theorem holds_W04_L088 : L088 W04 := all3_eq_of_bool (fun x y z => W04.actL x (W04.actR y z)) (fun x y z => W04.actR (W04.actL x y) (W04.actL x z)) (by decide)
theorem holds_W04_L089 : L089 W04 := all3_eq_of_bool (fun x y z => W04.actR (W04.actL x y) z) (fun x y z => W04.actL (W04.actR x z) (W04.actR y z)) (by decide)
theorem holds_W04_L091 : L091 W04 := all3_eq_of_bool (fun x y z => W04.actR (W04.actL x y) z) (fun x y z => W04.actL x (W04.actR y z)) (by decide)
theorem holds_W04_L093 : L093 W04 := all2_eq_of_bool (fun x y => W04.actL (W04.actR x y) (W04.actL x y)) (fun x y => y) (by decide)
theorem holds_W04_L094 : L094 W04 := all2_eq_of_bool (fun x y => W04.actR (W04.actR x y) (W04.actL x y)) (fun x y => x) (by decide)
theorem holds_W04_L106 : L106 W04 := all2_eq_of_bool (fun x y => W04.actL (W04.actL x y) (W04.actL x y)) (fun x y => W04.actL x (W04.actL y y)) (by decide)
theorem holds_W04_L107 : L107 W04 := all2_eq_of_bool (fun x y => W04.actR (W04.actR x y) (W04.actR x y)) (fun x y => W04.actR (W04.actR x x) y) (by decide)
theorem holds_W04_L110 : L110 W04 := all2_eq_of_bool (fun x y => (W04.rPow 2 (x, y)).1) (fun x y => x) (by decide)
theorem holds_W04_L111 : L111 W04 := all2_eq_of_bool (fun x y => (W04.rPow 2 (x, y)).2) (fun x y => y) (by decide)
theorem holds_W04_L137 : L137 W04 := all2_eq_of_bool (fun x y => W04.actL (W04.actL x y) y) (fun x y => W04.actL x y) (by decide)
theorem holds_W04_L138 : L138 W04 := all2_eq_of_bool (fun x y => W04.actR x (W04.actR x y)) (fun x y => W04.actR x y) (by decide)
theorem holds_W04_L143 : L143 W04 := trivial
theorem holds_W04_L016 : L016 W04 := ⟨holds_W04_L012, holds_W04_L015⟩
theorem holds_W04_L021 : L021 W04 := ⟨holds_W04_L020, holds_W04_L012, holds_W04_L015⟩
theorem holds_W04_L050 : L050 W04 := ⟨holds_W04_L048, holds_W04_L049⟩
theorem holds_W04_L051 : L051 W04 := ⟨holds_W04_L048, holds_W04_L049, holds_W04_L003⟩
theorem holds_W04_L054 : L054 W04 := ⟨holds_W04_L052, holds_W04_L053⟩
theorem holds_W04_L057 : L057 W04 := ⟨holds_W04_L055, holds_W04_L056⟩
theorem holds_W04_L062 : L062 W04 := ⟨holds_W04_L060, holds_W04_L061⟩
theorem holds_W04_L065 : L065 W04 := ⟨holds_W04_L063, holds_W04_L064⟩
theorem holds_W04_L077 : L077 W04 := ⟨holds_W04_L075, holds_W04_L076⟩
theorem holds_W04_L090 : L090 W04 := ⟨holds_W04_L088, holds_W04_L089⟩
theorem holds_W04_L095 : L095 W04 := ⟨holds_W04_L093, holds_W04_L094⟩
theorem holds_W04_L114 : L114 W04 := ⟨holds_W04_L003, holds_W04_L012, holds_W04_L015⟩
theorem holds_W04_L117 : L117 W04 := ⟨holds_W04_L020, holds_W04_L012, holds_W04_L015, holds_W04_L005⟩
theorem holds_W04_L123 : L123 W04 := ⟨holds_W04_L008, holds_W04_L003⟩
theorem holds_W04_L124 : L124 W04 := ⟨holds_W04_L008, holds_W04_L012, holds_W04_L015⟩
theorem holds_W04_L128 : L128 W04 := ⟨holds_W04_L075, holds_W04_L076, holds_W04_L012, holds_W04_L015⟩
theorem holds_W04_L129 : L129 W04 := ⟨holds_W04_L063, holds_W04_L003, holds_W04_L012, holds_W04_L015⟩
theorem holds_W04_L134 : L134 W04 := ⟨holds_W04_L036, holds_W04_L012⟩
theorem holds_W04_L135 : L135 W04 := ⟨holds_W04_L036, holds_W04_L039⟩
theorem holds_W05_L012 : L012 W05 := all3_imp_of_bool (fun x y _ => W05.actL x y) (fun x _ z => W05.actL x z) (fun _ y _ => y) (fun _ _ z => z) (by decide)
theorem holds_W05_L024 : L024 W05 := all1_eq_of_bool (fun x => W05.actL x x) (fun x => x) (by decide)
theorem holds_W05_L028 : L028 W05 := all1_eq_of_bool (fun x => W05.actL (W05.actL x x) (W05.actL x x)) (fun x => x) (by decide)
theorem holds_W05_L030 : L030 W05 := all1_eq_of_bool (fun x => W05.actL (W05.actL x x) (W05.actL x x)) (fun x => W05.actL x x) (by decide)
theorem holds_W05_L031 : L031 W05 := all1_eq_of_bool (fun x => W05.actR (W05.actR x x) (W05.actR x x)) (fun x => W05.actR x x) (by decide)
theorem holds_W05_L032 : L032 W05 := all2_imp_of_bool (fun x => W05.actL x x) (by decide)
theorem holds_W05_L035 : L035 W05 := all2_eq_of_bool (fun x y => W05.actR x x) (fun x y => W05.actR y y) (by decide)
theorem holds_W05_L036 : L036 W05 := all3_eq_of_bool (fun x y z => W05.actL x (W05.actL y z)) (fun x y z => W05.actL (W05.actL x y) (W05.actL x z)) (by decide)
theorem holds_W05_L037 : L037 W05 := all3_eq_of_bool (fun x y z => W05.actL (W05.actL x y) z) (fun x y z => W05.actL (W05.actL x z) (W05.actL y z)) (by decide)
theorem holds_W05_L039 : L039 W05 := all3_eq_of_bool (fun x y z => W05.actR (W05.actR x y) z) (fun x y z => W05.actR (W05.actR x z) (W05.actR y z)) (by decide)
theorem holds_W05_L041 : L041 W05 := all2_eq_of_bool (fun x y => W05.actL x y) (fun x y => y) (by decide)
theorem holds_W05_L048 : L048 W05 := all3_eq_of_bool (fun x y z => W05.actL x z) (fun x y z => W05.actL y z) (by decide)
theorem holds_W05_L052 : L052 W05 := all3_eq_of_bool (fun x y z => W05.actL x (W05.actL y z)) (fun x y z => W05.actL y (W05.actL x z)) (by decide)
theorem holds_W05_L053 : L053 W05 := all3_eq_of_bool (fun x y z => W05.actR (W05.actR z y) x) (fun x y z => W05.actR (W05.actR z x) y) (by decide)
theorem holds_W05_L055 : L055 W05 := all2_eq_of_bool (fun x y => W05.actL x (W05.actL x y)) (fun x y => y) (by decide)
theorem holds_W05_L058 : L058 W05 := all2_eq_of_bool (fun x y => W05.actL x (W05.actL x (W05.actL x y))) (fun x y => y) (by decide)
theorem holds_W05_L060 : L060 W05 := all3_eq_of_bool (fun x y z => W05.actL (W05.actL x y) z) (fun x y z => W05.actL y z) (by decide)
theorem holds_W05_L063 : L063 W05 := all3_eq_of_bool (fun x y z => W05.actL (W05.actL x y) (W05.actL x z)) (fun x y z => W05.actL (W05.actL y x) (W05.actL y z)) (by decide)
theorem holds_W05_L064 : L064 W05 := all3_eq_of_bool (fun x y z => W05.actR (W05.actR z x) (W05.actR y x)) (fun x y z => W05.actR (W05.actR z y) (W05.actR x y)) (by decide)
theorem holds_W05_L067 : L067 W05 := rightFaithful_of_bool W05 (by decide)
theorem holds_W05_L068 : L068 W05 := irretractable_of_bool W05 (by decide)
theorem holds_W05_L069 : L069 W05 := all3_eq_of_bool (fun x y z => W05.actL (W05.actL x y) z) (fun x y z => W05.actL x z) (by decide)
theorem holds_W05_L071 : L071 W05 := all3_eq_of_bool (fun x y z => W05.actL (W05.actR x y) z) (fun x y z => W05.actL x z) (by decide)
theorem holds_W05_L072 : L072 W05 := all3_eq_of_bool (fun x y z => W05.actL (W05.actL x y) z) (fun x y z => W05.actL x (W05.actL y z)) (by decide)
theorem holds_W05_L075 : L075 W05 := all4_eq_of_bool (fun w x y z => W05.actL (W05.actL w x) (W05.actL y z)) (fun w x y z => W05.actL (W05.actL w y) (W05.actL x z)) (by decide)
theorem holds_W05_L078 : L078 W05 := all4_eq_of_bool (fun w x y z => W05.actR (W05.actL w x) (W05.actL y z)) (fun w x y z => W05.actL (W05.actR w y) (W05.actR x z)) (by decide)
theorem holds_W05_L079 : L079 W05 := all2_eq_of_bool (fun x y => W05.actL x (W05.actL x y)) (fun x y => W05.actL (W05.actL x x) y) (by decide)
theorem holds_W05_L080 : L080 W05 := all2_eq_of_bool (fun x y => W05.actL (W05.actL x y) y) (fun x y => W05.actL x (W05.actL y y)) (by decide)
theorem holds_W05_L081 : L081 W05 := all2_eq_of_bool (fun x y => W05.actL x (W05.actL y x)) (fun x y => W05.actL (W05.actL x y) x) (by decide)
theorem holds_W05_L088 : L088 W05 := all3_eq_of_bool (fun x y z => W05.actL x (W05.actR y z)) (fun x y z => W05.actR (W05.actL x y) (W05.actL x z)) (by decide)
theorem holds_W05_L089 : L089 W05 := all3_eq_of_bool (fun x y z => W05.actR (W05.actL x y) z) (fun x y z => W05.actL (W05.actR x z) (W05.actR y z)) (by decide)
theorem holds_W05_L091 : L091 W05 := all3_eq_of_bool (fun x y z => W05.actR (W05.actL x y) z) (fun x y z => W05.actL x (W05.actR y z)) (by decide)
theorem holds_W05_L093 : L093 W05 := all2_eq_of_bool (fun x y => W05.actL (W05.actR x y) (W05.actL x y)) (fun x y => y) (by decide)
theorem holds_W05_L100 : L100 W05 := all2_eq_of_bool (fun x y => W05.actL x (W05.actL x y)) (fun x y => W05.actL x y) (by decide)
theorem holds_W05_L101 : L101 W05 := all2_eq_of_bool (fun x y => W05.actR (W05.actR x y) y) (fun x y => W05.actR x y) (by decide)
theorem holds_W05_L102 : L102 W05 := all2_eq_of_bool (fun x y => W05.actL (W05.actL x x) y) (fun x y => y) (by decide)
theorem holds_W05_L103 : L103 W05 := all2_eq_of_bool (fun x y => W05.actR x (W05.actR y y)) (fun x y => x) (by decide)
theorem holds_W05_L104 : L104 W05 := all2_eq_of_bool (fun x y => W05.actL x (W05.actL y y)) (fun x y => W05.actL y y) (by decide)
theorem holds_W05_L105 : L105 W05 := all2_eq_of_bool (fun x y => W05.actR (W05.actR x x) y) (fun x y => W05.actR x x) (by decide)
theorem holds_W05_L106 : L106 W05 := all2_eq_of_bool (fun x y => W05.actL (W05.actL x y) (W05.actL x y)) (fun x y => W05.actL x (W05.actL y y)) (by decide)
theorem holds_W05_L107 : L107 W05 := all2_eq_of_bool (fun x y => W05.actR (W05.actR x y) (W05.actR x y)) (fun x y => W05.actR (W05.actR x x) y) (by decide)
theorem holds_W05_L109 : L109 W05 := weakRectRigid_of_bool W05 (by decide)
theorem holds_W05_L111 : L111 W05 := all2_eq_of_bool (fun x y => (W05.rPow 2 (x, y)).2) (fun x y => y) (by decide)
theorem holds_W05_L137 : L137 W05 := all2_eq_of_bool (fun x y => W05.actL (W05.actL x y) y) (fun x y => W05.actL x y) (by decide)
theorem holds_W05_L143 : L143 W05 := trivial
theorem holds_W05_L054 : L054 W05 := ⟨holds_W05_L052, holds_W05_L053⟩
theorem holds_W05_L065 : L065 W05 := ⟨holds_W05_L063, holds_W05_L064⟩
theorem holds_W05_L090 : L090 W05 := ⟨holds_W05_L088, holds_W05_L089⟩
theorem holds_W05_L133 : L133 W05 := ⟨holds_W05_L036, holds_W05_L024⟩
theorem holds_W05_L134 : L134 W05 := ⟨holds_W05_L036, holds_W05_L012⟩
theorem holds_W05_L135 : L135 W05 := ⟨holds_W05_L036, holds_W05_L039⟩
theorem holds_W06_L002 : L002 W06 := fun x y => ⟨all2_eq_of_bool (fun a b => W06.actL a b) (fun _ b => b) (by decide) x y, all2_eq_of_bool (fun a b => W06.actR a b) (fun a _ => a) (by decide) x y⟩
theorem holds_W06_L003 : L003 W06 := all2_eq_of_bool (fun x y => W06.rPow 2 (x, y)) (fun x y => (x, y)) (by decide)
theorem holds_W06_L012 : L012 W06 := all3_imp_of_bool (fun x y _ => W06.actL x y) (fun x _ z => W06.actL x z) (fun _ y _ => y) (fun _ _ z => z) (by decide)
theorem holds_W06_L015 : L015 W06 := all3_imp_of_bool (fun x _ z => W06.actR x z) (fun _ y z => W06.actR y z) (fun x _ _ => x) (fun _ y _ => y) (by decide)
theorem holds_W06_L024 : L024 W06 := all1_eq_of_bool (fun x => W06.actL x x) (fun x => x) (by decide)
theorem holds_W06_L025 : L025 W06 := all1_eq_of_bool (fun x => W06.actR x x) (fun x => x) (by decide)
theorem holds_W06_L030 : L030 W06 := all1_eq_of_bool (fun x => W06.actL (W06.actL x x) (W06.actL x x)) (fun x => W06.actL x x) (by decide)
theorem holds_W06_L036 : L036 W06 := all3_eq_of_bool (fun x y z => W06.actL x (W06.actL y z)) (fun x y z => W06.actL (W06.actL x y) (W06.actL x z)) (by decide)
theorem holds_W06_L037 : L037 W06 := all3_eq_of_bool (fun x y z => W06.actL (W06.actL x y) z) (fun x y z => W06.actL (W06.actL x z) (W06.actL y z)) (by decide)
theorem holds_W06_L038 : L038 W06 := all3_eq_of_bool (fun x y z => W06.actR x (W06.actR y z)) (fun x y z => W06.actR (W06.actR x y) (W06.actR x z)) (by decide)
theorem holds_W06_L039 : L039 W06 := all3_eq_of_bool (fun x y z => W06.actR (W06.actR x y) z) (fun x y z => W06.actR (W06.actR x z) (W06.actR y z)) (by decide)
theorem holds_W06_L040 : L040 W06 := all2_eq_of_bool (fun x y => W06.actR x y) (fun x y => x) (by decide)
theorem holds_W06_L041 : L041 W06 := all2_eq_of_bool (fun x y => W06.actL x y) (fun x y => y) (by decide)
theorem holds_W06_L055 : L055 W06 := all2_eq_of_bool (fun x y => W06.actL x (W06.actL x y)) (fun x y => y) (by decide)
theorem holds_W06_L058 : L058 W06 := all2_eq_of_bool (fun x y => W06.actL x (W06.actL x (W06.actL x y))) (fun x y => y) (by decide)
theorem holds_W06_L072 : L072 W06 := all3_eq_of_bool (fun x y z => W06.actL (W06.actL x y) z) (fun x y z => W06.actL x (W06.actL y z)) (by decide)
theorem holds_W06_L073 : L073 W06 := all3_eq_of_bool (fun x y z => W06.actR (W06.actR x y) z) (fun x y z => W06.actR x (W06.actR y z)) (by decide)
theorem holds_W06_L079 : L079 W06 := all2_eq_of_bool (fun x y => W06.actL x (W06.actL x y)) (fun x y => W06.actL (W06.actL x x) y) (by decide)
theorem holds_W06_L080 : L080 W06 := all2_eq_of_bool (fun x y => W06.actL (W06.actL x y) y) (fun x y => W06.actL x (W06.actL y y)) (by decide)
theorem holds_W06_L081 : L081 W06 := all2_eq_of_bool (fun x y => W06.actL x (W06.actL y x)) (fun x y => W06.actL (W06.actL x y) x) (by decide)
theorem holds_W06_L100 : L100 W06 := all2_eq_of_bool (fun x y => W06.actL x (W06.actL x y)) (fun x y => W06.actL x y) (by decide)
theorem holds_W06_L102 : L102 W06 := all2_eq_of_bool (fun x y => W06.actL (W06.actL x x) y) (fun x y => y) (by decide)
theorem holds_W06_L104 : L104 W06 := all2_eq_of_bool (fun x y => W06.actL x (W06.actL y y)) (fun x y => W06.actL y y) (by decide)
theorem holds_W06_L110 : L110 W06 := all2_eq_of_bool (fun x y => (W06.rPow 2 (x, y)).1) (fun x y => x) (by decide)
theorem holds_W06_L111 : L111 W06 := all2_eq_of_bool (fun x y => (W06.rPow 2 (x, y)).2) (fun x y => y) (by decide)
theorem holds_W06_L026 : L026 W06 := ⟨holds_W06_L024, holds_W06_L025⟩
theorem holds_W06_L043 : L043 W06 := ⟨holds_W06_L040, holds_W06_L012, holds_W06_L024⟩
theorem holds_W06_L044 : L044 W06 := ⟨holds_W06_L040, holds_W06_L024, holds_W06_L055⟩
theorem holds_W06_L046 : L046 W06 := ⟨holds_W06_L041, holds_W06_L015⟩
theorem holds_W06_L047 : L047 W06 := ⟨holds_W06_L041, holds_W06_L015, holds_W06_L025⟩
theorem holds_W06_L074 : L074 W06 := ⟨holds_W06_L072, holds_W06_L073⟩
theorem holds_W06_L115 : L115 W06 := ⟨holds_W06_L003, holds_W06_L024, holds_W06_L025, holds_W06_L012, holds_W06_L015⟩
theorem holds_W06_L127 : L127 W06 := ⟨holds_W06_L072, holds_W06_L012, holds_W06_L015⟩
theorem holds_W06_L133 : L133 W06 := ⟨holds_W06_L036, holds_W06_L024⟩
theorem holds_W06_L136 : L136 W06 := ⟨holds_W06_L036, holds_W06_L037, holds_W06_L038, holds_W06_L039⟩
theorem holds_W07_L015 : L015 W07 := all3_imp_of_bool (fun x _ z => W07.actR x z) (fun _ y z => W07.actR y z) (fun x _ _ => x) (fun _ y _ => y) (by decide)
theorem holds_W07_L025 : L025 W07 := all1_eq_of_bool (fun x => W07.actR x x) (fun x => x) (by decide)
theorem holds_W07_L029 : L029 W07 := all1_eq_of_bool (fun x => W07.actR (W07.actR x x) (W07.actR x x)) (fun x => x) (by decide)
theorem holds_W07_L030 : L030 W07 := all1_eq_of_bool (fun x => W07.actL (W07.actL x x) (W07.actL x x)) (fun x => W07.actL x x) (by decide)
theorem holds_W07_L031 : L031 W07 := all1_eq_of_bool (fun x => W07.actR (W07.actR x x) (W07.actR x x)) (fun x => W07.actR x x) (by decide)
theorem holds_W07_L033 : L033 W07 := all2_imp_of_bool (fun x => W07.actR x x) (by decide)
theorem holds_W07_L034 : L034 W07 := all2_eq_of_bool (fun x y => W07.actL x x) (fun x y => W07.actL y y) (by decide)
theorem holds_W07_L036 : L036 W07 := all3_eq_of_bool (fun x y z => W07.actL x (W07.actL y z)) (fun x y z => W07.actL (W07.actL x y) (W07.actL x z)) (by decide)
theorem holds_W07_L038 : L038 W07 := all3_eq_of_bool (fun x y z => W07.actR x (W07.actR y z)) (fun x y z => W07.actR (W07.actR x y) (W07.actR x z)) (by decide)
theorem holds_W07_L039 : L039 W07 := all3_eq_of_bool (fun x y z => W07.actR (W07.actR x y) z) (fun x y z => W07.actR (W07.actR x z) (W07.actR y z)) (by decide)
theorem holds_W07_L040 : L040 W07 := all2_eq_of_bool (fun x y => W07.actR x y) (fun x y => x) (by decide)
theorem holds_W07_L049 : L049 W07 := all3_eq_of_bool (fun x y z => W07.actR x y) (fun x y z => W07.actR x z) (by decide)
theorem holds_W07_L052 : L052 W07 := all3_eq_of_bool (fun x y z => W07.actL x (W07.actL y z)) (fun x y z => W07.actL y (W07.actL x z)) (by decide)
theorem holds_W07_L053 : L053 W07 := all3_eq_of_bool (fun x y z => W07.actR (W07.actR z y) x) (fun x y z => W07.actR (W07.actR z x) y) (by decide)
theorem holds_W07_L056 : L056 W07 := all2_eq_of_bool (fun x y => W07.actR (W07.actR x y) y) (fun x y => x) (by decide)
theorem holds_W07_L059 : L059 W07 := all2_eq_of_bool (fun x y => W07.actR (W07.actR (W07.actR x y) y) y) (fun x y => x) (by decide)
theorem holds_W07_L061 : L061 W07 := all3_eq_of_bool (fun x y z => W07.actR z (W07.actR x y)) (fun x y z => W07.actR z x) (by decide)
theorem holds_W07_L063 : L063 W07 := all3_eq_of_bool (fun x y z => W07.actL (W07.actL x y) (W07.actL x z)) (fun x y z => W07.actL (W07.actL y x) (W07.actL y z)) (by decide)
theorem holds_W07_L064 : L064 W07 := all3_eq_of_bool (fun x y z => W07.actR (W07.actR z x) (W07.actR y x)) (fun x y z => W07.actR (W07.actR z y) (W07.actR x y)) (by decide)
theorem holds_W07_L066 : L066 W07 := leftFaithful_of_bool W07 (by decide)
theorem holds_W07_L068 : L068 W07 := irretractable_of_bool W07 (by decide)
theorem holds_W07_L070 : L070 W07 := all3_eq_of_bool (fun x y z => W07.actR z (W07.actR x y)) (fun x y z => W07.actR z y) (by decide)
theorem holds_W07_L071 : L071 W07 := all3_eq_of_bool (fun x y z => W07.actL (W07.actR x y) z) (fun x y z => W07.actL x z) (by decide)
theorem holds_W07_L073 : L073 W07 := all3_eq_of_bool (fun x y z => W07.actR (W07.actR x y) z) (fun x y z => W07.actR x (W07.actR y z)) (by decide)
theorem holds_W07_L076 : L076 W07 := all4_eq_of_bool (fun w x y z => W07.actR (W07.actR w x) (W07.actR y z)) (fun w x y z => W07.actR (W07.actR w y) (W07.actR x z)) (by decide)
theorem holds_W07_L078 : L078 W07 := all4_eq_of_bool (fun w x y z => W07.actR (W07.actL w x) (W07.actL y z)) (fun w x y z => W07.actL (W07.actR w y) (W07.actR x z)) (by decide)
theorem holds_W07_L082 : L082 W07 := all2_eq_of_bool (fun x y => W07.actR x (W07.actR y x)) (fun x y => W07.actR (W07.actR x y) x) (by decide)
theorem holds_W07_L088 : L088 W07 := all3_eq_of_bool (fun x y z => W07.actL x (W07.actR y z)) (fun x y z => W07.actR (W07.actL x y) (W07.actL x z)) (by decide)
theorem holds_W07_L089 : L089 W07 := all3_eq_of_bool (fun x y z => W07.actR (W07.actL x y) z) (fun x y z => W07.actL (W07.actR x z) (W07.actR y z)) (by decide)
theorem holds_W07_L091 : L091 W07 := all3_eq_of_bool (fun x y z => W07.actR (W07.actL x y) z) (fun x y z => W07.actL x (W07.actR y z)) (by decide)
theorem holds_W07_L092 : L092 W07 := all3_eq_of_bool (fun x y z => W07.actR (W07.actL x y) z) (fun x y z => W07.actL (W07.actR x z) y) (by decide)
theorem holds_W07_L094 : L094 W07 := all2_eq_of_bool (fun x y => W07.actR (W07.actR x y) (W07.actL x y)) (fun x y => x) (by decide)
theorem holds_W07_L100 : L100 W07 := all2_eq_of_bool (fun x y => W07.actL x (W07.actL x y)) (fun x y => W07.actL x y) (by decide)
theorem holds_W07_L101 : L101 W07 := all2_eq_of_bool (fun x y => W07.actR (W07.actR x y) y) (fun x y => W07.actR x y) (by decide)
theorem holds_W07_L102 : L102 W07 := all2_eq_of_bool (fun x y => W07.actL (W07.actL x x) y) (fun x y => y) (by decide)
theorem holds_W07_L103 : L103 W07 := all2_eq_of_bool (fun x y => W07.actR x (W07.actR y y)) (fun x y => x) (by decide)
theorem holds_W07_L104 : L104 W07 := all2_eq_of_bool (fun x y => W07.actL x (W07.actL y y)) (fun x y => W07.actL y y) (by decide)
theorem holds_W07_L105 : L105 W07 := all2_eq_of_bool (fun x y => W07.actR (W07.actR x x) y) (fun x y => W07.actR x x) (by decide)
theorem holds_W07_L106 : L106 W07 := all2_eq_of_bool (fun x y => W07.actL (W07.actL x y) (W07.actL x y)) (fun x y => W07.actL x (W07.actL y y)) (by decide)
theorem holds_W07_L107 : L107 W07 := all2_eq_of_bool (fun x y => W07.actR (W07.actR x y) (W07.actR x y)) (fun x y => W07.actR (W07.actR x x) y) (by decide)
theorem holds_W07_L109 : L109 W07 := weakRectRigid_of_bool W07 (by decide)
theorem holds_W07_L110 : L110 W07 := all2_eq_of_bool (fun x y => (W07.rPow 2 (x, y)).1) (fun x y => x) (by decide)
theorem holds_W07_L138 : L138 W07 := all2_eq_of_bool (fun x y => W07.actR x (W07.actR x y)) (fun x y => W07.actR x y) (by decide)
theorem holds_W07_L143 : L143 W07 := trivial
theorem holds_W07_L054 : L054 W07 := ⟨holds_W07_L052, holds_W07_L053⟩
theorem holds_W07_L065 : L065 W07 := ⟨holds_W07_L063, holds_W07_L064⟩
theorem holds_W07_L090 : L090 W07 := ⟨holds_W07_L088, holds_W07_L089⟩
theorem holds_W07_L135 : L135 W07 := ⟨holds_W07_L036, holds_W07_L039⟩
theorem holds_W08_L012 : L012 W08 := all3_imp_of_bool (fun x y _ => W08.actL x y) (fun x _ z => W08.actL x z) (fun _ y _ => y) (fun _ _ z => z) (by decide)
theorem holds_W08_L024 : L024 W08 := all1_eq_of_bool (fun x => W08.actL x x) (fun x => x) (by decide)
theorem holds_W08_L025 : L025 W08 := all1_eq_of_bool (fun x => W08.actR x x) (fun x => x) (by decide)
theorem holds_W08_L029 : L029 W08 := all1_eq_of_bool (fun x => W08.actR (W08.actR x x) (W08.actR x x)) (fun x => x) (by decide)
theorem holds_W08_L033 : L033 W08 := all2_imp_of_bool (fun x => W08.actR x x) (by decide)
theorem holds_W08_L036 : L036 W08 := all3_eq_of_bool (fun x y z => W08.actL x (W08.actL y z)) (fun x y z => W08.actL (W08.actL x y) (W08.actL x z)) (by decide)
theorem holds_W08_L037 : L037 W08 := all3_eq_of_bool (fun x y z => W08.actL (W08.actL x y) z) (fun x y z => W08.actL (W08.actL x z) (W08.actL y z)) (by decide)
theorem holds_W08_L038 : L038 W08 := all3_eq_of_bool (fun x y z => W08.actR x (W08.actR y z)) (fun x y z => W08.actR (W08.actR x y) (W08.actR x z)) (by decide)
theorem holds_W08_L039 : L039 W08 := all3_eq_of_bool (fun x y z => W08.actR (W08.actR x y) z) (fun x y z => W08.actR (W08.actR x z) (W08.actR y z)) (by decide)
theorem holds_W08_L041 : L041 W08 := all2_eq_of_bool (fun x y => W08.actL x y) (fun x y => y) (by decide)
theorem holds_W08_L048 : L048 W08 := all3_eq_of_bool (fun x y z => W08.actL x z) (fun x y z => W08.actL y z) (by decide)
theorem holds_W08_L052 : L052 W08 := all3_eq_of_bool (fun x y z => W08.actL x (W08.actL y z)) (fun x y z => W08.actL y (W08.actL x z)) (by decide)
theorem holds_W08_L055 : L055 W08 := all2_eq_of_bool (fun x y => W08.actL x (W08.actL x y)) (fun x y => y) (by decide)
theorem holds_W08_L058 : L058 W08 := all2_eq_of_bool (fun x y => W08.actL x (W08.actL x (W08.actL x y))) (fun x y => y) (by decide)
theorem holds_W08_L060 : L060 W08 := all3_eq_of_bool (fun x y z => W08.actL (W08.actL x y) z) (fun x y z => W08.actL y z) (by decide)
theorem holds_W08_L063 : L063 W08 := all3_eq_of_bool (fun x y z => W08.actL (W08.actL x y) (W08.actL x z)) (fun x y z => W08.actL (W08.actL y x) (W08.actL y z)) (by decide)
theorem holds_W08_L071 : L071 W08 := all3_eq_of_bool (fun x y z => W08.actL (W08.actR x y) z) (fun x y z => W08.actL x z) (by decide)
theorem holds_W08_L083 : L083 W08 := all2_eq_of_bool (fun x y => W08.actL x y) (fun x y => W08.actR x y) (by decide)
theorem holds_W08_L091 : L091 W08 := all3_eq_of_bool (fun x y z => W08.actR (W08.actL x y) z) (fun x y z => W08.actL x (W08.actR y z)) (by decide)
theorem holds_W08_L099 : L099 W08 := all2_eq_of_bool (fun x y => W08.actR x y) (fun x y => y) (by decide)
theorem holds_W08_L102 : L102 W08 := all2_eq_of_bool (fun x y => W08.actL (W08.actL x x) y) (fun x y => y) (by decide)
theorem holds_W08_L104 : L104 W08 := all2_eq_of_bool (fun x y => W08.actL x (W08.actL y y)) (fun x y => W08.actL y y) (by decide)
theorem holds_W08_L113 : L113 W08 := all2_eq_of_bool (fun x y => (W08.rPow 3 (x, y)).2) (fun x y => y) (by decide)
theorem holds_W08_L139 : L139 W08 := all2_eq_of_bool (fun x y => W08.actL (W08.actL x y) (W08.actR y x)) (fun x y => x) (by decide)
theorem holds_W08_L026 : L026 W08 := ⟨holds_W08_L024, holds_W08_L025⟩
theorem holds_W08_L134 : L134 W08 := ⟨holds_W08_L036, holds_W08_L012⟩
theorem holds_W08_L136 : L136 W08 := ⟨holds_W08_L036, holds_W08_L037, holds_W08_L038, holds_W08_L039⟩
theorem holds_W09_L006 : L006 W09 := all2_eq_of_bool (fun x y => W09.rPow 6 (x, y)) (fun x y => (x, y)) (by decide)
theorem holds_W09_L009 : L009 W09 := all2_eq_of_bool (fun x y => W09.actL x y) (fun x y => W09.actL y x) (by decide)
theorem holds_W09_L012 : L012 W09 := all3_imp_of_bool (fun x y _ => W09.actL x y) (fun x _ z => W09.actL x z) (fun _ y _ => y) (fun _ _ z => z) (by decide)
theorem holds_W09_L013 : L013 W09 := all3_imp_of_bool (fun x _ z => W09.actL x z) (fun _ y z => W09.actL y z) (fun x _ _ => x) (fun _ y _ => y) (by decide)
theorem holds_W09_L015 : L015 W09 := all3_imp_of_bool (fun x _ z => W09.actR x z) (fun _ y z => W09.actR y z) (fun x _ _ => x) (fun _ y _ => y) (by decide)
theorem holds_W09_L020 : L020 W09 := injectiveR_of_bool W09 (by decide)
theorem holds_W09_L024 : L024 W09 := all1_eq_of_bool (fun x => W09.actL x x) (fun x => x) (by decide)
theorem holds_W09_L025 : L025 W09 := all1_eq_of_bool (fun x => W09.actR x x) (fun x => x) (by decide)
theorem holds_W09_L028 : L028 W09 := all1_eq_of_bool (fun x => W09.actL (W09.actL x x) (W09.actL x x)) (fun x => x) (by decide)
theorem holds_W09_L032 : L032 W09 := all2_imp_of_bool (fun x => W09.actL x x) (by decide)
theorem holds_W09_L036 : L036 W09 := all3_eq_of_bool (fun x y z => W09.actL x (W09.actL y z)) (fun x y z => W09.actL (W09.actL x y) (W09.actL x z)) (by decide)
theorem holds_W09_L037 : L037 W09 := all3_eq_of_bool (fun x y z => W09.actL (W09.actL x y) z) (fun x y z => W09.actL (W09.actL x z) (W09.actL y z)) (by decide)
theorem holds_W09_L038 : L038 W09 := all3_eq_of_bool (fun x y z => W09.actR x (W09.actR y z)) (fun x y z => W09.actR (W09.actR x y) (W09.actR x z)) (by decide)
theorem holds_W09_L039 : L039 W09 := all3_eq_of_bool (fun x y z => W09.actR (W09.actR x y) z) (fun x y z => W09.actR (W09.actR x z) (W09.actR y z)) (by decide)
theorem holds_W09_L040 : L040 W09 := all2_eq_of_bool (fun x y => W09.actR x y) (fun x y => x) (by decide)
theorem holds_W09_L049 : L049 W09 := all3_eq_of_bool (fun x y z => W09.actR x y) (fun x y z => W09.actR x z) (by decide)
theorem holds_W09_L053 : L053 W09 := all3_eq_of_bool (fun x y z => W09.actR (W09.actR z y) x) (fun x y z => W09.actR (W09.actR z x) y) (by decide)
theorem holds_W09_L055 : L055 W09 := all2_eq_of_bool (fun x y => W09.actL x (W09.actL x y)) (fun x y => y) (by decide)
theorem holds_W09_L056 : L056 W09 := all2_eq_of_bool (fun x y => W09.actR (W09.actR x y) y) (fun x y => x) (by decide)
theorem holds_W09_L059 : L059 W09 := all2_eq_of_bool (fun x y => W09.actR (W09.actR (W09.actR x y) y) y) (fun x y => x) (by decide)
theorem holds_W09_L061 : L061 W09 := all3_eq_of_bool (fun x y z => W09.actR z (W09.actR x y)) (fun x y z => W09.actR z x) (by decide)
theorem holds_W09_L064 : L064 W09 := all3_eq_of_bool (fun x y z => W09.actR (W09.actR z x) (W09.actR y x)) (fun x y z => W09.actR (W09.actR z y) (W09.actR x y)) (by decide)
theorem holds_W09_L071 : L071 W09 := all3_eq_of_bool (fun x y z => W09.actL (W09.actR x y) z) (fun x y z => W09.actL x z) (by decide)
theorem holds_W09_L075 : L075 W09 := all4_eq_of_bool (fun w x y z => W09.actL (W09.actL w x) (W09.actL y z)) (fun w x y z => W09.actL (W09.actL w y) (W09.actL x z)) (by decide)
theorem holds_W09_L076 : L076 W09 := all4_eq_of_bool (fun w x y z => W09.actR (W09.actR w x) (W09.actR y z)) (fun w x y z => W09.actR (W09.actR w y) (W09.actR x z)) (by decide)
theorem holds_W09_L081 : L081 W09 := all2_eq_of_bool (fun x y => W09.actL x (W09.actL y x)) (fun x y => W09.actL (W09.actL x y) x) (by decide)
theorem holds_W09_L091 : L091 W09 := all3_eq_of_bool (fun x y z => W09.actR (W09.actL x y) z) (fun x y z => W09.actL x (W09.actR y z)) (by decide)
theorem holds_W09_L093 : L093 W09 := all2_eq_of_bool (fun x y => W09.actL (W09.actR x y) (W09.actL x y)) (fun x y => y) (by decide)
theorem holds_W09_L094 : L094 W09 := all2_eq_of_bool (fun x y => W09.actR (W09.actR x y) (W09.actL x y)) (fun x y => x) (by decide)
theorem holds_W09_L103 : L103 W09 := all2_eq_of_bool (fun x y => W09.actR x (W09.actR y y)) (fun x y => x) (by decide)
theorem holds_W09_L105 : L105 W09 := all2_eq_of_bool (fun x y => W09.actR (W09.actR x x) y) (fun x y => W09.actR x x) (by decide)
theorem holds_W09_L112 : L112 W09 := all2_eq_of_bool (fun x y => (W09.rPow 3 (x, y)).1) (fun x y => x) (by decide)
theorem holds_W09_L113 : L113 W09 := all2_eq_of_bool (fun x y => (W09.rPow 3 (x, y)).2) (fun x y => y) (by decide)
theorem holds_W09_L132 : L132 W09 := ⟨all2_eq_of_bool (fun x y => W09.actR x y) (fun x _ => x) (by decide), all2_eq_of_bool (fun x y => W09.actL x (W09.actL x (W09.actL x (W09.actL x y)))) (fun _ y => y) (by decide)⟩
theorem holds_W09_L139 : L139 W09 := all2_eq_of_bool (fun x y => W09.actL (W09.actL x y) (W09.actR y x)) (fun x y => x) (by decide)
theorem holds_W09_L140 : L140 W09 := all2_eq_of_bool (fun x y => W09.actL x (W09.actL y x)) (fun x y => y) (by decide)
theorem holds_W09_L004 : L004 W09 := fun x y => Prod.ext (holds_W09_L112 x y) (holds_W09_L113 x y)
theorem holds_W09_L016 : L016 W09 := ⟨holds_W09_L012, holds_W09_L015⟩
theorem holds_W09_L017 : L017 W09 := ⟨holds_W09_L012, holds_W09_L013⟩
theorem holds_W09_L021 : L021 W09 := ⟨holds_W09_L020, holds_W09_L012, holds_W09_L015⟩
theorem holds_W09_L026 : L026 W09 := ⟨holds_W09_L024, holds_W09_L025⟩
theorem holds_W09_L042 : L042 W09 := ⟨holds_W09_L040, holds_W09_L012⟩
theorem holds_W09_L043 : L043 W09 := ⟨holds_W09_L040, holds_W09_L012, holds_W09_L024⟩
theorem holds_W09_L044 : L044 W09 := ⟨holds_W09_L040, holds_W09_L024, holds_W09_L055⟩
theorem holds_W09_L045 : L045 W09 := ⟨holds_W09_L040, holds_W09_L012, holds_W09_L024, holds_W09_L013⟩
theorem holds_W09_L057 : L057 W09 := ⟨holds_W09_L055, holds_W09_L056⟩
theorem holds_W09_L095 : L095 W09 := ⟨holds_W09_L093, holds_W09_L094⟩
theorem holds_W09_L120 : L120 W09 := ⟨holds_W09_L024, holds_W09_L012, holds_W09_L013⟩
theorem holds_W09_L126 : L126 W09 := ⟨holds_W09_L009, holds_W09_L012, holds_W09_L015⟩
theorem holds_W09_L128 : L128 W09 := ⟨holds_W09_L075, holds_W09_L076, holds_W09_L012, holds_W09_L015⟩
theorem holds_W09_L131 : L131 W09 := ⟨holds_W09_L040, holds_W09_L055⟩
theorem holds_W09_L133 : L133 W09 := ⟨holds_W09_L036, holds_W09_L024⟩
theorem holds_W09_L134 : L134 W09 := ⟨holds_W09_L036, holds_W09_L012⟩
theorem holds_W09_L136 : L136 W09 := ⟨holds_W09_L036, holds_W09_L037, holds_W09_L038, holds_W09_L039⟩
theorem holds_W09_L142 : L142 W09 := ⟨holds_W09_L009, holds_W09_L024, holds_W09_L055⟩
theorem holds_W10_L003 : L003 W10 := all2_eq_of_bool (fun x y => W10.rPow 2 (x, y)) (fun x y => (x, y)) (by decide)
theorem holds_W10_L005 : L005 W10 := all2_eq_of_bool (fun x y => W10.rPow 4 (x, y)) (fun x y => (x, y)) (by decide)
theorem holds_W10_L006 : L006 W10 := all2_eq_of_bool (fun x y => W10.rPow 6 (x, y)) (fun x y => (x, y)) (by decide)
theorem holds_W10_L012 : L012 W10 := all3_imp_of_bool (fun x y _ => W10.actL x y) (fun x _ z => W10.actL x z) (fun _ y _ => y) (fun _ _ z => z) (by decide)
theorem holds_W10_L013 : L013 W10 := all3_imp_of_bool (fun x _ z => W10.actL x z) (fun _ y z => W10.actL y z) (fun x _ _ => x) (fun _ y _ => y) (by decide)
theorem holds_W10_L014 : L014 W10 := all3_imp_of_bool (fun x y _ => W10.actR x y) (fun x _ z => W10.actR x z) (fun _ y _ => y) (fun _ _ z => z) (by decide)
theorem holds_W10_L015 : L015 W10 := all3_imp_of_bool (fun x _ z => W10.actR x z) (fun _ y z => W10.actR y z) (fun x _ _ => x) (fun _ y _ => y) (by decide)
theorem holds_W10_L020 : L020 W10 := injectiveR_of_bool W10 (by decide)
theorem holds_W10_L066 : L066 W10 := leftFaithful_of_bool W10 (by decide)
theorem holds_W10_L067 : L067 W10 := rightFaithful_of_bool W10 (by decide)
theorem holds_W10_L068 : L068 W10 := irretractable_of_bool W10 (by decide)
theorem holds_W10_L108 : L108 W10 := (maxEntangleRect_iff_rightCancelL_leftCancelR W10).mpr ⟨all3_imp_of_bool (fun x _ z => W10.actL x z) (fun _ y z => W10.actL y z) (fun x _ _ => x) (fun _ y _ => y) (by decide), all3_imp_of_bool (fun x y _ => W10.actR x y) (fun x _ z => W10.actR x z) (fun _ y _ => y) (fun _ _ z => z) (by decide)⟩
theorem holds_W10_L109 : L109 W10 := weakRectRigid_of_bool W10 (by decide)
theorem holds_W10_L110 : L110 W10 := all2_eq_of_bool (fun x y => (W10.rPow 2 (x, y)).1) (fun x y => x) (by decide)
theorem holds_W10_L111 : L111 W10 := all2_eq_of_bool (fun x y => (W10.rPow 2 (x, y)).2) (fun x y => y) (by decide)
theorem holds_W10_L143 : L143 W10 := trivial
theorem holds_W10_L016 : L016 W10 := ⟨holds_W10_L012, holds_W10_L015⟩
theorem holds_W10_L017 : L017 W10 := ⟨holds_W10_L012, holds_W10_L013⟩
theorem holds_W10_L018 : L018 W10 := ⟨holds_W10_L014, holds_W10_L015⟩
theorem holds_W10_L019 : L019 W10 := ⟨holds_W10_L012, holds_W10_L013, holds_W10_L014, holds_W10_L015⟩
theorem holds_W10_L021 : L021 W10 := ⟨holds_W10_L020, holds_W10_L012, holds_W10_L015⟩
theorem holds_W10_L022 : L022 W10 := ⟨holds_W10_L020, holds_W10_L012, holds_W10_L013, holds_W10_L014, holds_W10_L015⟩
theorem holds_W10_L023 : L023 W10 := ⟨holds_W10_L003, holds_W10_L020, holds_W10_L012, holds_W10_L013, holds_W10_L014, holds_W10_L015⟩
theorem holds_W10_L114 : L114 W10 := ⟨holds_W10_L003, holds_W10_L012, holds_W10_L015⟩
theorem holds_W10_L117 : L117 W10 := ⟨holds_W10_L020, holds_W10_L012, holds_W10_L015, holds_W10_L005⟩
theorem holds_W10_L118 : L118 W10 := ⟨holds_W10_L020, holds_W10_L012, holds_W10_L013, holds_W10_L014, holds_W10_L015, holds_W10_L006⟩
theorem holds_W10_L119 : L119 W10 := ⟨holds_W10_L020, holds_W10_L012, holds_W10_L013, holds_W10_L014, holds_W10_L015, holds_W10_L005⟩
theorem holds_W11_L007 : L007 W11 := all2_eq_of_bool (fun x y => W11.rPow 2 (x, y)) (fun x y => W11.rMap (x, y)) (by decide)
theorem holds_W11_L008 : L008 W11 := all2_eq_of_bool (fun x y => W11.actL x y) (fun x y => W11.actR y x) (by decide)
theorem holds_W11_L009 : L009 W11 := all2_eq_of_bool (fun x y => W11.actL x y) (fun x y => W11.actL y x) (by decide)
theorem holds_W11_L010 : L010 W11 := all2_eq_of_bool (fun x y => W11.actR x y) (fun x y => W11.actR y x) (by decide)
theorem holds_W11_L034 : L034 W11 := all2_eq_of_bool (fun x y => W11.actL x x) (fun x y => W11.actL y y) (by decide)
theorem holds_W11_L035 : L035 W11 := all2_eq_of_bool (fun x y => W11.actR x x) (fun x y => W11.actR y y) (by decide)
theorem holds_W11_L036 : L036 W11 := all3_eq_of_bool (fun x y z => W11.actL x (W11.actL y z)) (fun x y z => W11.actL (W11.actL x y) (W11.actL x z)) (by decide)
theorem holds_W11_L037 : L037 W11 := all3_eq_of_bool (fun x y z => W11.actL (W11.actL x y) z) (fun x y z => W11.actL (W11.actL x z) (W11.actL y z)) (by decide)
theorem holds_W11_L038 : L038 W11 := all3_eq_of_bool (fun x y z => W11.actR x (W11.actR y z)) (fun x y z => W11.actR (W11.actR x y) (W11.actR x z)) (by decide)
theorem holds_W11_L039 : L039 W11 := all3_eq_of_bool (fun x y z => W11.actR (W11.actR x y) z) (fun x y z => W11.actR (W11.actR x z) (W11.actR y z)) (by decide)
theorem holds_W11_L048 : L048 W11 := all3_eq_of_bool (fun x y z => W11.actL x z) (fun x y z => W11.actL y z) (by decide)
theorem holds_W11_L049 : L049 W11 := all3_eq_of_bool (fun x y z => W11.actR x y) (fun x y z => W11.actR x z) (by decide)
theorem holds_W11_L060 : L060 W11 := all3_eq_of_bool (fun x y z => W11.actL (W11.actL x y) z) (fun x y z => W11.actL y z) (by decide)
theorem holds_W11_L061 : L061 W11 := all3_eq_of_bool (fun x y z => W11.actR z (W11.actR x y)) (fun x y z => W11.actR z x) (by decide)
theorem holds_W11_L083 : L083 W11 := all2_eq_of_bool (fun x y => W11.actL x y) (fun x y => W11.actR x y) (by decide)
theorem holds_W11_L092 : L092 W11 := all3_eq_of_bool (fun x y z => W11.actR (W11.actL x y) z) (fun x y z => W11.actL (W11.actR x z) y) (by decide)
theorem holds_W11_L096 : L096 W11 := all4_eq_of_bool (fun x y z w => W11.actL x y) (fun x y z w => W11.actL z w) (by decide)
theorem holds_W11_L097 : L097 W11 := all4_eq_of_bool (fun x y z w => W11.actR x y) (fun x y z w => W11.actR z w) (by decide)
theorem holds_W11_L011 : L011 W11 := ⟨holds_W11_L009, holds_W11_L010⟩
theorem holds_W11_L050 : L050 W11 := ⟨holds_W11_L048, holds_W11_L049⟩
theorem holds_W11_L062 : L062 W11 := ⟨holds_W11_L060, holds_W11_L061⟩
theorem holds_W11_L136 : L136 W11 := ⟨holds_W11_L036, holds_W11_L037, holds_W11_L038, holds_W11_L039⟩
theorem holds_W12_L007 : L007 W12 := all2_eq_of_bool (fun x y => W12.rPow 2 (x, y)) (fun x y => W12.rMap (x, y)) (by decide)
theorem holds_W12_L024 : L024 W12 := all1_eq_of_bool (fun x => W12.actL x x) (fun x => x) (by decide)
theorem holds_W12_L028 : L028 W12 := all1_eq_of_bool (fun x => W12.actL (W12.actL x x) (W12.actL x x)) (fun x => x) (by decide)
theorem holds_W12_L029 : L029 W12 := all1_eq_of_bool (fun x => W12.actR (W12.actR x x) (W12.actR x x)) (fun x => x) (by decide)
theorem holds_W12_L030 : L030 W12 := all1_eq_of_bool (fun x => W12.actL (W12.actL x x) (W12.actL x x)) (fun x => W12.actL x x) (by decide)
theorem holds_W12_L032 : L032 W12 := all2_imp_of_bool (fun x => W12.actL x x) (by decide)
theorem holds_W12_L033 : L033 W12 := all2_imp_of_bool (fun x => W12.actR x x) (by decide)
theorem holds_W12_L036 : L036 W12 := all3_eq_of_bool (fun x y z => W12.actL x (W12.actL y z)) (fun x y z => W12.actL (W12.actL x y) (W12.actL x z)) (by decide)
theorem holds_W12_L037 : L037 W12 := all3_eq_of_bool (fun x y z => W12.actL (W12.actL x y) z) (fun x y z => W12.actL (W12.actL x z) (W12.actL y z)) (by decide)
theorem holds_W12_L039 : L039 W12 := all3_eq_of_bool (fun x y z => W12.actR (W12.actR x y) z) (fun x y z => W12.actR (W12.actR x z) (W12.actR y z)) (by decide)
theorem holds_W12_L056 : L056 W12 := all2_eq_of_bool (fun x y => W12.actR (W12.actR x y) y) (fun x y => x) (by decide)
theorem holds_W12_L069 : L069 W12 := all3_eq_of_bool (fun x y z => W12.actL (W12.actL x y) z) (fun x y z => W12.actL x z) (by decide)
theorem holds_W12_L072 : L072 W12 := all3_eq_of_bool (fun x y z => W12.actL (W12.actL x y) z) (fun x y z => W12.actL x (W12.actL y z)) (by decide)
theorem holds_W12_L079 : L079 W12 := all2_eq_of_bool (fun x y => W12.actL x (W12.actL x y)) (fun x y => W12.actL (W12.actL x x) y) (by decide)
theorem holds_W12_L080 : L080 W12 := all2_eq_of_bool (fun x y => W12.actL (W12.actL x y) y) (fun x y => W12.actL x (W12.actL y y)) (by decide)
theorem holds_W12_L081 : L081 W12 := all2_eq_of_bool (fun x y => W12.actL x (W12.actL y x)) (fun x y => W12.actL (W12.actL x y) x) (by decide)
theorem holds_W12_L084 : L084 W12 := all2_eq_of_bool (fun x y => W12.actL x (W12.actR x y)) (fun x y => x) (by decide)
theorem holds_W12_L092 : L092 W12 := all3_eq_of_bool (fun x y z => W12.actR (W12.actL x y) z) (fun x y z => W12.actL (W12.actR x z) y) (by decide)
theorem holds_W12_L094 : L094 W12 := all2_eq_of_bool (fun x y => W12.actR (W12.actR x y) (W12.actL x y)) (fun x y => x) (by decide)
theorem holds_W12_L098 : L098 W12 := all2_eq_of_bool (fun x y => W12.actL x y) (fun x y => x) (by decide)
theorem holds_W12_L100 : L100 W12 := all2_eq_of_bool (fun x y => W12.actL x (W12.actL x y)) (fun x y => W12.actL x y) (by decide)
theorem holds_W12_L106 : L106 W12 := all2_eq_of_bool (fun x y => W12.actL (W12.actL x y) (W12.actL x y)) (fun x y => W12.actL x (W12.actL y y)) (by decide)
theorem holds_W12_L112 : L112 W12 := all2_eq_of_bool (fun x y => (W12.rPow 3 (x, y)).1) (fun x y => x) (by decide)
theorem holds_W12_L137 : L137 W12 := all2_eq_of_bool (fun x y => W12.actL (W12.actL x y) y) (fun x y => W12.actL x y) (by decide)
theorem holds_W12_L139 : L139 W12 := all2_eq_of_bool (fun x y => W12.actL (W12.actL x y) (W12.actR y x)) (fun x y => x) (by decide)
theorem holds_W12_L133 : L133 W12 := ⟨holds_W12_L036, holds_W12_L024⟩
theorem holds_W12_L135 : L135 W12 := ⟨holds_W12_L036, holds_W12_L039⟩
theorem holds_W13_L012 : L012 W13 := all3_imp_of_bool (fun x y _ => W13.actL x y) (fun x _ z => W13.actL x z) (fun _ y _ => y) (fun _ _ z => z) (by decide)
theorem holds_W13_L015 : L015 W13 := all3_imp_of_bool (fun x _ z => W13.actR x z) (fun _ y z => W13.actR y z) (fun x _ _ => x) (fun _ y _ => y) (by decide)
theorem holds_W13_L041 : L041 W13 := all2_eq_of_bool (fun x y => W13.actL x y) (fun x y => y) (by decide)
theorem holds_W13_L058 : L058 W13 := all2_eq_of_bool (fun x y => W13.actL x (W13.actL x (W13.actL x y))) (fun x y => y) (by decide)
theorem holds_W13_L072 : L072 W13 := all3_eq_of_bool (fun x y z => W13.actL (W13.actL x y) z) (fun x y z => W13.actL x (W13.actL y z)) (by decide)
theorem holds_W13_L102 : L102 W13 := all2_eq_of_bool (fun x y => W13.actL (W13.actL x x) y) (fun x y => y) (by decide)
theorem holds_W13_L104 : L104 W13 := all2_eq_of_bool (fun x y => W13.actL x (W13.actL y y)) (fun x y => W13.actL y y) (by decide)
theorem holds_W13_L046 : L046 W13 := ⟨holds_W13_L041, holds_W13_L015⟩
theorem holds_W13_L127 : L127 W13 := ⟨holds_W13_L072, holds_W13_L012, holds_W13_L015⟩
theorem holds_W14_L007 : L007 W14 := all2_eq_of_bool (fun x y => W14.rPow 2 (x, y)) (fun x y => W14.rMap (x, y)) (by decide)
theorem holds_W14_L009 : L009 W14 := all2_eq_of_bool (fun x y => W14.actL x y) (fun x y => W14.actL y x) (by decide)
theorem holds_W14_L010 : L010 W14 := all2_eq_of_bool (fun x y => W14.actR x y) (fun x y => W14.actR y x) (by decide)
theorem holds_W14_L024 : L024 W14 := all1_eq_of_bool (fun x => W14.actL x x) (fun x => x) (by decide)
theorem holds_W14_L025 : L025 W14 := all1_eq_of_bool (fun x => W14.actR x x) (fun x => x) (by decide)
theorem holds_W14_L027 : L027 W14 := all1_eq_of_bool (fun x => W14.actL x x) (fun x => W14.actR x x) (by decide)
theorem holds_W14_L028 : L028 W14 := all1_eq_of_bool (fun x => W14.actL (W14.actL x x) (W14.actL x x)) (fun x => x) (by decide)
theorem holds_W14_L029 : L029 W14 := all1_eq_of_bool (fun x => W14.actR (W14.actR x x) (W14.actR x x)) (fun x => x) (by decide)
theorem holds_W14_L030 : L030 W14 := all1_eq_of_bool (fun x => W14.actL (W14.actL x x) (W14.actL x x)) (fun x => W14.actL x x) (by decide)
theorem holds_W14_L031 : L031 W14 := all1_eq_of_bool (fun x => W14.actR (W14.actR x x) (W14.actR x x)) (fun x => W14.actR x x) (by decide)
theorem holds_W14_L032 : L032 W14 := all2_imp_of_bool (fun x => W14.actL x x) (by decide)
theorem holds_W14_L033 : L033 W14 := all2_imp_of_bool (fun x => W14.actR x x) (by decide)
theorem holds_W14_L036 : L036 W14 := all3_eq_of_bool (fun x y z => W14.actL x (W14.actL y z)) (fun x y z => W14.actL (W14.actL x y) (W14.actL x z)) (by decide)
theorem holds_W14_L037 : L037 W14 := all3_eq_of_bool (fun x y z => W14.actL (W14.actL x y) z) (fun x y z => W14.actL (W14.actL x z) (W14.actL y z)) (by decide)
theorem holds_W14_L038 : L038 W14 := all3_eq_of_bool (fun x y z => W14.actR x (W14.actR y z)) (fun x y z => W14.actR (W14.actR x y) (W14.actR x z)) (by decide)
theorem holds_W14_L039 : L039 W14 := all3_eq_of_bool (fun x y z => W14.actR (W14.actR x y) z) (fun x y z => W14.actR (W14.actR x z) (W14.actR y z)) (by decide)
theorem holds_W14_L052 : L052 W14 := all3_eq_of_bool (fun x y z => W14.actL x (W14.actL y z)) (fun x y z => W14.actL y (W14.actL x z)) (by decide)
theorem holds_W14_L053 : L053 W14 := all3_eq_of_bool (fun x y z => W14.actR (W14.actR z y) x) (fun x y z => W14.actR (W14.actR z x) y) (by decide)
theorem holds_W14_L063 : L063 W14 := all3_eq_of_bool (fun x y z => W14.actL (W14.actL x y) (W14.actL x z)) (fun x y z => W14.actL (W14.actL y x) (W14.actL y z)) (by decide)
theorem holds_W14_L064 : L064 W14 := all3_eq_of_bool (fun x y z => W14.actR (W14.actR z x) (W14.actR y x)) (fun x y z => W14.actR (W14.actR z y) (W14.actR x y)) (by decide)
theorem holds_W14_L072 : L072 W14 := all3_eq_of_bool (fun x y z => W14.actL (W14.actL x y) z) (fun x y z => W14.actL x (W14.actL y z)) (by decide)
theorem holds_W14_L073 : L073 W14 := all3_eq_of_bool (fun x y z => W14.actR (W14.actR x y) z) (fun x y z => W14.actR x (W14.actR y z)) (by decide)
theorem holds_W14_L075 : L075 W14 := all4_eq_of_bool (fun w x y z => W14.actL (W14.actL w x) (W14.actL y z)) (fun w x y z => W14.actL (W14.actL w y) (W14.actL x z)) (by decide)
theorem holds_W14_L076 : L076 W14 := all4_eq_of_bool (fun w x y z => W14.actR (W14.actR w x) (W14.actR y z)) (fun w x y z => W14.actR (W14.actR w y) (W14.actR x z)) (by decide)
theorem holds_W14_L079 : L079 W14 := all2_eq_of_bool (fun x y => W14.actL x (W14.actL x y)) (fun x y => W14.actL (W14.actL x x) y) (by decide)
theorem holds_W14_L080 : L080 W14 := all2_eq_of_bool (fun x y => W14.actL (W14.actL x y) y) (fun x y => W14.actL x (W14.actL y y)) (by decide)
theorem holds_W14_L081 : L081 W14 := all2_eq_of_bool (fun x y => W14.actL x (W14.actL y x)) (fun x y => W14.actL (W14.actL x y) x) (by decide)
theorem holds_W14_L082 : L082 W14 := all2_eq_of_bool (fun x y => W14.actR x (W14.actR y x)) (fun x y => W14.actR (W14.actR x y) x) (by decide)
theorem holds_W14_L084 : L084 W14 := all2_eq_of_bool (fun x y => W14.actL x (W14.actR x y)) (fun x y => x) (by decide)
theorem holds_W14_L085 : L085 W14 := all2_eq_of_bool (fun x y => W14.actR (W14.actL x y) y) (fun x y => y) (by decide)
theorem holds_W14_L088 : L088 W14 := all3_eq_of_bool (fun x y z => W14.actL x (W14.actR y z)) (fun x y z => W14.actR (W14.actL x y) (W14.actL x z)) (by decide)
theorem holds_W14_L089 : L089 W14 := all3_eq_of_bool (fun x y z => W14.actR (W14.actL x y) z) (fun x y z => W14.actL (W14.actR x z) (W14.actR y z)) (by decide)
theorem holds_W14_L100 : L100 W14 := all2_eq_of_bool (fun x y => W14.actL x (W14.actL x y)) (fun x y => W14.actL x y) (by decide)
theorem holds_W14_L101 : L101 W14 := all2_eq_of_bool (fun x y => W14.actR (W14.actR x y) y) (fun x y => W14.actR x y) (by decide)
theorem holds_W14_L106 : L106 W14 := all2_eq_of_bool (fun x y => W14.actL (W14.actL x y) (W14.actL x y)) (fun x y => W14.actL x (W14.actL y y)) (by decide)
theorem holds_W14_L107 : L107 W14 := all2_eq_of_bool (fun x y => W14.actR (W14.actR x y) (W14.actR x y)) (fun x y => W14.actR (W14.actR x x) y) (by decide)
theorem holds_W14_L137 : L137 W14 := all2_eq_of_bool (fun x y => W14.actL (W14.actL x y) y) (fun x y => W14.actL x y) (by decide)
theorem holds_W14_L138 : L138 W14 := all2_eq_of_bool (fun x y => W14.actR x (W14.actR x y)) (fun x y => W14.actR x y) (by decide)
theorem holds_W14_L011 : L011 W14 := ⟨holds_W14_L009, holds_W14_L010⟩
theorem holds_W14_L026 : L026 W14 := ⟨holds_W14_L024, holds_W14_L025⟩
theorem holds_W14_L054 : L054 W14 := ⟨holds_W14_L052, holds_W14_L053⟩
theorem holds_W14_L065 : L065 W14 := ⟨holds_W14_L063, holds_W14_L064⟩
theorem holds_W14_L074 : L074 W14 := ⟨holds_W14_L072, holds_W14_L073⟩
theorem holds_W14_L077 : L077 W14 := ⟨holds_W14_L075, holds_W14_L076⟩
theorem holds_W14_L090 : L090 W14 := ⟨holds_W14_L088, holds_W14_L089⟩
theorem holds_W14_L133 : L133 W14 := ⟨holds_W14_L036, holds_W14_L024⟩
theorem holds_W14_L135 : L135 W14 := ⟨holds_W14_L036, holds_W14_L039⟩
theorem holds_W14_L136 : L136 W14 := ⟨holds_W14_L036, holds_W14_L037, holds_W14_L038, holds_W14_L039⟩
theorem holds_W15_L010 : L010 W15 := all2_eq_of_bool (fun x y => W15.actR x y) (fun x y => W15.actR y x) (by decide)
theorem holds_W15_L012 : L012 W15 := all3_imp_of_bool (fun x y _ => W15.actL x y) (fun x _ z => W15.actL x z) (fun _ y _ => y) (fun _ _ z => z) (by decide)
theorem holds_W15_L014 : L014 W15 := all3_imp_of_bool (fun x y _ => W15.actR x y) (fun x _ z => W15.actR x z) (fun _ y _ => y) (fun _ _ z => z) (by decide)
theorem holds_W15_L015 : L015 W15 := all3_imp_of_bool (fun x _ z => W15.actR x z) (fun _ y z => W15.actR y z) (fun x _ _ => x) (fun _ y _ => y) (by decide)
theorem holds_W15_L024 : L024 W15 := all1_eq_of_bool (fun x => W15.actL x x) (fun x => x) (by decide)
theorem holds_W15_L025 : L025 W15 := all1_eq_of_bool (fun x => W15.actR x x) (fun x => x) (by decide)
theorem holds_W15_L029 : L029 W15 := all1_eq_of_bool (fun x => W15.actR (W15.actR x x) (W15.actR x x)) (fun x => x) (by decide)
theorem holds_W15_L033 : L033 W15 := all2_imp_of_bool (fun x => W15.actR x x) (by decide)
theorem holds_W15_L036 : L036 W15 := all3_eq_of_bool (fun x y z => W15.actL x (W15.actL y z)) (fun x y z => W15.actL (W15.actL x y) (W15.actL x z)) (by decide)
theorem holds_W15_L037 : L037 W15 := all3_eq_of_bool (fun x y z => W15.actL (W15.actL x y) z) (fun x y z => W15.actL (W15.actL x z) (W15.actL y z)) (by decide)
theorem holds_W15_L038 : L038 W15 := all3_eq_of_bool (fun x y z => W15.actR x (W15.actR y z)) (fun x y z => W15.actR (W15.actR x y) (W15.actR x z)) (by decide)
theorem holds_W15_L039 : L039 W15 := all3_eq_of_bool (fun x y z => W15.actR (W15.actR x y) z) (fun x y z => W15.actR (W15.actR x z) (W15.actR y z)) (by decide)
theorem holds_W15_L041 : L041 W15 := all2_eq_of_bool (fun x y => W15.actL x y) (fun x y => y) (by decide)
theorem holds_W15_L055 : L055 W15 := all2_eq_of_bool (fun x y => W15.actL x (W15.actL x y)) (fun x y => y) (by decide)
theorem holds_W15_L056 : L056 W15 := all2_eq_of_bool (fun x y => W15.actR (W15.actR x y) y) (fun x y => x) (by decide)
theorem holds_W15_L072 : L072 W15 := all3_eq_of_bool (fun x y z => W15.actL (W15.actL x y) z) (fun x y z => W15.actL x (W15.actL y z)) (by decide)
theorem holds_W15_L075 : L075 W15 := all4_eq_of_bool (fun w x y z => W15.actL (W15.actL w x) (W15.actL y z)) (fun w x y z => W15.actL (W15.actL w y) (W15.actL x z)) (by decide)
theorem holds_W15_L076 : L076 W15 := all4_eq_of_bool (fun w x y z => W15.actR (W15.actR w x) (W15.actR y z)) (fun w x y z => W15.actR (W15.actR w y) (W15.actR x z)) (by decide)
theorem holds_W15_L082 : L082 W15 := all2_eq_of_bool (fun x y => W15.actR x (W15.actR y x)) (fun x y => W15.actR (W15.actR x y) x) (by decide)
theorem holds_W15_L093 : L093 W15 := all2_eq_of_bool (fun x y => W15.actL (W15.actR x y) (W15.actL x y)) (fun x y => y) (by decide)
theorem holds_W15_L094 : L094 W15 := all2_eq_of_bool (fun x y => W15.actR (W15.actR x y) (W15.actL x y)) (fun x y => x) (by decide)
theorem holds_W15_L112 : L112 W15 := all2_eq_of_bool (fun x y => (W15.rPow 3 (x, y)).1) (fun x y => x) (by decide)
theorem holds_W15_L113 : L113 W15 := all2_eq_of_bool (fun x y => (W15.rPow 3 (x, y)).2) (fun x y => y) (by decide)
theorem holds_W15_L141 : L141 W15 := all2_eq_of_bool (fun x y => W15.actR (W15.actR x y) x) (fun x y => y) (by decide)
theorem holds_W15_L004 : L004 W15 := fun x y => Prod.ext (holds_W15_L112 x y) (holds_W15_L113 x y)
theorem holds_W15_L026 : L026 W15 := ⟨holds_W15_L024, holds_W15_L025⟩
theorem holds_W15_L046 : L046 W15 := ⟨holds_W15_L041, holds_W15_L015⟩
theorem holds_W15_L047 : L047 W15 := ⟨holds_W15_L041, holds_W15_L015, holds_W15_L025⟩
theorem holds_W15_L057 : L057 W15 := ⟨holds_W15_L055, holds_W15_L056⟩
theorem holds_W15_L095 : L095 W15 := ⟨holds_W15_L093, holds_W15_L094⟩
theorem holds_W15_L121 : L121 W15 := ⟨holds_W15_L025, holds_W15_L014, holds_W15_L015⟩
theorem holds_W15_L127 : L127 W15 := ⟨holds_W15_L072, holds_W15_L012, holds_W15_L015⟩
theorem holds_W15_L128 : L128 W15 := ⟨holds_W15_L075, holds_W15_L076, holds_W15_L012, holds_W15_L015⟩
theorem holds_W15_L136 : L136 W15 := ⟨holds_W15_L036, holds_W15_L037, holds_W15_L038, holds_W15_L039⟩
theorem holds_W16_L007 : L007 W16 := all2_eq_of_bool (fun x y => W16.rPow 2 (x, y)) (fun x y => W16.rMap (x, y)) (by decide)
theorem holds_W16_L012 : L012 W16 := all3_imp_of_bool (fun x y _ => W16.actL x y) (fun x _ z => W16.actL x z) (fun _ y _ => y) (fun _ _ z => z) (by decide)
theorem holds_W16_L025 : L025 W16 := all1_eq_of_bool (fun x => W16.actR x x) (fun x => x) (by decide)
theorem holds_W16_L028 : L028 W16 := all1_eq_of_bool (fun x => W16.actL (W16.actL x x) (W16.actL x x)) (fun x => x) (by decide)
theorem holds_W16_L029 : L029 W16 := all1_eq_of_bool (fun x => W16.actR (W16.actR x x) (W16.actR x x)) (fun x => x) (by decide)
theorem holds_W16_L032 : L032 W16 := all2_imp_of_bool (fun x => W16.actL x x) (by decide)
theorem holds_W16_L033 : L033 W16 := all2_imp_of_bool (fun x => W16.actR x x) (by decide)
theorem holds_W16_L036 : L036 W16 := all3_eq_of_bool (fun x y z => W16.actL x (W16.actL y z)) (fun x y z => W16.actL (W16.actL x y) (W16.actL x z)) (by decide)
theorem holds_W16_L038 : L038 W16 := all3_eq_of_bool (fun x y z => W16.actR x (W16.actR y z)) (fun x y z => W16.actR (W16.actR x y) (W16.actR x z)) (by decide)
theorem holds_W16_L039 : L039 W16 := all3_eq_of_bool (fun x y z => W16.actR (W16.actR x y) z) (fun x y z => W16.actR (W16.actR x z) (W16.actR y z)) (by decide)
theorem holds_W16_L055 : L055 W16 := all2_eq_of_bool (fun x y => W16.actL x (W16.actL x y)) (fun x y => y) (by decide)
theorem holds_W16_L070 : L070 W16 := all3_eq_of_bool (fun x y z => W16.actR z (W16.actR x y)) (fun x y z => W16.actR z y) (by decide)
theorem holds_W16_L085 : L085 W16 := all2_eq_of_bool (fun x y => W16.actR (W16.actL x y) y) (fun x y => y) (by decide)
theorem holds_W16_L093 : L093 W16 := all2_eq_of_bool (fun x y => W16.actL (W16.actR x y) (W16.actL x y)) (fun x y => y) (by decide)
theorem holds_W16_L099 : L099 W16 := all2_eq_of_bool (fun x y => W16.actR x y) (fun x y => y) (by decide)
theorem holds_W16_L101 : L101 W16 := all2_eq_of_bool (fun x y => W16.actR (W16.actR x y) y) (fun x y => W16.actR x y) (by decide)
theorem holds_W16_L107 : L107 W16 := all2_eq_of_bool (fun x y => W16.actR (W16.actR x y) (W16.actR x y)) (fun x y => W16.actR (W16.actR x x) y) (by decide)
theorem holds_W16_L113 : L113 W16 := all2_eq_of_bool (fun x y => (W16.rPow 3 (x, y)).2) (fun x y => y) (by decide)
theorem holds_W16_L138 : L138 W16 := all2_eq_of_bool (fun x y => W16.actR x (W16.actR x y)) (fun x y => W16.actR x y) (by decide)
theorem holds_W16_L134 : L134 W16 := ⟨holds_W16_L036, holds_W16_L012⟩
theorem holds_W16_L135 : L135 W16 := ⟨holds_W16_L036, holds_W16_L039⟩
theorem holds_W17_L009 : L009 W17 := all2_eq_of_bool (fun x y => W17.actL x y) (fun x y => W17.actL y x) (by decide)
theorem holds_W17_L012 : L012 W17 := all3_imp_of_bool (fun x y _ => W17.actL x y) (fun x _ z => W17.actL x z) (fun _ y _ => y) (fun _ _ z => z) (by decide)
theorem holds_W17_L015 : L015 W17 := all3_imp_of_bool (fun x _ z => W17.actR x z) (fun _ y z => W17.actR y z) (fun x _ _ => x) (fun _ y _ => y) (by decide)
theorem holds_W17_L032 : L032 W17 := all2_imp_of_bool (fun x => W17.actL x x) (by decide)
theorem holds_W17_L033 : L033 W17 := all2_imp_of_bool (fun x => W17.actR x x) (by decide)
theorem holds_W17_L059 : L059 W17 := all2_eq_of_bool (fun x y => W17.actR (W17.actR (W17.actR x y) y) y) (fun x y => x) (by decide)
theorem holds_W17_L075 : L075 W17 := all4_eq_of_bool (fun w x y z => W17.actL (W17.actL w x) (W17.actL y z)) (fun w x y z => W17.actL (W17.actL w y) (W17.actL x z)) (by decide)
theorem holds_W17_L076 : L076 W17 := all4_eq_of_bool (fun w x y z => W17.actR (W17.actR w x) (W17.actR y z)) (fun w x y z => W17.actR (W17.actR w y) (W17.actR x z)) (by decide)
theorem holds_W17_L081 : L081 W17 := all2_eq_of_bool (fun x y => W17.actL x (W17.actL y x)) (fun x y => W17.actL (W17.actL x y) x) (by decide)
theorem holds_W17_L112 : L112 W17 := all2_eq_of_bool (fun x y => (W17.rPow 3 (x, y)).1) (fun x y => x) (by decide)
theorem holds_W17_L113 : L113 W17 := all2_eq_of_bool (fun x y => (W17.rPow 3 (x, y)).2) (fun x y => y) (by decide)
theorem holds_W17_L140 : L140 W17 := all2_eq_of_bool (fun x y => W17.actL x (W17.actL y x)) (fun x y => y) (by decide)
theorem holds_W17_L004 : L004 W17 := fun x y => Prod.ext (holds_W17_L112 x y) (holds_W17_L113 x y)
theorem holds_W17_L126 : L126 W17 := ⟨holds_W17_L009, holds_W17_L012, holds_W17_L015⟩
theorem holds_W17_L128 : L128 W17 := ⟨holds_W17_L075, holds_W17_L076, holds_W17_L012, holds_W17_L015⟩
theorem holds_W18_L010 : L010 W18 := all2_eq_of_bool (fun x y => W18.actR x y) (fun x y => W18.actR y x) (by decide)
theorem holds_W18_L035 : L035 W18 := all2_eq_of_bool (fun x y => W18.actR x x) (fun x y => W18.actR y y) (by decide)
theorem holds_W18_L036 : L036 W18 := all3_eq_of_bool (fun x y z => W18.actL x (W18.actL y z)) (fun x y z => W18.actL (W18.actL x y) (W18.actL x z)) (by decide)
theorem holds_W18_L037 : L037 W18 := all3_eq_of_bool (fun x y z => W18.actL (W18.actL x y) z) (fun x y z => W18.actL (W18.actL x z) (W18.actL y z)) (by decide)
theorem holds_W18_L038 : L038 W18 := all3_eq_of_bool (fun x y z => W18.actR x (W18.actR y z)) (fun x y z => W18.actR (W18.actR x y) (W18.actR x z)) (by decide)
theorem holds_W18_L039 : L039 W18 := all3_eq_of_bool (fun x y z => W18.actR (W18.actR x y) z) (fun x y z => W18.actR (W18.actR x z) (W18.actR y z)) (by decide)
theorem holds_W18_L072 : L072 W18 := all3_eq_of_bool (fun x y z => W18.actL (W18.actL x y) z) (fun x y z => W18.actL x (W18.actL y z)) (by decide)
theorem holds_W18_L073 : L073 W18 := all3_eq_of_bool (fun x y z => W18.actR (W18.actR x y) z) (fun x y z => W18.actR x (W18.actR y z)) (by decide)
theorem holds_W18_L097 : L097 W18 := all4_eq_of_bool (fun x y z w => W18.actR x y) (fun x y z w => W18.actR z w) (by decide)
theorem holds_W18_L098 : L098 W18 := all2_eq_of_bool (fun x y => W18.actL x y) (fun x y => x) (by decide)
theorem holds_W18_L112 : L112 W18 := all2_eq_of_bool (fun x y => (W18.rPow 3 (x, y)).1) (fun x y => x) (by decide)
theorem holds_W18_L139 : L139 W18 := all2_eq_of_bool (fun x y => W18.actL (W18.actL x y) (W18.actR y x)) (fun x y => x) (by decide)
theorem holds_W18_L074 : L074 W18 := ⟨holds_W18_L072, holds_W18_L073⟩
theorem holds_W18_L136 : L136 W18 := ⟨holds_W18_L036, holds_W18_L037, holds_W18_L038, holds_W18_L039⟩
theorem holds_W19_L003 : L003 W19 := all2_eq_of_bool (fun x y => W19.rPow 2 (x, y)) (fun x y => (x, y)) (by decide)
theorem holds_W19_L012 : L012 W19 := all3_imp_of_bool (fun x y _ => W19.actL x y) (fun x _ z => W19.actL x z) (fun _ y _ => y) (fun _ _ z => z) (by decide)
theorem holds_W19_L015 : L015 W19 := all3_imp_of_bool (fun x _ z => W19.actR x z) (fun _ y z => W19.actR y z) (fun x _ _ => x) (fun _ y _ => y) (by decide)
theorem holds_W19_L036 : L036 W19 := all3_eq_of_bool (fun x y z => W19.actL x (W19.actL y z)) (fun x y z => W19.actL (W19.actL x y) (W19.actL x z)) (by decide)
theorem holds_W19_L048 : L048 W19 := all3_eq_of_bool (fun x y z => W19.actL x z) (fun x y z => W19.actL y z) (by decide)
theorem holds_W19_L049 : L049 W19 := all3_eq_of_bool (fun x y z => W19.actR x y) (fun x y z => W19.actR x z) (by decide)
theorem holds_W19_L058 : L058 W19 := all2_eq_of_bool (fun x y => W19.actL x (W19.actL x (W19.actL x y))) (fun x y => y) (by decide)
theorem holds_W19_L063 : L063 W19 := all3_eq_of_bool (fun x y z => W19.actL (W19.actL x y) (W19.actL x z)) (fun x y z => W19.actL (W19.actL y x) (W19.actL y z)) (by decide)
theorem holds_W19_L075 : L075 W19 := all4_eq_of_bool (fun w x y z => W19.actL (W19.actL w x) (W19.actL y z)) (fun w x y z => W19.actL (W19.actL w y) (W19.actL x z)) (by decide)
theorem holds_W19_L076 : L076 W19 := all4_eq_of_bool (fun w x y z => W19.actR (W19.actR w x) (W19.actR y z)) (fun w x y z => W19.actR (W19.actR w y) (W19.actR x z)) (by decide)
theorem holds_W19_L086 : L086 W19 := all2_eq_of_bool (fun x y => W19.actR (W19.actL x y) x) (fun x y => y) (by decide)
theorem holds_W19_L087 : L087 W19 := all2_eq_of_bool (fun x y => W19.actL y (W19.actR x y)) (fun x y => x) (by decide)
theorem holds_W19_L110 : L110 W19 := all2_eq_of_bool (fun x y => (W19.rPow 2 (x, y)).1) (fun x y => x) (by decide)
theorem holds_W19_L111 : L111 W19 := all2_eq_of_bool (fun x y => (W19.rPow 2 (x, y)).2) (fun x y => y) (by decide)
theorem holds_W19_L051 : L051 W19 := ⟨holds_W19_L048, holds_W19_L049, holds_W19_L003⟩
theorem holds_W19_L128 : L128 W19 := ⟨holds_W19_L075, holds_W19_L076, holds_W19_L012, holds_W19_L015⟩
theorem holds_W19_L129 : L129 W19 := ⟨holds_W19_L063, holds_W19_L003, holds_W19_L012, holds_W19_L015⟩
theorem holds_W19_L134 : L134 W19 := ⟨holds_W19_L036, holds_W19_L012⟩
theorem holds_W20_L007 : L007 W20 := all2_eq_of_bool (fun x y => W20.rPow 2 (x, y)) (fun x y => W20.rMap (x, y)) (by decide)
theorem holds_W20_L024 : L024 W20 := all1_eq_of_bool (fun x => W20.actL x x) (fun x => x) (by decide)
theorem holds_W20_L025 : L025 W20 := all1_eq_of_bool (fun x => W20.actR x x) (fun x => x) (by decide)
theorem holds_W20_L027 : L027 W20 := all1_eq_of_bool (fun x => W20.actL x x) (fun x => W20.actR x x) (by decide)
theorem holds_W20_L028 : L028 W20 := all1_eq_of_bool (fun x => W20.actL (W20.actL x x) (W20.actL x x)) (fun x => x) (by decide)
theorem holds_W20_L029 : L029 W20 := all1_eq_of_bool (fun x => W20.actR (W20.actR x x) (W20.actR x x)) (fun x => x) (by decide)
theorem holds_W20_L032 : L032 W20 := all2_imp_of_bool (fun x => W20.actL x x) (by decide)
theorem holds_W20_L069 : L069 W20 := all3_eq_of_bool (fun x y z => W20.actL (W20.actL x y) z) (fun x y z => W20.actL x z) (by decide)
theorem holds_W20_L079 : L079 W20 := all2_eq_of_bool (fun x y => W20.actL x (W20.actL x y)) (fun x y => W20.actL (W20.actL x x) y) (by decide)
theorem holds_W20_L080 : L080 W20 := all2_eq_of_bool (fun x y => W20.actL (W20.actL x y) y) (fun x y => W20.actL x (W20.actL y y)) (by decide)
theorem holds_W20_L085 : L085 W20 := all2_eq_of_bool (fun x y => W20.actR (W20.actL x y) y) (fun x y => y) (by decide)
theorem holds_W20_L088 : L088 W20 := all3_eq_of_bool (fun x y z => W20.actL x (W20.actR y z)) (fun x y z => W20.actR (W20.actL x y) (W20.actL x z)) (by decide)
theorem holds_W20_L089 : L089 W20 := all3_eq_of_bool (fun x y z => W20.actR (W20.actL x y) z) (fun x y z => W20.actL (W20.actR x z) (W20.actR y z)) (by decide)
theorem holds_W20_L099 : L099 W20 := all2_eq_of_bool (fun x y => W20.actR x y) (fun x y => y) (by decide)
theorem holds_W20_L100 : L100 W20 := all2_eq_of_bool (fun x y => W20.actL x (W20.actL x y)) (fun x y => W20.actL x y) (by decide)
theorem holds_W20_L106 : L106 W20 := all2_eq_of_bool (fun x y => W20.actL (W20.actL x y) (W20.actL x y)) (fun x y => W20.actL x (W20.actL y y)) (by decide)
theorem holds_W20_L113 : L113 W20 := all2_eq_of_bool (fun x y => (W20.rPow 3 (x, y)).2) (fun x y => y) (by decide)
theorem holds_W20_L137 : L137 W20 := all2_eq_of_bool (fun x y => W20.actL (W20.actL x y) y) (fun x y => W20.actL x y) (by decide)
theorem holds_W20_L139 : L139 W20 := all2_eq_of_bool (fun x y => W20.actL (W20.actL x y) (W20.actR y x)) (fun x y => x) (by decide)
theorem holds_W20_L026 : L026 W20 := ⟨holds_W20_L024, holds_W20_L025⟩
theorem holds_W20_L090 : L090 W20 := ⟨holds_W20_L088, holds_W20_L089⟩
theorem holds_W21_L012 : L012 W21 := all3_imp_of_bool (fun x y _ => W21.actL x y) (fun x _ z => W21.actL x z) (fun _ y _ => y) (fun _ _ z => z) (by decide)
theorem holds_W21_L015 : L015 W21 := all3_imp_of_bool (fun x _ z => W21.actR x z) (fun _ y z => W21.actR y z) (fun x _ _ => x) (fun _ y _ => y) (by decide)
theorem holds_W21_L028 : L028 W21 := all1_eq_of_bool (fun x => W21.actL (W21.actL x x) (W21.actL x x)) (fun x => x) (by decide)
theorem holds_W21_L032 : L032 W21 := all2_imp_of_bool (fun x => W21.actL x x) (by decide)
theorem holds_W21_L035 : L035 W21 := all2_eq_of_bool (fun x y => W21.actR x x) (fun x y => W21.actR y y) (by decide)
theorem holds_W21_L036 : L036 W21 := all3_eq_of_bool (fun x y z => W21.actL x (W21.actL y z)) (fun x y z => W21.actL (W21.actL x y) (W21.actL x z)) (by decide)
theorem holds_W21_L055 : L055 W21 := all2_eq_of_bool (fun x y => W21.actL x (W21.actL x y)) (fun x y => y) (by decide)
theorem holds_W21_L059 : L059 W21 := all2_eq_of_bool (fun x y => W21.actR (W21.actR (W21.actR x y) y) y) (fun x y => x) (by decide)
theorem holds_W21_L075 : L075 W21 := all4_eq_of_bool (fun w x y z => W21.actL (W21.actL w x) (W21.actL y z)) (fun w x y z => W21.actL (W21.actL w y) (W21.actL x z)) (by decide)
theorem holds_W21_L076 : L076 W21 := all4_eq_of_bool (fun w x y z => W21.actR (W21.actR w x) (W21.actR y z)) (fun w x y z => W21.actR (W21.actR w y) (W21.actR x z)) (by decide)
theorem holds_W21_L093 : L093 W21 := all2_eq_of_bool (fun x y => W21.actL (W21.actR x y) (W21.actL x y)) (fun x y => y) (by decide)
theorem holds_W21_L094 : L094 W21 := all2_eq_of_bool (fun x y => W21.actR (W21.actR x y) (W21.actL x y)) (fun x y => x) (by decide)
theorem holds_W21_L112 : L112 W21 := all2_eq_of_bool (fun x y => (W21.rPow 3 (x, y)).1) (fun x y => x) (by decide)
theorem holds_W21_L113 : L113 W21 := all2_eq_of_bool (fun x y => (W21.rPow 3 (x, y)).2) (fun x y => y) (by decide)
theorem holds_W21_L004 : L004 W21 := fun x y => Prod.ext (holds_W21_L112 x y) (holds_W21_L113 x y)
theorem holds_W21_L095 : L095 W21 := ⟨holds_W21_L093, holds_W21_L094⟩
theorem holds_W21_L128 : L128 W21 := ⟨holds_W21_L075, holds_W21_L076, holds_W21_L012, holds_W21_L015⟩
theorem holds_W21_L134 : L134 W21 := ⟨holds_W21_L036, holds_W21_L012⟩
theorem holds_W22_L009 : L009 W22 := all2_eq_of_bool (fun x y => W22.actL x y) (fun x y => W22.actL y x) (by decide)
theorem holds_W22_L034 : L034 W22 := all2_eq_of_bool (fun x y => W22.actL x x) (fun x y => W22.actL y y) (by decide)
theorem holds_W22_L036 : L036 W22 := all3_eq_of_bool (fun x y z => W22.actL x (W22.actL y z)) (fun x y z => W22.actL (W22.actL x y) (W22.actL x z)) (by decide)
theorem holds_W22_L037 : L037 W22 := all3_eq_of_bool (fun x y z => W22.actL (W22.actL x y) z) (fun x y z => W22.actL (W22.actL x z) (W22.actL y z)) (by decide)
theorem holds_W22_L038 : L038 W22 := all3_eq_of_bool (fun x y z => W22.actR x (W22.actR y z)) (fun x y z => W22.actR (W22.actR x y) (W22.actR x z)) (by decide)
theorem holds_W22_L039 : L039 W22 := all3_eq_of_bool (fun x y z => W22.actR (W22.actR x y) z) (fun x y z => W22.actR (W22.actR x z) (W22.actR y z)) (by decide)
theorem holds_W22_L096 : L096 W22 := all4_eq_of_bool (fun x y z w => W22.actL x y) (fun x y z w => W22.actL z w) (by decide)
theorem holds_W22_L099 : L099 W22 := all2_eq_of_bool (fun x y => W22.actR x y) (fun x y => y) (by decide)
theorem holds_W22_L113 : L113 W22 := all2_eq_of_bool (fun x y => (W22.rPow 3 (x, y)).2) (fun x y => y) (by decide)
theorem holds_W22_L136 : L136 W22 := ⟨holds_W22_L036, holds_W22_L037, holds_W22_L038, holds_W22_L039⟩
theorem holds_W23_L003 : L003 W23 := all2_eq_of_bool (fun x y => W23.rPow 2 (x, y)) (fun x y => (x, y)) (by decide)
theorem holds_W23_L008 : L008 W23 := all2_eq_of_bool (fun x y => W23.actL x y) (fun x y => W23.actR y x) (by decide)
theorem holds_W23_L012 : L012 W23 := all3_imp_of_bool (fun x y _ => W23.actL x y) (fun x _ z => W23.actL x z) (fun _ y _ => y) (fun _ _ z => z) (by decide)
theorem holds_W23_L015 : L015 W23 := all3_imp_of_bool (fun x _ z => W23.actR x z) (fun _ y z => W23.actR y z) (fun x _ _ => x) (fun _ y _ => y) (by decide)
theorem holds_W23_L024 : L024 W23 := all1_eq_of_bool (fun x => W23.actL x x) (fun x => x) (by decide)
theorem holds_W23_L025 : L025 W23 := all1_eq_of_bool (fun x => W23.actR x x) (fun x => x) (by decide)
theorem holds_W23_L060 : L060 W23 := all3_eq_of_bool (fun x y z => W23.actL (W23.actL x y) z) (fun x y z => W23.actL y z) (by decide)
theorem holds_W23_L061 : L061 W23 := all3_eq_of_bool (fun x y z => W23.actR z (W23.actR x y)) (fun x y z => W23.actR z x) (by decide)
theorem holds_W23_L063 : L063 W23 := all3_eq_of_bool (fun x y z => W23.actL (W23.actL x y) (W23.actL x z)) (fun x y z => W23.actL (W23.actL y x) (W23.actL y z)) (by decide)
theorem holds_W23_L086 : L086 W23 := all2_eq_of_bool (fun x y => W23.actR (W23.actL x y) x) (fun x y => y) (by decide)
theorem holds_W23_L087 : L087 W23 := all2_eq_of_bool (fun x y => W23.actL y (W23.actR x y)) (fun x y => x) (by decide)
theorem holds_W23_L110 : L110 W23 := all2_eq_of_bool (fun x y => (W23.rPow 2 (x, y)).1) (fun x y => x) (by decide)
theorem holds_W23_L111 : L111 W23 := all2_eq_of_bool (fun x y => (W23.rPow 2 (x, y)).2) (fun x y => y) (by decide)
theorem holds_W23_L062 : L062 W23 := ⟨holds_W23_L060, holds_W23_L061⟩
theorem holds_W23_L115 : L115 W23 := ⟨holds_W23_L003, holds_W23_L024, holds_W23_L025, holds_W23_L012, holds_W23_L015⟩
theorem holds_W23_L123 : L123 W23 := ⟨holds_W23_L008, holds_W23_L003⟩
theorem holds_W23_L124 : L124 W23 := ⟨holds_W23_L008, holds_W23_L012, holds_W23_L015⟩
theorem holds_W23_L129 : L129 W23 := ⟨holds_W23_L063, holds_W23_L003, holds_W23_L012, holds_W23_L015⟩
theorem holds_W24_L012 : L012 W24 := all3_imp_of_bool (fun x y _ => W24.actL x y) (fun x _ z => W24.actL x z) (fun _ y _ => y) (fun _ _ z => z) (by decide)
theorem holds_W24_L015 : L015 W24 := all3_imp_of_bool (fun x _ z => W24.actR x z) (fun _ y z => W24.actR y z) (fun x _ _ => x) (fun _ y _ => y) (by decide)
theorem holds_W24_L029 : L029 W24 := all1_eq_of_bool (fun x => W24.actR (W24.actR x x) (W24.actR x x)) (fun x => x) (by decide)
theorem holds_W24_L034 : L034 W24 := all2_eq_of_bool (fun x y => W24.actL x x) (fun x y => W24.actL y y) (by decide)
theorem holds_W24_L056 : L056 W24 := all2_eq_of_bool (fun x y => W24.actR (W24.actR x y) y) (fun x y => x) (by decide)
theorem holds_W24_L058 : L058 W24 := all2_eq_of_bool (fun x y => W24.actL x (W24.actL x (W24.actL x y))) (fun x y => y) (by decide)
theorem holds_W24_L075 : L075 W24 := all4_eq_of_bool (fun w x y z => W24.actL (W24.actL w x) (W24.actL y z)) (fun w x y z => W24.actL (W24.actL w y) (W24.actL x z)) (by decide)
theorem holds_W24_L076 : L076 W24 := all4_eq_of_bool (fun w x y z => W24.actR (W24.actR w x) (W24.actR y z)) (fun w x y z => W24.actR (W24.actR w y) (W24.actR x z)) (by decide)
theorem holds_W24_L093 : L093 W24 := all2_eq_of_bool (fun x y => W24.actL (W24.actR x y) (W24.actL x y)) (fun x y => y) (by decide)
theorem holds_W24_L094 : L094 W24 := all2_eq_of_bool (fun x y => W24.actR (W24.actR x y) (W24.actL x y)) (fun x y => x) (by decide)
theorem holds_W24_L112 : L112 W24 := all2_eq_of_bool (fun x y => (W24.rPow 3 (x, y)).1) (fun x y => x) (by decide)
theorem holds_W24_L113 : L113 W24 := all2_eq_of_bool (fun x y => (W24.rPow 3 (x, y)).2) (fun x y => y) (by decide)
theorem holds_W24_L004 : L004 W24 := fun x y => Prod.ext (holds_W24_L112 x y) (holds_W24_L113 x y)
theorem holds_W24_L095 : L095 W24 := ⟨holds_W24_L093, holds_W24_L094⟩
theorem holds_W24_L128 : L128 W24 := ⟨holds_W24_L075, holds_W24_L076, holds_W24_L012, holds_W24_L015⟩
theorem holds_W25_L009 : L009 W25 := all2_eq_of_bool (fun x y => W25.actL x y) (fun x y => W25.actL y x) (by decide)
theorem holds_W25_L010 : L010 W25 := all2_eq_of_bool (fun x y => W25.actR x y) (fun x y => W25.actR y x) (by decide)
theorem holds_W25_L036 : L036 W25 := all3_eq_of_bool (fun x y z => W25.actL x (W25.actL y z)) (fun x y z => W25.actL (W25.actL x y) (W25.actL x z)) (by decide)
theorem holds_W25_L037 : L037 W25 := all3_eq_of_bool (fun x y z => W25.actL (W25.actL x y) z) (fun x y z => W25.actL (W25.actL x z) (W25.actL y z)) (by decide)
theorem holds_W25_L038 : L038 W25 := all3_eq_of_bool (fun x y z => W25.actR x (W25.actR y z)) (fun x y z => W25.actR (W25.actR x y) (W25.actR x z)) (by decide)
theorem holds_W25_L039 : L039 W25 := all3_eq_of_bool (fun x y z => W25.actR (W25.actR x y) z) (fun x y z => W25.actR (W25.actR x z) (W25.actR y z)) (by decide)
theorem holds_W25_L072 : L072 W25 := all3_eq_of_bool (fun x y z => W25.actL (W25.actL x y) z) (fun x y z => W25.actL x (W25.actL y z)) (by decide)
theorem holds_W25_L073 : L073 W25 := all3_eq_of_bool (fun x y z => W25.actR (W25.actR x y) z) (fun x y z => W25.actR x (W25.actR y z)) (by decide)
theorem holds_W25_L079 : L079 W25 := all2_eq_of_bool (fun x y => W25.actL x (W25.actL x y)) (fun x y => W25.actL (W25.actL x x) y) (by decide)
theorem holds_W25_L080 : L080 W25 := all2_eq_of_bool (fun x y => W25.actL (W25.actL x y) y) (fun x y => W25.actL x (W25.actL y y)) (by decide)
theorem holds_W25_L082 : L082 W25 := all2_eq_of_bool (fun x y => W25.actR x (W25.actR y x)) (fun x y => W25.actR (W25.actR x y) x) (by decide)
theorem holds_W25_L083 : L083 W25 := all2_eq_of_bool (fun x y => W25.actL x y) (fun x y => W25.actR x y) (by decide)
theorem holds_W25_L091 : L091 W25 := all3_eq_of_bool (fun x y z => W25.actR (W25.actL x y) z) (fun x y z => W25.actL x (W25.actR y z)) (by decide)
theorem holds_W25_L092 : L092 W25 := all3_eq_of_bool (fun x y z => W25.actR (W25.actL x y) z) (fun x y z => W25.actL (W25.actR x z) y) (by decide)
theorem holds_W25_L011 : L011 W25 := ⟨holds_W25_L009, holds_W25_L010⟩
theorem holds_W25_L074 : L074 W25 := ⟨holds_W25_L072, holds_W25_L073⟩
theorem holds_W25_L136 : L136 W25 := ⟨holds_W25_L036, holds_W25_L037, holds_W25_L038, holds_W25_L039⟩
theorem holds_W26_L028 : L028 W26 := all1_eq_of_bool (fun x => W26.actL (W26.actL x x) (W26.actL x x)) (fun x => x) (by decide)
theorem holds_W26_L029 : L029 W26 := all1_eq_of_bool (fun x => W26.actR (W26.actR x x) (W26.actR x x)) (fun x => x) (by decide)
theorem holds_W26_L033 : L033 W26 := all2_imp_of_bool (fun x => W26.actR x x) (by decide)
theorem holds_W26_L063 : L063 W26 := all3_eq_of_bool (fun x y z => W26.actL (W26.actL x y) (W26.actL x z)) (fun x y z => W26.actL (W26.actL y x) (W26.actL y z)) (by decide)
theorem holds_W26_L064 : L064 W26 := all3_eq_of_bool (fun x y z => W26.actR (W26.actR z x) (W26.actR y x)) (fun x y z => W26.actR (W26.actR z y) (W26.actR x y)) (by decide)
theorem holds_W26_L086 : L086 W26 := all2_eq_of_bool (fun x y => W26.actR (W26.actL x y) x) (fun x y => y) (by decide)
theorem holds_W26_L087 : L087 W26 := all2_eq_of_bool (fun x y => W26.actL y (W26.actR x y)) (fun x y => x) (by decide)
theorem holds_W26_L091 : L091 W26 := all3_eq_of_bool (fun x y z => W26.actR (W26.actL x y) z) (fun x y z => W26.actL x (W26.actR y z)) (by decide)
theorem holds_W26_L065 : L065 W26 := ⟨holds_W26_L063, holds_W26_L064⟩
theorem holds_W27_L003 : L003 W27 := all2_eq_of_bool (fun x y => W27.rPow 2 (x, y)) (fun x y => (x, y)) (by decide)
theorem holds_W27_L008 : L008 W27 := all2_eq_of_bool (fun x y => W27.actL x y) (fun x y => W27.actR y x) (by decide)
theorem holds_W27_L027 : L027 W27 := all1_eq_of_bool (fun x => W27.actL x x) (fun x => W27.actR x x) (by decide)
theorem holds_W27_L029 : L029 W27 := all1_eq_of_bool (fun x => W27.actR (W27.actR x x) (W27.actR x x)) (fun x => x) (by decide)
theorem holds_W27_L033 : L033 W27 := all2_imp_of_bool (fun x => W27.actR x x) (by decide)
theorem holds_W27_L069 : L069 W27 := all3_eq_of_bool (fun x y z => W27.actL (W27.actL x y) z) (fun x y z => W27.actL x z) (by decide)
theorem holds_W27_L070 : L070 W27 := all3_eq_of_bool (fun x y z => W27.actR z (W27.actR x y)) (fun x y z => W27.actR z y) (by decide)
theorem holds_W27_L084 : L084 W27 := all2_eq_of_bool (fun x y => W27.actL x (W27.actR x y)) (fun x y => x) (by decide)
theorem holds_W27_L085 : L085 W27 := all2_eq_of_bool (fun x y => W27.actR (W27.actL x y) y) (fun x y => y) (by decide)
theorem holds_W27_L093 : L093 W27 := all2_eq_of_bool (fun x y => W27.actL (W27.actR x y) (W27.actL x y)) (fun x y => y) (by decide)
theorem holds_W27_L094 : L094 W27 := all2_eq_of_bool (fun x y => W27.actR (W27.actR x y) (W27.actL x y)) (fun x y => x) (by decide)
theorem holds_W27_L110 : L110 W27 := all2_eq_of_bool (fun x y => (W27.rPow 2 (x, y)).1) (fun x y => x) (by decide)
theorem holds_W27_L111 : L111 W27 := all2_eq_of_bool (fun x y => (W27.rPow 2 (x, y)).2) (fun x y => y) (by decide)
theorem holds_W27_L137 : L137 W27 := all2_eq_of_bool (fun x y => W27.actL (W27.actL x y) y) (fun x y => W27.actL x y) (by decide)
theorem holds_W27_L138 : L138 W27 := all2_eq_of_bool (fun x y => W27.actR x (W27.actR x y)) (fun x y => W27.actR x y) (by decide)
theorem holds_W27_L095 : L095 W27 := ⟨holds_W27_L093, holds_W27_L094⟩
theorem holds_W27_L123 : L123 W27 := ⟨holds_W27_L008, holds_W27_L003⟩
theorem holds_W28_L007 : L007 W28 := all2_eq_of_bool (fun x y => W28.rPow 2 (x, y)) (fun x y => W28.rMap (x, y)) (by decide)
theorem holds_W28_L037 : L037 W28 := all3_eq_of_bool (fun x y z => W28.actL (W28.actL x y) z) (fun x y z => W28.actL (W28.actL x z) (W28.actL y z)) (by decide)
theorem holds_W28_L060 : L060 W28 := all3_eq_of_bool (fun x y z => W28.actL (W28.actL x y) z) (fun x y z => W28.actL y z) (by decide)
theorem holds_W28_L067 : L067 W28 := rightFaithful_of_bool W28 (by decide)
theorem holds_W28_L068 : L068 W28 := irretractable_of_bool W28 (by decide)
theorem holds_W28_L072 : L072 W28 := all3_eq_of_bool (fun x y z => W28.actL (W28.actL x y) z) (fun x y z => W28.actL x (W28.actL y z)) (by decide)
theorem holds_W28_L073 : L073 W28 := all3_eq_of_bool (fun x y z => W28.actR (W28.actR x y) z) (fun x y z => W28.actR x (W28.actR y z)) (by decide)
theorem holds_W28_L081 : L081 W28 := all2_eq_of_bool (fun x y => W28.actL x (W28.actL y x)) (fun x y => W28.actL (W28.actL x y) x) (by decide)
theorem holds_W28_L082 : L082 W28 := all2_eq_of_bool (fun x y => W28.actR x (W28.actR y x)) (fun x y => W28.actR (W28.actR x y) x) (by decide)
theorem holds_W28_L083 : L083 W28 := all2_eq_of_bool (fun x y => W28.actL x y) (fun x y => W28.actR x y) (by decide)
theorem holds_W28_L091 : L091 W28 := all3_eq_of_bool (fun x y z => W28.actR (W28.actL x y) z) (fun x y z => W28.actL x (W28.actR y z)) (by decide)
theorem holds_W28_L100 : L100 W28 := all2_eq_of_bool (fun x y => W28.actL x (W28.actL x y)) (fun x y => W28.actL x y) (by decide)
theorem holds_W28_L104 : L104 W28 := all2_eq_of_bool (fun x y => W28.actL x (W28.actL y y)) (fun x y => W28.actL y y) (by decide)
theorem holds_W28_L074 : L074 W28 := ⟨holds_W28_L072, holds_W28_L073⟩
theorem holds_W29_L008 : L008 W29 := all2_eq_of_bool (fun x y => W29.actL x y) (fun x y => W29.actR y x) (by decide)
theorem holds_W29_L012 : L012 W29 := all3_imp_of_bool (fun x y _ => W29.actL x y) (fun x _ z => W29.actL x z) (fun _ y _ => y) (fun _ _ z => z) (by decide)
theorem holds_W29_L015 : L015 W29 := all3_imp_of_bool (fun x _ z => W29.actR x z) (fun _ y z => W29.actR y z) (fun x _ _ => x) (fun _ y _ => y) (by decide)
theorem holds_W29_L124 : L124 W29 := ⟨holds_W29_L008, holds_W29_L012, holds_W29_L015⟩
theorem holds_W30_L012 : L012 W30 := all3_imp_of_bool (fun x y _ => W30.actL x y) (fun x _ z => W30.actL x z) (fun _ y _ => y) (fun _ _ z => z) (by decide)
theorem holds_W30_L013 : L013 W30 := all3_imp_of_bool (fun x _ z => W30.actL x z) (fun _ y z => W30.actL y z) (fun x _ _ => x) (fun _ y _ => y) (by decide)
theorem holds_W30_L024 : L024 W30 := all1_eq_of_bool (fun x => W30.actL x x) (fun x => x) (by decide)
theorem holds_W30_L040 : L040 W30 := all2_eq_of_bool (fun x y => W30.actR x y) (fun x y => x) (by decide)
theorem holds_W30_L058 : L058 W30 := all2_eq_of_bool (fun x y => W30.actL x (W30.actL x (W30.actL x y))) (fun x y => y) (by decide)
theorem holds_W30_L140 : L140 W30 := all2_eq_of_bool (fun x y => W30.actL x (W30.actL y x)) (fun x y => y) (by decide)
theorem holds_W30_L042 : L042 W30 := ⟨holds_W30_L040, holds_W30_L012⟩
theorem holds_W30_L043 : L043 W30 := ⟨holds_W30_L040, holds_W30_L012, holds_W30_L024⟩
theorem holds_W30_L045 : L045 W30 := ⟨holds_W30_L040, holds_W30_L012, holds_W30_L024, holds_W30_L013⟩
theorem holds_W30_L120 : L120 W30 := ⟨holds_W30_L024, holds_W30_L012, holds_W30_L013⟩
theorem holds_W31_L010 : L010 W31 := all2_eq_of_bool (fun x y => W31.actR x y) (fun x y => W31.actR y x) (by decide)
theorem holds_W31_L058 : L058 W31 := all2_eq_of_bool (fun x y => W31.actL x (W31.actL x (W31.actL x y))) (fun x y => y) (by decide)
theorem holds_W31_L141 : L141 W31 := all2_eq_of_bool (fun x y => W31.actR (W31.actR x y) x) (fun x y => y) (by decide)
theorem holds_W32_L003 : L003 W32 := all2_eq_of_bool (fun x y => W32.rPow 2 (x, y)) (fun x y => (x, y)) (by decide)
theorem holds_W32_L012 : L012 W32 := all3_imp_of_bool (fun x y _ => W32.actL x y) (fun x _ z => W32.actL x z) (fun _ y _ => y) (fun _ _ z => z) (by decide)
theorem holds_W32_L015 : L015 W32 := all3_imp_of_bool (fun x _ z => W32.actR x z) (fun _ y z => W32.actR y z) (fun x _ _ => x) (fun _ y _ => y) (by decide)
theorem holds_W32_L055 : L055 W32 := all2_eq_of_bool (fun x y => W32.actL x (W32.actL x y)) (fun x y => y) (by decide)
theorem holds_W32_L056 : L056 W32 := all2_eq_of_bool (fun x y => W32.actR (W32.actR x y) y) (fun x y => x) (by decide)
theorem holds_W32_L063 : L063 W32 := all3_eq_of_bool (fun x y z => W32.actL (W32.actL x y) (W32.actL x z)) (fun x y z => W32.actL (W32.actL y x) (W32.actL y z)) (by decide)
theorem holds_W32_L110 : L110 W32 := all2_eq_of_bool (fun x y => (W32.rPow 2 (x, y)).1) (fun x y => x) (by decide)
theorem holds_W32_L111 : L111 W32 := all2_eq_of_bool (fun x y => (W32.rPow 2 (x, y)).2) (fun x y => y) (by decide)
theorem holds_W32_L057 : L057 W32 := ⟨holds_W32_L055, holds_W32_L056⟩
theorem holds_W32_L129 : L129 W32 := ⟨holds_W32_L063, holds_W32_L003, holds_W32_L012, holds_W32_L015⟩
theorem holds_W33_L035 : L035 W33 := all2_eq_of_bool (fun x y => W33.actR x x) (fun x y => W33.actR y y) (by decide)
theorem holds_W33_L055 : L055 W33 := all2_eq_of_bool (fun x y => W33.actL x (W33.actL x y)) (fun x y => y) (by decide)
theorem holds_W33_L088 : L088 W33 := all3_eq_of_bool (fun x y z => W33.actL x (W33.actR y z)) (fun x y z => W33.actR (W33.actL x y) (W33.actL x z)) (by decide)
theorem holds_W33_L089 : L089 W33 := all3_eq_of_bool (fun x y z => W33.actR (W33.actL x y) z) (fun x y z => W33.actL (W33.actR x z) (W33.actR y z)) (by decide)
theorem holds_W33_L102 : L102 W33 := all2_eq_of_bool (fun x y => W33.actL (W33.actL x x) y) (fun x y => y) (by decide)
theorem holds_W33_L103 : L103 W33 := all2_eq_of_bool (fun x y => W33.actR x (W33.actR y y)) (fun x y => x) (by decide)
theorem holds_W33_L105 : L105 W33 := all2_eq_of_bool (fun x y => W33.actR (W33.actR x x) y) (fun x y => W33.actR x x) (by decide)
theorem holds_W33_L090 : L090 W33 := ⟨holds_W33_L088, holds_W33_L089⟩
theorem holds_W34_L063 : L063 W34 := all3_eq_of_bool (fun x y z => W34.actL (W34.actL x y) (W34.actL x z)) (fun x y z => W34.actL (W34.actL y x) (W34.actL y z)) (by decide)
theorem holds_W34_L066 : L066 W34 := leftFaithful_of_bool W34 (by decide)
theorem holds_W34_L092 : L092 W34 := all3_eq_of_bool (fun x y z => W34.actR (W34.actL x y) z) (fun x y z => W34.actL (W34.actR x z) y) (by decide)
theorem holds_W34_L101 : L101 W34 := all2_eq_of_bool (fun x y => W34.actR (W34.actR x y) y) (fun x y => W34.actR x y) (by decide)
theorem holds_W35_L012 : L012 W35 := all3_imp_of_bool (fun x y _ => W35.actL x y) (fun x _ z => W35.actL x z) (fun _ y _ => y) (fun _ _ z => z) (by decide)
theorem holds_W35_L024 : L024 W35 := all1_eq_of_bool (fun x => W35.actL x x) (fun x => x) (by decide)
theorem holds_W35_L036 : L036 W35 := all3_eq_of_bool (fun x y z => W35.actL x (W35.actL y z)) (fun x y z => W35.actL (W35.actL x y) (W35.actL x z)) (by decide)
theorem holds_W35_L040 : L040 W35 := all2_eq_of_bool (fun x y => W35.actR x y) (fun x y => x) (by decide)
theorem holds_W35_L055 : L055 W35 := all2_eq_of_bool (fun x y => W35.actL x (W35.actL x y)) (fun x y => y) (by decide)
theorem holds_W35_L056 : L056 W35 := all2_eq_of_bool (fun x y => W35.actR (W35.actR x y) y) (fun x y => x) (by decide)
theorem holds_W35_L132 : L132 W35 := ⟨all2_eq_of_bool (fun x y => W35.actR x y) (fun x _ => x) (by decide), all2_eq_of_bool (fun x y => W35.actL x (W35.actL x (W35.actL x (W35.actL x y)))) (fun _ y => y) (by decide)⟩
theorem holds_W35_L042 : L042 W35 := ⟨holds_W35_L040, holds_W35_L012⟩
theorem holds_W35_L043 : L043 W35 := ⟨holds_W35_L040, holds_W35_L012, holds_W35_L024⟩
theorem holds_W35_L044 : L044 W35 := ⟨holds_W35_L040, holds_W35_L024, holds_W35_L055⟩
theorem holds_W35_L057 : L057 W35 := ⟨holds_W35_L055, holds_W35_L056⟩
theorem holds_W35_L131 : L131 W35 := ⟨holds_W35_L040, holds_W35_L055⟩
theorem holds_W35_L133 : L133 W35 := ⟨holds_W35_L036, holds_W35_L024⟩
theorem holds_W35_L134 : L134 W35 := ⟨holds_W35_L036, holds_W35_L012⟩
theorem holds_W36_L003 : L003 W36 := all2_eq_of_bool (fun x y => W36.rPow 2 (x, y)) (fun x y => (x, y)) (by decide)
theorem holds_W36_L008 : L008 W36 := all2_eq_of_bool (fun x y => W36.actL x y) (fun x y => W36.actR y x) (by decide)
theorem holds_W36_L012 : L012 W36 := all3_imp_of_bool (fun x y _ => W36.actL x y) (fun x _ z => W36.actL x z) (fun _ y _ => y) (fun _ _ z => z) (by decide)
theorem holds_W36_L015 : L015 W36 := all3_imp_of_bool (fun x _ z => W36.actR x z) (fun _ y z => W36.actR y z) (fun x _ _ => x) (fun _ y _ => y) (by decide)
theorem holds_W36_L024 : L024 W36 := all1_eq_of_bool (fun x => W36.actL x x) (fun x => x) (by decide)
theorem holds_W36_L025 : L025 W36 := all1_eq_of_bool (fun x => W36.actR x x) (fun x => x) (by decide)
theorem holds_W36_L055 : L055 W36 := all2_eq_of_bool (fun x y => W36.actL x (W36.actL x y)) (fun x y => y) (by decide)
theorem holds_W36_L056 : L056 W36 := all2_eq_of_bool (fun x y => W36.actR (W36.actR x y) y) (fun x y => x) (by decide)
theorem holds_W36_L063 : L063 W36 := all3_eq_of_bool (fun x y z => W36.actL (W36.actL x y) (W36.actL x z)) (fun x y z => W36.actL (W36.actL y x) (W36.actL y z)) (by decide)
theorem holds_W36_L064 : L064 W36 := all3_eq_of_bool (fun x y z => W36.actR (W36.actR z x) (W36.actR y x)) (fun x y z => W36.actR (W36.actR z y) (W36.actR x y)) (by decide)
theorem holds_W36_L068 : L068 W36 := irretractable_of_bool W36 (by decide)
theorem holds_W36_L086 : L086 W36 := all2_eq_of_bool (fun x y => W36.actR (W36.actL x y) x) (fun x y => y) (by decide)
theorem holds_W36_L087 : L087 W36 := all2_eq_of_bool (fun x y => W36.actL y (W36.actR x y)) (fun x y => x) (by decide)
theorem holds_W36_L107 : L107 W36 := all2_eq_of_bool (fun x y => W36.actR (W36.actR x y) (W36.actR x y)) (fun x y => W36.actR (W36.actR x x) y) (by decide)
theorem holds_W36_L110 : L110 W36 := all2_eq_of_bool (fun x y => (W36.rPow 2 (x, y)).1) (fun x y => x) (by decide)
theorem holds_W36_L111 : L111 W36 := all2_eq_of_bool (fun x y => (W36.rPow 2 (x, y)).2) (fun x y => y) (by decide)
theorem holds_W36_L026 : L026 W36 := ⟨holds_W36_L024, holds_W36_L025⟩
theorem holds_W36_L057 : L057 W36 := ⟨holds_W36_L055, holds_W36_L056⟩
theorem holds_W36_L065 : L065 W36 := ⟨holds_W36_L063, holds_W36_L064⟩
theorem holds_W36_L115 : L115 W36 := ⟨holds_W36_L003, holds_W36_L024, holds_W36_L025, holds_W36_L012, holds_W36_L015⟩
theorem holds_W36_L116 : L116 W36 := ⟨holds_W36_L003, holds_W36_L024, holds_W36_L025, holds_W36_L012, holds_W36_L015, holds_W36_L068⟩
theorem holds_W36_L124 : L124 W36 := ⟨holds_W36_L008, holds_W36_L012, holds_W36_L015⟩
theorem holds_W36_L129 : L129 W36 := ⟨holds_W36_L063, holds_W36_L003, holds_W36_L012, holds_W36_L015⟩
theorem holds_W37_L012 : L012 W37 := all3_imp_of_bool (fun x y _ => W37.actL x y) (fun x _ z => W37.actL x z) (fun _ y _ => y) (fun _ _ z => z) (by decide)
theorem holds_W37_L015 : L015 W37 := all3_imp_of_bool (fun x _ z => W37.actR x z) (fun _ y z => W37.actR y z) (fun x _ _ => x) (fun _ y _ => y) (by decide)
theorem holds_W37_L041 : L041 W37 := all2_eq_of_bool (fun x y => W37.actL x y) (fun x y => y) (by decide)
theorem holds_W37_L072 : L072 W37 := all3_eq_of_bool (fun x y z => W37.actL (W37.actL x y) z) (fun x y z => W37.actL x (W37.actL y z)) (by decide)
theorem holds_W37_L046 : L046 W37 := ⟨holds_W37_L041, holds_W37_L015⟩
theorem holds_W37_L127 : L127 W37 := ⟨holds_W37_L072, holds_W37_L012, holds_W37_L015⟩
theorem holds_W38_L009 : L009 W38 := all2_eq_of_bool (fun x y => W38.actL x y) (fun x y => W38.actL y x) (by decide)
theorem holds_W38_L034 : L034 W38 := all2_eq_of_bool (fun x y => W38.actL x x) (fun x y => W38.actL y y) (by decide)
theorem holds_W38_L096 : L096 W38 := all4_eq_of_bool (fun x y z w => W38.actL x y) (fun x y z w => W38.actL z w) (by decide)
theorem holds_W39_L024 : L024 W39 := all1_eq_of_bool (fun x => W39.actL x x) (fun x => x) (by decide)
theorem holds_W39_L036 : L036 W39 := all3_eq_of_bool (fun x y z => W39.actL x (W39.actL y z)) (fun x y z => W39.actL (W39.actL x y) (W39.actL x z)) (by decide)
theorem holds_W39_L061 : L061 W39 := all3_eq_of_bool (fun x y z => W39.actR z (W39.actR x y)) (fun x y z => W39.actR z x) (by decide)
theorem holds_W39_L084 : L084 W39 := all2_eq_of_bool (fun x y => W39.actL x (W39.actR x y)) (fun x y => x) (by decide)
theorem holds_W39_L139 : L139 W39 := all2_eq_of_bool (fun x y => W39.actL (W39.actL x y) (W39.actR y x)) (fun x y => x) (by decide)
theorem holds_W39_L133 : L133 W39 := ⟨holds_W39_L036, holds_W39_L024⟩
theorem holds_W40_L097 : L097 W40 := all4_eq_of_bool (fun x y z w => W40.actR x y) (fun x y z w => W40.actR z w) (by decide)
theorem holds_W41_L006 : L006 W41 := all2_eq_of_bool (fun x y => W41.rPow 6 (x, y)) (fun x y => (x, y)) (by decide)
theorem holds_W41_L008 : L008 W41 := all2_eq_of_bool (fun x y => W41.actL x y) (fun x y => W41.actR y x) (by decide)
theorem holds_W41_L012 : L012 W41 := all3_imp_of_bool (fun x y _ => W41.actL x y) (fun x _ z => W41.actL x z) (fun _ y _ => y) (fun _ _ z => z) (by decide)
theorem holds_W41_L013 : L013 W41 := all3_imp_of_bool (fun x _ z => W41.actL x z) (fun _ y z => W41.actL y z) (fun x _ _ => x) (fun _ y _ => y) (by decide)
theorem holds_W41_L014 : L014 W41 := all3_imp_of_bool (fun x y _ => W41.actR x y) (fun x _ z => W41.actR x z) (fun _ y _ => y) (fun _ _ z => z) (by decide)
theorem holds_W41_L015 : L015 W41 := all3_imp_of_bool (fun x _ z => W41.actR x z) (fun _ y z => W41.actR y z) (fun x _ _ => x) (fun _ y _ => y) (by decide)
theorem holds_W41_L020 : L020 W41 := cov_CubicBraid_InjectiveR W41 (all2_eq_of_bool (fun x y => W41.rPow 3 (x, y)) (fun x y => (x, y)) (by decide))
theorem holds_W41_L108 : L108 W41 := (maxEntangleRect_iff_rightCancelL_leftCancelR W41).mpr ⟨all3_imp_of_bool (fun x _ z => W41.actL x z) (fun _ y z => W41.actL y z) (fun x _ _ => x) (fun _ y _ => y) (by decide), all3_imp_of_bool (fun x y _ => W41.actR x y) (fun x _ z => W41.actR x z) (fun _ y _ => y) (fun _ _ z => z) (by decide)⟩
theorem holds_W41_L112 : L112 W41 := all2_eq_of_bool (fun x y => (W41.rPow 3 (x, y)).1) (fun x y => x) (by decide)
theorem holds_W41_L113 : L113 W41 := all2_eq_of_bool (fun x y => (W41.rPow 3 (x, y)).2) (fun x y => y) (by decide)
theorem holds_W41_L004 : L004 W41 := fun x y => Prod.ext (holds_W41_L112 x y) (holds_W41_L113 x y)
theorem holds_W41_L019 : L019 W41 := ⟨holds_W41_L012, holds_W41_L013, holds_W41_L014, holds_W41_L015⟩
theorem holds_W41_L022 : L022 W41 := ⟨holds_W41_L020, holds_W41_L012, holds_W41_L013, holds_W41_L014, holds_W41_L015⟩
theorem holds_W41_L118 : L118 W41 := ⟨holds_W41_L020, holds_W41_L012, holds_W41_L013, holds_W41_L014, holds_W41_L015, holds_W41_L006⟩
theorem holds_W41_L124 : L124 W41 := ⟨holds_W41_L008, holds_W41_L012, holds_W41_L015⟩
theorem holds_W41_L125 : L125 W41 := ⟨holds_W41_L008, holds_W41_L020, holds_W41_L012, holds_W41_L013, holds_W41_L014, holds_W41_L015⟩
theorem holds_W42_L038 : L038 W42 := all3_eq_of_bool (fun x y z => W42.actR x (W42.actR y z)) (fun x y z => W42.actR (W42.actR x y) (W42.actR x z)) (by decide)
theorem holds_W42_L083 : L083 W42 := all2_eq_of_bool (fun x y => W42.actL x y) (fun x y => W42.actR x y) (by decide)
theorem holds_W42_L105 : L105 W42 := all2_eq_of_bool (fun x y => W42.actR (W42.actR x x) y) (fun x y => W42.actR x x) (by decide)
theorem holds_W43_L014 : L014 W43 := all3_imp_of_bool (fun x y _ => W43.actR x y) (fun x _ z => W43.actR x z) (fun _ y _ => y) (fun _ _ z => z) (by decide)
theorem holds_W43_L015 : L015 W43 := all3_imp_of_bool (fun x _ z => W43.actR x z) (fun _ y z => W43.actR y z) (fun x _ _ => x) (fun _ y _ => y) (by decide)
theorem holds_W43_L025 : L025 W43 := all1_eq_of_bool (fun x => W43.actR x x) (fun x => x) (by decide)
theorem holds_W43_L041 : L041 W43 := all2_eq_of_bool (fun x y => W43.actL x y) (fun x y => y) (by decide)
theorem holds_W43_L059 : L059 W43 := all2_eq_of_bool (fun x y => W43.actR (W43.actR (W43.actR x y) y) y) (fun x y => x) (by decide)
theorem holds_W43_L141 : L141 W43 := all2_eq_of_bool (fun x y => W43.actR (W43.actR x y) x) (fun x y => y) (by decide)
theorem holds_W43_L047 : L047 W43 := ⟨holds_W43_L041, holds_W43_L015, holds_W43_L025⟩
theorem holds_W43_L121 : L121 W43 := ⟨holds_W43_L025, holds_W43_L014, holds_W43_L015⟩
theorem holds_W44_L009 : L009 W44 := all2_eq_of_bool (fun x y => W44.actL x y) (fun x y => W44.actL y x) (by decide)
theorem holds_W44_L012 : L012 W44 := all3_imp_of_bool (fun x y _ => W44.actL x y) (fun x _ z => W44.actL x z) (fun _ y _ => y) (fun _ _ z => z) (by decide)
theorem holds_W44_L013 : L013 W44 := all3_imp_of_bool (fun x _ z => W44.actL x z) (fun _ y z => W44.actL y z) (fun x _ _ => x) (fun _ y _ => y) (by decide)
theorem holds_W44_L015 : L015 W44 := all3_imp_of_bool (fun x _ z => W44.actR x z) (fun _ y z => W44.actR y z) (fun x _ _ => x) (fun _ y _ => y) (by decide)
theorem holds_W44_L024 : L024 W44 := all1_eq_of_bool (fun x => W44.actL x x) (fun x => x) (by decide)
theorem holds_W44_L040 : L040 W44 := all2_eq_of_bool (fun x y => W44.actR x y) (fun x y => x) (by decide)
theorem holds_W44_L132 : L132 W44 := ⟨all2_eq_of_bool (fun x y => W44.actR x y) (fun x _ => x) (by decide), all2_eq_of_bool (fun x y => W44.actL x (W44.actL x (W44.actL x (W44.actL x y)))) (fun _ y => y) (by decide)⟩
theorem holds_W44_L043 : L043 W44 := ⟨holds_W44_L040, holds_W44_L012, holds_W44_L024⟩
theorem holds_W44_L045 : L045 W44 := ⟨holds_W44_L040, holds_W44_L012, holds_W44_L024, holds_W44_L013⟩
theorem holds_W44_L120 : L120 W44 := ⟨holds_W44_L024, holds_W44_L012, holds_W44_L013⟩
theorem holds_W44_L126 : L126 W44 := ⟨holds_W44_L009, holds_W44_L012, holds_W44_L015⟩
theorem holds_W45_L034 : L034 W45 := all2_eq_of_bool (fun x y => W45.actL x x) (fun x y => W45.actL y y) (by decide)
theorem holds_W45_L059 : L059 W45 := all2_eq_of_bool (fun x y => W45.actR (W45.actR (W45.actR x y) y) y) (fun x y => x) (by decide)
theorem holds_W45_L071 : L071 W45 := all3_eq_of_bool (fun x y z => W45.actL (W45.actR x y) z) (fun x y z => W45.actL x z) (by decide)
theorem holds_W45_L088 : L088 W45 := all3_eq_of_bool (fun x y z => W45.actL x (W45.actR y z)) (fun x y z => W45.actR (W45.actL x y) (W45.actL x z)) (by decide)
theorem holds_W45_L089 : L089 W45 := all3_eq_of_bool (fun x y z => W45.actR (W45.actL x y) z) (fun x y z => W45.actL (W45.actR x z) (W45.actR y z)) (by decide)
theorem holds_W45_L102 : L102 W45 := all2_eq_of_bool (fun x y => W45.actL (W45.actL x x) y) (fun x y => y) (by decide)
theorem holds_W45_L090 : L090 W45 := ⟨holds_W45_L088, holds_W45_L089⟩
theorem holds_W46_L025 : L025 W46 := all1_eq_of_bool (fun x => W46.actR x x) (fun x => x) (by decide)
theorem holds_W46_L079 : L079 W46 := all2_eq_of_bool (fun x y => W46.actL x (W46.actL x y)) (fun x y => W46.actL (W46.actL x x) y) (by decide)
theorem holds_W46_L099 : L099 W46 := all2_eq_of_bool (fun x y => W46.actR x y) (fun x y => y) (by decide)
theorem holds_W47_L003 : L003 W47 := all2_eq_of_bool (fun x y => W47.rPow 2 (x, y)) (fun x y => (x, y)) (by decide)
theorem holds_W47_L012 : L012 W47 := all3_imp_of_bool (fun x y _ => W47.actL x y) (fun x _ z => W47.actL x z) (fun _ y _ => y) (fun _ _ z => z) (by decide)
theorem holds_W47_L015 : L015 W47 := all3_imp_of_bool (fun x _ z => W47.actR x z) (fun _ y z => W47.actR y z) (fun x _ _ => x) (fun _ y _ => y) (by decide)
theorem holds_W47_L024 : L024 W47 := all1_eq_of_bool (fun x => W47.actL x x) (fun x => x) (by decide)
theorem holds_W47_L025 : L025 W47 := all1_eq_of_bool (fun x => W47.actR x x) (fun x => x) (by decide)
theorem holds_W47_L110 : L110 W47 := all2_eq_of_bool (fun x y => (W47.rPow 2 (x, y)).1) (fun x y => x) (by decide)
theorem holds_W47_L111 : L111 W47 := all2_eq_of_bool (fun x y => (W47.rPow 2 (x, y)).2) (fun x y => y) (by decide)
theorem holds_W47_L115 : L115 W47 := ⟨holds_W47_L003, holds_W47_L024, holds_W47_L025, holds_W47_L012, holds_W47_L015⟩
theorem holds_W48_L096 : L096 W48 := all4_eq_of_bool (fun x y z w => W48.actL x y) (fun x y z w => W48.actL z w) (by decide)
theorem holds_W49_L009 : L009 W49 := all2_eq_of_bool (fun x y => W49.actL x y) (fun x y => W49.actL y x) (by decide)
theorem holds_W49_L010 : L010 W49 := all2_eq_of_bool (fun x y => W49.actR x y) (fun x y => W49.actR y x) (by decide)
theorem holds_W49_L011 : L011 W49 := ⟨holds_W49_L009, holds_W49_L010⟩
theorem holds_W50_L098 : L098 W50 := all2_eq_of_bool (fun x y => W50.actL x y) (fun x y => x) (by decide)
theorem holds_W51_L060 : L060 W51 := all3_eq_of_bool (fun x y z => W51.actL (W51.actL x y) z) (fun x y z => W51.actL y z) (by decide)
theorem holds_W51_L061 : L061 W51 := all3_eq_of_bool (fun x y z => W51.actR z (W51.actR x y)) (fun x y z => W51.actR z x) (by decide)
theorem holds_W51_L080 : L080 W51 := all2_eq_of_bool (fun x y => W51.actL (W51.actL x y) y) (fun x y => W51.actL x (W51.actL y y)) (by decide)
theorem holds_W51_L104 : L104 W51 := all2_eq_of_bool (fun x y => W51.actL x (W51.actL y y)) (fun x y => W51.actL y y) (by decide)
theorem holds_W51_L105 : L105 W51 := all2_eq_of_bool (fun x y => W51.actR (W51.actR x x) y) (fun x y => W51.actR x x) (by decide)
theorem holds_W51_L062 : L062 W51 := ⟨holds_W51_L060, holds_W51_L061⟩
theorem holds_W52_L098 : L098 W52 := all2_eq_of_bool (fun x y => W52.actL x y) (fun x y => x) (by decide)
theorem holds_W53_L037 : L037 W53 := all3_eq_of_bool (fun x y z => W53.actL (W53.actL x y) z) (fun x y z => W53.actL (W53.actL x z) (W53.actL y z)) (by decide)
theorem holds_W53_L038 : L038 W53 := all3_eq_of_bool (fun x y z => W53.actR x (W53.actR y z)) (fun x y z => W53.actR (W53.actR x y) (W53.actR x z)) (by decide)
theorem holds_W54_L010 : L010 W54 := all2_eq_of_bool (fun x y => W54.actR x y) (fun x y => W54.actR y x) (by decide)
theorem holds_W54_L097 : L097 W54 := all4_eq_of_bool (fun x y z w => W54.actR x y) (fun x y z w => W54.actR z w) (by decide)
theorem holds_W55_L012 : L012 W55 := all3_imp_of_bool (fun x y _ => W55.actL x y) (fun x _ z => W55.actL x z) (fun _ y _ => y) (fun _ _ z => z) (by decide)
theorem holds_W55_L015 : L015 W55 := all3_imp_of_bool (fun x _ z => W55.actR x z) (fun _ y z => W55.actR y z) (fun x _ _ => x) (fun _ y _ => y) (by decide)
theorem holds_W55_L025 : L025 W55 := all1_eq_of_bool (fun x => W55.actR x x) (fun x => x) (by decide)
theorem holds_W55_L041 : L041 W55 := all2_eq_of_bool (fun x y => W55.actL x y) (fun x y => y) (by decide)
theorem holds_W55_L072 : L072 W55 := all3_eq_of_bool (fun x y z => W55.actL (W55.actL x y) z) (fun x y z => W55.actL x (W55.actL y z)) (by decide)
theorem holds_W55_L046 : L046 W55 := ⟨holds_W55_L041, holds_W55_L015⟩
theorem holds_W55_L047 : L047 W55 := ⟨holds_W55_L041, holds_W55_L015, holds_W55_L025⟩
theorem holds_W55_L127 : L127 W55 := ⟨holds_W55_L072, holds_W55_L012, holds_W55_L015⟩
theorem holds_W56_L009 : L009 W56 := all2_eq_of_bool (fun x y => W56.actL x y) (fun x y => W56.actL y x) (by decide)
theorem holds_W56_L012 : L012 W56 := all3_imp_of_bool (fun x y _ => W56.actL x y) (fun x _ z => W56.actL x z) (fun _ y _ => y) (fun _ _ z => z) (by decide)
theorem holds_W56_L015 : L015 W56 := all3_imp_of_bool (fun x _ z => W56.actR x z) (fun _ y z => W56.actR y z) (fun x _ _ => x) (fun _ y _ => y) (by decide)
theorem holds_W56_L034 : L034 W56 := all2_eq_of_bool (fun x y => W56.actL x x) (fun x y => W56.actL y y) (by decide)
theorem holds_W56_L126 : L126 W56 := ⟨holds_W56_L009, holds_W56_L012, holds_W56_L015⟩
theorem holds_W57_L014 : L014 W57 := all3_imp_of_bool (fun x y _ => W57.actR x y) (fun x _ z => W57.actR x z) (fun _ y _ => y) (fun _ _ z => z) (by decide)
theorem holds_W57_L015 : L015 W57 := all3_imp_of_bool (fun x _ z => W57.actR x z) (fun _ y z => W57.actR y z) (fun x _ _ => x) (fun _ y _ => y) (by decide)
theorem holds_W57_L025 : L025 W57 := all1_eq_of_bool (fun x => W57.actR x x) (fun x => x) (by decide)
theorem holds_W57_L121 : L121 W57 := ⟨holds_W57_L025, holds_W57_L014, holds_W57_L015⟩
theorem holds_W58_L012 : L012 W58 := all3_imp_of_bool (fun x y _ => W58.actL x y) (fun x _ z => W58.actL x z) (fun _ y _ => y) (fun _ _ z => z) (by decide)
theorem holds_W58_L040 : L040 W58 := all2_eq_of_bool (fun x y => W58.actR x y) (fun x y => x) (by decide)
theorem holds_W58_L042 : L042 W58 := ⟨holds_W58_L040, holds_W58_L012⟩
theorem holds_W59_L035 : L035 W59 := all2_eq_of_bool (fun x y => W59.actR x x) (fun x y => W59.actR y y) (by decide)
theorem holds_W60_L086 : L086 W60 := all2_eq_of_bool (fun x y => W60.actR (W60.actL x y) x) (fun x y => y) (by decide)
theorem holds_W60_L087 : L087 W60 := all2_eq_of_bool (fun x y => W60.actL y (W60.actR x y)) (fun x y => x) (by decide)
theorem holds_W61_L058 : L058 W61 := all2_eq_of_bool (fun x y => W61.actL x (W61.actL x (W61.actL x y))) (fun x y => y) (by decide)
theorem holds_W62_L102 : L102 W62 := all2_eq_of_bool (fun x y => W62.actL (W62.actL x x) y) (fun x y => y) (by decide)
theorem holds_W63_L012 : L012 W63 := all3_imp_of_bool (fun x y _ => W63.actL x y) (fun x _ z => W63.actL x z) (fun _ y _ => y) (fun _ _ z => z) (by decide)
theorem holds_W63_L036 : L036 W63 := all3_eq_of_bool (fun x y z => W63.actL x (W63.actL y z)) (fun x y z => W63.actL (W63.actL x y) (W63.actL x z)) (by decide)
theorem holds_W63_L085 : L085 W63 := all2_eq_of_bool (fun x y => W63.actR (W63.actL x y) y) (fun x y => y) (by decide)
theorem holds_W63_L134 : L134 W63 := ⟨holds_W63_L036, holds_W63_L012⟩
theorem holds_W64_L005 : L005 W64 := all2_eq_of_bool (fun x y => W64.rPow 4 (x, y)) (fun x y => (x, y)) (by decide)
theorem holds_W64_L012 : L012 W64 := all3_imp_of_bool (fun x y _ => W64.actL x y) (fun x _ z => W64.actL x z) (fun _ y _ => y) (fun _ _ z => z) (by decide)
theorem holds_W64_L013 : L013 W64 := all3_imp_of_bool (fun x _ z => W64.actL x z) (fun _ y z => W64.actL y z) (fun x _ _ => x) (fun _ y _ => y) (by decide)
theorem holds_W64_L014 : L014 W64 := all3_imp_of_bool (fun x y _ => W64.actR x y) (fun x _ z => W64.actR x z) (fun _ y _ => y) (fun _ _ z => z) (by decide)
theorem holds_W64_L015 : L015 W64 := all3_imp_of_bool (fun x _ z => W64.actR x z) (fun _ y z => W64.actR y z) (fun x _ _ => x) (fun _ y _ => y) (by decide)
theorem holds_W64_L020 : L020 W64 := order9_noninvolutive_twoUnitary_spectra.2.1.1
theorem holds_W64_L108 : L108 W64 := (maxEntangleRect_iff_rightCancelL_leftCancelR W64).mpr ⟨all3_imp_of_bool (fun x _ z => W64.actL x z) (fun _ y z => W64.actL y z) (fun x _ _ => x) (fun _ y _ => y) (by decide), all3_imp_of_bool (fun x y _ => W64.actR x y) (fun x _ z => W64.actR x z) (fun _ y _ => y) (fun _ _ z => z) (by decide)⟩
theorem holds_W64_L019 : L019 W64 := ⟨holds_W64_L012, holds_W64_L013, holds_W64_L014, holds_W64_L015⟩
theorem holds_W64_L022 : L022 W64 := ⟨holds_W64_L020, holds_W64_L012, holds_W64_L013, holds_W64_L014, holds_W64_L015⟩
theorem holds_W64_L119 : L119 W64 := ⟨holds_W64_L020, holds_W64_L012, holds_W64_L013, holds_W64_L014, holds_W64_L015, holds_W64_L005⟩
theorem holds_W65_L132 : L132 W65 := ⟨all2_eq_of_bool (fun x y => W65.actR x y) (fun x _ => x) (by decide), all2_eq_of_bool (fun x y => W65.actL x (W65.actL x (W65.actL x (W65.actL x y)))) (fun _ y => y) (by decide)⟩
theorem holds_W66_L024 : L024 W66 := all1_eq_of_bool (fun x => W66.actL x x) (fun x => x) (by decide)
theorem holds_W66_L040 : L040 W66 := all2_eq_of_bool (fun x y => W66.actR x y) (fun x y => x) (by decide)
theorem holds_W66_L055 : L055 W66 := all2_eq_of_bool (fun x y => W66.actL x (W66.actL x y)) (fun x y => y) (by decide)
theorem holds_W66_L044 : L044 W66 := ⟨holds_W66_L040, holds_W66_L024, holds_W66_L055⟩
theorem holds_W67_L008 : L008 W67 := all2_eq_of_bool (fun x y => W67.actL x y) (fun x y => W67.actR y x) (by decide)
theorem holds_W67_L012 : L012 W67 := all3_imp_of_bool (fun x y _ => W67.actL x y) (fun x _ z => W67.actL x z) (fun _ y _ => y) (fun _ _ z => z) (by decide)
theorem holds_W67_L015 : L015 W67 := all3_imp_of_bool (fun x _ z => W67.actR x z) (fun _ y z => W67.actR y z) (fun x _ _ => x) (fun _ y _ => y) (by decide)
theorem holds_W67_L124 : L124 W67 := ⟨holds_W67_L008, holds_W67_L012, holds_W67_L015⟩
theorem holds_W68_L139 : L139 W68 := all2_eq_of_bool (fun x y => W68.actL (W68.actL x y) (W68.actR y x)) (fun x y => x) (by decide)
theorem holds_W69_L060 : L060 W69 := all3_eq_of_bool (fun x y z => W69.actL (W69.actL x y) z) (fun x y z => W69.actL y z) (by decide)
theorem holds_W69_L061 : L061 W69 := all3_eq_of_bool (fun x y z => W69.actR z (W69.actR x y)) (fun x y z => W69.actR z x) (by decide)
theorem holds_W69_L062 : L062 W69 := ⟨holds_W69_L060, holds_W69_L061⟩
theorem holds_W70_L009 : L009 W70 := all2_eq_of_bool (fun x y => W70.actL x y) (fun x y => W70.actL y x) (by decide)
theorem holds_W71_L010 : L010 W71 := all2_eq_of_bool (fun x y => W71.actR x y) (fun x y => W71.actR y x) (by decide)
theorem holds_W72_L103 : L103 W72 := all2_eq_of_bool (fun x y => W72.actR x (W72.actR y y)) (fun x y => x) (by decide)
theorem holds_W73_L103 : L103 W73 := all2_eq_of_bool (fun x y => W73.actR x (W73.actR y y)) (fun x y => x) (by decide)
theorem holds_W74_L009 : L009 W74 := all2_eq_of_bool (fun x y => W74.actL x y) (fun x y => W74.actL y x) (by decide)
theorem holds_W74_L012 : L012 W74 := all3_imp_of_bool (fun x y _ => W74.actL x y) (fun x _ z => W74.actL x z) (fun _ y _ => y) (fun _ _ z => z) (by decide)
theorem holds_W74_L015 : L015 W74 := all3_imp_of_bool (fun x _ z => W74.actR x z) (fun _ y z => W74.actR y z) (fun x _ _ => x) (fun _ y _ => y) (by decide)
theorem holds_W74_L126 : L126 W74 := ⟨holds_W74_L009, holds_W74_L012, holds_W74_L015⟩
theorem holds_W75_L113 : L113 W75 := all2_eq_of_bool (fun x y => (W75.rPow 3 (x, y)).2) (fun x y => y) (by decide)
theorem holds_W76_L112 : L112 W76 := all2_eq_of_bool (fun x y => (W76.rPow 3 (x, y)).1) (fun x y => x) (by decide)

end YBLattice
