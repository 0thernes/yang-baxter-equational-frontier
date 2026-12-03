/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue

Kernel-checked concrete 1-tuple refutation lemmas `not_holds_Wkk_Ljjj : ¬ Ljjj Wkk`
for the minimal separating witness bank.
-/
module

public import YBLattice.WitnessDefs

@[expose] public section

namespace YBLattice

theorem not_holds_W00_L000 : ¬ L000 W00 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W00_L002 : ¬ L002 W00 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W00_L009 : ¬ L009 W00 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W00_L010 : ¬ L010 W00 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W00_L011 : ¬ L011 W00 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W00_L012 : ¬ L012 W00 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide); revert h0; decide
theorem not_holds_W00_L015 : ¬ L015 W00 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide); revert h0; decide
theorem not_holds_W00_L016 : ¬ L016 W00 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide); revert h0; decide) (h.1)
theorem not_holds_W00_L017 : ¬ L017 W00 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide); revert h0; decide) (h.1)
theorem not_holds_W00_L018 : ¬ L018 W00 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide); revert h0; decide) (h.2)
theorem not_holds_W00_L019 : ¬ L019 W00 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide); revert h0; decide) (h.1)
theorem not_holds_W00_L021 : ¬ L021 W00 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide); revert h0; decide) (h.2.1)
theorem not_holds_W00_L022 : ¬ L022 W00 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide); revert h0; decide) (h.2.1)
theorem not_holds_W00_L023 : ¬ L023 W00 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide); revert h0; decide) (h.2.2.1)
theorem not_holds_W00_L034 : ¬ L034 W00 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W00_L035 : ¬ L035 W00 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W00_L040 : ¬ L040 W00 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W00_L041 : ¬ L041 W00 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W00_L042 : ¬ L042 W00 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W00_L043 : ¬ L043 W00 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W00_L044 : ¬ L044 W00 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W00_L045 : ¬ L045 W00 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W00_L046 : ¬ L046 W00 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W00_L047 : ¬ L047 W00 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W00_L048 : ¬ L048 W00 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W00_L049 : ¬ L049 W00 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W00_L050 : ¬ L050 W00 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W00_L051 : ¬ L051 W00 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W00_L052 : ¬ L052 W00 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W00_L053 : ¬ L053 W00 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W00_L054 : ¬ L054 W00 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W00_L055 : ¬ L055 W00 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W00_L056 : ¬ L056 W00 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W00_L057 : ¬ L057 W00 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W00_L058 : ¬ L058 W00 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W00_L059 : ¬ L059 W00 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W00_L060 : ¬ L060 W00 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W00_L061 : ¬ L061 W00 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W00_L062 : ¬ L062 W00 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W00_L063 : ¬ L063 W00 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W00_L064 : ¬ L064 W00 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W00_L065 : ¬ L065 W00 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W00_L071 : ¬ L071 W00 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W00_L083 : ¬ L083 W00 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W00_L086 : ¬ L086 W00 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W00_L087 : ¬ L087 W00 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W00_L091 : ¬ L091 W00 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W00_L096 : ¬ L096 W00 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W00_L097 : ¬ L097 W00 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W00_L102 : ¬ L102 W00 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W00_L103 : ¬ L103 W00 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W00_L104 : ¬ L104 W00 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W00_L105 : ¬ L105 W00 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W00_L114 : ¬ L114 W00 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide); revert h0; decide) (h.2.1)
theorem not_holds_W00_L115 : ¬ L115 W00 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide); revert h0; decide) (h.2.2.2.1)
theorem not_holds_W00_L116 : ¬ L116 W00 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide); revert h0; decide) (h.2.2.2.1)
theorem not_holds_W00_L117 : ¬ L117 W00 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide); revert h0; decide) (h.2.1)
theorem not_holds_W00_L118 : ¬ L118 W00 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide); revert h0; decide) (h.2.1)
theorem not_holds_W00_L119 : ¬ L119 W00 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide); revert h0; decide) (h.2.1)
theorem not_holds_W00_L120 : ¬ L120 W00 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide); revert h0; decide) (h.2.1)
theorem not_holds_W00_L121 : ¬ L121 W00 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide); revert h0; decide) (h.2.2)
theorem not_holds_W00_L122 : ¬ L122 W00 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide); revert h0; decide) (h.2.2.2.1)
theorem not_holds_W00_L124 : ¬ L124 W00 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide); revert h0; decide) (h.2.1)
theorem not_holds_W00_L125 : ¬ L125 W00 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide); revert h0; decide) (h.2.2.1)
theorem not_holds_W00_L126 : ¬ L126 W00 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W00_L127 : ¬ L127 W00 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide); revert h0; decide) (h.2.1)
theorem not_holds_W00_L128 : ¬ L128 W00 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide); revert h0; decide) (h.2.2.1)
theorem not_holds_W00_L129 : ¬ L129 W00 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W00_L130 : ¬ L130 W00 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W00_L131 : ¬ L131 W00 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W00_L132 : ¬ L132 W00 := fun h => by have h0 := h.1 ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W00_L134 : ¬ L134 W00 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide); revert h0; decide) (h.2)
theorem not_holds_W00_L140 : ¬ L140 W00 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W00_L141 : ¬ L141 W00 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W00_L142 : ¬ L142 W00 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W01_L000 : ¬ L000 W01 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W01_L001 : ¬ L001 W01 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W01_L002 : ¬ L002 W01 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W01_L003 : ¬ L003 W01 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W01_L004 : ¬ L004 W01 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W01_L006 : ¬ L006 W01 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W01_L007 : ¬ L007 W01 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W01_L008 : ¬ L008 W01 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W01_L009 : ¬ L009 W01 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W01_L010 : ¬ L010 W01 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W01_L011 : ¬ L011 W01 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W01_L013 : ¬ L013 W01 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide); revert h0; decide
theorem not_holds_W01_L014 : ¬ L014 W01 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide); revert h0; decide
theorem not_holds_W01_L017 : ¬ L017 W01 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide); revert h0; decide) (h.2)
theorem not_holds_W01_L018 : ¬ L018 W01 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide); revert h0; decide) (h.1)
theorem not_holds_W01_L019 : ¬ L019 W01 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide); revert h0; decide) (h.2.1)
theorem not_holds_W01_L022 : ¬ L022 W01 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide); revert h0; decide) (h.2.2.1)
theorem not_holds_W01_L023 : ¬ L023 W01 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W01_L024 : ¬ L024 W01 := fun h => by have h0 := h ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W01_L026 : ¬ L026 W01 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W01_L027 : ¬ L027 W01 := fun h => by have h0 := h ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W01_L030 : ¬ L030 W01 := fun h => by have h0 := h ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W01_L034 : ¬ L034 W01 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W01_L035 : ¬ L035 W01 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W01_L037 : ¬ L037 W01 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W01_L041 : ¬ L041 W01 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W01_L043 : ¬ L043 W01 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩; revert h0; decide) (h.2.2)
theorem not_holds_W01_L044 : ¬ L044 W01 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩; revert h0; decide) (h.2.1)
theorem not_holds_W01_L045 : ¬ L045 W01 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩; revert h0; decide) (h.2.2.1)
theorem not_holds_W01_L046 : ¬ L046 W01 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W01_L047 : ¬ L047 W01 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W01_L051 : ¬ L051 W01 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.2.2)
theorem not_holds_W01_L058 : ¬ L058 W01 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W01_L066 : ¬ L066 W01 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ (all1_eq_of_bool (fun z => W01.actL ⟨0, by decide⟩ z) (fun z => W01.actL ⟨1, by decide⟩ z) (by decide)); revert h0; decide
theorem not_holds_W01_L067 : ¬ L067 W01 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ (all1_eq_of_bool (fun z => W01.actR z ⟨0, by decide⟩) (fun z => W01.actR z ⟨1, by decide⟩) (by decide)); revert h0; decide
theorem not_holds_W01_L068 : ¬ L068 W01 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ (all1_eq_of_bool (fun z => W01.actL ⟨0, by decide⟩ z) (fun z => W01.actL ⟨1, by decide⟩ z) (by decide)) (all1_eq_of_bool (fun z => W01.actR z ⟨0, by decide⟩) (fun z => W01.actR z ⟨1, by decide⟩) (by decide)); revert h0; decide
theorem not_holds_W01_L072 : ¬ L072 W01 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W01_L074 : ¬ L074 W01 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W01_L079 : ¬ L079 W01 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W01_L080 : ¬ L080 W01 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W01_L081 : ¬ L081 W01 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W01_L083 : ¬ L083 W01 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W01_L084 : ¬ L084 W01 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W01_L085 : ¬ L085 W01 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W01_L086 : ¬ L086 W01 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W01_L087 : ¬ L087 W01 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W01_L096 : ¬ L096 W01 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W01_L097 : ¬ L097 W01 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W01_L098 : ¬ L098 W01 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W01_L099 : ¬ L099 W01 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W01_L100 : ¬ L100 W01 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W01_L102 : ¬ L102 W01 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W01_L104 : ¬ L104 W01 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W01_L108 : ¬ L108 W01 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide) (by decide) (by decide); revert h0; decide
theorem not_holds_W01_L109 : ¬ L109 W01 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide) (by decide) (by decide); revert h0; decide
theorem not_holds_W01_L110 : ¬ L110 W01 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W01_L111 : ¬ L111 W01 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W01_L112 : ¬ L112 W01 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W01_L113 : ¬ L113 W01 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W01_L114 : ¬ L114 W01 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W01_L115 : ¬ L115 W01 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W01_L116 : ¬ L116 W01 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W01_L118 : ¬ L118 W01 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide); revert h0; decide) (h.2.2.1)
theorem not_holds_W01_L119 : ¬ L119 W01 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide); revert h0; decide) (h.2.2.1)
theorem not_holds_W01_L120 : ¬ L120 W01 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W01_L121 : ¬ L121 W01 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide); revert h0; decide) (h.2.1)
theorem not_holds_W01_L122 : ¬ L122 W01 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W01_L123 : ¬ L123 W01 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W01_L124 : ¬ L124 W01 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W01_L125 : ¬ L125 W01 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W01_L126 : ¬ L126 W01 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W01_L127 : ¬ L127 W01 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W01_L129 : ¬ L129 W01 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.2.1)
theorem not_holds_W01_L130 : ¬ L130 W01 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.2.2.1)
theorem not_holds_W01_L133 : ¬ L133 W01 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩; revert h0; decide) (h.2)
theorem not_holds_W01_L136 : ¬ L136 W01 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.2.1)
theorem not_holds_W01_L139 : ¬ L139 W01 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W01_L140 : ¬ L140 W01 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W01_L141 : ¬ L141 W01 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W01_L142 : ¬ L142 W01 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W02_L000 : ¬ L000 W02 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W02_L001 : ¬ L001 W02 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W02_L002 : ¬ L002 W02 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W02_L003 : ¬ L003 W02 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W02_L004 : ¬ L004 W02 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W02_L005 : ¬ L005 W02 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W02_L006 : ¬ L006 W02 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W02_L008 : ¬ L008 W02 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W02_L012 : ¬ L012 W02 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide); revert h0; decide
theorem not_holds_W02_L013 : ¬ L013 W02 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide); revert h0; decide
theorem not_holds_W02_L016 : ¬ L016 W02 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide); revert h0; decide) (h.1)
theorem not_holds_W02_L017 : ¬ L017 W02 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide); revert h0; decide) (h.1)
theorem not_holds_W02_L019 : ¬ L019 W02 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide); revert h0; decide) (h.1)
theorem not_holds_W02_L020 : ¬ L020 W02 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide); revert h0; decide
theorem not_holds_W02_L021 : ¬ L021 W02 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide); revert h0; decide) (h.1)
theorem not_holds_W02_L022 : ¬ L022 W02 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide); revert h0; decide) (h.1)
theorem not_holds_W02_L023 : ¬ L023 W02 := fun h => (fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W02_L024 : ¬ L024 W02 := fun h => by have h0 := h ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W02_L025 : ¬ L025 W02 := fun h => by have h0 := h ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W02_L026 : ¬ L026 W02 := fun h => (fun h => by have h0 := h ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W02_L028 : ¬ L028 W02 := fun h => by have h0 := h ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W02_L029 : ¬ L029 W02 := fun h => by have h0 := h ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W02_L032 : ¬ L032 W02 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide); revert h0; decide
theorem not_holds_W02_L033 : ¬ L033 W02 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide); revert h0; decide
theorem not_holds_W02_L038 : ¬ L038 W02 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W02_L039 : ¬ L039 W02 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W02_L040 : ¬ L040 W02 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W02_L041 : ¬ L041 W02 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W02_L042 : ¬ L042 W02 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W02_L043 : ¬ L043 W02 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W02_L044 : ¬ L044 W02 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W02_L045 : ¬ L045 W02 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W02_L046 : ¬ L046 W02 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W02_L047 : ¬ L047 W02 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W02_L049 : ¬ L049 W02 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W02_L050 : ¬ L050 W02 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.2)
theorem not_holds_W02_L051 : ¬ L051 W02 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.2.1)
theorem not_holds_W02_L055 : ¬ L055 W02 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W02_L057 : ¬ L057 W02 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W02_L058 : ¬ L058 W02 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W02_L059 : ¬ L059 W02 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W02_L061 : ¬ L061 W02 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W02_L062 : ¬ L062 W02 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.2)
theorem not_holds_W02_L064 : ¬ L064 W02 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W02_L065 : ¬ L065 W02 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.2)
theorem not_holds_W02_L066 : ¬ L066 W02 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ (all1_eq_of_bool (fun z => W02.actL ⟨0, by decide⟩ z) (fun z => W02.actL ⟨1, by decide⟩ z) (by decide)); revert h0; decide
theorem not_holds_W02_L070 : ¬ L070 W02 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W02_L083 : ¬ L083 W02 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W02_L084 : ¬ L084 W02 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W02_L086 : ¬ L086 W02 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W02_L087 : ¬ L087 W02 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W02_L089 : ¬ L089 W02 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W02_L090 : ¬ L090 W02 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.2)
theorem not_holds_W02_L091 : ¬ L091 W02 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W02_L092 : ¬ L092 W02 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W02_L093 : ¬ L093 W02 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W02_L094 : ¬ L094 W02 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W02_L095 : ¬ L095 W02 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W02_L097 : ¬ L097 W02 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W02_L098 : ¬ L098 W02 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W02_L099 : ¬ L099 W02 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W02_L101 : ¬ L101 W02 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W02_L102 : ¬ L102 W02 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W02_L105 : ¬ L105 W02 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W02_L107 : ¬ L107 W02 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W02_L108 : ¬ L108 W02 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide) (by decide) (by decide); revert h0; decide
theorem not_holds_W02_L110 : ¬ L110 W02 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W02_L111 : ¬ L111 W02 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W02_L112 : ¬ L112 W02 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W02_L113 : ¬ L113 W02 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W02_L114 : ¬ L114 W02 := fun h => (fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W02_L115 : ¬ L115 W02 := fun h => (fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W02_L116 : ¬ L116 W02 := fun h => (fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W02_L117 : ¬ L117 W02 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide); revert h0; decide) (h.1)
theorem not_holds_W02_L118 : ¬ L118 W02 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide); revert h0; decide) (h.1)
theorem not_holds_W02_L119 : ¬ L119 W02 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide); revert h0; decide) (h.1)
theorem not_holds_W02_L120 : ¬ L120 W02 := fun h => (fun h => by have h0 := h ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W02_L121 : ¬ L121 W02 := fun h => (fun h => by have h0 := h ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W02_L122 : ¬ L122 W02 := fun h => (fun h => by have h0 := h ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W02_L123 : ¬ L123 W02 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W02_L124 : ¬ L124 W02 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W02_L125 : ¬ L125 W02 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W02_L126 : ¬ L126 W02 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide); revert h0; decide) (h.2.1)
theorem not_holds_W02_L127 : ¬ L127 W02 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide); revert h0; decide) (h.2.1)
theorem not_holds_W02_L128 : ¬ L128 W02 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide); revert h0; decide) (h.2.2.1)
theorem not_holds_W02_L129 : ¬ L129 W02 := fun h => (fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.2.1)
theorem not_holds_W02_L130 : ¬ L130 W02 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.2.1)
theorem not_holds_W02_L131 : ¬ L131 W02 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W02_L132 : ¬ L132 W02 := fun h => by have h0 := h.1 ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W02_L133 : ¬ L133 W02 := fun h => (fun h => by have h0 := h ⟨1, by decide⟩; revert h0; decide) (h.2)
theorem not_holds_W02_L134 : ¬ L134 W02 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide); revert h0; decide) (h.2)
theorem not_holds_W02_L135 : ¬ L135 W02 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.2)
theorem not_holds_W02_L136 : ¬ L136 W02 := fun h => (fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.2.2.1)
theorem not_holds_W02_L138 : ¬ L138 W02 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W02_L139 : ¬ L139 W02 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W02_L140 : ¬ L140 W02 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W02_L142 : ¬ L142 W02 := fun h => (fun h => by have h0 := h ⟨1, by decide⟩; revert h0; decide) (h.2.1)
theorem not_holds_W03_L000 : ¬ L000 W03 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W03_L001 : ¬ L001 W03 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W03_L002 : ¬ L002 W03 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W03_L003 : ¬ L003 W03 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W03_L004 : ¬ L004 W03 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W03_L005 : ¬ L005 W03 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W03_L006 : ¬ L006 W03 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W03_L008 : ¬ L008 W03 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W03_L014 : ¬ L014 W03 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide); revert h0; decide
theorem not_holds_W03_L015 : ¬ L015 W03 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide); revert h0; decide
theorem not_holds_W03_L016 : ¬ L016 W03 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide); revert h0; decide) (h.2)
theorem not_holds_W03_L018 : ¬ L018 W03 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide); revert h0; decide) (h.1)
theorem not_holds_W03_L019 : ¬ L019 W03 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide); revert h0; decide) (h.2.2.1)
theorem not_holds_W03_L020 : ¬ L020 W03 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide); revert h0; decide
theorem not_holds_W03_L021 : ¬ L021 W03 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide); revert h0; decide) (h.1)
theorem not_holds_W03_L022 : ¬ L022 W03 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide); revert h0; decide) (h.1)
theorem not_holds_W03_L023 : ¬ L023 W03 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W03_L024 : ¬ L024 W03 := fun h => by have h0 := h ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W03_L025 : ¬ L025 W03 := fun h => by have h0 := h ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W03_L026 : ¬ L026 W03 := fun h => (fun h => by have h0 := h ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W03_L028 : ¬ L028 W03 := fun h => by have h0 := h ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W03_L029 : ¬ L029 W03 := fun h => by have h0 := h ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W03_L032 : ¬ L032 W03 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide); revert h0; decide
theorem not_holds_W03_L033 : ¬ L033 W03 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide); revert h0; decide
theorem not_holds_W03_L036 : ¬ L036 W03 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W03_L037 : ¬ L037 W03 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W03_L040 : ¬ L040 W03 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W03_L041 : ¬ L041 W03 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W03_L042 : ¬ L042 W03 := fun h => (fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W03_L043 : ¬ L043 W03 := fun h => (fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W03_L044 : ¬ L044 W03 := fun h => (fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W03_L045 : ¬ L045 W03 := fun h => (fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W03_L046 : ¬ L046 W03 := fun h => (fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W03_L047 : ¬ L047 W03 := fun h => (fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W03_L048 : ¬ L048 W03 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W03_L050 : ¬ L050 W03 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W03_L051 : ¬ L051 W03 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W03_L056 : ¬ L056 W03 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W03_L057 : ¬ L057 W03 := fun h => (fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.2)
theorem not_holds_W03_L058 : ¬ L058 W03 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W03_L059 : ¬ L059 W03 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W03_L060 : ¬ L060 W03 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W03_L062 : ¬ L062 W03 := fun h => (fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W03_L063 : ¬ L063 W03 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W03_L065 : ¬ L065 W03 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W03_L067 : ¬ L067 W03 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ (all1_eq_of_bool (fun z => W03.actR z ⟨0, by decide⟩) (fun z => W03.actR z ⟨1, by decide⟩) (by decide)); revert h0; decide
theorem not_holds_W03_L069 : ¬ L069 W03 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W03_L071 : ¬ L071 W03 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W03_L083 : ¬ L083 W03 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W03_L085 : ¬ L085 W03 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W03_L086 : ¬ L086 W03 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W03_L087 : ¬ L087 W03 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W03_L088 : ¬ L088 W03 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W03_L090 : ¬ L090 W03 := fun h => (fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W03_L091 : ¬ L091 W03 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W03_L092 : ¬ L092 W03 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W03_L093 : ¬ L093 W03 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W03_L094 : ¬ L094 W03 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W03_L095 : ¬ L095 W03 := fun h => (fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W03_L096 : ¬ L096 W03 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W03_L098 : ¬ L098 W03 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W03_L099 : ¬ L099 W03 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W03_L100 : ¬ L100 W03 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W03_L103 : ¬ L103 W03 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W03_L104 : ¬ L104 W03 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W03_L106 : ¬ L106 W03 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W03_L108 : ¬ L108 W03 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide) (by decide) (by decide); revert h0; decide
theorem not_holds_W03_L110 : ¬ L110 W03 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W03_L111 : ¬ L111 W03 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W03_L112 : ¬ L112 W03 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W03_L113 : ¬ L113 W03 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W03_L114 : ¬ L114 W03 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W03_L115 : ¬ L115 W03 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W03_L116 : ¬ L116 W03 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W03_L117 : ¬ L117 W03 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide); revert h0; decide) (h.1)
theorem not_holds_W03_L118 : ¬ L118 W03 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide); revert h0; decide) (h.1)
theorem not_holds_W03_L119 : ¬ L119 W03 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide); revert h0; decide) (h.1)
theorem not_holds_W03_L120 : ¬ L120 W03 := fun h => (fun h => by have h0 := h ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W03_L121 : ¬ L121 W03 := fun h => (fun h => by have h0 := h ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W03_L122 : ¬ L122 W03 := fun h => (fun h => by have h0 := h ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W03_L123 : ¬ L123 W03 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W03_L124 : ¬ L124 W03 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W03_L125 : ¬ L125 W03 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W03_L126 : ¬ L126 W03 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide); revert h0; decide) (h.2.2)
theorem not_holds_W03_L127 : ¬ L127 W03 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide); revert h0; decide) (h.2.2)
theorem not_holds_W03_L128 : ¬ L128 W03 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide); revert h0; decide) (h.2.2.2)
theorem not_holds_W03_L129 : ¬ L129 W03 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W03_L130 : ¬ L130 W03 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W03_L131 : ¬ L131 W03 := fun h => (fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W03_L132 : ¬ L132 W03 := fun h => by have h0 := h.1 ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W03_L133 : ¬ L133 W03 := fun h => (fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W03_L134 : ¬ L134 W03 := fun h => (fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W03_L135 : ¬ L135 W03 := fun h => (fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W03_L136 : ¬ L136 W03 := fun h => (fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W03_L137 : ¬ L137 W03 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W03_L139 : ¬ L139 W03 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W03_L141 : ¬ L141 W03 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W03_L142 : ¬ L142 W03 := fun h => (fun h => by have h0 := h ⟨1, by decide⟩; revert h0; decide) (h.2.1)
theorem not_holds_W04_L000 : ¬ L000 W04 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W04_L001 : ¬ L001 W04 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W04_L002 : ¬ L002 W04 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W04_L004 : ¬ L004 W04 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W04_L007 : ¬ L007 W04 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W04_L009 : ¬ L009 W04 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W04_L010 : ¬ L010 W04 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W04_L011 : ¬ L011 W04 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W04_L013 : ¬ L013 W04 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide); revert h0; decide
theorem not_holds_W04_L014 : ¬ L014 W04 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide); revert h0; decide
theorem not_holds_W04_L017 : ¬ L017 W04 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide); revert h0; decide) (h.2)
theorem not_holds_W04_L018 : ¬ L018 W04 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide); revert h0; decide) (h.1)
theorem not_holds_W04_L019 : ¬ L019 W04 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide); revert h0; decide) (h.2.1)
theorem not_holds_W04_L022 : ¬ L022 W04 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide); revert h0; decide) (h.2.2.1)
theorem not_holds_W04_L023 : ¬ L023 W04 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide); revert h0; decide) (h.2.2.2.1)
theorem not_holds_W04_L024 : ¬ L024 W04 := fun h => by have h0 := h ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W04_L025 : ¬ L025 W04 := fun h => by have h0 := h ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W04_L026 : ¬ L026 W04 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W04_L030 : ¬ L030 W04 := fun h => by have h0 := h ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W04_L031 : ¬ L031 W04 := fun h => by have h0 := h ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W04_L034 : ¬ L034 W04 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W04_L035 : ¬ L035 W04 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W04_L037 : ¬ L037 W04 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W04_L038 : ¬ L038 W04 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W04_L040 : ¬ L040 W04 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W04_L041 : ¬ L041 W04 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W04_L042 : ¬ L042 W04 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W04_L043 : ¬ L043 W04 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W04_L044 : ¬ L044 W04 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W04_L045 : ¬ L045 W04 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W04_L046 : ¬ L046 W04 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W04_L047 : ¬ L047 W04 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W04_L058 : ¬ L058 W04 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W04_L059 : ¬ L059 W04 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W04_L066 : ¬ L066 W04 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ (all1_eq_of_bool (fun z => W04.actL ⟨0, by decide⟩ z) (fun z => W04.actL ⟨1, by decide⟩ z) (by decide)); revert h0; decide
theorem not_holds_W04_L067 : ¬ L067 W04 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ (all1_eq_of_bool (fun z => W04.actR z ⟨0, by decide⟩) (fun z => W04.actR z ⟨1, by decide⟩) (by decide)); revert h0; decide
theorem not_holds_W04_L068 : ¬ L068 W04 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ (all1_eq_of_bool (fun z => W04.actL ⟨0, by decide⟩ z) (fun z => W04.actL ⟨1, by decide⟩ z) (by decide)) (all1_eq_of_bool (fun z => W04.actR z ⟨0, by decide⟩) (fun z => W04.actR z ⟨1, by decide⟩) (by decide)); revert h0; decide
theorem not_holds_W04_L072 : ¬ L072 W04 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W04_L073 : ¬ L073 W04 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W04_L074 : ¬ L074 W04 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W04_L079 : ¬ L079 W04 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W04_L080 : ¬ L080 W04 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W04_L081 : ¬ L081 W04 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W04_L082 : ¬ L082 W04 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W04_L083 : ¬ L083 W04 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W04_L092 : ¬ L092 W04 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W04_L096 : ¬ L096 W04 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W04_L097 : ¬ L097 W04 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W04_L098 : ¬ L098 W04 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W04_L099 : ¬ L099 W04 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W04_L100 : ¬ L100 W04 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W04_L101 : ¬ L101 W04 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W04_L102 : ¬ L102 W04 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W04_L103 : ¬ L103 W04 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W04_L104 : ¬ L104 W04 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W04_L105 : ¬ L105 W04 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W04_L108 : ¬ L108 W04 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide) (by decide) (by decide); revert h0; decide
theorem not_holds_W04_L109 : ¬ L109 W04 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide) (by decide) (by decide); revert h0; decide
theorem not_holds_W04_L112 : ¬ L112 W04 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W04_L113 : ¬ L113 W04 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W04_L115 : ¬ L115 W04 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩; revert h0; decide) (h.2.1)
theorem not_holds_W04_L116 : ¬ L116 W04 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩; revert h0; decide) (h.2.1)
theorem not_holds_W04_L118 : ¬ L118 W04 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide); revert h0; decide) (h.2.2.1)
theorem not_holds_W04_L119 : ¬ L119 W04 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide); revert h0; decide) (h.2.2.1)
theorem not_holds_W04_L120 : ¬ L120 W04 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W04_L121 : ¬ L121 W04 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W04_L122 : ¬ L122 W04 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W04_L125 : ¬ L125 W04 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide); revert h0; decide) (h.2.2.2.1)
theorem not_holds_W04_L126 : ¬ L126 W04 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W04_L127 : ¬ L127 W04 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W04_L130 : ¬ L130 W04 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide); revert h0; decide) (h.2.2.2.2.2.1)
theorem not_holds_W04_L131 : ¬ L131 W04 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W04_L132 : ¬ L132 W04 := fun h => by have h0 := h.1 ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W04_L133 : ¬ L133 W04 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩; revert h0; decide) (h.2)
theorem not_holds_W04_L136 : ¬ L136 W04 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.2.1)
theorem not_holds_W04_L139 : ¬ L139 W04 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W04_L140 : ¬ L140 W04 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W04_L141 : ¬ L141 W04 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W04_L142 : ¬ L142 W04 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W05_L000 : ¬ L000 W05 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W05_L001 : ¬ L001 W05 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W05_L002 : ¬ L002 W05 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W05_L003 : ¬ L003 W05 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W05_L004 : ¬ L004 W05 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W05_L005 : ¬ L005 W05 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W05_L006 : ¬ L006 W05 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W05_L007 : ¬ L007 W05 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W05_L008 : ¬ L008 W05 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W05_L009 : ¬ L009 W05 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W05_L010 : ¬ L010 W05 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W05_L011 : ¬ L011 W05 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W05_L013 : ¬ L013 W05 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide); revert h0; decide
theorem not_holds_W05_L014 : ¬ L014 W05 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide); revert h0; decide
theorem not_holds_W05_L015 : ¬ L015 W05 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide); revert h0; decide
theorem not_holds_W05_L016 : ¬ L016 W05 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide); revert h0; decide) (h.2)
theorem not_holds_W05_L017 : ¬ L017 W05 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide); revert h0; decide) (h.2)
theorem not_holds_W05_L018 : ¬ L018 W05 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide); revert h0; decide) (h.1)
theorem not_holds_W05_L019 : ¬ L019 W05 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide); revert h0; decide) (h.2.1)
theorem not_holds_W05_L020 : ¬ L020 W05 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide); revert h0; decide
theorem not_holds_W05_L021 : ¬ L021 W05 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide); revert h0; decide) (h.1)
theorem not_holds_W05_L022 : ¬ L022 W05 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide); revert h0; decide) (h.1)
theorem not_holds_W05_L023 : ¬ L023 W05 := fun h => (fun h => by have h0 := h ⟨1, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W05_L025 : ¬ L025 W05 := fun h => by have h0 := h ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W05_L026 : ¬ L026 W05 := fun h => (fun h => by have h0 := h ⟨1, by decide⟩; revert h0; decide) (h.2)
theorem not_holds_W05_L027 : ¬ L027 W05 := fun h => by have h0 := h ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W05_L029 : ¬ L029 W05 := fun h => by have h0 := h ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W05_L033 : ¬ L033 W05 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide); revert h0; decide
theorem not_holds_W05_L034 : ¬ L034 W05 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W05_L038 : ¬ L038 W05 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W05_L040 : ¬ L040 W05 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W05_L042 : ¬ L042 W05 := fun h => (fun h => by have h0 := h ⟨1, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W05_L043 : ¬ L043 W05 := fun h => (fun h => by have h0 := h ⟨1, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W05_L044 : ¬ L044 W05 := fun h => (fun h => by have h0 := h ⟨1, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W05_L045 : ¬ L045 W05 := fun h => (fun h => by have h0 := h ⟨1, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W05_L046 : ¬ L046 W05 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide); revert h0; decide) (h.2)
theorem not_holds_W05_L047 : ¬ L047 W05 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide); revert h0; decide) (h.2.1)
theorem not_holds_W05_L049 : ¬ L049 W05 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W05_L050 : ¬ L050 W05 := fun h => (fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.2)
theorem not_holds_W05_L051 : ¬ L051 W05 := fun h => (fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.2.1)
theorem not_holds_W05_L056 : ¬ L056 W05 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W05_L057 : ¬ L057 W05 := fun h => (fun h => by have h0 := h ⟨1, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.2)
theorem not_holds_W05_L059 : ¬ L059 W05 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W05_L061 : ¬ L061 W05 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W05_L062 : ¬ L062 W05 := fun h => (fun h => by have h0 := h ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.2)
theorem not_holds_W05_L066 : ¬ L066 W05 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ (all1_eq_of_bool (fun z => W05.actL ⟨0, by decide⟩ z) (fun z => W05.actL ⟨1, by decide⟩ z) (by decide)); revert h0; decide
theorem not_holds_W05_L070 : ¬ L070 W05 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W05_L073 : ¬ L073 W05 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W05_L074 : ¬ L074 W05 := fun h => (fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.2)
theorem not_holds_W05_L076 : ¬ L076 W05 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W05_L077 : ¬ L077 W05 := fun h => (fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.2)
theorem not_holds_W05_L082 : ¬ L082 W05 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W05_L083 : ¬ L083 W05 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W05_L084 : ¬ L084 W05 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W05_L085 : ¬ L085 W05 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W05_L086 : ¬ L086 W05 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W05_L087 : ¬ L087 W05 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W05_L092 : ¬ L092 W05 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W05_L094 : ¬ L094 W05 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W05_L095 : ¬ L095 W05 := fun h => (fun h => by have h0 := h ⟨1, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.2)
theorem not_holds_W05_L096 : ¬ L096 W05 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W05_L097 : ¬ L097 W05 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W05_L098 : ¬ L098 W05 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W05_L099 : ¬ L099 W05 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W05_L108 : ¬ L108 W05 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide) (by decide) (by decide); revert h0; decide
theorem not_holds_W05_L110 : ¬ L110 W05 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W05_L112 : ¬ L112 W05 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W05_L113 : ¬ L113 W05 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W05_L114 : ¬ L114 W05 := fun h => (fun h => by have h0 := h ⟨1, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W05_L115 : ¬ L115 W05 := fun h => (fun h => by have h0 := h ⟨1, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W05_L116 : ¬ L116 W05 := fun h => (fun h => by have h0 := h ⟨1, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W05_L117 : ¬ L117 W05 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide); revert h0; decide) (h.1)
theorem not_holds_W05_L118 : ¬ L118 W05 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide); revert h0; decide) (h.1)
theorem not_holds_W05_L119 : ¬ L119 W05 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide); revert h0; decide) (h.1)
theorem not_holds_W05_L120 : ¬ L120 W05 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide); revert h0; decide) (h.2.2)
theorem not_holds_W05_L121 : ¬ L121 W05 := fun h => (fun h => by have h0 := h ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W05_L122 : ¬ L122 W05 := fun h => (fun h => by have h0 := h ⟨1, by decide⟩; revert h0; decide) (h.2.1)
theorem not_holds_W05_L123 : ¬ L123 W05 := fun h => (fun h => by have h0 := h ⟨1, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W05_L124 : ¬ L124 W05 := fun h => (fun h => by have h0 := h ⟨1, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W05_L125 : ¬ L125 W05 := fun h => (fun h => by have h0 := h ⟨1, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W05_L126 : ¬ L126 W05 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W05_L127 : ¬ L127 W05 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide); revert h0; decide) (h.2.2)
theorem not_holds_W05_L128 : ¬ L128 W05 := fun h => (fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.2.1)
theorem not_holds_W05_L129 : ¬ L129 W05 := fun h => (fun h => by have h0 := h ⟨1, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.2.1)
theorem not_holds_W05_L130 : ¬ L130 W05 := fun h => (fun h => by have h0 := h ⟨1, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.2.2.1)
theorem not_holds_W05_L131 : ¬ L131 W05 := fun h => (fun h => by have h0 := h ⟨1, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W05_L132 : ¬ L132 W05 := fun h => by have h0 := h.1 ⟨1, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W05_L136 : ¬ L136 W05 := fun h => (fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.2.2.1)
theorem not_holds_W05_L138 : ¬ L138 W05 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W05_L139 : ¬ L139 W05 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W05_L140 : ¬ L140 W05 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W05_L141 : ¬ L141 W05 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W05_L142 : ¬ L142 W05 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W06_L000 : ¬ L000 W06 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W06_L001 : ¬ L001 W06 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W06_L004 : ¬ L004 W06 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W06_L007 : ¬ L007 W06 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W06_L009 : ¬ L009 W06 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W06_L010 : ¬ L010 W06 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W06_L011 : ¬ L011 W06 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W06_L013 : ¬ L013 W06 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide); revert h0; decide
theorem not_holds_W06_L014 : ¬ L014 W06 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide); revert h0; decide
theorem not_holds_W06_L017 : ¬ L017 W06 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide); revert h0; decide) (h.2)
theorem not_holds_W06_L018 : ¬ L018 W06 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide); revert h0; decide) (h.1)
theorem not_holds_W06_L019 : ¬ L019 W06 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide); revert h0; decide) (h.2.1)
theorem not_holds_W06_L022 : ¬ L022 W06 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide); revert h0; decide) (h.2.2.1)
theorem not_holds_W06_L023 : ¬ L023 W06 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide); revert h0; decide) (h.2.2.2.1)
theorem not_holds_W06_L034 : ¬ L034 W06 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W06_L035 : ¬ L035 W06 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W06_L045 : ¬ L045 W06 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide); revert h0; decide) (h.2.2.2)
theorem not_holds_W06_L066 : ¬ L066 W06 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ (all1_eq_of_bool (fun z => W06.actL ⟨0, by decide⟩ z) (fun z => W06.actL ⟨1, by decide⟩ z) (by decide)); revert h0; decide
theorem not_holds_W06_L067 : ¬ L067 W06 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ (all1_eq_of_bool (fun z => W06.actR z ⟨0, by decide⟩) (fun z => W06.actR z ⟨1, by decide⟩) (by decide)); revert h0; decide
theorem not_holds_W06_L068 : ¬ L068 W06 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ (all1_eq_of_bool (fun z => W06.actL ⟨0, by decide⟩ z) (fun z => W06.actL ⟨1, by decide⟩ z) (by decide)) (all1_eq_of_bool (fun z => W06.actR z ⟨0, by decide⟩) (fun z => W06.actR z ⟨1, by decide⟩) (by decide)); revert h0; decide
theorem not_holds_W06_L083 : ¬ L083 W06 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W06_L096 : ¬ L096 W06 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W06_L097 : ¬ L097 W06 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W06_L098 : ¬ L098 W06 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W06_L099 : ¬ L099 W06 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W06_L108 : ¬ L108 W06 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide) (by decide) (by decide); revert h0; decide
theorem not_holds_W06_L109 : ¬ L109 W06 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide) (by decide) (by decide); revert h0; decide
theorem not_holds_W06_L112 : ¬ L112 W06 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W06_L113 : ¬ L113 W06 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W06_L116 : ¬ L116 W06 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ (all1_eq_of_bool (fun z => W06.actL ⟨0, by decide⟩ z) (fun z => W06.actL ⟨1, by decide⟩ z) (by decide)) (all1_eq_of_bool (fun z => W06.actR z ⟨0, by decide⟩) (fun z => W06.actR z ⟨1, by decide⟩) (by decide)); revert h0; decide) (h.2.2.2.2.2)
theorem not_holds_W06_L118 : ¬ L118 W06 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide); revert h0; decide) (h.2.2.1)
theorem not_holds_W06_L119 : ¬ L119 W06 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide); revert h0; decide) (h.2.2.1)
theorem not_holds_W06_L120 : ¬ L120 W06 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide); revert h0; decide) (h.2.2)
theorem not_holds_W06_L121 : ¬ L121 W06 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide); revert h0; decide) (h.2.1)
theorem not_holds_W06_L122 : ¬ L122 W06 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide); revert h0; decide) (h.2.2.2.2.1)
theorem not_holds_W06_L125 : ¬ L125 W06 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide); revert h0; decide) (h.2.2.2.1)
theorem not_holds_W06_L126 : ¬ L126 W06 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W06_L130 : ¬ L130 W06 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide); revert h0; decide) (h.2.2.2.2.2.1)
theorem not_holds_W06_L139 : ¬ L139 W06 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W06_L140 : ¬ L140 W06 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W06_L141 : ¬ L141 W06 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W06_L142 : ¬ L142 W06 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W07_L003 : ¬ L003 W07 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W07_L005 : ¬ L005 W07 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W07_L006 : ¬ L006 W07 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W07_L007 : ¬ L007 W07 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W07_L008 : ¬ L008 W07 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W07_L009 : ¬ L009 W07 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W07_L010 : ¬ L010 W07 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W07_L011 : ¬ L011 W07 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W07_L012 : ¬ L012 W07 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide); revert h0; decide
theorem not_holds_W07_L013 : ¬ L013 W07 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide); revert h0; decide
theorem not_holds_W07_L016 : ¬ L016 W07 := fun h => (fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide); revert h0; decide) (h.1)
theorem not_holds_W07_L020 : ¬ L020 W07 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide); revert h0; decide
theorem not_holds_W07_L021 : ¬ L021 W07 := fun h => (fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide); revert h0; decide) (h.1)
theorem not_holds_W07_L027 : ¬ L027 W07 := fun h => by have h0 := h ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W07_L028 : ¬ L028 W07 := fun h => by have h0 := h ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W07_L032 : ¬ L032 W07 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide); revert h0; decide
theorem not_holds_W07_L035 : ¬ L035 W07 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W07_L037 : ¬ L037 W07 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W07_L042 : ¬ L042 W07 := fun h => (fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide); revert h0; decide) (h.2)
theorem not_holds_W07_L048 : ¬ L048 W07 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W07_L050 : ¬ L050 W07 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W07_L055 : ¬ L055 W07 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W07_L057 : ¬ L057 W07 := fun h => (fun h => by have h0 := h ⟨1, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W07_L060 : ¬ L060 W07 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W07_L062 : ¬ L062 W07 := fun h => (fun h => by have h0 := h ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W07_L069 : ¬ L069 W07 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W07_L072 : ¬ L072 W07 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W07_L074 : ¬ L074 W07 := fun h => (fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W07_L075 : ¬ L075 W07 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W07_L077 : ¬ L077 W07 := fun h => (fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W07_L079 : ¬ L079 W07 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W07_L080 : ¬ L080 W07 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W07_L081 : ¬ L081 W07 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W07_L084 : ¬ L084 W07 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W07_L085 : ¬ L085 W07 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W07_L093 : ¬ L093 W07 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W07_L095 : ¬ L095 W07 := fun h => (fun h => by have h0 := h ⟨1, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W07_L111 : ¬ L111 W07 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W07_L117 : ¬ L117 W07 := fun h => (fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide); revert h0; decide) (h.1)
theorem not_holds_W07_L123 : ¬ L123 W07 := fun h => (fun h => by have h0 := h ⟨1, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W07_L128 : ¬ L128 W07 := fun h => (fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W07_L131 : ¬ L131 W07 := fun h => (fun h => by have h0 := h ⟨1, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.2)
theorem not_holds_W07_L132 : ¬ L132 W07 := fun h => by have h0 := h.2 ⟨1, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W07_L134 : ¬ L134 W07 := fun h => (fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide); revert h0; decide) (h.2)
theorem not_holds_W07_L137 : ¬ L137 W07 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W08_L000 : ¬ L000 W08 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W08_L001 : ¬ L001 W08 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W08_L002 : ¬ L002 W08 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W08_L003 : ¬ L003 W08 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W08_L004 : ¬ L004 W08 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W08_L005 : ¬ L005 W08 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W08_L006 : ¬ L006 W08 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W08_L008 : ¬ L008 W08 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W08_L009 : ¬ L009 W08 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W08_L010 : ¬ L010 W08 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W08_L011 : ¬ L011 W08 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W08_L013 : ¬ L013 W08 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide); revert h0; decide
theorem not_holds_W08_L015 : ¬ L015 W08 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide); revert h0; decide
theorem not_holds_W08_L016 : ¬ L016 W08 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide); revert h0; decide) (h.2)
theorem not_holds_W08_L017 : ¬ L017 W08 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide); revert h0; decide) (h.2)
theorem not_holds_W08_L018 : ¬ L018 W08 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide); revert h0; decide) (h.2)
theorem not_holds_W08_L019 : ¬ L019 W08 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide); revert h0; decide) (h.2.1)
theorem not_holds_W08_L020 : ¬ L020 W08 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide); revert h0; decide
theorem not_holds_W08_L021 : ¬ L021 W08 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide); revert h0; decide) (h.1)
theorem not_holds_W08_L022 : ¬ L022 W08 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide); revert h0; decide) (h.1)
theorem not_holds_W08_L023 : ¬ L023 W08 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W08_L034 : ¬ L034 W08 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W08_L035 : ¬ L035 W08 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W08_L040 : ¬ L040 W08 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W08_L042 : ¬ L042 W08 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W08_L043 : ¬ L043 W08 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W08_L044 : ¬ L044 W08 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W08_L045 : ¬ L045 W08 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W08_L046 : ¬ L046 W08 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide); revert h0; decide) (h.2)
theorem not_holds_W08_L047 : ¬ L047 W08 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide); revert h0; decide) (h.2.1)
theorem not_holds_W08_L049 : ¬ L049 W08 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W08_L050 : ¬ L050 W08 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.2)
theorem not_holds_W08_L051 : ¬ L051 W08 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.2.1)
theorem not_holds_W08_L053 : ¬ L053 W08 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W08_L054 : ¬ L054 W08 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.2)
theorem not_holds_W08_L056 : ¬ L056 W08 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W08_L057 : ¬ L057 W08 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.2)
theorem not_holds_W08_L059 : ¬ L059 W08 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W08_L061 : ¬ L061 W08 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W08_L062 : ¬ L062 W08 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.2)
theorem not_holds_W08_L064 : ¬ L064 W08 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W08_L065 : ¬ L065 W08 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.2)
theorem not_holds_W08_L066 : ¬ L066 W08 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ (all1_eq_of_bool (fun z => W08.actL ⟨0, by decide⟩ z) (fun z => W08.actL ⟨1, by decide⟩ z) (by decide)); revert h0; decide
theorem not_holds_W08_L084 : ¬ L084 W08 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W08_L086 : ¬ L086 W08 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W08_L087 : ¬ L087 W08 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W08_L092 : ¬ L092 W08 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W08_L094 : ¬ L094 W08 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W08_L095 : ¬ L095 W08 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.2)
theorem not_holds_W08_L096 : ¬ L096 W08 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W08_L097 : ¬ L097 W08 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W08_L098 : ¬ L098 W08 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W08_L103 : ¬ L103 W08 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W08_L105 : ¬ L105 W08 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W08_L108 : ¬ L108 W08 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide) (by decide) (by decide); revert h0; decide
theorem not_holds_W08_L110 : ¬ L110 W08 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W08_L112 : ¬ L112 W08 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W08_L114 : ¬ L114 W08 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W08_L115 : ¬ L115 W08 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W08_L116 : ¬ L116 W08 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W08_L117 : ¬ L117 W08 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide); revert h0; decide) (h.1)
theorem not_holds_W08_L118 : ¬ L118 W08 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide); revert h0; decide) (h.1)
theorem not_holds_W08_L119 : ¬ L119 W08 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide); revert h0; decide) (h.1)
theorem not_holds_W08_L120 : ¬ L120 W08 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide); revert h0; decide) (h.2.2)
theorem not_holds_W08_L121 : ¬ L121 W08 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide); revert h0; decide) (h.2.2)
theorem not_holds_W08_L122 : ¬ L122 W08 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide); revert h0; decide) (h.2.2.1)
theorem not_holds_W08_L123 : ¬ L123 W08 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W08_L124 : ¬ L124 W08 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W08_L125 : ¬ L125 W08 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W08_L126 : ¬ L126 W08 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W08_L127 : ¬ L127 W08 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide); revert h0; decide) (h.2.2)
theorem not_holds_W08_L128 : ¬ L128 W08 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide); revert h0; decide) (h.2.2.2)
theorem not_holds_W08_L129 : ¬ L129 W08 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.2.1)
theorem not_holds_W08_L130 : ¬ L130 W08 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.2.1)
theorem not_holds_W08_L131 : ¬ L131 W08 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W08_L132 : ¬ L132 W08 := fun h => by have h0 := h.1 ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W08_L140 : ¬ L140 W08 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W08_L141 : ¬ L141 W08 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W08_L142 : ¬ L142 W08 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W09_L000 : ¬ L000 W09 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W09_L001 : ¬ L001 W09 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W09_L002 : ¬ L002 W09 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W09_L003 : ¬ L003 W09 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W09_L005 : ¬ L005 W09 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W09_L007 : ¬ L007 W09 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W09_L008 : ¬ L008 W09 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W09_L010 : ¬ L010 W09 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W09_L011 : ¬ L011 W09 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.2)
theorem not_holds_W09_L014 : ¬ L014 W09 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide); revert h0; decide
theorem not_holds_W09_L018 : ¬ L018 W09 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide); revert h0; decide) (h.1)
theorem not_holds_W09_L019 : ¬ L019 W09 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide); revert h0; decide) (h.2.2.1)
theorem not_holds_W09_L022 : ¬ L022 W09 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide); revert h0; decide) (h.2.2.2.1)
theorem not_holds_W09_L023 : ¬ L023 W09 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W09_L034 : ¬ L034 W09 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W09_L035 : ¬ L035 W09 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W09_L041 : ¬ L041 W09 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W09_L046 : ¬ L046 W09 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W09_L047 : ¬ L047 W09 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W09_L048 : ¬ L048 W09 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W09_L050 : ¬ L050 W09 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W09_L051 : ¬ L051 W09 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W09_L052 : ¬ L052 W09 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W09_L054 : ¬ L054 W09 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W09_L058 : ¬ L058 W09 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W09_L060 : ¬ L060 W09 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W09_L062 : ¬ L062 W09 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W09_L063 : ¬ L063 W09 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W09_L065 : ¬ L065 W09 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W09_L067 : ¬ L067 W09 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ (all1_eq_of_bool (fun z => W09.actR z ⟨0, by decide⟩) (fun z => W09.actR z ⟨1, by decide⟩) (by decide)); revert h0; decide
theorem not_holds_W09_L069 : ¬ L069 W09 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W09_L072 : ¬ L072 W09 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W09_L074 : ¬ L074 W09 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W09_L079 : ¬ L079 W09 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W09_L080 : ¬ L080 W09 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W09_L083 : ¬ L083 W09 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W09_L085 : ¬ L085 W09 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W09_L086 : ¬ L086 W09 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W09_L087 : ¬ L087 W09 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W09_L096 : ¬ L096 W09 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W09_L097 : ¬ L097 W09 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W09_L098 : ¬ L098 W09 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W09_L099 : ¬ L099 W09 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W09_L100 : ¬ L100 W09 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W09_L102 : ¬ L102 W09 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W09_L104 : ¬ L104 W09 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W09_L108 : ¬ L108 W09 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide) (by decide) (by decide); revert h0; decide
theorem not_holds_W09_L110 : ¬ L110 W09 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W09_L111 : ¬ L111 W09 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W09_L114 : ¬ L114 W09 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W09_L115 : ¬ L115 W09 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W09_L116 : ¬ L116 W09 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W09_L117 : ¬ L117 W09 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.2.2.2)
theorem not_holds_W09_L118 : ¬ L118 W09 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide); revert h0; decide) (h.2.2.2.1)
theorem not_holds_W09_L119 : ¬ L119 W09 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide); revert h0; decide) (h.2.2.2.1)
theorem not_holds_W09_L121 : ¬ L121 W09 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide); revert h0; decide) (h.2.1)
theorem not_holds_W09_L122 : ¬ L122 W09 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide); revert h0; decide) (h.2.2.2.2.2.1)
theorem not_holds_W09_L123 : ¬ L123 W09 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W09_L124 : ¬ L124 W09 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W09_L125 : ¬ L125 W09 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W09_L127 : ¬ L127 W09 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W09_L129 : ¬ L129 W09 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W09_L130 : ¬ L130 W09 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W09_L137 : ¬ L137 W09 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W09_L141 : ¬ L141 W09 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W10_L000 : ¬ L000 W10 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W10_L001 : ¬ L001 W10 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W10_L002 : ¬ L002 W10 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W10_L004 : ¬ L004 W10 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W10_L007 : ¬ L007 W10 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W10_L008 : ¬ L008 W10 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W10_L009 : ¬ L009 W10 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨2, by decide⟩; revert h0; decide
theorem not_holds_W10_L010 : ¬ L010 W10 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W10_L011 : ¬ L011 W10 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨2, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W10_L024 : ¬ L024 W10 := fun h => by have h0 := h ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W10_L025 : ¬ L025 W10 := fun h => by have h0 := h ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W10_L026 : ¬ L026 W10 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W10_L027 : ¬ L027 W10 := fun h => by have h0 := h ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W10_L028 : ¬ L028 W10 := fun h => by have h0 := h ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W10_L029 : ¬ L029 W10 := fun h => by have h0 := h ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W10_L030 : ¬ L030 W10 := fun h => by have h0 := h ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W10_L031 : ¬ L031 W10 := fun h => by have h0 := h ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W10_L032 : ¬ L032 W10 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide); revert h0; decide
theorem not_holds_W10_L033 : ¬ L033 W10 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide); revert h0; decide
theorem not_holds_W10_L034 : ¬ L034 W10 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨2, by decide⟩; revert h0; decide
theorem not_holds_W10_L035 : ¬ L035 W10 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W10_L036 : ¬ L036 W10 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W10_L037 : ¬ L037 W10 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W10_L038 : ¬ L038 W10 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W10_L039 : ¬ L039 W10 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W10_L040 : ¬ L040 W10 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W10_L041 : ¬ L041 W10 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W10_L042 : ¬ L042 W10 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W10_L043 : ¬ L043 W10 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W10_L044 : ¬ L044 W10 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W10_L045 : ¬ L045 W10 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W10_L046 : ¬ L046 W10 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W10_L047 : ¬ L047 W10 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W10_L048 : ¬ L048 W10 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W10_L049 : ¬ L049 W10 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W10_L050 : ¬ L050 W10 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W10_L051 : ¬ L051 W10 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W10_L052 : ¬ L052 W10 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W10_L053 : ¬ L053 W10 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W10_L054 : ¬ L054 W10 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W10_L055 : ¬ L055 W10 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W10_L056 : ¬ L056 W10 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W10_L057 : ¬ L057 W10 := fun h => (fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W10_L058 : ¬ L058 W10 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W10_L059 : ¬ L059 W10 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W10_L060 : ¬ L060 W10 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W10_L061 : ¬ L061 W10 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W10_L062 : ¬ L062 W10 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W10_L063 : ¬ L063 W10 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W10_L064 : ¬ L064 W10 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W10_L065 : ¬ L065 W10 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W10_L069 : ¬ L069 W10 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W10_L070 : ¬ L070 W10 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W10_L071 : ¬ L071 W10 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W10_L072 : ¬ L072 W10 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W10_L073 : ¬ L073 W10 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W10_L074 : ¬ L074 W10 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W10_L075 : ¬ L075 W10 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W10_L076 : ¬ L076 W10 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W10_L077 : ¬ L077 W10 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W10_L078 : ¬ L078 W10 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W10_L079 : ¬ L079 W10 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W10_L080 : ¬ L080 W10 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W10_L081 : ¬ L081 W10 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W10_L082 : ¬ L082 W10 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W10_L083 : ¬ L083 W10 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W10_L084 : ¬ L084 W10 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W10_L085 : ¬ L085 W10 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W10_L086 : ¬ L086 W10 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W10_L087 : ¬ L087 W10 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W10_L088 : ¬ L088 W10 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W10_L089 : ¬ L089 W10 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W10_L090 : ¬ L090 W10 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W10_L091 : ¬ L091 W10 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W10_L092 : ¬ L092 W10 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W10_L093 : ¬ L093 W10 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W10_L094 : ¬ L094 W10 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W10_L095 : ¬ L095 W10 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W10_L096 : ¬ L096 W10 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W10_L097 : ¬ L097 W10 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W10_L098 : ¬ L098 W10 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W10_L099 : ¬ L099 W10 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W10_L100 : ¬ L100 W10 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W10_L101 : ¬ L101 W10 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W10_L102 : ¬ L102 W10 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W10_L103 : ¬ L103 W10 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W10_L104 : ¬ L104 W10 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W10_L105 : ¬ L105 W10 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W10_L106 : ¬ L106 W10 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W10_L107 : ¬ L107 W10 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W10_L112 : ¬ L112 W10 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W10_L113 : ¬ L113 W10 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W10_L115 : ¬ L115 W10 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩; revert h0; decide) (h.2.1)
theorem not_holds_W10_L116 : ¬ L116 W10 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩; revert h0; decide) (h.2.1)
theorem not_holds_W10_L120 : ¬ L120 W10 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W10_L121 : ¬ L121 W10 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W10_L122 : ¬ L122 W10 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W10_L123 : ¬ L123 W10 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W10_L124 : ¬ L124 W10 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W10_L125 : ¬ L125 W10 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W10_L126 : ¬ L126 W10 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨2, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W10_L127 : ¬ L127 W10 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W10_L128 : ¬ L128 W10 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W10_L129 : ¬ L129 W10 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W10_L130 : ¬ L130 W10 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W10_L131 : ¬ L131 W10 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W10_L132 : ¬ L132 W10 := fun h => by have h0 := h.1 ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W10_L133 : ¬ L133 W10 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W10_L134 : ¬ L134 W10 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W10_L135 : ¬ L135 W10 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W10_L136 : ¬ L136 W10 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W10_L137 : ¬ L137 W10 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W10_L138 : ¬ L138 W10 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W10_L139 : ¬ L139 W10 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W10_L140 : ¬ L140 W10 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨2, by decide⟩; revert h0; decide
theorem not_holds_W10_L141 : ¬ L141 W10 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W10_L142 : ¬ L142 W10 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨2, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W11_L003 : ¬ L003 W11 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W11_L005 : ¬ L005 W11 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W11_L006 : ¬ L006 W11 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W11_L012 : ¬ L012 W11 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide); revert h0; decide
theorem not_holds_W11_L013 : ¬ L013 W11 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide); revert h0; decide
theorem not_holds_W11_L014 : ¬ L014 W11 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide); revert h0; decide
theorem not_holds_W11_L015 : ¬ L015 W11 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide); revert h0; decide
theorem not_holds_W11_L016 : ¬ L016 W11 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide); revert h0; decide) (h.1)
theorem not_holds_W11_L017 : ¬ L017 W11 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide); revert h0; decide) (h.1)
theorem not_holds_W11_L018 : ¬ L018 W11 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide); revert h0; decide) (h.1)
theorem not_holds_W11_L020 : ¬ L020 W11 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide); revert h0; decide
theorem not_holds_W11_L021 : ¬ L021 W11 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide); revert h0; decide) (h.1)
theorem not_holds_W11_L024 : ¬ L024 W11 := fun h => by have h0 := h ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W11_L025 : ¬ L025 W11 := fun h => by have h0 := h ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W11_L026 : ¬ L026 W11 := fun h => (fun h => by have h0 := h ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W11_L028 : ¬ L028 W11 := fun h => by have h0 := h ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W11_L029 : ¬ L029 W11 := fun h => by have h0 := h ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W11_L032 : ¬ L032 W11 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide); revert h0; decide
theorem not_holds_W11_L033 : ¬ L033 W11 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide); revert h0; decide
theorem not_holds_W11_L041 : ¬ L041 W11 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W11_L055 : ¬ L055 W11 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W11_L056 : ¬ L056 W11 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W11_L057 : ¬ L057 W11 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W11_L058 : ¬ L058 W11 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W11_L066 : ¬ L066 W11 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ (all1_eq_of_bool (fun z => W11.actL ⟨0, by decide⟩ z) (fun z => W11.actL ⟨1, by decide⟩ z) (by decide)); revert h0; decide
theorem not_holds_W11_L067 : ¬ L067 W11 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ (all1_eq_of_bool (fun z => W11.actR z ⟨0, by decide⟩) (fun z => W11.actR z ⟨1, by decide⟩) (by decide)); revert h0; decide
theorem not_holds_W11_L068 : ¬ L068 W11 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ (all1_eq_of_bool (fun z => W11.actL ⟨0, by decide⟩ z) (fun z => W11.actL ⟨1, by decide⟩ z) (by decide)) (all1_eq_of_bool (fun z => W11.actR z ⟨0, by decide⟩) (fun z => W11.actR z ⟨1, by decide⟩) (by decide)); revert h0; decide
theorem not_holds_W11_L084 : ¬ L084 W11 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W11_L085 : ¬ L085 W11 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W11_L093 : ¬ L093 W11 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W11_L094 : ¬ L094 W11 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W11_L095 : ¬ L095 W11 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W11_L099 : ¬ L099 W11 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W11_L102 : ¬ L102 W11 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W11_L103 : ¬ L103 W11 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W11_L109 : ¬ L109 W11 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide) (by decide) (by decide); revert h0; decide
theorem not_holds_W11_L110 : ¬ L110 W11 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W11_L111 : ¬ L111 W11 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W11_L113 : ¬ L113 W11 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W11_L117 : ¬ L117 W11 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide); revert h0; decide) (h.1)
theorem not_holds_W11_L123 : ¬ L123 W11 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.2)
theorem not_holds_W11_L128 : ¬ L128 W11 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide); revert h0; decide) (h.2.2.1)
theorem not_holds_W11_L133 : ¬ L133 W11 := fun h => (fun h => by have h0 := h ⟨1, by decide⟩; revert h0; decide) (h.2)
theorem not_holds_W11_L134 : ¬ L134 W11 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide); revert h0; decide) (h.2)
theorem not_holds_W11_L139 : ¬ L139 W11 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W11_L140 : ¬ L140 W11 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W11_L141 : ¬ L141 W11 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W12_L001 : ¬ L001 W12 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W12_L003 : ¬ L003 W12 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W12_L004 : ¬ L004 W12 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W12_L005 : ¬ L005 W12 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W12_L006 : ¬ L006 W12 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W12_L008 : ¬ L008 W12 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W12_L014 : ¬ L014 W12 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide); revert h0; decide
theorem not_holds_W12_L020 : ¬ L020 W12 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide); revert h0; decide
theorem not_holds_W12_L025 : ¬ L025 W12 := fun h => by have h0 := h ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W12_L026 : ¬ L026 W12 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩; revert h0; decide) (h.2)
theorem not_holds_W12_L027 : ¬ L027 W12 := fun h => by have h0 := h ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W12_L031 : ¬ L031 W12 := fun h => by have h0 := h ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W12_L038 : ¬ L038 W12 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W12_L067 : ¬ L067 W12 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ (all1_eq_of_bool (fun z => W12.actR z ⟨0, by decide⟩) (fun z => W12.actR z ⟨1, by decide⟩) (by decide)); revert h0; decide
theorem not_holds_W12_L071 : ¬ L071 W12 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W12_L073 : ¬ L073 W12 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W12_L074 : ¬ L074 W12 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.2)
theorem not_holds_W12_L082 : ¬ L082 W12 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W12_L085 : ¬ L085 W12 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W12_L088 : ¬ L088 W12 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W12_L090 : ¬ L090 W12 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W12_L093 : ¬ L093 W12 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W12_L095 : ¬ L095 W12 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W12_L099 : ¬ L099 W12 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W12_L101 : ¬ L101 W12 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W12_L108 : ¬ L108 W12 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide) (by decide) (by decide); revert h0; decide
theorem not_holds_W12_L111 : ¬ L111 W12 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W12_L113 : ¬ L113 W12 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W12_L123 : ¬ L123 W12 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W12_L136 : ¬ L136 W12 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.2.2.1)
theorem not_holds_W13_L002 : ¬ L002 W13 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W13_L003 : ¬ L003 W13 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W13_L006 : ¬ L006 W13 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W13_L008 : ¬ L008 W13 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W13_L025 : ¬ L025 W13 := fun h => by have h0 := h ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W13_L026 : ¬ L026 W13 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩; revert h0; decide) (h.2)
theorem not_holds_W13_L027 : ¬ L027 W13 := fun h => by have h0 := h ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W13_L031 : ¬ L031 W13 := fun h => by have h0 := h ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W13_L038 : ¬ L038 W13 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W13_L040 : ¬ L040 W13 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W13_L042 : ¬ L042 W13 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W13_L043 : ¬ L043 W13 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W13_L044 : ¬ L044 W13 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W13_L047 : ¬ L047 W13 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩; revert h0; decide) (h.2.2)
theorem not_holds_W13_L051 : ¬ L051 W13 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.2.2)
theorem not_holds_W13_L059 : ¬ L059 W13 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W13_L073 : ¬ L073 W13 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W13_L074 : ¬ L074 W13 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.2)
theorem not_holds_W13_L082 : ¬ L082 W13 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W13_L084 : ¬ L084 W13 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W13_L085 : ¬ L085 W13 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W13_L086 : ¬ L086 W13 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W13_L087 : ¬ L087 W13 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W13_L092 : ¬ L092 W13 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W13_L101 : ¬ L101 W13 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W13_L103 : ¬ L103 W13 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W13_L105 : ¬ L105 W13 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W13_L110 : ¬ L110 W13 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W13_L111 : ¬ L111 W13 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W13_L114 : ¬ L114 W13 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W13_L115 : ¬ L115 W13 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W13_L123 : ¬ L123 W13 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W13_L124 : ¬ L124 W13 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W13_L129 : ¬ L129 W13 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.2.1)
theorem not_holds_W13_L131 : ¬ L131 W13 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W13_L132 : ¬ L132 W13 := fun h => by have h0 := h.1 ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W13_L136 : ¬ L136 W13 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.2.2.1)
theorem not_holds_W14_L034 : ¬ L034 W14 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W14_L035 : ¬ L035 W14 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W14_L069 : ¬ L069 W14 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W14_L070 : ¬ L070 W14 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W14_L071 : ¬ L071 W14 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W14_L078 : ¬ L078 W14 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W14_L091 : ¬ L091 W14 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W14_L093 : ¬ L093 W14 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W15_L000 : ¬ L000 W15 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W15_L001 : ¬ L001 W15 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W15_L002 : ¬ L002 W15 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W15_L003 : ¬ L003 W15 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W15_L005 : ¬ L005 W15 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W15_L007 : ¬ L007 W15 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W15_L008 : ¬ L008 W15 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W15_L009 : ¬ L009 W15 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W15_L011 : ¬ L011 W15 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W15_L013 : ¬ L013 W15 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide); revert h0; decide
theorem not_holds_W15_L017 : ¬ L017 W15 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide); revert h0; decide) (h.2)
theorem not_holds_W15_L019 : ¬ L019 W15 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide); revert h0; decide) (h.2.1)
theorem not_holds_W15_L022 : ¬ L022 W15 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide); revert h0; decide) (h.2.2.1)
theorem not_holds_W15_L023 : ¬ L023 W15 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W15_L034 : ¬ L034 W15 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W15_L035 : ¬ L035 W15 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W15_L040 : ¬ L040 W15 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W15_L042 : ¬ L042 W15 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W15_L043 : ¬ L043 W15 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W15_L044 : ¬ L044 W15 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W15_L045 : ¬ L045 W15 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W15_L049 : ¬ L049 W15 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W15_L050 : ¬ L050 W15 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.2)
theorem not_holds_W15_L051 : ¬ L051 W15 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.2.1)
theorem not_holds_W15_L053 : ¬ L053 W15 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W15_L054 : ¬ L054 W15 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.2)
theorem not_holds_W15_L059 : ¬ L059 W15 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W15_L061 : ¬ L061 W15 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W15_L062 : ¬ L062 W15 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.2)
theorem not_holds_W15_L064 : ¬ L064 W15 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W15_L065 : ¬ L065 W15 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.2)
theorem not_holds_W15_L066 : ¬ L066 W15 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ (all1_eq_of_bool (fun z => W15.actL ⟨0, by decide⟩ z) (fun z => W15.actL ⟨1, by decide⟩ z) (by decide)); revert h0; decide
theorem not_holds_W15_L070 : ¬ L070 W15 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W15_L073 : ¬ L073 W15 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W15_L074 : ¬ L074 W15 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.2)
theorem not_holds_W15_L083 : ¬ L083 W15 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W15_L084 : ¬ L084 W15 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W15_L086 : ¬ L086 W15 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W15_L087 : ¬ L087 W15 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W15_L092 : ¬ L092 W15 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W15_L096 : ¬ L096 W15 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W15_L097 : ¬ L097 W15 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W15_L098 : ¬ L098 W15 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W15_L099 : ¬ L099 W15 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W15_L101 : ¬ L101 W15 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W15_L103 : ¬ L103 W15 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W15_L105 : ¬ L105 W15 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W15_L108 : ¬ L108 W15 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide) (by decide) (by decide); revert h0; decide
theorem not_holds_W15_L110 : ¬ L110 W15 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W15_L111 : ¬ L111 W15 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W15_L114 : ¬ L114 W15 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W15_L115 : ¬ L115 W15 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W15_L116 : ¬ L116 W15 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W15_L117 : ¬ L117 W15 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.2.2.2)
theorem not_holds_W15_L118 : ¬ L118 W15 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide); revert h0; decide) (h.2.2.1)
theorem not_holds_W15_L119 : ¬ L119 W15 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide); revert h0; decide) (h.2.2.1)
theorem not_holds_W15_L120 : ¬ L120 W15 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide); revert h0; decide) (h.2.2)
theorem not_holds_W15_L122 : ¬ L122 W15 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide); revert h0; decide) (h.2.2.2.2.1)
theorem not_holds_W15_L123 : ¬ L123 W15 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W15_L124 : ¬ L124 W15 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W15_L125 : ¬ L125 W15 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W15_L126 : ¬ L126 W15 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W15_L129 : ¬ L129 W15 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.2.1)
theorem not_holds_W15_L130 : ¬ L130 W15 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.2.1)
theorem not_holds_W15_L131 : ¬ L131 W15 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W15_L132 : ¬ L132 W15 := fun h => by have h0 := h.1 ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W15_L138 : ¬ L138 W15 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W15_L139 : ¬ L139 W15 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W15_L140 : ¬ L140 W15 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W15_L142 : ¬ L142 W15 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W16_L024 : ¬ L024 W16 := fun h => by have h0 := h ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W16_L026 : ¬ L026 W16 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W16_L027 : ¬ L027 W16 := fun h => by have h0 := h ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W16_L030 : ¬ L030 W16 := fun h => by have h0 := h ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W16_L037 : ¬ L037 W16 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W16_L072 : ¬ L072 W16 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W16_L074 : ¬ L074 W16 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W16_L079 : ¬ L079 W16 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W16_L080 : ¬ L080 W16 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W16_L081 : ¬ L081 W16 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W16_L089 : ¬ L089 W16 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W16_L090 : ¬ L090 W16 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.2)
theorem not_holds_W16_L091 : ¬ L091 W16 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W16_L100 : ¬ L100 W16 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W16_L133 : ¬ L133 W16 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩; revert h0; decide) (h.2)
theorem not_holds_W16_L136 : ¬ L136 W16 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.2.1)
theorem not_holds_W16_L139 : ¬ L139 W16 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W17_L024 : ¬ L024 W17 := fun h => by have h0 := h ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W17_L025 : ¬ L025 W17 := fun h => by have h0 := h ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W17_L026 : ¬ L026 W17 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W17_L028 : ¬ L028 W17 := fun h => by have h0 := h ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W17_L029 : ¬ L029 W17 := fun h => by have h0 := h ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W17_L030 : ¬ L030 W17 := fun h => by have h0 := h ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W17_L031 : ¬ L031 W17 := fun h => by have h0 := h ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W17_L036 : ¬ L036 W17 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W17_L037 : ¬ L037 W17 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W17_L038 : ¬ L038 W17 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W17_L040 : ¬ L040 W17 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W17_L042 : ¬ L042 W17 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W17_L043 : ¬ L043 W17 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W17_L044 : ¬ L044 W17 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W17_L045 : ¬ L045 W17 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W17_L056 : ¬ L056 W17 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W17_L057 : ¬ L057 W17 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.2)
theorem not_holds_W17_L071 : ¬ L071 W17 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W17_L073 : ¬ L073 W17 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W17_L082 : ¬ L082 W17 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W17_L088 : ¬ L088 W17 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W17_L090 : ¬ L090 W17 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W17_L091 : ¬ L091 W17 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W17_L092 : ¬ L092 W17 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W17_L093 : ¬ L093 W17 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W17_L094 : ¬ L094 W17 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W17_L095 : ¬ L095 W17 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W17_L101 : ¬ L101 W17 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W17_L103 : ¬ L103 W17 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W17_L105 : ¬ L105 W17 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W17_L106 : ¬ L106 W17 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W17_L120 : ¬ L120 W17 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W17_L131 : ¬ L131 W17 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W17_L132 : ¬ L132 W17 := fun h => by have h0 := h.1 ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W17_L133 : ¬ L133 W17 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W17_L134 : ¬ L134 W17 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W17_L135 : ¬ L135 W17 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W17_L136 : ¬ L136 W17 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W17_L139 : ¬ L139 W17 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W17_L142 : ¬ L142 W17 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩; revert h0; decide) (h.2.1)
theorem not_holds_W18_L009 : ¬ L009 W18 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W18_L011 : ¬ L011 W18 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W18_L027 : ¬ L027 W18 := fun h => by have h0 := h ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W18_L029 : ¬ L029 W18 := fun h => by have h0 := h ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W18_L033 : ¬ L033 W18 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide); revert h0; decide
theorem not_holds_W18_L034 : ¬ L034 W18 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W18_L052 : ¬ L052 W18 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W18_L054 : ¬ L054 W18 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W18_L088 : ¬ L088 W18 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W18_L090 : ¬ L090 W18 := fun h => (fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W18_L094 : ¬ L094 W18 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W19_L008 : ¬ L008 W19 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W19_L024 : ¬ L024 W19 := fun h => by have h0 := h ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W19_L027 : ¬ L027 W19 := fun h => by have h0 := h ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W19_L028 : ¬ L028 W19 := fun h => by have h0 := h ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W19_L029 : ¬ L029 W19 := fun h => by have h0 := h ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W19_L030 : ¬ L030 W19 := fun h => by have h0 := h ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W19_L037 : ¬ L037 W19 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W19_L041 : ¬ L041 W19 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W19_L055 : ¬ L055 W19 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W19_L056 : ¬ L056 W19 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W19_L057 : ¬ L057 W19 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W19_L072 : ¬ L072 W19 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W19_L079 : ¬ L079 W19 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W19_L080 : ¬ L080 W19 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W19_L081 : ¬ L081 W19 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W19_L093 : ¬ L093 W19 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W19_L094 : ¬ L094 W19 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W19_L095 : ¬ L095 W19 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W19_L100 : ¬ L100 W19 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W19_L102 : ¬ L102 W19 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W19_L104 : ¬ L104 W19 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W19_L123 : ¬ L123 W19 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W19_L124 : ¬ L124 W19 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W19_L133 : ¬ L133 W19 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩; revert h0; decide) (h.2)
theorem not_holds_W20_L036 : ¬ L036 W20 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W20_L037 : ¬ L037 W20 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W20_L072 : ¬ L072 W20 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W20_L075 : ¬ L075 W20 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W20_L077 : ¬ L077 W20 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W20_L081 : ¬ L081 W20 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨2, by decide⟩; revert h0; decide
theorem not_holds_W20_L093 : ¬ L093 W20 := fun h => by have h0 := h ⟨2, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W20_L133 : ¬ L133 W20 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W20_L135 : ¬ L135 W20 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W20_L136 : ¬ L136 W20 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W21_L027 : ¬ L027 W21 := fun h => by have h0 := h ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W21_L029 : ¬ L029 W21 := fun h => by have h0 := h ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W21_L030 : ¬ L030 W21 := fun h => by have h0 := h ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W21_L033 : ¬ L033 W21 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide); revert h0; decide
theorem not_holds_W21_L039 : ¬ L039 W21 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W21_L049 : ¬ L049 W21 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W21_L061 : ¬ L061 W21 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W21_L064 : ¬ L064 W21 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W21_L070 : ¬ L070 W21 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W21_L072 : ¬ L072 W21 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W21_L079 : ¬ L079 W21 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W21_L080 : ¬ L080 W21 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W21_L081 : ¬ L081 W21 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W21_L089 : ¬ L089 W21 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W21_L090 : ¬ L090 W21 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.2)
theorem not_holds_W21_L107 : ¬ L107 W21 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W21_L135 : ¬ L135 W21 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.2)
theorem not_holds_W21_L138 : ¬ L138 W21 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W22_L010 : ¬ L010 W22 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W22_L011 : ¬ L011 W22 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.2)
theorem not_holds_W22_L027 : ¬ L027 W22 := fun h => by have h0 := h ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W22_L028 : ¬ L028 W22 := fun h => by have h0 := h ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W22_L032 : ¬ L032 W22 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide); revert h0; decide
theorem not_holds_W22_L035 : ¬ L035 W22 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W22_L053 : ¬ L053 W22 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W22_L054 : ¬ L054 W22 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.2)
theorem not_holds_W22_L089 : ¬ L089 W22 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W23_L002 : ¬ L002 W23 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W23_L040 : ¬ L040 W23 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W23_L041 : ¬ L041 W23 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W23_L042 : ¬ L042 W23 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W23_L043 : ¬ L043 W23 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W23_L044 : ¬ L044 W23 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W23_L046 : ¬ L046 W23 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W23_L047 : ¬ L047 W23 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W23_L048 : ¬ L048 W23 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W23_L049 : ¬ L049 W23 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W23_L050 : ¬ L050 W23 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W23_L051 : ¬ L051 W23 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W23_L058 : ¬ L058 W23 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W23_L059 : ¬ L059 W23 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W23_L069 : ¬ L069 W23 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W23_L070 : ¬ L070 W23 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W23_L072 : ¬ L072 W23 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W23_L073 : ¬ L073 W23 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W23_L074 : ¬ L074 W23 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W23_L079 : ¬ L079 W23 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W23_L080 : ¬ L080 W23 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W23_L084 : ¬ L084 W23 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W23_L085 : ¬ L085 W23 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W23_L092 : ¬ L092 W23 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W23_L100 : ¬ L100 W23 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W23_L101 : ¬ L101 W23 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W23_L102 : ¬ L102 W23 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W23_L103 : ¬ L103 W23 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W23_L104 : ¬ L104 W23 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W23_L105 : ¬ L105 W23 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W23_L127 : ¬ L127 W23 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W23_L131 : ¬ L131 W23 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W23_L132 : ¬ L132 W23 := fun h => by have h0 := h.1 ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W23_L137 : ¬ L137 W23 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W23_L138 : ¬ L138 W23 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W24_L028 : ¬ L028 W24 := fun h => by have h0 := h ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W24_L031 : ¬ L031 W24 := fun h => by have h0 := h ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W24_L032 : ¬ L032 W24 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide); revert h0; decide
theorem not_holds_W24_L036 : ¬ L036 W24 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W24_L048 : ¬ L048 W24 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W24_L060 : ¬ L060 W24 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W24_L063 : ¬ L063 W24 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W24_L069 : ¬ L069 W24 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W24_L071 : ¬ L071 W24 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W24_L073 : ¬ L073 W24 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W24_L082 : ¬ L082 W24 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W24_L088 : ¬ L088 W24 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W24_L090 : ¬ L090 W24 := fun h => (fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W24_L091 : ¬ L091 W24 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W24_L106 : ¬ L106 W24 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W24_L134 : ¬ L134 W24 := fun h => (fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W24_L135 : ¬ L135 W24 := fun h => (fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W24_L137 : ¬ L137 W24 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W25_L007 : ¬ L007 W25 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W25_L030 : ¬ L030 W25 := fun h => by have h0 := h ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W25_L031 : ¬ L031 W25 := fun h => by have h0 := h ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W25_L048 : ¬ L048 W25 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W25_L060 : ¬ L060 W25 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W25_L069 : ¬ L069 W25 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W25_L070 : ¬ L070 W25 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W25_L071 : ¬ L071 W25 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W25_L100 : ¬ L100 W25 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W25_L101 : ¬ L101 W25 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W25_L104 : ¬ L104 W25 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W25_L137 : ¬ L137 W25 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W25_L138 : ¬ L138 W25 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W26_L003 : ¬ L003 W26 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W26_L006 : ¬ L006 W26 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W26_L036 : ¬ L036 W26 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W26_L039 : ¬ L039 W26 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W26_L060 : ¬ L060 W26 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W26_L061 : ¬ L061 W26 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W26_L062 : ¬ L062 W26 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W26_L071 : ¬ L071 W26 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W26_L088 : ¬ L088 W26 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W26_L089 : ¬ L089 W26 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W26_L090 : ¬ L090 W26 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W26_L106 : ¬ L106 W26 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W26_L107 : ¬ L107 W26 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W26_L110 : ¬ L110 W26 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W26_L111 : ¬ L111 W26 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W26_L114 : ¬ L114 W26 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W26_L129 : ¬ L129 W26 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.2.1)
theorem not_holds_W26_L134 : ¬ L134 W26 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W26_L135 : ¬ L135 W26 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W27_L036 : ¬ L036 W27 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨2, by decide⟩; revert h0; decide
theorem not_holds_W27_L039 : ¬ L039 W27 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩; revert h0; decide
theorem not_holds_W27_L075 : ¬ L075 W27 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨2, by decide⟩; revert h0; decide
theorem not_holds_W27_L076 : ¬ L076 W27 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨2, by decide⟩; revert h0; decide
theorem not_holds_W27_L077 : ¬ L077 W27 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨2, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W27_L078 : ¬ L078 W27 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨2, by decide⟩; revert h0; decide
theorem not_holds_W27_L088 : ¬ L088 W27 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨2, by decide⟩; revert h0; decide
theorem not_holds_W27_L089 : ¬ L089 W27 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩; revert h0; decide
theorem not_holds_W27_L090 : ¬ L090 W27 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨2, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W27_L106 : ¬ L106 W27 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨2, by decide⟩; revert h0; decide
theorem not_holds_W27_L107 : ¬ L107 W27 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨2, by decide⟩; revert h0; decide
theorem not_holds_W27_L135 : ¬ L135 W27 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨2, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W28_L036 : ¬ L036 W28 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W28_L038 : ¬ L038 W28 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W28_L052 : ¬ L052 W28 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W28_L063 : ¬ L063 W28 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W28_L071 : ¬ L071 W28 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W28_L075 : ¬ L075 W28 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W28_L076 : ¬ L076 W28 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W28_L077 : ¬ L077 W28 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W28_L078 : ¬ L078 W28 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W28_L088 : ¬ L088 W28 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W28_L090 : ¬ L090 W28 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W28_L106 : ¬ L106 W28 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W28_L109 : ¬ L109 W28 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide) (by decide) (by decide) (by decide); revert h0; decide
theorem not_holds_W28_L135 : ¬ L135 W28 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W28_L136 : ¬ L136 W28 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W29_L003 : ¬ L003 W29 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W29_L005 : ¬ L005 W29 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W29_L028 : ¬ L028 W29 := fun h => by have h0 := h ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W29_L029 : ¬ L029 W29 := fun h => by have h0 := h ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W29_L055 : ¬ L055 W29 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W29_L056 : ¬ L056 W29 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W29_L057 : ¬ L057 W29 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W29_L086 : ¬ L086 W29 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W29_L087 : ¬ L087 W29 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W29_L093 : ¬ L093 W29 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W29_L094 : ¬ L094 W29 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W29_L095 : ¬ L095 W29 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W29_L110 : ¬ L110 W29 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W29_L111 : ¬ L111 W29 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W29_L114 : ¬ L114 W29 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W29_L117 : ¬ L117 W29 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.2.2.2)
theorem not_holds_W29_L123 : ¬ L123 W29 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.2)
theorem not_holds_W29_L129 : ¬ L129 W29 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.2.1)
theorem not_holds_W30_L009 : ¬ L009 W30 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W30_L044 : ¬ L044 W30 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.2.2)
theorem not_holds_W30_L052 : ¬ L052 W30 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W30_L055 : ¬ L055 W30 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W30_L057 : ¬ L057 W30 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W30_L093 : ¬ L093 W30 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W30_L095 : ¬ L095 W30 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W30_L126 : ¬ L126 W30 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W30_L131 : ¬ L131 W30 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.2)
theorem not_holds_W30_L132 : ¬ L132 W30 := fun h => by have h0 := h.2 ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W30_L139 : ¬ L139 W30 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W30_L142 : ¬ L142 W30 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W31_L030 : ¬ L030 W31 := fun h => by have h0 := h ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W31_L031 : ¬ L031 W31 := fun h => by have h0 := h ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W31_L037 : ¬ L037 W31 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W31_L039 : ¬ L039 W31 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W31_L072 : ¬ L072 W31 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W31_L079 : ¬ L079 W31 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W31_L080 : ¬ L080 W31 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W31_L081 : ¬ L081 W31 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W31_L089 : ¬ L089 W31 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W31_L100 : ¬ L100 W31 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W31_L104 : ¬ L104 W31 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W31_L107 : ¬ L107 W31 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W32_L028 : ¬ L028 W32 := fun h => by have h0 := h ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W32_L029 : ¬ L029 W32 := fun h => by have h0 := h ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W32_L036 : ¬ L036 W32 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W32_L039 : ¬ L039 W32 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W32_L060 : ¬ L060 W32 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W32_L061 : ¬ L061 W32 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W32_L062 : ¬ L062 W32 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W32_L071 : ¬ L071 W32 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W32_L086 : ¬ L086 W32 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W32_L087 : ¬ L087 W32 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W32_L088 : ¬ L088 W32 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W32_L089 : ¬ L089 W32 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W32_L090 : ¬ L090 W32 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W32_L093 : ¬ L093 W32 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W32_L094 : ¬ L094 W32 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W32_L095 : ¬ L095 W32 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W32_L106 : ¬ L106 W32 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W32_L107 : ¬ L107 W32 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W32_L134 : ¬ L134 W32 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W32_L135 : ¬ L135 W32 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W33_L036 : ¬ L036 W33 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W33_L071 : ¬ L071 W33 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W33_L075 : ¬ L075 W33 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W33_L078 : ¬ L078 W33 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩; revert h0; decide
theorem not_holds_W33_L106 : ¬ L106 W33 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W34_L036 : ¬ L036 W34 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W34_L039 : ¬ L039 W34 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W34_L052 : ¬ L052 W34 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W34_L076 : ¬ L076 W34 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W34_L078 : ¬ L078 W34 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W34_L089 : ¬ L089 W34 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W34_L106 : ¬ L106 W34 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W34_L107 : ¬ L107 W34 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W34_L109 : ¬ L109 W34 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide) (by decide) (by decide); revert h0; decide
theorem not_holds_W34_L135 : ¬ L135 W34 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W35_L037 : ¬ L037 W35 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩; revert h0; decide
theorem not_holds_W35_L075 : ¬ L075 W35 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W35_L077 : ¬ L077 W35 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W35_L128 : ¬ L128 W35 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W35_L136 : ¬ L136 W35 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩; revert h0; decide) (h.2.1)
theorem not_holds_W36_L000 : ¬ L000 W36 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W36_L001 : ¬ L001 W36 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W36_L002 : ¬ L002 W36 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨2, by decide⟩; revert h0; decide
theorem not_holds_W36_L004 : ¬ L004 W36 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W36_L007 : ¬ L007 W36 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W36_L009 : ¬ L009 W36 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W36_L010 : ¬ L010 W36 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W36_L011 : ¬ L011 W36 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W36_L013 : ¬ L013 W36 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide); revert h0; decide
theorem not_holds_W36_L014 : ¬ L014 W36 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide); revert h0; decide
theorem not_holds_W36_L017 : ¬ L017 W36 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide); revert h0; decide) (h.2)
theorem not_holds_W36_L018 : ¬ L018 W36 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide); revert h0; decide) (h.1)
theorem not_holds_W36_L019 : ¬ L019 W36 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide); revert h0; decide) (h.2.1)
theorem not_holds_W36_L022 : ¬ L022 W36 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide); revert h0; decide) (h.2.2.1)
theorem not_holds_W36_L023 : ¬ L023 W36 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide); revert h0; decide) (h.2.2.2.1)
theorem not_holds_W36_L034 : ¬ L034 W36 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W36_L035 : ¬ L035 W36 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W36_L036 : ¬ L036 W36 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W36_L037 : ¬ L037 W36 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩; revert h0; decide
theorem not_holds_W36_L038 : ¬ L038 W36 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W36_L039 : ¬ L039 W36 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W36_L040 : ¬ L040 W36 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨2, by decide⟩; revert h0; decide
theorem not_holds_W36_L041 : ¬ L041 W36 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨6, by decide⟩; revert h0; decide
theorem not_holds_W36_L042 : ¬ L042 W36 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨2, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W36_L043 : ¬ L043 W36 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨2, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W36_L044 : ¬ L044 W36 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨2, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W36_L045 : ¬ L045 W36 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨2, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W36_L046 : ¬ L046 W36 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨6, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W36_L047 : ¬ L047 W36 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨6, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W36_L048 : ¬ L048 W36 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩; revert h0; decide
theorem not_holds_W36_L049 : ¬ L049 W36 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩; revert h0; decide
theorem not_holds_W36_L050 : ¬ L050 W36 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W36_L051 : ¬ L051 W36 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W36_L052 : ¬ L052 W36 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W36_L053 : ¬ L053 W36 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W36_L054 : ¬ L054 W36 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W36_L058 : ¬ L058 W36 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨6, by decide⟩; revert h0; decide
theorem not_holds_W36_L059 : ¬ L059 W36 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨2, by decide⟩; revert h0; decide
theorem not_holds_W36_L060 : ¬ L060 W36 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨6, by decide⟩ ⟨2, by decide⟩; revert h0; decide
theorem not_holds_W36_L061 : ¬ L061 W36 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W36_L062 : ¬ L062 W36 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨6, by decide⟩ ⟨2, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W36_L069 : ¬ L069 W36 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩; revert h0; decide
theorem not_holds_W36_L070 : ¬ L070 W36 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩; revert h0; decide
theorem not_holds_W36_L071 : ¬ L071 W36 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W36_L072 : ¬ L072 W36 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨6, by decide⟩; revert h0; decide
theorem not_holds_W36_L073 : ¬ L073 W36 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩; revert h0; decide
theorem not_holds_W36_L074 : ¬ L074 W36 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨6, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W36_L075 : ¬ L075 W36 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W36_L076 : ¬ L076 W36 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W36_L077 : ¬ L077 W36 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W36_L078 : ¬ L078 W36 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩; revert h0; decide
theorem not_holds_W36_L079 : ¬ L079 W36 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨6, by decide⟩; revert h0; decide
theorem not_holds_W36_L080 : ¬ L080 W36 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨6, by decide⟩; revert h0; decide
theorem not_holds_W36_L081 : ¬ L081 W36 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨2, by decide⟩; revert h0; decide
theorem not_holds_W36_L082 : ¬ L082 W36 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨2, by decide⟩; revert h0; decide
theorem not_holds_W36_L083 : ¬ L083 W36 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W36_L084 : ¬ L084 W36 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨2, by decide⟩; revert h0; decide
theorem not_holds_W36_L085 : ¬ L085 W36 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨6, by decide⟩; revert h0; decide
theorem not_holds_W36_L088 : ¬ L088 W36 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩; revert h0; decide
theorem not_holds_W36_L089 : ¬ L089 W36 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨6, by decide⟩; revert h0; decide
theorem not_holds_W36_L090 : ¬ L090 W36 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W36_L091 : ¬ L091 W36 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩; revert h0; decide
theorem not_holds_W36_L092 : ¬ L092 W36 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩; revert h0; decide
theorem not_holds_W36_L096 : ¬ L096 W36 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W36_L097 : ¬ L097 W36 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩; revert h0; decide
theorem not_holds_W36_L098 : ¬ L098 W36 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W36_L099 : ¬ L099 W36 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W36_L100 : ¬ L100 W36 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨6, by decide⟩; revert h0; decide
theorem not_holds_W36_L101 : ¬ L101 W36 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨2, by decide⟩; revert h0; decide
theorem not_holds_W36_L102 : ¬ L102 W36 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨6, by decide⟩; revert h0; decide
theorem not_holds_W36_L103 : ¬ L103 W36 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨2, by decide⟩; revert h0; decide
theorem not_holds_W36_L104 : ¬ L104 W36 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨6, by decide⟩; revert h0; decide
theorem not_holds_W36_L105 : ¬ L105 W36 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨2, by decide⟩; revert h0; decide
theorem not_holds_W36_L108 : ¬ L108 W36 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide) (by decide) (by decide); revert h0; decide
theorem not_holds_W36_L109 : ¬ L109 W36 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide) (by decide) (by decide); revert h0; decide
theorem not_holds_W36_L112 : ¬ L112 W36 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W36_L113 : ¬ L113 W36 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W36_L118 : ¬ L118 W36 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide); revert h0; decide) (h.2.2.1)
theorem not_holds_W36_L119 : ¬ L119 W36 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide); revert h0; decide) (h.2.2.1)
theorem not_holds_W36_L120 : ¬ L120 W36 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide); revert h0; decide) (h.2.2)
theorem not_holds_W36_L121 : ¬ L121 W36 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide); revert h0; decide) (h.2.1)
theorem not_holds_W36_L122 : ¬ L122 W36 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide); revert h0; decide) (h.2.2.2.2.1)
theorem not_holds_W36_L125 : ¬ L125 W36 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide); revert h0; decide) (h.2.2.2.1)
theorem not_holds_W36_L126 : ¬ L126 W36 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W36_L127 : ¬ L127 W36 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨6, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W36_L128 : ¬ L128 W36 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W36_L130 : ¬ L130 W36 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide); revert h0; decide) (h.2.2.2.2.2.1)
theorem not_holds_W36_L131 : ¬ L131 W36 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨2, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W36_L132 : ¬ L132 W36 := fun h => by have h0 := h.1 ⟨0, by decide⟩ ⟨2, by decide⟩; revert h0; decide
theorem not_holds_W36_L133 : ¬ L133 W36 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W36_L134 : ¬ L134 W36 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W36_L135 : ¬ L135 W36 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W36_L136 : ¬ L136 W36 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W36_L137 : ¬ L137 W36 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨6, by decide⟩; revert h0; decide
theorem not_holds_W36_L138 : ¬ L138 W36 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨2, by decide⟩; revert h0; decide
theorem not_holds_W36_L139 : ¬ L139 W36 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W36_L140 : ¬ L140 W36 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W36_L141 : ¬ L141 W36 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W36_L142 : ¬ L142 W36 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W37_L029 : ¬ L029 W37 := fun h => by have h0 := h ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W37_L056 : ¬ L056 W37 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W37_L057 : ¬ L057 W37 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.2)
theorem not_holds_W37_L094 : ¬ L094 W37 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W37_L095 : ¬ L095 W37 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.2)
theorem not_holds_W38_L031 : ¬ L031 W38 := fun h => by have h0 := h ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W38_L073 : ¬ L073 W38 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W38_L074 : ¬ L074 W38 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.2)
theorem not_holds_W38_L076 : ¬ L076 W38 := fun h => by have h0 := h ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W38_L077 : ¬ L077 W38 := fun h => (fun h => by have h0 := h ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.2)
theorem not_holds_W38_L082 : ¬ L082 W38 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W39_L039 : ¬ L039 W39 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W39_L053 : ¬ L053 W39 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W39_L064 : ¬ L064 W39 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W39_L070 : ¬ L070 W39 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W39_L076 : ¬ L076 W39 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W39_L078 : ¬ L078 W39 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W39_L089 : ¬ L089 W39 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W39_L107 : ¬ L107 W39 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W39_L135 : ¬ L135 W39 := fun h => (fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.2)
theorem not_holds_W39_L138 : ¬ L138 W39 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W40_L007 : ¬ L007 W40 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨2, by decide⟩; revert h0; decide
theorem not_holds_W40_L030 : ¬ L030 W40 := fun h => by have h0 := h ⟨2, by decide⟩; revert h0; decide
theorem not_holds_W40_L072 : ¬ L072 W40 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩; revert h0; decide
theorem not_holds_W40_L074 : ¬ L074 W40 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W40_L079 : ¬ L079 W40 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨2, by decide⟩; revert h0; decide
theorem not_holds_W40_L080 : ¬ L080 W40 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨2, by decide⟩; revert h0; decide
theorem not_holds_W40_L081 : ¬ L081 W40 := fun h => by have h0 := h ⟨2, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W41_L000 : ¬ L000 W41 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W41_L001 : ¬ L001 W41 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W41_L002 : ¬ L002 W41 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W41_L003 : ¬ L003 W41 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W41_L005 : ¬ L005 W41 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W41_L007 : ¬ L007 W41 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W41_L009 : ¬ L009 W41 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W41_L010 : ¬ L010 W41 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W41_L011 : ¬ L011 W41 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W41_L023 : ¬ L023 W41 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W41_L024 : ¬ L024 W41 := fun h => by have h0 := h ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W41_L025 : ¬ L025 W41 := fun h => by have h0 := h ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W41_L026 : ¬ L026 W41 := fun h => (fun h => by have h0 := h ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W41_L028 : ¬ L028 W41 := fun h => by have h0 := h ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W41_L029 : ¬ L029 W41 := fun h => by have h0 := h ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W41_L030 : ¬ L030 W41 := fun h => by have h0 := h ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W41_L031 : ¬ L031 W41 := fun h => by have h0 := h ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W41_L034 : ¬ L034 W41 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W41_L035 : ¬ L035 W41 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W41_L036 : ¬ L036 W41 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W41_L037 : ¬ L037 W41 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W41_L038 : ¬ L038 W41 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W41_L039 : ¬ L039 W41 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W41_L040 : ¬ L040 W41 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W41_L041 : ¬ L041 W41 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W41_L042 : ¬ L042 W41 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W41_L043 : ¬ L043 W41 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W41_L044 : ¬ L044 W41 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W41_L045 : ¬ L045 W41 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W41_L046 : ¬ L046 W41 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W41_L047 : ¬ L047 W41 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W41_L048 : ¬ L048 W41 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W41_L049 : ¬ L049 W41 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W41_L050 : ¬ L050 W41 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W41_L051 : ¬ L051 W41 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W41_L052 : ¬ L052 W41 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W41_L053 : ¬ L053 W41 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W41_L054 : ¬ L054 W41 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W41_L055 : ¬ L055 W41 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W41_L056 : ¬ L056 W41 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W41_L057 : ¬ L057 W41 := fun h => (fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W41_L058 : ¬ L058 W41 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W41_L059 : ¬ L059 W41 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W41_L060 : ¬ L060 W41 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W41_L061 : ¬ L061 W41 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W41_L062 : ¬ L062 W41 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W41_L063 : ¬ L063 W41 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W41_L064 : ¬ L064 W41 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W41_L065 : ¬ L065 W41 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W41_L069 : ¬ L069 W41 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W41_L070 : ¬ L070 W41 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W41_L071 : ¬ L071 W41 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W41_L072 : ¬ L072 W41 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W41_L073 : ¬ L073 W41 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W41_L074 : ¬ L074 W41 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W41_L075 : ¬ L075 W41 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W41_L076 : ¬ L076 W41 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W41_L077 : ¬ L077 W41 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W41_L078 : ¬ L078 W41 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W41_L079 : ¬ L079 W41 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W41_L080 : ¬ L080 W41 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W41_L081 : ¬ L081 W41 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W41_L082 : ¬ L082 W41 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W41_L083 : ¬ L083 W41 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W41_L084 : ¬ L084 W41 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W41_L085 : ¬ L085 W41 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W41_L086 : ¬ L086 W41 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W41_L087 : ¬ L087 W41 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W41_L088 : ¬ L088 W41 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W41_L089 : ¬ L089 W41 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W41_L090 : ¬ L090 W41 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W41_L091 : ¬ L091 W41 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W41_L092 : ¬ L092 W41 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W41_L093 : ¬ L093 W41 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W41_L094 : ¬ L094 W41 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W41_L095 : ¬ L095 W41 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W41_L096 : ¬ L096 W41 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W41_L097 : ¬ L097 W41 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W41_L098 : ¬ L098 W41 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W41_L099 : ¬ L099 W41 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W41_L100 : ¬ L100 W41 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W41_L101 : ¬ L101 W41 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W41_L102 : ¬ L102 W41 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W41_L103 : ¬ L103 W41 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W41_L104 : ¬ L104 W41 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨3, by decide⟩; revert h0; decide
theorem not_holds_W41_L105 : ¬ L105 W41 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W41_L106 : ¬ L106 W41 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W41_L107 : ¬ L107 W41 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W41_L110 : ¬ L110 W41 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W41_L111 : ¬ L111 W41 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W41_L114 : ¬ L114 W41 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W41_L115 : ¬ L115 W41 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W41_L116 : ¬ L116 W41 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W41_L117 : ¬ L117 W41 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.2.2.2)
theorem not_holds_W41_L119 : ¬ L119 W41 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.2.2.2.2.2)
theorem not_holds_W41_L120 : ¬ L120 W41 := fun h => (fun h => by have h0 := h ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W41_L121 : ¬ L121 W41 := fun h => (fun h => by have h0 := h ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W41_L122 : ¬ L122 W41 := fun h => (fun h => by have h0 := h ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W41_L123 : ¬ L123 W41 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.2)
theorem not_holds_W41_L126 : ¬ L126 W41 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W41_L127 : ¬ L127 W41 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W41_L128 : ¬ L128 W41 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W41_L129 : ¬ L129 W41 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W41_L130 : ¬ L130 W41 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W41_L131 : ¬ L131 W41 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W41_L132 : ¬ L132 W41 := fun h => by have h0 := h.1 ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W41_L133 : ¬ L133 W41 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W41_L134 : ¬ L134 W41 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W41_L135 : ¬ L135 W41 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W41_L136 : ¬ L136 W41 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W41_L137 : ¬ L137 W41 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W41_L138 : ¬ L138 W41 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W41_L139 : ¬ L139 W41 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W41_L140 : ¬ L140 W41 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W41_L141 : ¬ L141 W41 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W41_L142 : ¬ L142 W41 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W42_L037 : ¬ L037 W42 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W42_L039 : ¬ L039 W42 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W42_L053 : ¬ L053 W42 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W42_L064 : ¬ L064 W42 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W42_L076 : ¬ L076 W42 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W42_L089 : ¬ L089 W42 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W42_L107 : ¬ L107 W42 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W43_L010 : ¬ L010 W43 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W43_L053 : ¬ L053 W43 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W43_L056 : ¬ L056 W43 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W43_L057 : ¬ L057 W43 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.2)
theorem not_holds_W43_L094 : ¬ L094 W43 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W43_L095 : ¬ L095 W43 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.2)
theorem not_holds_W44_L004 : ¬ L004 W44 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W44_L006 : ¬ L006 W44 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W44_L055 : ¬ L055 W44 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W44_L057 : ¬ L057 W44 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W44_L093 : ¬ L093 W44 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W44_L095 : ¬ L095 W44 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W44_L112 : ¬ L112 W44 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W44_L113 : ¬ L113 W44 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W44_L131 : ¬ L131 W44 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.2)
theorem not_holds_W44_L140 : ¬ L140 W44 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W45_L039 : ¬ L039 W45 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W45_L076 : ¬ L076 W45 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W45_L078 : ¬ L078 W45 := fun h => by have h0 := h ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W45_L107 : ¬ L107 W45 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W46_L069 : ¬ L069 W46 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W46_L080 : ¬ L080 W46 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W46_L106 : ¬ L106 W46 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W47_L008 : ¬ L008 W47 := fun h => by have h0 := h ⟨3, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W47_L055 : ¬ L055 W47 := fun h => by have h0 := h ⟨3, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W47_L056 : ¬ L056 W47 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨3, by decide⟩; revert h0; decide
theorem not_holds_W47_L057 : ¬ L057 W47 := fun h => (fun h => by have h0 := h ⟨3, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W47_L093 : ¬ L093 W47 := fun h => by have h0 := h ⟨3, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W47_L094 : ¬ L094 W47 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨3, by decide⟩; revert h0; decide
theorem not_holds_W47_L095 : ¬ L095 W47 := fun h => (fun h => by have h0 := h ⟨3, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W47_L123 : ¬ L123 W47 := fun h => (fun h => by have h0 := h ⟨3, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W47_L124 : ¬ L124 W47 := fun h => (fun h => by have h0 := h ⟨3, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W48_L007 : ¬ L007 W48 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W49_L027 : ¬ L027 W49 := fun h => by have h0 := h ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W50_L070 : ¬ L070 W50 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W51_L071 : ¬ L071 W51 := fun h => by have h0 := h ⟨3, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩; revert h0; decide
theorem not_holds_W51_L079 : ¬ L079 W51 := fun h => by have h0 := h ⟨3, by decide⟩ ⟨2, by decide⟩; revert h0; decide
theorem not_holds_W51_L088 : ¬ L088 W51 := fun h => by have h0 := h ⟨3, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W51_L089 : ¬ L089 W51 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨3, by decide⟩ ⟨2, by decide⟩; revert h0; decide
theorem not_holds_W51_L090 : ¬ L090 W51 := fun h => (fun h => by have h0 := h ⟨3, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W51_L091 : ¬ L091 W51 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨3, by decide⟩ ⟨2, by decide⟩; revert h0; decide
theorem not_holds_W51_L100 : ¬ L100 W51 := fun h => by have h0 := h ⟨3, by decide⟩ ⟨2, by decide⟩; revert h0; decide
theorem not_holds_W51_L101 : ¬ L101 W51 := fun h => by have h0 := h ⟨3, by decide⟩ ⟨2, by decide⟩; revert h0; decide
theorem not_holds_W52_L039 : ¬ L039 W52 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W52_L076 : ¬ L076 W52 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W52_L077 : ¬ L077 W52 := fun h => (fun h => by have h0 := h ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.2)
theorem not_holds_W52_L107 : ¬ L107 W52 := fun h => by have h0 := h ⟨2, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W52_L135 : ¬ L135 W52 := fun h => (fun h => by have h0 := h ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.2)
theorem not_holds_W53_L081 : ¬ L081 W53 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W53_L082 : ¬ L082 W53 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W54_L075 : ¬ L075 W54 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W54_L077 : ¬ L077 W54 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W55_L006 : ¬ L006 W55 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨3, by decide⟩; revert h0; decide
theorem not_holds_W55_L038 : ¬ L038 W55 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩; revert h0; decide
theorem not_holds_W55_L076 : ¬ L076 W55 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩; revert h0; decide
theorem not_holds_W55_L077 : ¬ L077 W55 := fun h => (fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩; revert h0; decide) (h.2)
theorem not_holds_W55_L128 : ¬ L128 W55 := fun h => (fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩; revert h0; decide) (h.2.1)
theorem not_holds_W55_L136 : ¬ L136 W55 := fun h => (fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩; revert h0; decide) (h.2.2.1)
theorem not_holds_W56_L027 : ¬ L027 W56 := fun h => by have h0 := h ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W56_L032 : ¬ L032 W56 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide); revert h0; decide
theorem not_holds_W56_L052 : ¬ L052 W56 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W57_L004 : ¬ L004 W57 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W57_L006 : ¬ L006 W57 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W57_L112 : ¬ L112 W57 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W57_L113 : ¬ L113 W57 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W57_L141 : ¬ L141 W57 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W58_L028 : ¬ L028 W58 := fun h => by have h0 := h ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W59_L053 : ¬ L053 W59 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W60_L005 : ¬ L005 W60 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨2, by decide⟩; revert h0; decide
theorem not_holds_W60_L117 : ¬ L117 W60 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨2, by decide⟩; revert h0; decide) (h.2.2.2)
theorem not_holds_W61_L075 : ¬ L075 W61 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨3, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W61_L078 : ¬ L078 W61 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨3, by decide⟩; revert h0; decide
theorem not_holds_W62_L052 : ¬ L052 W62 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W62_L089 : ¬ L089 W62 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W63_L078 : ¬ L078 W63 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W63_L137 : ¬ L137 W63 := fun h => by have h0 := h ⟨2, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W64_L003 : ¬ L003 W64 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W64_L006 : ¬ L006 W64 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W64_L023 : ¬ L023 W64 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W64_L110 : ¬ L110 W64 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W64_L111 : ¬ L111 W64 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W64_L114 : ¬ L114 W64 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.1)
theorem not_holds_W64_L118 : ¬ L118 W64 := fun h => (fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide) (h.2.2.2.2.2)
theorem not_holds_W65_L028 : ¬ L028 W65 := fun h => by have h0 := h ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W66_L006 : ¬ L006 W66 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W67_L006 : ¬ L006 W67 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W68_L109 : ¬ L109 W68 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide) (by decide) (by decide); revert h0; decide
theorem not_holds_W69_L078 : ¬ L078 W69 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W70_L075 : ¬ L075 W70 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; revert h0; decide
theorem not_holds_W71_L076 : ¬ L076 W71 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨2, by decide⟩; revert h0; decide
theorem not_holds_W72_L053 : ¬ L053 W72 := fun h => by have h0 := h ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W73_L088 : ¬ L088 W73 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W74_L059 : ¬ L059 W74 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨0, by decide⟩; revert h0; decide
theorem not_holds_W75_L109 : ¬ L109 W75 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨3, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide) (by decide) (by decide); revert h0; decide
theorem not_holds_W76_L109 : ¬ L109 W76 := fun h => by have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide) (by decide) (by decide) (by decide); revert h0; decide

end YBLattice
