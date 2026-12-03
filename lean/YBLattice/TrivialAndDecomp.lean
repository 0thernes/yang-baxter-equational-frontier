/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue

Trivial-algebra covers (`L000 -> Lxxx`), top-law covers (`Lxxx -> L143`),
and exact syntactic conjunction projections/constructors for all compound laws.
-/
module

public import YBLattice.BoolCheckers

@[expose] public section

namespace YBLattice

theorem cov_Trivial_L001 : LawImplies L000 L001 := fun _ h => fun _ _ => ⟨h _ _, h _ _⟩
theorem cov_Trivial_L002 : LawImplies L000 L002 := fun _ h => fun _ _ => ⟨h _ _, h _ _⟩
theorem cov_Trivial_L003 : LawImplies L000 L003 := fun _ h => fun _ _ => Prod.ext (h _ _) (h _ _)
theorem cov_Trivial_L004 : LawImplies L000 L004 := fun _ h => fun _ _ => Prod.ext (h _ _) (h _ _)
theorem cov_Trivial_L005 : LawImplies L000 L005 := fun _ h => fun _ _ => Prod.ext (h _ _) (h _ _)
theorem cov_Trivial_L006 : LawImplies L000 L006 := fun _ h => fun _ _ => Prod.ext (h _ _) (h _ _)
theorem cov_Trivial_L007 : LawImplies L000 L007 := fun _ h => fun _ _ => Prod.ext (h _ _) (h _ _)
theorem cov_Trivial_L008 : LawImplies L000 L008 := fun _ h => fun _ _ => h _ _
theorem cov_Trivial_L009 : LawImplies L000 L009 := fun _ h => fun _ _ => h _ _
theorem cov_Trivial_L010 : LawImplies L000 L010 := fun _ h => fun _ _ => h _ _
theorem cov_Trivial_L011 : LawImplies L000 L011 := fun _ h => ⟨fun _ _ => h _ _, fun _ _ => h _ _⟩
theorem cov_Trivial_L012 : LawImplies L000 L012 := fun _ h => fun _ _ _ _ => h _ _
theorem cov_Trivial_L013 : LawImplies L000 L013 := fun _ h => fun _ _ _ _ => h _ _
theorem cov_Trivial_L014 : LawImplies L000 L014 := fun _ h => fun _ _ _ _ => h _ _
theorem cov_Trivial_L015 : LawImplies L000 L015 := fun _ h => fun _ _ _ _ => h _ _
theorem cov_Trivial_L016 : LawImplies L000 L016 := fun _ h => ⟨fun _ _ _ _ => h _ _, fun _ _ _ _ => h _ _⟩
theorem cov_Trivial_L017 : LawImplies L000 L017 := fun _ h => ⟨fun _ _ _ _ => h _ _, fun _ _ _ _ => h _ _⟩
theorem cov_Trivial_L018 : LawImplies L000 L018 := fun _ h => ⟨fun _ _ _ _ => h _ _, fun _ _ _ _ => h _ _⟩
theorem cov_Trivial_L019 : LawImplies L000 L019 := fun _ h => ⟨fun _ _ _ _ => h _ _, fun _ _ _ _ => h _ _, fun _ _ _ _ => h _ _, fun _ _ _ _ => h _ _⟩
theorem cov_Trivial_L020 : LawImplies L000 L020 := fun _ h => fun _ _ _ _ _ _ => ⟨h _ _, h _ _⟩
theorem cov_Trivial_L021 : LawImplies L000 L021 := fun _ h => ⟨fun _ _ _ _ _ _ => ⟨h _ _, h _ _⟩, fun _ _ _ _ => h _ _, fun _ _ _ _ => h _ _⟩
theorem cov_Trivial_L022 : LawImplies L000 L022 := fun _ h => ⟨fun _ _ _ _ _ _ => ⟨h _ _, h _ _⟩, fun _ _ _ _ => h _ _, fun _ _ _ _ => h _ _, fun _ _ _ _ => h _ _, fun _ _ _ _ => h _ _⟩
theorem cov_Trivial_L023 : LawImplies L000 L023 := fun _ h => ⟨fun _ _ => Prod.ext (h _ _) (h _ _), fun _ _ _ _ _ _ => ⟨h _ _, h _ _⟩, fun _ _ _ _ => h _ _, fun _ _ _ _ => h _ _, fun _ _ _ _ => h _ _, fun _ _ _ _ => h _ _⟩
theorem cov_Trivial_L024 : LawImplies L000 L024 := fun _ h => fun _ => h _ _
theorem cov_Trivial_L025 : LawImplies L000 L025 := fun _ h => fun _ => h _ _
theorem cov_Trivial_L026 : LawImplies L000 L026 := fun _ h => ⟨fun _ => h _ _, fun _ => h _ _⟩
theorem cov_Trivial_L027 : LawImplies L000 L027 := fun _ h => fun _ => h _ _
theorem cov_Trivial_L028 : LawImplies L000 L028 := fun _ h => fun _ => h _ _
theorem cov_Trivial_L029 : LawImplies L000 L029 := fun _ h => fun _ => h _ _
theorem cov_Trivial_L030 : LawImplies L000 L030 := fun _ h => fun _ => h _ _
theorem cov_Trivial_L031 : LawImplies L000 L031 := fun _ h => fun _ => h _ _
theorem cov_Trivial_L032 : LawImplies L000 L032 := fun _ h => fun _ _ _ => h _ _
theorem cov_Trivial_L033 : LawImplies L000 L033 := fun _ h => fun _ _ _ => h _ _
theorem cov_Trivial_L034 : LawImplies L000 L034 := fun _ h => fun _ _ => h _ _
theorem cov_Trivial_L035 : LawImplies L000 L035 := fun _ h => fun _ _ => h _ _
theorem cov_Trivial_L036 : LawImplies L000 L036 := fun _ h => fun _ _ _ => h _ _
theorem cov_Trivial_L037 : LawImplies L000 L037 := fun _ h => fun _ _ _ => h _ _
theorem cov_Trivial_L038 : LawImplies L000 L038 := fun _ h => fun _ _ _ => h _ _
theorem cov_Trivial_L039 : LawImplies L000 L039 := fun _ h => fun _ _ _ => h _ _
theorem cov_Trivial_L040 : LawImplies L000 L040 := fun _ h => fun _ _ => h _ _
theorem cov_Trivial_L041 : LawImplies L000 L041 := fun _ h => fun _ _ => h _ _
theorem cov_Trivial_L042 : LawImplies L000 L042 := fun _ h => ⟨fun _ _ => h _ _, fun _ _ _ _ => h _ _⟩
theorem cov_Trivial_L043 : LawImplies L000 L043 := fun _ h => ⟨fun _ _ => h _ _, fun _ _ _ _ => h _ _, fun _ => h _ _⟩
theorem cov_Trivial_L044 : LawImplies L000 L044 := fun _ h => ⟨fun _ _ => h _ _, fun _ => h _ _, fun _ _ => h _ _⟩
theorem cov_Trivial_L045 : LawImplies L000 L045 := fun _ h => ⟨fun _ _ => h _ _, fun _ _ _ _ => h _ _, fun _ => h _ _, fun _ _ _ _ => h _ _⟩
theorem cov_Trivial_L046 : LawImplies L000 L046 := fun _ h => ⟨fun _ _ => h _ _, fun _ _ _ _ => h _ _⟩
theorem cov_Trivial_L047 : LawImplies L000 L047 := fun _ h => ⟨fun _ _ => h _ _, fun _ _ _ _ => h _ _, fun _ => h _ _⟩
theorem cov_Trivial_L048 : LawImplies L000 L048 := fun _ h => fun _ _ _ => h _ _
theorem cov_Trivial_L049 : LawImplies L000 L049 := fun _ h => fun _ _ _ => h _ _
theorem cov_Trivial_L050 : LawImplies L000 L050 := fun _ h => ⟨fun _ _ _ => h _ _, fun _ _ _ => h _ _⟩
theorem cov_Trivial_L051 : LawImplies L000 L051 := fun _ h => ⟨fun _ _ _ => h _ _, fun _ _ _ => h _ _, fun _ _ => Prod.ext (h _ _) (h _ _)⟩
theorem cov_Trivial_L052 : LawImplies L000 L052 := fun _ h => fun _ _ _ => h _ _
theorem cov_Trivial_L053 : LawImplies L000 L053 := fun _ h => fun _ _ _ => h _ _
theorem cov_Trivial_L054 : LawImplies L000 L054 := fun _ h => ⟨fun _ _ _ => h _ _, fun _ _ _ => h _ _⟩
theorem cov_Trivial_L055 : LawImplies L000 L055 := fun _ h => fun _ _ => h _ _
theorem cov_Trivial_L056 : LawImplies L000 L056 := fun _ h => fun _ _ => h _ _
theorem cov_Trivial_L057 : LawImplies L000 L057 := fun _ h => ⟨fun _ _ => h _ _, fun _ _ => h _ _⟩
theorem cov_Trivial_L058 : LawImplies L000 L058 := fun _ h => fun _ _ => h _ _
theorem cov_Trivial_L059 : LawImplies L000 L059 := fun _ h => fun _ _ => h _ _
theorem cov_Trivial_L060 : LawImplies L000 L060 := fun _ h => fun _ _ _ => h _ _
theorem cov_Trivial_L061 : LawImplies L000 L061 := fun _ h => fun _ _ _ => h _ _
theorem cov_Trivial_L062 : LawImplies L000 L062 := fun _ h => ⟨fun _ _ _ => h _ _, fun _ _ _ => h _ _⟩
theorem cov_Trivial_L063 : LawImplies L000 L063 := fun _ h => fun _ _ _ => h _ _
theorem cov_Trivial_L064 : LawImplies L000 L064 := fun _ h => fun _ _ _ => h _ _
theorem cov_Trivial_L065 : LawImplies L000 L065 := fun _ h => ⟨fun _ _ _ => h _ _, fun _ _ _ => h _ _⟩
theorem cov_Trivial_L066 : LawImplies L000 L066 := fun _ h => fun _ _ _ => h _ _
theorem cov_Trivial_L067 : LawImplies L000 L067 := fun _ h => fun _ _ _ => h _ _
theorem cov_Trivial_L068 : LawImplies L000 L068 := fun _ h => fun _ _ _ _ => h _ _
theorem cov_Trivial_L069 : LawImplies L000 L069 := fun _ h => fun _ _ _ => h _ _
theorem cov_Trivial_L070 : LawImplies L000 L070 := fun _ h => fun _ _ _ => h _ _
theorem cov_Trivial_L071 : LawImplies L000 L071 := fun _ h => fun _ _ _ => h _ _
theorem cov_Trivial_L072 : LawImplies L000 L072 := fun _ h => fun _ _ _ => h _ _
theorem cov_Trivial_L073 : LawImplies L000 L073 := fun _ h => fun _ _ _ => h _ _
theorem cov_Trivial_L074 : LawImplies L000 L074 := fun _ h => ⟨fun _ _ _ => h _ _, fun _ _ _ => h _ _⟩
theorem cov_Trivial_L075 : LawImplies L000 L075 := fun _ h => fun _ _ _ _ => h _ _
theorem cov_Trivial_L076 : LawImplies L000 L076 := fun _ h => fun _ _ _ _ => h _ _
theorem cov_Trivial_L077 : LawImplies L000 L077 := fun _ h => ⟨fun _ _ _ _ => h _ _, fun _ _ _ _ => h _ _⟩
theorem cov_Trivial_L078 : LawImplies L000 L078 := fun _ h => fun _ _ _ _ => h _ _
theorem cov_Trivial_L079 : LawImplies L000 L079 := fun _ h => fun _ _ => h _ _
theorem cov_Trivial_L080 : LawImplies L000 L080 := fun _ h => fun _ _ => h _ _
theorem cov_Trivial_L081 : LawImplies L000 L081 := fun _ h => fun _ _ => h _ _
theorem cov_Trivial_L082 : LawImplies L000 L082 := fun _ h => fun _ _ => h _ _
theorem cov_Trivial_L083 : LawImplies L000 L083 := fun _ h => fun _ _ => h _ _
theorem cov_Trivial_L084 : LawImplies L000 L084 := fun _ h => fun _ _ => h _ _
theorem cov_Trivial_L085 : LawImplies L000 L085 := fun _ h => fun _ _ => h _ _
theorem cov_Trivial_L086 : LawImplies L000 L086 := fun _ h => fun _ _ => h _ _
theorem cov_Trivial_L087 : LawImplies L000 L087 := fun _ h => fun _ _ => h _ _
theorem cov_Trivial_L088 : LawImplies L000 L088 := fun _ h => fun _ _ _ => h _ _
theorem cov_Trivial_L089 : LawImplies L000 L089 := fun _ h => fun _ _ _ => h _ _
theorem cov_Trivial_L090 : LawImplies L000 L090 := fun _ h => ⟨fun _ _ _ => h _ _, fun _ _ _ => h _ _⟩
theorem cov_Trivial_L091 : LawImplies L000 L091 := fun _ h => fun _ _ _ => h _ _
theorem cov_Trivial_L092 : LawImplies L000 L092 := fun _ h => fun _ _ _ => h _ _
theorem cov_Trivial_L093 : LawImplies L000 L093 := fun _ h => fun _ _ => h _ _
theorem cov_Trivial_L094 : LawImplies L000 L094 := fun _ h => fun _ _ => h _ _
theorem cov_Trivial_L095 : LawImplies L000 L095 := fun _ h => ⟨fun _ _ => h _ _, fun _ _ => h _ _⟩
theorem cov_Trivial_L096 : LawImplies L000 L096 := fun _ h => fun _ _ _ _ => h _ _
theorem cov_Trivial_L097 : LawImplies L000 L097 := fun _ h => fun _ _ _ _ => h _ _
theorem cov_Trivial_L098 : LawImplies L000 L098 := fun _ h => fun _ _ => h _ _
theorem cov_Trivial_L099 : LawImplies L000 L099 := fun _ h => fun _ _ => h _ _
theorem cov_Trivial_L100 : LawImplies L000 L100 := fun _ h => fun _ _ => h _ _
theorem cov_Trivial_L101 : LawImplies L000 L101 := fun _ h => fun _ _ => h _ _
theorem cov_Trivial_L102 : LawImplies L000 L102 := fun _ h => fun _ _ => h _ _
theorem cov_Trivial_L103 : LawImplies L000 L103 := fun _ h => fun _ _ => h _ _
theorem cov_Trivial_L104 : LawImplies L000 L104 := fun _ h => fun _ _ => h _ _
theorem cov_Trivial_L105 : LawImplies L000 L105 := fun _ h => fun _ _ => h _ _
theorem cov_Trivial_L106 : LawImplies L000 L106 := fun _ h => fun _ _ => h _ _
theorem cov_Trivial_L107 : LawImplies L000 L107 := fun _ h => fun _ _ => h _ _
theorem cov_Trivial_L108 : LawImplies L000 L108 := fun _ h => fun _ _ _ _ _ _ _ _ => ⟨h _ _, h _ _⟩
theorem cov_Trivial_L109 : LawImplies L000 L109 := fun _ h => fun _ _ _ _ _ _ _ _ => Or.inl (h _ _)
theorem cov_Trivial_L110 : LawImplies L000 L110 := fun _ h => fun _ _ => h _ _
theorem cov_Trivial_L111 : LawImplies L000 L111 := fun _ h => fun _ _ => h _ _
theorem cov_Trivial_L112 : LawImplies L000 L112 := fun _ h => fun _ _ => h _ _
theorem cov_Trivial_L113 : LawImplies L000 L113 := fun _ h => fun _ _ => h _ _
theorem cov_Trivial_L114 : LawImplies L000 L114 := fun _ h => ⟨fun _ _ => Prod.ext (h _ _) (h _ _), fun _ _ _ _ => h _ _, fun _ _ _ _ => h _ _⟩
theorem cov_Trivial_L115 : LawImplies L000 L115 := fun _ h => ⟨fun _ _ => Prod.ext (h _ _) (h _ _), fun _ => h _ _, fun _ => h _ _, fun _ _ _ _ => h _ _, fun _ _ _ _ => h _ _⟩
theorem cov_Trivial_L116 : LawImplies L000 L116 := fun _ h => ⟨fun _ _ => Prod.ext (h _ _) (h _ _), fun _ => h _ _, fun _ => h _ _, fun _ _ _ _ => h _ _, fun _ _ _ _ => h _ _, fun _ _ _ _ => h _ _⟩
theorem cov_Trivial_L117 : LawImplies L000 L117 := fun _ h => ⟨fun _ _ _ _ _ _ => ⟨h _ _, h _ _⟩, fun _ _ _ _ => h _ _, fun _ _ _ _ => h _ _, fun _ _ => Prod.ext (h _ _) (h _ _)⟩
theorem cov_Trivial_L118 : LawImplies L000 L118 := fun _ h => ⟨fun _ _ _ _ _ _ => ⟨h _ _, h _ _⟩, fun _ _ _ _ => h _ _, fun _ _ _ _ => h _ _, fun _ _ _ _ => h _ _, fun _ _ _ _ => h _ _, fun _ _ => Prod.ext (h _ _) (h _ _)⟩
theorem cov_Trivial_L119 : LawImplies L000 L119 := fun _ h => ⟨fun _ _ _ _ _ _ => ⟨h _ _, h _ _⟩, fun _ _ _ _ => h _ _, fun _ _ _ _ => h _ _, fun _ _ _ _ => h _ _, fun _ _ _ _ => h _ _, fun _ _ => Prod.ext (h _ _) (h _ _)⟩
theorem cov_Trivial_L120 : LawImplies L000 L120 := fun _ h => ⟨fun _ => h _ _, fun _ _ _ _ => h _ _, fun _ _ _ _ => h _ _⟩
theorem cov_Trivial_L121 : LawImplies L000 L121 := fun _ h => ⟨fun _ => h _ _, fun _ _ _ _ => h _ _, fun _ _ _ _ => h _ _⟩
theorem cov_Trivial_L122 : LawImplies L000 L122 := fun _ h => ⟨fun _ => h _ _, fun _ => h _ _, fun _ _ _ _ _ _ => ⟨h _ _, h _ _⟩, fun _ _ _ _ => h _ _, fun _ _ _ _ => h _ _, fun _ _ _ _ => h _ _, fun _ _ _ _ => h _ _⟩
theorem cov_Trivial_L123 : LawImplies L000 L123 := fun _ h => ⟨fun _ _ => h _ _, fun _ _ => Prod.ext (h _ _) (h _ _)⟩
theorem cov_Trivial_L124 : LawImplies L000 L124 := fun _ h => ⟨fun _ _ => h _ _, fun _ _ _ _ => h _ _, fun _ _ _ _ => h _ _⟩
theorem cov_Trivial_L125 : LawImplies L000 L125 := fun _ h => ⟨fun _ _ => h _ _, fun _ _ _ _ _ _ => ⟨h _ _, h _ _⟩, fun _ _ _ _ => h _ _, fun _ _ _ _ => h _ _, fun _ _ _ _ => h _ _, fun _ _ _ _ => h _ _⟩
theorem cov_Trivial_L126 : LawImplies L000 L126 := fun _ h => ⟨fun _ _ => h _ _, fun _ _ _ _ => h _ _, fun _ _ _ _ => h _ _⟩
theorem cov_Trivial_L127 : LawImplies L000 L127 := fun _ h => ⟨fun _ _ _ => h _ _, fun _ _ _ _ => h _ _, fun _ _ _ _ => h _ _⟩
theorem cov_Trivial_L128 : LawImplies L000 L128 := fun _ h => ⟨fun _ _ _ _ => h _ _, fun _ _ _ _ => h _ _, fun _ _ _ _ => h _ _, fun _ _ _ _ => h _ _⟩
theorem cov_Trivial_L129 : LawImplies L000 L129 := fun _ h => ⟨fun _ _ _ => h _ _, fun _ _ => Prod.ext (h _ _) (h _ _), fun _ _ _ _ => h _ _, fun _ _ _ _ => h _ _⟩
theorem cov_Trivial_L130 : LawImplies L000 L130 := fun _ h => ⟨fun _ _ _ => h _ _, fun _ _ _ => h _ _, fun _ _ => Prod.ext (h _ _) (h _ _), fun _ _ _ _ _ _ => ⟨h _ _, h _ _⟩, fun _ _ _ _ => h _ _, fun _ _ _ _ => h _ _, fun _ _ _ _ => h _ _, fun _ _ _ _ => h _ _⟩
theorem cov_Trivial_L131 : LawImplies L000 L131 := fun _ h => ⟨fun _ _ => h _ _, fun _ _ => h _ _⟩
theorem cov_Trivial_L132 : LawImplies L000 L132 := fun _ h => ⟨fun _ _ => h _ _, fun _ _ => h _ _⟩
theorem cov_Trivial_L133 : LawImplies L000 L133 := fun _ h => ⟨fun _ _ _ => h _ _, fun _ => h _ _⟩
theorem cov_Trivial_L134 : LawImplies L000 L134 := fun _ h => ⟨fun _ _ _ => h _ _, fun _ _ _ _ => h _ _⟩
theorem cov_Trivial_L135 : LawImplies L000 L135 := fun _ h => ⟨fun _ _ _ => h _ _, fun _ _ _ => h _ _⟩
theorem cov_Trivial_L136 : LawImplies L000 L136 := fun _ h => ⟨fun _ _ _ => h _ _, fun _ _ _ => h _ _, fun _ _ _ => h _ _, fun _ _ _ => h _ _⟩
theorem cov_Trivial_L137 : LawImplies L000 L137 := fun _ h => fun _ _ => h _ _
theorem cov_Trivial_L138 : LawImplies L000 L138 := fun _ h => fun _ _ => h _ _
theorem cov_Trivial_L139 : LawImplies L000 L139 := fun _ h => fun _ _ => h _ _
theorem cov_Trivial_L140 : LawImplies L000 L140 := fun _ h => fun _ _ => h _ _
theorem cov_Trivial_L141 : LawImplies L000 L141 := fun _ h => fun _ _ => h _ _
theorem cov_Trivial_L142 : LawImplies L000 L142 := fun _ h => ⟨fun _ _ => h _ _, fun _ => h _ _, fun _ _ => h _ _⟩
theorem cov_Trivial_L143 : LawImplies L000 L143 := fun _ _ => trivial

theorem cov_Any_L000 : LawImplies L000 L143 := fun _ _ => trivial
theorem cov_Any_L001 : LawImplies L001 L143 := fun _ _ => trivial
theorem cov_Any_L002 : LawImplies L002 L143 := fun _ _ => trivial
theorem cov_Any_L003 : LawImplies L003 L143 := fun _ _ => trivial
theorem cov_Any_L004 : LawImplies L004 L143 := fun _ _ => trivial
theorem cov_Any_L005 : LawImplies L005 L143 := fun _ _ => trivial
theorem cov_Any_L006 : LawImplies L006 L143 := fun _ _ => trivial
theorem cov_Any_L007 : LawImplies L007 L143 := fun _ _ => trivial
theorem cov_Any_L008 : LawImplies L008 L143 := fun _ _ => trivial
theorem cov_Any_L009 : LawImplies L009 L143 := fun _ _ => trivial
theorem cov_Any_L010 : LawImplies L010 L143 := fun _ _ => trivial
theorem cov_Any_L011 : LawImplies L011 L143 := fun _ _ => trivial
theorem cov_Any_L012 : LawImplies L012 L143 := fun _ _ => trivial
theorem cov_Any_L013 : LawImplies L013 L143 := fun _ _ => trivial
theorem cov_Any_L014 : LawImplies L014 L143 := fun _ _ => trivial
theorem cov_Any_L015 : LawImplies L015 L143 := fun _ _ => trivial
theorem cov_Any_L016 : LawImplies L016 L143 := fun _ _ => trivial
theorem cov_Any_L017 : LawImplies L017 L143 := fun _ _ => trivial
theorem cov_Any_L018 : LawImplies L018 L143 := fun _ _ => trivial
theorem cov_Any_L019 : LawImplies L019 L143 := fun _ _ => trivial
theorem cov_Any_L020 : LawImplies L020 L143 := fun _ _ => trivial
theorem cov_Any_L021 : LawImplies L021 L143 := fun _ _ => trivial
theorem cov_Any_L022 : LawImplies L022 L143 := fun _ _ => trivial
theorem cov_Any_L023 : LawImplies L023 L143 := fun _ _ => trivial
theorem cov_Any_L024 : LawImplies L024 L143 := fun _ _ => trivial
theorem cov_Any_L025 : LawImplies L025 L143 := fun _ _ => trivial
theorem cov_Any_L026 : LawImplies L026 L143 := fun _ _ => trivial
theorem cov_Any_L027 : LawImplies L027 L143 := fun _ _ => trivial
theorem cov_Any_L028 : LawImplies L028 L143 := fun _ _ => trivial
theorem cov_Any_L029 : LawImplies L029 L143 := fun _ _ => trivial
theorem cov_Any_L030 : LawImplies L030 L143 := fun _ _ => trivial
theorem cov_Any_L031 : LawImplies L031 L143 := fun _ _ => trivial
theorem cov_Any_L032 : LawImplies L032 L143 := fun _ _ => trivial
theorem cov_Any_L033 : LawImplies L033 L143 := fun _ _ => trivial
theorem cov_Any_L034 : LawImplies L034 L143 := fun _ _ => trivial
theorem cov_Any_L035 : LawImplies L035 L143 := fun _ _ => trivial
theorem cov_Any_L036 : LawImplies L036 L143 := fun _ _ => trivial
theorem cov_Any_L037 : LawImplies L037 L143 := fun _ _ => trivial
theorem cov_Any_L038 : LawImplies L038 L143 := fun _ _ => trivial
theorem cov_Any_L039 : LawImplies L039 L143 := fun _ _ => trivial
theorem cov_Any_L040 : LawImplies L040 L143 := fun _ _ => trivial
theorem cov_Any_L041 : LawImplies L041 L143 := fun _ _ => trivial
theorem cov_Any_L042 : LawImplies L042 L143 := fun _ _ => trivial
theorem cov_Any_L043 : LawImplies L043 L143 := fun _ _ => trivial
theorem cov_Any_L044 : LawImplies L044 L143 := fun _ _ => trivial
theorem cov_Any_L045 : LawImplies L045 L143 := fun _ _ => trivial
theorem cov_Any_L046 : LawImplies L046 L143 := fun _ _ => trivial
theorem cov_Any_L047 : LawImplies L047 L143 := fun _ _ => trivial
theorem cov_Any_L048 : LawImplies L048 L143 := fun _ _ => trivial
theorem cov_Any_L049 : LawImplies L049 L143 := fun _ _ => trivial
theorem cov_Any_L050 : LawImplies L050 L143 := fun _ _ => trivial
theorem cov_Any_L051 : LawImplies L051 L143 := fun _ _ => trivial
theorem cov_Any_L052 : LawImplies L052 L143 := fun _ _ => trivial
theorem cov_Any_L053 : LawImplies L053 L143 := fun _ _ => trivial
theorem cov_Any_L054 : LawImplies L054 L143 := fun _ _ => trivial
theorem cov_Any_L055 : LawImplies L055 L143 := fun _ _ => trivial
theorem cov_Any_L056 : LawImplies L056 L143 := fun _ _ => trivial
theorem cov_Any_L057 : LawImplies L057 L143 := fun _ _ => trivial
theorem cov_Any_L058 : LawImplies L058 L143 := fun _ _ => trivial
theorem cov_Any_L059 : LawImplies L059 L143 := fun _ _ => trivial
theorem cov_Any_L060 : LawImplies L060 L143 := fun _ _ => trivial
theorem cov_Any_L061 : LawImplies L061 L143 := fun _ _ => trivial
theorem cov_Any_L062 : LawImplies L062 L143 := fun _ _ => trivial
theorem cov_Any_L063 : LawImplies L063 L143 := fun _ _ => trivial
theorem cov_Any_L064 : LawImplies L064 L143 := fun _ _ => trivial
theorem cov_Any_L065 : LawImplies L065 L143 := fun _ _ => trivial
theorem cov_Any_L066 : LawImplies L066 L143 := fun _ _ => trivial
theorem cov_Any_L067 : LawImplies L067 L143 := fun _ _ => trivial
theorem cov_Any_L068 : LawImplies L068 L143 := fun _ _ => trivial
theorem cov_Any_L069 : LawImplies L069 L143 := fun _ _ => trivial
theorem cov_Any_L070 : LawImplies L070 L143 := fun _ _ => trivial
theorem cov_Any_L071 : LawImplies L071 L143 := fun _ _ => trivial
theorem cov_Any_L072 : LawImplies L072 L143 := fun _ _ => trivial
theorem cov_Any_L073 : LawImplies L073 L143 := fun _ _ => trivial
theorem cov_Any_L074 : LawImplies L074 L143 := fun _ _ => trivial
theorem cov_Any_L075 : LawImplies L075 L143 := fun _ _ => trivial
theorem cov_Any_L076 : LawImplies L076 L143 := fun _ _ => trivial
theorem cov_Any_L077 : LawImplies L077 L143 := fun _ _ => trivial
theorem cov_Any_L078 : LawImplies L078 L143 := fun _ _ => trivial
theorem cov_Any_L079 : LawImplies L079 L143 := fun _ _ => trivial
theorem cov_Any_L080 : LawImplies L080 L143 := fun _ _ => trivial
theorem cov_Any_L081 : LawImplies L081 L143 := fun _ _ => trivial
theorem cov_Any_L082 : LawImplies L082 L143 := fun _ _ => trivial
theorem cov_Any_L083 : LawImplies L083 L143 := fun _ _ => trivial
theorem cov_Any_L084 : LawImplies L084 L143 := fun _ _ => trivial
theorem cov_Any_L085 : LawImplies L085 L143 := fun _ _ => trivial
theorem cov_Any_L086 : LawImplies L086 L143 := fun _ _ => trivial
theorem cov_Any_L087 : LawImplies L087 L143 := fun _ _ => trivial
theorem cov_Any_L088 : LawImplies L088 L143 := fun _ _ => trivial
theorem cov_Any_L089 : LawImplies L089 L143 := fun _ _ => trivial
theorem cov_Any_L090 : LawImplies L090 L143 := fun _ _ => trivial
theorem cov_Any_L091 : LawImplies L091 L143 := fun _ _ => trivial
theorem cov_Any_L092 : LawImplies L092 L143 := fun _ _ => trivial
theorem cov_Any_L093 : LawImplies L093 L143 := fun _ _ => trivial
theorem cov_Any_L094 : LawImplies L094 L143 := fun _ _ => trivial
theorem cov_Any_L095 : LawImplies L095 L143 := fun _ _ => trivial
theorem cov_Any_L096 : LawImplies L096 L143 := fun _ _ => trivial
theorem cov_Any_L097 : LawImplies L097 L143 := fun _ _ => trivial
theorem cov_Any_L098 : LawImplies L098 L143 := fun _ _ => trivial
theorem cov_Any_L099 : LawImplies L099 L143 := fun _ _ => trivial
theorem cov_Any_L100 : LawImplies L100 L143 := fun _ _ => trivial
theorem cov_Any_L101 : LawImplies L101 L143 := fun _ _ => trivial
theorem cov_Any_L102 : LawImplies L102 L143 := fun _ _ => trivial
theorem cov_Any_L103 : LawImplies L103 L143 := fun _ _ => trivial
theorem cov_Any_L104 : LawImplies L104 L143 := fun _ _ => trivial
theorem cov_Any_L105 : LawImplies L105 L143 := fun _ _ => trivial
theorem cov_Any_L106 : LawImplies L106 L143 := fun _ _ => trivial
theorem cov_Any_L107 : LawImplies L107 L143 := fun _ _ => trivial
theorem cov_Any_L108 : LawImplies L108 L143 := fun _ _ => trivial
theorem cov_Any_L109 : LawImplies L109 L143 := fun _ _ => trivial
theorem cov_Any_L110 : LawImplies L110 L143 := fun _ _ => trivial
theorem cov_Any_L111 : LawImplies L111 L143 := fun _ _ => trivial
theorem cov_Any_L112 : LawImplies L112 L143 := fun _ _ => trivial
theorem cov_Any_L113 : LawImplies L113 L143 := fun _ _ => trivial
theorem cov_Any_L114 : LawImplies L114 L143 := fun _ _ => trivial
theorem cov_Any_L115 : LawImplies L115 L143 := fun _ _ => trivial
theorem cov_Any_L116 : LawImplies L116 L143 := fun _ _ => trivial
theorem cov_Any_L117 : LawImplies L117 L143 := fun _ _ => trivial
theorem cov_Any_L118 : LawImplies L118 L143 := fun _ _ => trivial
theorem cov_Any_L119 : LawImplies L119 L143 := fun _ _ => trivial
theorem cov_Any_L120 : LawImplies L120 L143 := fun _ _ => trivial
theorem cov_Any_L121 : LawImplies L121 L143 := fun _ _ => trivial
theorem cov_Any_L122 : LawImplies L122 L143 := fun _ _ => trivial
theorem cov_Any_L123 : LawImplies L123 L143 := fun _ _ => trivial
theorem cov_Any_L124 : LawImplies L124 L143 := fun _ _ => trivial
theorem cov_Any_L125 : LawImplies L125 L143 := fun _ _ => trivial
theorem cov_Any_L126 : LawImplies L126 L143 := fun _ _ => trivial
theorem cov_Any_L127 : LawImplies L127 L143 := fun _ _ => trivial
theorem cov_Any_L128 : LawImplies L128 L143 := fun _ _ => trivial
theorem cov_Any_L129 : LawImplies L129 L143 := fun _ _ => trivial
theorem cov_Any_L130 : LawImplies L130 L143 := fun _ _ => trivial
theorem cov_Any_L131 : LawImplies L131 L143 := fun _ _ => trivial
theorem cov_Any_L132 : LawImplies L132 L143 := fun _ _ => trivial
theorem cov_Any_L133 : LawImplies L133 L143 := fun _ _ => trivial
theorem cov_Any_L134 : LawImplies L134 L143 := fun _ _ => trivial
theorem cov_Any_L135 : LawImplies L135 L143 := fun _ _ => trivial
theorem cov_Any_L136 : LawImplies L136 L143 := fun _ _ => trivial
theorem cov_Any_L137 : LawImplies L137 L143 := fun _ _ => trivial
theorem cov_Any_L138 : LawImplies L138 L143 := fun _ _ => trivial
theorem cov_Any_L139 : LawImplies L139 L143 := fun _ _ => trivial
theorem cov_Any_L140 : LawImplies L140 L143 := fun _ _ => trivial
theorem cov_Any_L141 : LawImplies L141 L143 := fun _ _ => trivial
theorem cov_Any_L142 : LawImplies L142 L143 := fun _ _ => trivial

theorem proj_L003_L110 : LawImplies L003 L110 := fun _ h x y => congrArg Prod.fst (h x y)
theorem proj_L003_L111 : LawImplies L003 L111 := fun _ h x y => congrArg Prod.snd (h x y)
theorem mk_L003_from_parts {P : ∀ {α : Type}, SYBA α → Prop} (h1 : LawImplies P L110) (h2 : LawImplies P L111) : LawImplies P L003 :=
  fun A hP x y => Prod.ext (h1 A hP x y) (h2 A hP x y)
theorem proj_L004_L112 : LawImplies L004 L112 := fun _ h x y => congrArg Prod.fst (h x y)
theorem proj_L004_L113 : LawImplies L004 L113 := fun _ h x y => congrArg Prod.snd (h x y)
theorem mk_L004_from_parts {P : ∀ {α : Type}, SYBA α → Prop} (h1 : LawImplies P L112) (h2 : LawImplies P L113) : LawImplies P L004 :=
  fun A hP x y => Prod.ext (h1 A hP x y) (h2 A hP x y)

theorem proj_L011_L009 : LawImplies L011 L009 := fun _ h => h.1
theorem proj_L011_L010 : LawImplies L011 L010 := fun _ h => h.2
theorem proj_L016_L012 : LawImplies L016 L012 := fun _ h => h.1
theorem proj_L016_L015 : LawImplies L016 L015 := fun _ h => h.2
theorem proj_L017_L012 : LawImplies L017 L012 := fun _ h => h.1
theorem proj_L017_L013 : LawImplies L017 L013 := fun _ h => h.2
theorem proj_L018_L014 : LawImplies L018 L014 := fun _ h => h.1
theorem proj_L018_L015 : LawImplies L018 L015 := fun _ h => h.2
theorem proj_L019_L012 : LawImplies L019 L012 := fun _ h => h.1
theorem proj_L019_L013 : LawImplies L019 L013 := fun _ h => h.2.1
theorem proj_L019_L014 : LawImplies L019 L014 := fun _ h => h.2.2.1
theorem proj_L019_L015 : LawImplies L019 L015 := fun _ h => h.2.2.2
theorem proj_L021_L020 : LawImplies L021 L020 := fun _ h => h.1
theorem proj_L021_L012 : LawImplies L021 L012 := fun _ h => h.2.1
theorem proj_L021_L015 : LawImplies L021 L015 := fun _ h => h.2.2
theorem proj_L022_L020 : LawImplies L022 L020 := fun _ h => h.1
theorem proj_L022_L012 : LawImplies L022 L012 := fun _ h => h.2.1
theorem proj_L022_L013 : LawImplies L022 L013 := fun _ h => h.2.2.1
theorem proj_L022_L014 : LawImplies L022 L014 := fun _ h => h.2.2.2.1
theorem proj_L022_L015 : LawImplies L022 L015 := fun _ h => h.2.2.2.2
theorem proj_L023_L003 : LawImplies L023 L003 := fun _ h => h.1
theorem proj_L023_L020 : LawImplies L023 L020 := fun _ h => h.2.1
theorem proj_L023_L012 : LawImplies L023 L012 := fun _ h => h.2.2.1
theorem proj_L023_L013 : LawImplies L023 L013 := fun _ h => h.2.2.2.1
theorem proj_L023_L014 : LawImplies L023 L014 := fun _ h => h.2.2.2.2.1
theorem proj_L023_L015 : LawImplies L023 L015 := fun _ h => h.2.2.2.2.2
theorem proj_L026_L024 : LawImplies L026 L024 := fun _ h => h.1
theorem proj_L026_L025 : LawImplies L026 L025 := fun _ h => h.2
theorem proj_L042_L040 : LawImplies L042 L040 := fun _ h => h.1
theorem proj_L042_L012 : LawImplies L042 L012 := fun _ h => h.2
theorem proj_L043_L040 : LawImplies L043 L040 := fun _ h => h.1
theorem proj_L043_L012 : LawImplies L043 L012 := fun _ h => h.2.1
theorem proj_L043_L024 : LawImplies L043 L024 := fun _ h => h.2.2
theorem proj_L044_L040 : LawImplies L044 L040 := fun _ h => h.1
theorem proj_L044_L024 : LawImplies L044 L024 := fun _ h => h.2.1
theorem proj_L044_L055 : LawImplies L044 L055 := fun _ h => h.2.2
theorem proj_L045_L040 : LawImplies L045 L040 := fun _ h => h.1
theorem proj_L045_L012 : LawImplies L045 L012 := fun _ h => h.2.1
theorem proj_L045_L024 : LawImplies L045 L024 := fun _ h => h.2.2.1
theorem proj_L045_L013 : LawImplies L045 L013 := fun _ h => h.2.2.2
theorem proj_L046_L041 : LawImplies L046 L041 := fun _ h => h.1
theorem proj_L046_L015 : LawImplies L046 L015 := fun _ h => h.2
theorem proj_L047_L041 : LawImplies L047 L041 := fun _ h => h.1
theorem proj_L047_L015 : LawImplies L047 L015 := fun _ h => h.2.1
theorem proj_L047_L025 : LawImplies L047 L025 := fun _ h => h.2.2
theorem proj_L050_L048 : LawImplies L050 L048 := fun _ h => h.1
theorem proj_L050_L049 : LawImplies L050 L049 := fun _ h => h.2
theorem proj_L051_L048 : LawImplies L051 L048 := fun _ h => h.1
theorem proj_L051_L049 : LawImplies L051 L049 := fun _ h => h.2.1
theorem proj_L051_L003 : LawImplies L051 L003 := fun _ h => h.2.2
theorem proj_L054_L052 : LawImplies L054 L052 := fun _ h => h.1
theorem proj_L054_L053 : LawImplies L054 L053 := fun _ h => h.2
theorem proj_L057_L055 : LawImplies L057 L055 := fun _ h => h.1
theorem proj_L057_L056 : LawImplies L057 L056 := fun _ h => h.2
theorem proj_L062_L060 : LawImplies L062 L060 := fun _ h => h.1
theorem proj_L062_L061 : LawImplies L062 L061 := fun _ h => h.2
theorem proj_L065_L063 : LawImplies L065 L063 := fun _ h => h.1
theorem proj_L065_L064 : LawImplies L065 L064 := fun _ h => h.2
theorem proj_L074_L072 : LawImplies L074 L072 := fun _ h => h.1
theorem proj_L074_L073 : LawImplies L074 L073 := fun _ h => h.2
theorem proj_L077_L075 : LawImplies L077 L075 := fun _ h => h.1
theorem proj_L077_L076 : LawImplies L077 L076 := fun _ h => h.2
theorem proj_L090_L088 : LawImplies L090 L088 := fun _ h => h.1
theorem proj_L090_L089 : LawImplies L090 L089 := fun _ h => h.2
theorem proj_L095_L093 : LawImplies L095 L093 := fun _ h => h.1
theorem proj_L095_L094 : LawImplies L095 L094 := fun _ h => h.2
theorem proj_L114_L003 : LawImplies L114 L003 := fun _ h => h.1
theorem proj_L114_L012 : LawImplies L114 L012 := fun _ h => h.2.1
theorem proj_L114_L015 : LawImplies L114 L015 := fun _ h => h.2.2
theorem proj_L115_L003 : LawImplies L115 L003 := fun _ h => h.1
theorem proj_L115_L024 : LawImplies L115 L024 := fun _ h => h.2.1
theorem proj_L115_L025 : LawImplies L115 L025 := fun _ h => h.2.2.1
theorem proj_L115_L012 : LawImplies L115 L012 := fun _ h => h.2.2.2.1
theorem proj_L115_L015 : LawImplies L115 L015 := fun _ h => h.2.2.2.2
theorem proj_L116_L003 : LawImplies L116 L003 := fun _ h => h.1
theorem proj_L116_L024 : LawImplies L116 L024 := fun _ h => h.2.1
theorem proj_L116_L025 : LawImplies L116 L025 := fun _ h => h.2.2.1
theorem proj_L116_L012 : LawImplies L116 L012 := fun _ h => h.2.2.2.1
theorem proj_L116_L015 : LawImplies L116 L015 := fun _ h => h.2.2.2.2.1
theorem proj_L116_L068 : LawImplies L116 L068 := fun _ h => h.2.2.2.2.2
theorem proj_L117_L020 : LawImplies L117 L020 := fun _ h => h.1
theorem proj_L117_L012 : LawImplies L117 L012 := fun _ h => h.2.1
theorem proj_L117_L015 : LawImplies L117 L015 := fun _ h => h.2.2.1
theorem proj_L117_L005 : LawImplies L117 L005 := fun _ h => h.2.2.2
theorem proj_L118_L020 : LawImplies L118 L020 := fun _ h => h.1
theorem proj_L118_L012 : LawImplies L118 L012 := fun _ h => h.2.1
theorem proj_L118_L013 : LawImplies L118 L013 := fun _ h => h.2.2.1
theorem proj_L118_L014 : LawImplies L118 L014 := fun _ h => h.2.2.2.1
theorem proj_L118_L015 : LawImplies L118 L015 := fun _ h => h.2.2.2.2.1
theorem proj_L118_L006 : LawImplies L118 L006 := fun _ h => h.2.2.2.2.2
theorem proj_L119_L020 : LawImplies L119 L020 := fun _ h => h.1
theorem proj_L119_L012 : LawImplies L119 L012 := fun _ h => h.2.1
theorem proj_L119_L013 : LawImplies L119 L013 := fun _ h => h.2.2.1
theorem proj_L119_L014 : LawImplies L119 L014 := fun _ h => h.2.2.2.1
theorem proj_L119_L015 : LawImplies L119 L015 := fun _ h => h.2.2.2.2.1
theorem proj_L119_L005 : LawImplies L119 L005 := fun _ h => h.2.2.2.2.2
theorem proj_L120_L024 : LawImplies L120 L024 := fun _ h => h.1
theorem proj_L120_L012 : LawImplies L120 L012 := fun _ h => h.2.1
theorem proj_L120_L013 : LawImplies L120 L013 := fun _ h => h.2.2
theorem proj_L121_L025 : LawImplies L121 L025 := fun _ h => h.1
theorem proj_L121_L014 : LawImplies L121 L014 := fun _ h => h.2.1
theorem proj_L121_L015 : LawImplies L121 L015 := fun _ h => h.2.2
theorem proj_L122_L024 : LawImplies L122 L024 := fun _ h => h.1
theorem proj_L122_L025 : LawImplies L122 L025 := fun _ h => h.2.1
theorem proj_L122_L020 : LawImplies L122 L020 := fun _ h => h.2.2.1
theorem proj_L122_L012 : LawImplies L122 L012 := fun _ h => h.2.2.2.1
theorem proj_L122_L013 : LawImplies L122 L013 := fun _ h => h.2.2.2.2.1
theorem proj_L122_L014 : LawImplies L122 L014 := fun _ h => h.2.2.2.2.2.1
theorem proj_L122_L015 : LawImplies L122 L015 := fun _ h => h.2.2.2.2.2.2
theorem proj_L123_L008 : LawImplies L123 L008 := fun _ h => h.1
theorem proj_L123_L003 : LawImplies L123 L003 := fun _ h => h.2
theorem proj_L124_L008 : LawImplies L124 L008 := fun _ h => h.1
theorem proj_L124_L012 : LawImplies L124 L012 := fun _ h => h.2.1
theorem proj_L124_L015 : LawImplies L124 L015 := fun _ h => h.2.2
theorem proj_L125_L008 : LawImplies L125 L008 := fun _ h => h.1
theorem proj_L125_L020 : LawImplies L125 L020 := fun _ h => h.2.1
theorem proj_L125_L012 : LawImplies L125 L012 := fun _ h => h.2.2.1
theorem proj_L125_L013 : LawImplies L125 L013 := fun _ h => h.2.2.2.1
theorem proj_L125_L014 : LawImplies L125 L014 := fun _ h => h.2.2.2.2.1
theorem proj_L125_L015 : LawImplies L125 L015 := fun _ h => h.2.2.2.2.2
theorem proj_L126_L009 : LawImplies L126 L009 := fun _ h => h.1
theorem proj_L126_L012 : LawImplies L126 L012 := fun _ h => h.2.1
theorem proj_L126_L015 : LawImplies L126 L015 := fun _ h => h.2.2
theorem proj_L127_L072 : LawImplies L127 L072 := fun _ h => h.1
theorem proj_L127_L012 : LawImplies L127 L012 := fun _ h => h.2.1
theorem proj_L127_L015 : LawImplies L127 L015 := fun _ h => h.2.2
theorem proj_L128_L075 : LawImplies L128 L075 := fun _ h => h.1
theorem proj_L128_L076 : LawImplies L128 L076 := fun _ h => h.2.1
theorem proj_L128_L012 : LawImplies L128 L012 := fun _ h => h.2.2.1
theorem proj_L128_L015 : LawImplies L128 L015 := fun _ h => h.2.2.2
theorem proj_L129_L063 : LawImplies L129 L063 := fun _ h => h.1
theorem proj_L129_L003 : LawImplies L129 L003 := fun _ h => h.2.1
theorem proj_L129_L012 : LawImplies L129 L012 := fun _ h => h.2.2.1
theorem proj_L129_L015 : LawImplies L129 L015 := fun _ h => h.2.2.2
theorem proj_L130_L063 : LawImplies L130 L063 := fun _ h => h.1
theorem proj_L130_L064 : LawImplies L130 L064 := fun _ h => h.2.1
theorem proj_L130_L003 : LawImplies L130 L003 := fun _ h => h.2.2.1
theorem proj_L130_L020 : LawImplies L130 L020 := fun _ h => h.2.2.2.1
theorem proj_L130_L012 : LawImplies L130 L012 := fun _ h => h.2.2.2.2.1
theorem proj_L130_L013 : LawImplies L130 L013 := fun _ h => h.2.2.2.2.2.1
theorem proj_L130_L014 : LawImplies L130 L014 := fun _ h => h.2.2.2.2.2.2.1
theorem proj_L130_L015 : LawImplies L130 L015 := fun _ h => h.2.2.2.2.2.2.2
theorem proj_L131_L040 : LawImplies L131 L040 := fun _ h => h.1
theorem proj_L131_L055 : LawImplies L131 L055 := fun _ h => h.2
theorem proj_L133_L036 : LawImplies L133 L036 := fun _ h => h.1
theorem proj_L133_L024 : LawImplies L133 L024 := fun _ h => h.2
theorem proj_L134_L036 : LawImplies L134 L036 := fun _ h => h.1
theorem proj_L134_L012 : LawImplies L134 L012 := fun _ h => h.2
theorem proj_L135_L036 : LawImplies L135 L036 := fun _ h => h.1
theorem proj_L135_L039 : LawImplies L135 L039 := fun _ h => h.2
theorem proj_L136_L036 : LawImplies L136 L036 := fun _ h => h.1
theorem proj_L136_L037 : LawImplies L136 L037 := fun _ h => h.2.1
theorem proj_L136_L038 : LawImplies L136 L038 := fun _ h => h.2.2.1
theorem proj_L136_L039 : LawImplies L136 L039 := fun _ h => h.2.2.2
theorem proj_L142_L009 : LawImplies L142 L009 := fun _ h => h.1
theorem proj_L142_L024 : LawImplies L142 L024 := fun _ h => h.2.1
theorem proj_L142_L055 : LawImplies L142 L055 := fun _ h => h.2.2

end YBLattice
