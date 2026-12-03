\* SPDX-License-Identifier: Apache-2.0
\* Copyright (c) 2026 Alexander Stephen Donahue
--------------------------- MODULE SYBAProtocol ---------------------------
EXTENDS Naturals, FiniteSets

\* Formal TLA+ design model of the BRAID-LATTICE equational atlas closure protocol.
\* Models a finite set of equational laws `Laws` and ordered pairs (i, j) with i /= j.
\* Proved implications P and finite witness separations S evolve monotonically while
\* strictly maintaining disjointness (soundness) and bounded cardinality.

CONSTANTS Laws

Pairs == { p \in Laws \X Laws : p[1] # p[2] }

VARIABLES P, S

Init ==
  /\ P = {}
  /\ S = {}

\* Add a sound universal cover edge (cannot contradict any existing witness separation)
AddCover(p) ==
  /\ p \in Pairs \ (P \cup S)
  /\ P' = P \cup {p}
  /\ S' = S

\* Transitive closure step on P (requires sound separation invariant: no cycle into S)
TransitiveStep(a, b, c) ==
  /\ <<a, b>> \in P
  /\ <<b, c>> \in P
  /\ a # c
  /\ <<a, c>> \notin P
  /\ <<a, c>> \notin S
  /\ P' = P \cup {<<a, c>>}
  /\ S' = S

\* Add a finite witness separation edge (cannot contradict any proved implication)
AddWitnessSep(p) ==
  /\ p \in Pairs \ (P \cup S)
  /\ P' = P
  /\ S' = S \cup {p}

Next ==
  \/ \E p \in Pairs : AddCover(p)
  \/ \E a, b, c \in Laws : TransitiveStep(a, b, c)
  \/ \E p \in Pairs : AddWitnessSep(p)

TypeOK ==
  /\ P \subseteq Pairs
  /\ S \subseteq Pairs

\* Critical safety invariant: proved universal implications and finite counterexample
\* separations MUST remain strictly disjoint at every reachable state.
Invariant_DisjointClosure ==
  (P \cap S) = {}

\* Coverage monotonicity: closed pairs never exceed total ordered pairs.
Invariant_BoundedClosure ==
  Cardinality(P) + Cardinality(S) <= Cardinality(Pairs)

Spec == Init /\ [][Next]_<<P, S>>
=============================================================================
