import AlmostAllContacts.Eight
import AlmostAllContacts.Nine

/-!
# Main theorems, as far as they do not need the tables (math-model 057f, section 4, and 057i)

The tables prove three statements about finitely many cases: `SevenTable`, `EighthExcluded` (`Eight.lean`) and `NinthExcluded` (`Nine.lean`).
Here they are hypotheses; `Full.lean` proves them and removes them from these theorems.  `EightUnique` stays a hypothesis there too.
-/

open TwoMoreLines (DisjointBases contacts ContactBound)

namespace AlmostAllContacts

/-- **Eight disjoint bases without an external triangle have at most 25 contacts**; with 25, the three missing contacts have six different
ends. -/
theorem eightTheorem_of (S : SevenTable) (K : EighthExcluded) : EightTheorem :=
  eight_theorem (no_twoOfEight S K) (no_pathAndEdge S K) (no_path4 S K) (no_triangle S K)

/-- **Nine have at most 32**; with 32, the four missing contacts have eight different ends. -/
theorem nineTheorem_of (S : SevenTable) (K : EighthExcluded) : NineTheorem :=
  nine_theorem (no_twoOfEight S K) (no_pathAndEdge S K) (no_path4 S K) (no_triangle S K)

/-- **057i**: at most 30 contacts of nine bases, at most 37 of ten. -/
theorem nineTenTheorem_of (S : SevenTable) (K : EighthExcluded) (L : NinthExcluded) (U : EightUnique) : NineTenTheorem :=
  have h := nine_bound_30_of (no_twoOfEight S K) U L
  ⟨h, step h (by norm_num)⟩

end AlmostAllContacts
