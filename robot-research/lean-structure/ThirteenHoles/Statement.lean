import TwoHoles.Main

/-!
# Two disjoint odd holes from a pentagon at thirteen bases: definitions

Definitions and the one named hypothesis (a `Prop`) only; main theorems in `Main.lean`, controls in `Examples.lean`.
Sources: math-model 052f (`odd-holes/052f-thirteen-bases-from-a-pentagon.md`) and 052g (`odd-holes/052g-thirteen-bases-have-two-holes.md`), by another model.

From `TwoHoles` (052d, 052e): `Ring G c` (`c 0, …, c 4` is a pentagon), `bases G` (all triangles), `r G v` (number of bases through `v`; *private*: 1, *shared*: at
least 2), `cn G u v` (common neighbours), `only G c i` (the set `Fᵢ`: rays outside the pentagon, joined to `c i` and to no other `c j`, in a base away from `c i`),
`thirds G c i` (the third ray of the base with the edge `c i, c (i+1)`, if it exists and is shared), `ee G c i` (1 if the edge `c i, c (i+1)` lies in a base).
-/

open Classical TriangleRules OddHoles TwoHoles

namespace ThirteenHoles
variable {V : Type} [Fintype V] (G : SimpleGraph V) (c : Fin 5 → V)

/-- The bases through `c i` with both other rays in `Fᵢ`; their number is **`uᵢ`** in section 2. -/
noncomputable def prs (i : Fin 5) : Finset (Finset V) := {t ∈ bases G | c i ∈ t ∧ ∀ u ∈ t, u ≠ c i → u ∈ only G c i}

/-- **The two statements at the start of section 3**, for one pentagon: if it has a private ray, the four other rays are shared, and the three edges between them
lie in bases. -/
def Tame : Prop := ∀ i, r G (c i) ≤ 1 → (2 ≤ r G (c (i + 1)) ∧ 2 ≤ r G (c (i + 2)) ∧ 2 ≤ r G (c (i + 3)) ∧ 2 ≤ r G (c (i + 4))) ∧
  ee G c (i + 1) = 1 ∧ ee G c (i + 2) = 1 ∧ ee G c (i + 3) = 1

/-- **What the search of 052g is used for here**, the only hypothesis of `pentagon_of_thirteen` and `two_holes_of_thirteen`; not proved in Lean.  A statement about
finite graphs without geometry: a graph on 29 or 30 vertices with exactly thirteen triangles, every vertex in at least one and at most four of them, without a
four-cycle and without a pentagon, has an independent set that meets every triangle.  The text searches more: all base families, with pentagons allowed as long
as each of them meets every odd hole. -/
def NoPentagonSearch : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V), (Fintype.card V = 29 ∨ Fintype.card V = 30) → (bases G).card = 13 → (∀ v, 1 ≤ r G v ∧ r G v ≤ 4) →
    NoFourCycle G → (∀ c, ¬Ring G c) → ∃ A : Finset V, (∀ u ∈ A, ∀ v ∈ A, ¬G.Adj u v) ∧ ∀ t ∈ bases G, ∃ v ∈ t, v ∈ A

end ThirteenHoles
