import FiveOnAPlane.DataSix

/-! # Six marked rays: eight systems on 23 rays, definitions (math-model 053d)

The systems are given by a table of right angles (`r6_i`) and approximate coordinates (`z6_i`), both from `six.txt`.
`raysSix k` is one exact system with these right angles, near these coordinates (`ExampleSix.lean` has the existence). -/

open TriangleRules BowTies FifteenActive ThreeOnAPlane

namespace FiveOnAPlane

/-- The eight tables of right angles; 23 is the normal, 17 to 22 the marked rays. -/
def rows6 : Fin 8 → List ℕ := ![r6_0, r6_1, r6_2, r6_3, r6_4, r6_5, r6_6, r6_7]
/-- The eight lists of coordinates. -/
def approx6 : Fin 8 → List (List ℤ) := ![z6_0, z6_1, z6_2, z6_3, z6_4, z6_5, z6_6, z6_7]
/-- The eight approximate inverses. -/
def inv6 : Fin 8 → List (List ℤ) := ![m6_0, m6_1, m6_2, m6_3, m6_4, m6_5, m6_6, m6_7]

/-- **The table of 053d**: the numbers of strings with 0, 1, ..., 6 ones. -/
def weights6 : Fin 8 → List ℕ :=
  ![[0, 6, 11, 18, 8, 0, 0], [0, 6, 12, 18, 8, 0, 0], [0, 6, 13, 18, 8, 0, 0], [0, 6, 14, 18, 8, 0, 0],
    [0, 6, 14, 18, 9, 0, 0], [0, 6, 15, 18, 8, 0, 0], [0, 6, 11, 19, 12, 3, 0], [0, 6, 15, 19, 12, 3, 0]]
/-- The numbers of strings. -/
def number6 : Fin 8 → ℕ := ![43, 44, 45, 46, 47, 47, 51, 55]
/-- The numbers of colourings. -/
def colourings6 : Fin 8 → ℕ := ![88, 94, 90, 88, 98, 94, 90, 95]

/-- The marked rays 17, ..., 22. -/
def marks6 : Set (Fin 23) := {i | 17 ≤ (i : ℕ)}

/-- Two marked systems have **the same type up to the order of the marked rays**. -/
def SameType {Y Y' : Type} (y : Y → E) (S : Set Y) (y' : Y' → E) (S' : Set Y') : Prop :=
  ∃ f : Y → Y', Set.BijOn f S S' ∧ (fun T => f '' T) '' strings y S = strings y' S'

end FiveOnAPlane
