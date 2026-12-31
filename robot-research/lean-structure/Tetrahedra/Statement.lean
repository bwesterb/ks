import ParityBlocks.Main

/-!
# Five or six separated rays that lie in an odd number of bases (math-model 057zzbk): definitions and statements

Definitions and statements (as `Prop`s) only.  Theorems: `Main.lean`; controls: `Examples.lean`; axioms: `Ax.lean`.  From other libraries: `E` (Euclidean 3-space); `orthGraph x` (all right angles between the rays
`x v`); `RealRays x`: nonzero vectors on different lines; `mult T v`: the number of members of `T` that contain `v`; `used T`: the rays in some member of `T`; `Bases x T`: the members of `T` are bases of the rays
`x`; `boundary T`: the rays in an odd number of members of `T`; `Separated T`: no two rays of the boundary in a common member of `T` or with a common mate; `fam l`: the triples of a list; `near l v w`: `v ≠ w` in a
common triple; `IsCopy l f T`: `f` is injective and `T` consists of the images of the triples in `l`; `Placed l x`: real rays with at least the right angles of the triples in `l`; `Congruent x y`: the same lines
after an isometry; `colourings x`: sets with exactly one ray in each base and no two rays at a right angle; `On v a b c`: `v` is on the line of `(a, b, c)`.
-/

open scoped InnerProductSpace
open TriangleRules
open SevenAndThree (RealRays)
open EvenBases (mult used)
open ParityBlocks

namespace Tetrahedra

/-! ### The two patterns -/

/-- **Five terminals** 0 to 4 on 16 rays: the tetrahedron on the last four bases, with every edge but one divided by a base. -/
def nine : List (List (Fin 16)) := [[0, 5, 6], [1, 7, 8], [2, 9, 10], [3, 11, 12], [4, 13, 14], [5, 7, 10], [6, 11, 14], [8, 12, 15], [9, 13, 15]]

/-- **Six terminals** 0 to 4 and 17 on 18 rays: all six edges are divided. -/
def six : List (List (Fin 18)) := [[0, 5, 6], [1, 7, 8], [2, 9, 10], [3, 11, 12], [4, 13, 14], [5, 7, 10], [6, 11, 14], [8, 12, 15], [9, 13, 16], [15, 16, 17]]

def ends5 : Finset (Fin 16) := {0, 1, 2, 3, 4}
def ends6 : Finset (Fin 18) := {0, 1, 2, 3, 4, 17}

/-- **The theorem**: a separated boundary with at least five rays, on at most 18 rays, is one of the two patterns. -/
def TwoPatterns : Prop := ∀ (V : Type) [DecidableEq V] (x : V → E) (T : Finset (Finset V)), RealRays x → Bases x T → Separated T → (used T).card ≤ 18 → 5 ≤ (boundary T).card →
  ((boundary T).card = 5 ∧ (used T).card = 16 ∧ T.card = 9 ∧ ∃ f, IsCopy nine f T ∧ boundary T = ends5.image f) ∨
  ((boundary T).card = 6 ∧ (used T).card = 18 ∧ T.card = 10 ∧ ∃ f, IsCopy six f T ∧ boundary T = ends6.image f)

/-! ### The reduction for any boundary of size five -/

section
variable {V : Type} [DecidableEq V]

/-- **The two operations**: delete a base with at least two rays of the boundary; or delete two bases `v u a` and `w u b`, where `v` and `w` are in the boundary. -/
inductive Step : Finset (Finset V) → Finset (Finset V) → Prop
  | drop (T : Finset (Finset V)) (t : Finset V) : t ∈ T → 2 ≤ (boundary T ∩ t).card → Step T (T.erase t)
  | exchange (T : Finset (Finset V)) (s t : Finset V) (v w u a b : V) : s ∈ T → t ∈ T → s ≠ t → v ∈ boundary T → w ∈ boundary T → v ≠ w → s = {v, u, a} → t = {w, u, b} →
      (∀ r ∈ T, (boundary T ∩ r).card ≤ 1) → boundary ((T.erase s).erase t) = insert a (insert b (((boundary T).erase v).erase w)) →
      (boundary ((T.erase s).erase t)).card = (boundary T).card → Step T ((T.erase s).erase t)

end

/-- **The reduction**: from a boundary of size five on at most 18 rays the operations always lead to size at most four or to the pattern on 16 rays. -/
def Reduction : Prop := ∀ (V : Type) [DecidableEq V] (x : V → E) (T : Finset (Finset V)), RealRays x → Bases x T → (used T).card ≤ 18 → (boundary T).card = 5 →
  ∃ T' ⊆ T, Relation.ReflTransGen Step T T' ∧ ((boundary T').card ≤ 4 ∨ ∃ f, IsCopy nine f T' ∧ boundary T' = ends5.image f)

/-! ### All placements with five terminals -/

/-- A placement with the coordinates of the text. -/
structure Seeded (r u : ℝ) (x : Fin 16 → E) : Prop extends Placed nine x where
  x8 : x 8 = !₂[1, 0, 0]
  x12 : x 12 = !₂[0, 1, 0]
  x15 : x 15 = !₂[0, 0, 1]
  x7 : x 7 = !₂[0, 1, r]
  x11 : x 11 = !₂[1, 0, u]

/-- The parameters. -/
structure Par2 (r u : ℝ) : Prop where
  r0 : 0 < r
  u0 : 0 < u
  ne : r ≠ u

noncomputable def D (r u : ℝ) : ℝ := r ^ 2 - u ^ 2
noncomputable def S (r u : ℝ) : ℝ := D r u ^ 2 + r ^ 2 * u ^ 2
noncomputable def t (r u : ℝ) : ℝ := (r ^ 2 - u ^ 2) / (r * u)

/-- The four pairs that can be at a further right angle. -/
def pairs : List (Fin 16 × Fin 16) := [(1, 14), (3, 10), (2, 11), (4, 7)]

/-- When the pair is at a right angle. -/
def Cond (r u : ℝ) (e : Fin 16 × Fin 16) : Prop := e = (1, 14) ∧ D r u = -1 ∨ e = (3, 10) ∧ D r u = 1 ∨ e = (2, 11) ∧ S r u = D r u ∨ e = (4, 7) ∧ S r u = -D r u

/-- **All placements**.  Every pair of positive, different parameters has a placement; every placement with these coordinates has different parameters, the forced rays of the text, and exactly the listed right angles
and those of `Cond`; every placement is one of these after an isometry, and the two parameters can be read off. -/
def Placements : Prop :=
  (∀ r u, Par2 r u → ∃ x, Seeded r u x) ∧
  (∀ r u x, 0 < r → 0 < u → Seeded r u x → r ≠ u ∧ On (x 9) 1 (t r u) 0 ∧ On (x 13) (-t r u) 1 0 ∧ On (x 10) (-r * t r u) r (-1) ∧ On (x 14) u (u * t r u) (-1) ∧
    ∀ v w, v ≠ w → (⟪x v, x w⟫_ℝ = 0 ↔ near nine v w = true ∨ Cond r u (v, w) ∨ Cond r u (w, v))) ∧
  ∀ y, Placed nine y → ∃ r u x, Par2 r u ∧ Seeded r u x ∧ ParityBlocks.Congruent y x ∧
    ⟪y 7, y 12⟫_ℝ ≠ 0 ∧ ⟪y 7, y 15⟫_ℝ ^ 2 * ‖y 12‖ ^ 2 = r ^ 2 * (⟪y 7, y 12⟫_ℝ ^ 2 * ‖y 15‖ ^ 2) ∧ ⟪y 11, y 8⟫_ℝ ≠ 0 ∧ ⟪y 11, y 15⟫_ℝ ^ 2 * ‖y 8‖ ^ 2 = u ^ 2 * (⟪y 11, y 8⟫_ℝ ^ 2 * ‖y 15‖ ^ 2)

/-- **The four conditions** exclude each other, and each occurs. -/
def Exclusive : Prop := (∀ r u, Par2 r u → ∀ e e', Cond r u e → Cond r u e' → e = e') ∧ ∀ e ∈ pairs, ∃ r u, Par2 r u ∧ Cond r u e

/-- **At most one further right angle**, and a ray at right angles to both of its rays is at no right angle to any other ray. -/
def OneExtra : Prop := ∀ y, Placed nine y →
  (∀ v w v' w', v < w → v' < w' → ⟪y v, y w⟫_ℝ = 0 → ⟪y v', y w'⟫_ℝ = 0 → near nine v w = false → near nine v' w' = false → v = v' ∧ w = w') ∧
  ∀ v w, v ≠ w → ⟪y v, y w⟫_ℝ = 0 → near nine v w = false → ∀ z : E, z ≠ 0 → ⟪z, y v⟫_ℝ = 0 → ⟪z, y w⟫_ℝ = 0 → ∀ k, k ≠ v → k ≠ w → ⟪z, y k⟫_ℝ ≠ 0

/-- **The consequence for a separator**: if a set of at most 18 rays contains the pattern and each of its other rays is in a base inside the set and at right angles to at least three rays of it, then there are no other
rays, or two, which form a base with a ray of the pattern. -/
def Separator : Prop := ∀ (V : Type) [DecidableEq V] (x : V → E) (f : Fin 16 → V) (W : Finset V), RealRays x → Function.Injective f → (Placed nine fun v => x (f v)) → Finset.univ.image f ⊆ W → W.card ≤ 18 →
  (∀ v ∈ W, v ∉ Finset.univ.image f → (∃ b, (orthGraph x).IsNClique 3 b ∧ b ⊆ W ∧ v ∈ b) ∧ ∃ n ⊆ W, n.card = 3 ∧ ∀ w ∈ n, (orthGraph x).Adj v w) →
  W = Finset.univ.image f ∨ ∃ p q k, p ≠ q ∧ p ∉ Finset.univ.image f ∧ q ∉ Finset.univ.image f ∧ W = insert p (insert q (Finset.univ.image f)) ∧ (orthGraph x).IsNClique 3 {p, q, f k}

/-! ### Colourings -/

/-- The choices at the terminals that a further right angle removes, once each. -/
def lost (e : Fin 16 × Fin 16) : List (Finset (Fin 16)) :=
  if e = (1, 14) then [{0, 1, 3}, {1, 2, 3}, {1}] else if e = (3, 10) then [{0, 1, 3}, {1, 3, 4}, {3}] else if e = (2, 11) then [{0, 2, 4}, {1, 2, 4}, {2}] else if e = (4, 7) then [{0, 2, 4}, {2, 3, 4}, {4}] else []

/-- The number of colourings for each choice at the terminals, without a further right angle. -/
def table5 (A : Finset (Fin 16)) : ℕ := if A.card = 1 then 2 else if A.card = 3 ∧ A ≠ {0, 1, 2} ∧ A ≠ {0, 3, 4} then 1 else 0

/-- **The colourings with five terminals**: 18, or 15 with a further right angle, with the numbers for each choice; so every single terminal can be chosen in every placement. -/
def Colourings5 : Prop := ∀ y, Placed nine y →
  ((∀ e ∈ pairs, ⟪y e.1, y e.2⟫_ℝ ≠ 0) → (colourings y).ncard = 18 ∧ ∀ A ⊆ ends5, {C ∈ colourings y | C ∩ ends5 = A}.ncard = table5 A) ∧
  (∀ e ∈ pairs, ⟪y e.1, y e.2⟫_ℝ = 0 → (colourings y).ncard = 15 ∧ ∀ A ⊆ ends5, {C ∈ colourings y | C ∩ ends5 = A}.ncard = table5 A - (lost e).count A) ∧
  ∀ i ∈ ends5, ∃ C ∈ colourings y, C ∩ ends5 = {i}

/-- **The colourings with six terminals**, if there is no further right angle: 30, two for each choice of two terminals, none for the others. -/
def Colourings6 : Prop := ∀ y : Fin 18 → E, (∀ v w, v ≠ w → (⟪y v, y w⟫_ℝ = 0 ↔ near six v w = true)) → (colourings y).ncard = 30 ∧ ∀ A ⊆ ends6, {C ∈ colourings y | C ∩ ends6 = A}.ncard = if A.card = 2 then 2 else 0

/-! ### Whole-number examples -/

/-- The vector with these whole numbers. -/
noncomputable def whole (c : Fin 3 → ℤ) : E := !₂[(c 0 : ℝ), (c 1 : ℝ), (c 2 : ℝ)]

/-- The coordinates in section 4 of the text. -/
def coord6 : Fin 18 → Fin 3 → ℤ := ![![1, 8, -23], ![-5, 5, -2], ![-17, -4, 1], ![-1, -1, -1], ![-17, 7, 28], ![-7, -2, -1], ![-1, 3, 1], ![-1, 1, 5], ![1, 1, 0], ![0, 1, 4], ![-1, 4, -1], ![1, 1, -2], ![-1, 1, 0],
  ![0, -4, 1], ![7, 1, 4], ![0, 0, 1], ![1, 0, 0], ![0, 1, 0]]

/-- **Both patterns occur with whole numbers**, without any further right angle, and their boundaries are separated. -/
def WholeExamples : Prop :=
  (∃ c : Fin 16 → Fin 3 → ℤ, RealRays (fun v => whole (c v)) ∧ (∀ v w, v ≠ w → (⟪whole (c v), whole (c w)⟫_ℝ = 0 ↔ near nine v w = true)) ∧ Bases (fun v => whole (c v)) (fam nine) ∧ Separated (fam nine) ∧
    boundary (fam nine) = ends5) ∧
  RealRays (fun v => whole (coord6 v)) ∧ (∀ v w, v ≠ w → (⟪whole (coord6 v), whole (coord6 w)⟫_ℝ = 0 ↔ near six v w = true)) ∧ Bases (fun v => whole (coord6 v)) (fam six) ∧ Separated (fam six) ∧
    boundary (fam six) = ends6

end Tetrahedra
