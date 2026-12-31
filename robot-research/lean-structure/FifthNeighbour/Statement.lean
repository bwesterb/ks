import QuadrantSwitches.Statement

/-!
# Two repeated rays need a fifth horizontal: definitions (math-model 051p)

Definitions only.  Theorems: `Main.lean`; controls: `Examples.lean`.

From `QuadrantSwitches` (051l): `IsRays x`: finitely many different rays of ℝ³; `CannotBeZero x v`: no choice of 1s without two
rays at a right angle leaves `v` at 0 and meets all bases; `untouched x (allBases x) (x v)`: the bases without `v` and without
neighbour of `v`; `usedRays`: the different rays in them; `mult`: in how many of them a ray occurs; `Horizontal`, `Active`;
`Axes p a b`: `a`, `b` are orthonormal and perpendicular to the pole `p`.
-/

open scoped InnerProductSpace
open Classical TriangleRules BowTies QuadrantSwitches

namespace FifthNeighbour

/-! ### Slopes: the plane at height 1 over the pole -/

/-- The dot product of the plane. -/
def dot (z w : ℝ × ℝ) : ℝ := z.1 * w.1 + z.2 * w.2

/-- **The slope** of a vector `y` that is not horizontal: the line of `y` is spanned by `slope + unit pole`, the slope in the
coordinates `a`, `b`. -/
noncomputable def slope (p a b y : E) : ℝ × ℝ := (⟪y, a⟫_ℝ / ⟪y, ‖p‖⁻¹ • p⟫_ℝ, ⟪y, b⟫_ℝ / ⟪y, ‖p‖⁻¹ • p⟫_ℝ)

/-- The coordinates of a horizontal vector. -/
noncomputable def flat (a b y : E) : ℝ × ℝ := (⟪y, a⟫_ℝ, ⟪y, b⟫_ℝ)

/-- The direction of the planar line perpendicular to `d`. -/
def normal (d : ℝ × ℝ) : ℝ × ℝ := (-d.2, d.1)

/-- The orthogonal projection of `z` onto the line spanned by `e`. -/
noncomputable def onto (e z : ℝ × ℝ) : ℝ × ℝ := (dot z e / dot e e) • e

/-- **The reached slopes**: from the slopes `Q` by repeated projection onto the lines spanned by the members of `L`. -/
inductive Reach (L Q : Set (ℝ × ℝ)) : ℝ × ℝ → Prop
  | root {z} : z ∈ Q → Reach L Q z
  | step {z e} : e ∈ L → Reach L Q z → Reach L Q (onto e z)

variable {V : Type}

/-- **A selection of the horizontal rays**: no two selected ones are perpendicular, and of two perpendicular horizontals one is
selected. -/
structure Selects (x : V → E) (p : E) (S : Set V) : Prop where
  hor : ∀ s ∈ S, Horizontal x p s
  free : ∀ s ∈ S, ∀ s' ∈ S, ¬Orth x s s'
  pair : ∀ h h', Horizontal x p h → Horizontal x p h' → Orth x h h' → h ∈ S ∨ h' ∈ S

/-- The active lines: perpendicular to the horizontals that are not selected. -/
def activeLines (x : V → E) (p a b : E) (S : Set V) : Set (ℝ × ℝ) :=
  {e | ∃ h, Horizontal x p h ∧ h ∉ S ∧ e = normal (flat a b (x h))}

/-- The neighbours of `v`. -/
noncomputable def neighbours [Fintype V] (x : V → E) (v : V) : Finset V := {w | (orthGraph x).Adj v w}

end FifthNeighbour
