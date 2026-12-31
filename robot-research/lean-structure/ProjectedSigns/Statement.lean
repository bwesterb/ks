import BowTies.Statement

/-!
# Signs of projected directions: definitions (math-model 056ap and 057zd, section 3)

Definitions only.  Theorems: `Rules.lean`, `Main.lean`; controls: `Examples.lean`.

`p` is the pole (the ray `x` of the texts), any vector of ℝ³.  `y` is *turned towards the pole* if `0 < ⟪p, y⟫`; a ray that is
not at a right angle to `p` has such a vector.  No vector has to be of length one.
-/

open scoped InnerProductSpace
open TriangleRules hiding cross
open BowTies

namespace ProjectedSigns

/-- The bracket `p · (a × b)`; the texts write `[a, b]` for its sign.  It is `‖p‖` times the determinant of the projections of
`a`, `b` along `p`. -/
noncomputable def br (p a b : E) : ℝ := ⟪p, cross a b⟫_ℝ

/-- `‖p‖²` times the inner product of the projections of `a` and `b` along `p`. -/
noncomputable def pl (p a b : E) : ℝ := ⟪p, p⟫_ℝ * ⟪a, b⟫_ℝ - ⟪p, a⟫_ℝ * ⟪p, b⟫_ℝ

/-- Two vectors on different lines. -/
def Off (a b : E) : Prop := ∀ r : ℝ, b ≠ r • a

/-- Two real numbers have the same sign, both not zero. -/
def SameSign (r s : ℝ) : Prop := 0 < r * s

/-- Two real numbers have opposite signs, both not zero. -/
def OppSign (r s : ℝ) : Prop := r * s < 0

end ProjectedSigns
