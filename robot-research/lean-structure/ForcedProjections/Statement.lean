import FourAngles.Statement

/-!
# Four coplanar rays at two bases, and projections of forced ones: definitions (math-model 057zzy and 057zzu)

Definitions only.  Theorems: `Coplanar.lean`, `Third.lean`, `Projections.lean`, `Pairings.lean`, `Avoid.lean`; controls: `Examples.lean`;
list of the axioms used: `Ax.lean`.

From `FourAngles`: `TwoBases p q s t f g` (two bases `f = (x,u,v)`, `g = (y,w,z)` with `x ⟂ y`, `p ⟂ u`, `q ⟂ v`, `s ⟂ w`, `t ⟂ z`),
`Placement p q s t F G` (the same with unit vectors), `SameRays` (equal up to signs), `Different p q` (not on one line),
`ForcedOneIn x S v` (`v` is 1 in every colouring of the rays `S`), `ExceptionalPartition` (the partition of 072c).
-/

open scoped InnerProductSpace
open TriangleRules FourAngles

namespace ForcedProjections

/-- Four different rays in one plane, oriented so that all six inner products are positive.  (Any lengths.) -/
structure Four (p q s t : E) : Prop where
  coplanar : ∃ h : E, h ≠ 0 ∧ ⟪h, p⟫_ℝ = 0 ∧ ⟪h, q⟫_ℝ = 0 ∧ ⟪h, s⟫_ℝ = 0 ∧ ⟪h, t⟫_ℝ = 0
  pos : 0 < ⟪p, q⟫_ℝ ∧ 0 < ⟪s, t⟫_ℝ ∧ 0 < ⟪p, s⟫_ℝ ∧ 0 < ⟪p, t⟫_ℝ ∧ 0 < ⟪q, s⟫_ℝ ∧ 0 < ⟪q, t⟫_ℝ
  diff : Different p q ∧ Different s t ∧ Different p s ∧ Different p t ∧ Different q s ∧ Different q t

/-- The number that belongs to the pairing `ab | cd`: the root of the product of the two inner products.  In the text
`X = root p q s t`, `Y = root p s q t`, `Z = root p t q s`. -/
noncomputable def root (a b c d : E) : ℝ := √(⟪a, b⟫_ℝ * ⟪c, d⟫_ℝ)

/-- The four rays block two bases with `x ⟂ y`, in the pairing `pq | st`. -/
def Blocks (p q s t : E) : Prop := ∃ f g : Fin 3 → E, TwoBases p q s t f g

/-- The reflection in the plane orthogonal to the unit vector `h`. -/
noncomputable def mirror (h v : E) : E := v - (2 * ⟪h, v⟫_ℝ) • h

variable {V : Type}

/-- `v` is a **forced zero** of the rays `S`: it is 0 in every colouring of `S`. -/
def ForcedZeroIn (x : V → E) (S : Set V) (v : V) : Prop := v ∈ S ∧ ∀ c, BowTies.IsColouring x S c → v ∉ c

/-- The projection of `q` to the plane orthogonal to `h` (`q - (q · h) h` for a unit vector `h`). -/
noncomputable def proj (q h : E) : E := q - (⟪q, h⟫_ℝ / ⟪h, h⟫_ℝ) • h

/-- The placement `F = (x,u,v)`, `G = (y,w,z)` has no incidental meeting with the old ray `j`: none of the six new rays lies on `j`, and none is
orthogonal to `j`, except the prescribed `u ⟂ p`, `v ⟂ q`, `w ⟂ s`, `z ⟂ t`. -/
structure Avoids (p q s t : E) (F G : Fin 3 → E) (j : E) : Prop where
  apart_F : ∀ i, Different (F i) j
  apart_G : ∀ i, Different (G i) j
  x : ⟪j, F 0⟫_ℝ ≠ 0
  y : ⟪j, G 0⟫_ℝ ≠ 0
  u : Different p j → ⟪j, F 1⟫_ℝ ≠ 0
  v : Different q j → ⟪j, F 2⟫_ℝ ≠ 0
  w : Different s j → ⟪j, G 1⟫_ℝ ≠ 0
  z : Different t j → ⟪j, G 2⟫_ℝ ≠ 0

/-- The direction with angle `θ` in the plane of `a` and `b`. -/
noncomputable def dir (a b : E) (θ : ℝ) : E := Real.cos θ • a + Real.sin θ • b

end ForcedProjections
