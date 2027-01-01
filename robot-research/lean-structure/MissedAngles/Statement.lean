import RepeatedSupports.Test
import SharedRays.Main

/-!
# Angles in a selection that misses one, two or three bases: definitions (math-model 088, 088c)

Only definitions.  `E` is Euclidean 3-space; a ray is given by a unit vector, and the overlap of two rays is the absolute value of the inner product.
From `FourAngles`: `IsMu m`: `m` is the positive root of `27 m³ + 63 m² + m - 27` (0.57959...); `TwoBases p q s t f g`: two bases `f = (x,u,v)`, `g = (y,w,z)`
with `x ⟂ y` and `p ⟂ u`, `q ⟂ v`, `s ⟂ w`, `t ⟂ z`.  From `SharedRays`: `System x F`: rays on different lines and a list `F` of bases without a colouring;
`Sel x S`: no right angle in `S`; `missed F S`: the bases of `F` without a ray of `S`.
-/

open scoped InnerProductSpace
open TriangleRules

namespace MissedAngles

/-- The rays are given by unit vectors. -/
def Units (S : Set E) : Prop := ∀ s ∈ S, ‖s‖ = 1

/-- The ray `v` can be added to `S`. -/
def Avail (S : Set E) (v : E) : Prop := ∀ s ∈ S, ⟪s, v⟫_ℝ ≠ 0

/-- **`S` can be extended to the bases `F k`**: one ray of each, at a right angle to no ray of `S` and to none of the others (the same ray may serve two bases). -/
def Extends (S : Set E) {ι : Type} (F : ι → Fin 3 → E) : Prop :=
  ∃ c : ι → Fin 3, (∀ k, Avail S (F k (c k))) ∧ ∀ k l, ⟪F k (c k), F l (c l)⟫_ℝ ≠ 0

/-- The number `m = (5 - √5)/4 = 0.69098...` of 088c. -/
noncomputable def bound3 : ℝ := (5 - √5) / 4

/-- The overlap of two nonzero vectors. -/
noncomputable def overlap (a b : E) : ℝ := |⟪a, b⟫_ℝ| / (‖a‖ * ‖b‖)

end MissedAngles
