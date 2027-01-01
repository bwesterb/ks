import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic

/-!
# The erasing rule in coordinates, and the length of the erasing arc (definitions)

`c : Fin 3 → ℝ` are the coordinates of a ray in an orthonormal frame.  Its label is the index of
the largest absolute coordinate, its score the sum of the two other absolute coordinates divided
by the largest.
-/

namespace HoleLimits

/-- The largest absolute coordinate. -/
noncomputable def mx (c : Fin 3 → ℝ) : ℝ := max |c 0| (max |c 1| |c 2|)
/-- The smallest absolute coordinate. -/
noncomputable def lo (c : Fin 3 → ℝ) : ℝ := min |c 0| (min |c 1| |c 2|)
/-- The sum of the absolute coordinates.  The score is `nn c / mx c - 1`. -/
noncomputable def nn (c : Fin 3 → ℝ) : ℝ := |c 0| + |c 1| + |c 2|

/-- `y` has a label in common with `x`, and its score is not larger (here without division).  This
is when a perpendicular `y` erases `x`.  (With ties, which have probability 0, a ray has several
labels, and two rays may erase each other.) -/
def Beats (y x : Fin 3 → ℝ) : Prop :=
  (∃ i, |x i| = mx x ∧ |y i| = mx y) ∧ nn y * mx x ≤ nn x * mx y

/-- **The length `L` of the erasing arc** (radians) for the ray `(p, q, 1)`, `0 < p < q < 1`
(062d §§1, 6): the same-label arc `(-u, -v, 1)`, `p u + q v = 1`, starts at `u₀ = (1-q)/p`; the
part with smaller score ends at `1` or at `u* = (q(p+q)-1)/(q-p)`, whichever is smaller.  The
angle between the two ends has tangent `(u-u₀) R / (q (1 + u u₀) + 1 - p u)`, with
`R = √(1+p²+q²)`. -/
noncomputable def ellpq (p q : ℝ) : ℝ :=
  let u₀ := (1 - q) / p
  let u₁ := min 1 ((q * (p + q) - 1) / (q - p))
  if u₀ ≤ u₁ then Real.arctan ((u₁ - u₀) * √(1 + p ^ 2 + q ^ 2) / (q * (1 + u₁ * u₀) + 1 - p * u₁))
  else 0

/-- The same for arbitrary coordinates, in any order and with any signs. -/
noncomputable def ell (c : Fin 3 → ℝ) : ℝ := ellpq (lo c / mx c) ((nn c - lo c - mx c) / mx c)

end HoleLimits
