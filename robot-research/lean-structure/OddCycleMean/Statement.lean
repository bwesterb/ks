import OddHoles.Main
import Independent.Cylinder

/-!
# An orthonormal basis maximises the mean least squared cosine on odd cycles: definitions

Definitions only; main theorems in `Main.lean`, controls in `Examples.lean`.
Source: math-model 052c (`odd-holes/052c-basis-maximises-the-odd-cycle-mean.md`), by another model.

From other libraries: `E` (Euclidean 3-space); `PatternRule.dir` (the uniform probability measure on directions);
`OddHoles.cosSq x p v` (squared cosine of the angle between `p` and `x v`); `OddHoles.leastOn x C p` (the smallest of them over the
`v` in the finite set `C`); `Polygon.Frame a b c` (`a, b, c` orthonormal);
`OddHoles.IsOddHole`, `oddHoles`, `mult`, `HolesDecide`, `Small` as in the library `OddHoles`.
-/

open scoped InnerProductSpace
open TriangleRules

namespace OddCycleMean

/-- `F₀ = 1/3 - 2(1 - 1/√3)/π = 0.0642661…`. -/
noncomputable def basisMean : ℝ := 1 / 3 - 2 * (1 - 1 / √3) / Real.pi

/-- `C` contains an odd cycle of right angles: `y 0, y 1, …, y (k-1)` in `C`, `k` odd, each orthogonal to the next one and the last one to
the first.  Repetitions are allowed (a closed walk), so this is weaker than a cycle in the graph of right angles. -/
def HasOddCycle {V : Type} (x : V → E) (C : Finset V) : Prop :=
  ∃ k : ℕ, Odd k ∧ ∃ y : ZMod k → V, (∀ i, y i ∈ C) ∧ ∀ i, ⟪x (y i), x (y (i + 1))⟫_ℝ = 0

/-- The least squared cosine of `p` with four unit vectors. -/
noncomputable def low4 (X Y Z W p : E) : ℝ :=
  min (min (⟪p, X⟫_ℝ ^ 2) (⟪p, Y⟫_ℝ ^ 2)) (min (⟪p, Z⟫_ℝ ^ 2) (⟪p, W⟫_ℝ ^ 2)) / ‖p‖ ^ 2

/-- **The position (3) of the text.**  `X, Y, K` orthonormal; `Z = aX + bY + gK`, `W = cX + dY + fK` orthogonal unit vectors with
`0 ≤ b ≤ a ≤ c`, `|d| ≤ c`, `g ≥ 0`. -/
structure Position (a b g c d f : ℝ) : Prop where
  b0 : 0 ≤ b
  ba : b ≤ a
  ac : a ≤ c
  dc : |d| ≤ c
  g0 : 0 ≤ g
  nZ : a ^ 2 + b ^ 2 + g ^ 2 = 1
  nW : c ^ 2 + d ^ 2 + f ^ 2 = 1
  orth : a * c + b * d + g * f = 0

/-- The bound for four rays in this position. -/
def Bound (a b g c d f : ℝ) : Prop :=
  ∀ X Y K : E, Polygon.Frame K X Y → ∫ p, low4 X Y (a • X + b • Y + g • K) (c • X + d • Y + f • K) p ∂PatternRule.dir ≤ basisMean

end OddCycleMean
