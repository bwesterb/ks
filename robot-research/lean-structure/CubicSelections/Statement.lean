import FrameCubics.Statement
import CubicCurve.Statement

/-!
# Selections for the zero frames of every harmonic cubic: definitions

Texts: robot-research/math-model/frame-cubics/067g, 067h, 067i, 067j.

The definitions of `FrameCubics.Statement` are used unchanged: `IsCubic`, `IsHarmonic`, `IsFrame`,
`IsSelection`, `Coherent`, and the two statements `ZeroFramesColourable` and `ThreeSelections` that
are proved in this library.  Here are the three normal forms of the classification.  In each of them
the value of the cubic is described on orthogonal frames only: other values play no role.
-/

open scoped InnerProductSpace
open TriangleRules (E)

namespace CubicSelections

/-- Three selections without a common ray, each with representatives of pairwise positive inner
products. -/
def HasThree (C : E → E → E → ℝ) : Prop :=
  ∃ S₁ S₂ S₃, FrameCubics.IsSelection C S₁ ∧ FrameCubics.IsSelection C S₂ ∧ FrameCubics.IsSelection C S₃ ∧
    FrameCubics.Coherent S₁ ∧ FrameCubics.Coherent S₂ ∧ FrameCubics.Coherent S₃ ∧
      ∀ x, ¬(x ∈ S₁ ∧ x ∈ S₂ ∧ x ∈ S₃)

/-- **Cases 1 and 2 of 067g** (a special triangle): in the orthonormal basis `u` the value on a frame
is `∑ cᵢ xᵢ yᵢ zᵢ`. -/
def Diagonal (C : E → E → E → ℝ) (u : OrthonormalBasis (Fin 3) ℝ E) (c : Fin 3 → ℝ) : Prop :=
  ∀ x y z, FrameCubics.IsFrame x y z → C x y z = ∑ i, c i * (⟪u i, x⟫_ℝ * ⟪u i, y⟫_ℝ * ⟪u i, z⟫_ℝ)

/-- **Case 3 of 067g, in the form of 067e**: four weights.  The vector `x` stands for the function
`fᵢ = ⟪eᵢ, x⟫` on four points; it has mean zero, the inner product is `E(fg)`, and on frames the cubic
is a multiple of `E(fgh)`. -/
structure FourPoints (C : E → E → E → ℝ) (p : Fin 4 → ℝ) (e : Fin 4 → E) : Prop where
  weight : CubicCurve.IsWeight p
  mean_zero : ∀ x, ∑ i, p i * ⟪e i, x⟫_ℝ = 0
  isometry : ∀ x y, ∑ i, p i * (⟪e i, x⟫_ℝ * ⟪e i, y⟫_ℝ) = ⟪x, y⟫_ℝ
  cubic : ∃ k : ℝ, k ≠ 0 ∧ ∀ x y z, FrameCubics.IsFrame x y z →
    C x y z = k * ∑ i, p i * (⟪e i, x⟫_ℝ * ⟪e i, y⟫_ℝ * ⟪e i, z⟫_ℝ)

/-- **Case 4 of 067g, equation (1)** (the three-leaf star): three weights and one more coordinate.
The vector `x` stands for `(f, t)` with `fᵢ = ⟪eᵢ, x⟫` and `t = ⟪τ, x⟫`; `E f = 0`, the inner product is
`E(fg) + tu`, and on frames the cubic is a multiple of `E(fgh) + A t u v`, where `|A| < 2`. -/
structure Star (C : E → E → E → ℝ) (p : Fin 3 → ℝ) (e : Fin 3 → E) (τ : E) (A : ℝ) : Prop where
  weight : CubicCurve.IsWeight p
  bound : |A| < 2
  mean_zero : ∀ x, ∑ i, p i * ⟪e i, x⟫_ℝ = 0
  isometry : ∀ x y, ∑ i, p i * (⟪e i, x⟫_ℝ * ⟪e i, y⟫_ℝ) + ⟪τ, x⟫_ℝ * ⟪τ, y⟫_ℝ = ⟪x, y⟫_ℝ
  gram : ∀ i j, i ≠ j → ⟪e i, e j⟫_ℝ = -1
  gram_tau : ∀ i, ⟪e i, τ⟫_ℝ = 0
  tau : ⟪τ, τ⟫_ℝ = 1
  cubic : ∃ k : ℝ, k ≠ 0 ∧ ∀ x y z, FrameCubics.IsFrame x y z →
    C x y z = k * (∑ i, p i * (⟪e i, x⟫_ℝ * ⟪e i, y⟫_ℝ * ⟪e i, z⟫_ℝ) + A * (⟪τ, x⟫_ℝ * ⟪τ, y⟫_ℝ * ⟪τ, z⟫_ℝ))

end CubicSelections
