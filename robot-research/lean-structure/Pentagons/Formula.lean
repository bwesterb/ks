import OddCycleMean.Main
import Pentagons.Statement

/-! # Three rays: definitions of section 4 -/

open MeasureTheory TriangleRules
open scoped InnerProductSpace

namespace Pentagons

/-- `H(ε)` of section 4 for a pair with inner product `r`; `A`, `B` are the inner products with the remaining ray, `Δ` the Gram determinant. -/
noncomputable def HH (r A B Δ ε : ℝ) : ℝ :=
  1 - 1 / 2 * ∑ η ∈ ({-1, 1} : Finset ℝ), (1 + ε * r + η * (A + ε * B)) / √((1 + ε * r + η * (A + ε * B)) ^ 2 + 2 * Δ / (1 - ε * r))

/-- `w (H(1) + H(-1))`. -/
noncomputable def wall (r A B Δ : ℝ) : ℝ := √(1 - r ^ 2) * (HH r A B Δ 1 + HH r A B Δ (-1))

/-- The sum over the three pairs, for `X·Y = 0`, `X·Z = a`, `Y·Z = b`. -/
noncomputable def walls (a b : ℝ) : ℝ :=
  wall 0 a b (1 - a ^ 2 - b ^ 2) + wall a 0 b (1 - a ^ 2 - b ^ 2) + wall b 0 a (1 - a ^ 2 - b ^ 2)

/-- **Named hypothesis: formula (8)** for `X·Y = 0`, `0 ≤ Y·Z ≤ X·Z ≤ 1/√2`: the mean least squared cosine with three unit vectors
(`OddCycleMean.low3 X Y Z p`: the smallest of the three squared cosines of `p`).  The text proves it with the divergence theorem; not proved here. -/
def FormulaEight : Prop :=
  ∀ X Y Z : E, ‖X‖ = 1 → ‖Y‖ = 1 → ‖Z‖ = 1 → ⟪X, Y⟫_ℝ = 0 → 0 ≤ ⟪Y, Z⟫_ℝ → ⟪Y, Z⟫_ℝ ≤ ⟪X, Z⟫_ℝ → ⟪X, Z⟫_ℝ ≤ 1 / √2 →
    ∫ p, OddCycleMean.low3 X Y Z p ∂PatternRule.dir = 1 / 3 - 1 / (3 * Real.pi) * walls ⟪X, Z⟫_ℝ ⟪Y, Z⟫_ℝ

end Pentagons
