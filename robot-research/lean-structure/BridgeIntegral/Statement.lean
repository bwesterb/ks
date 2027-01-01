import GapIntegrals.Statement

/-!
# The certified integral for a bridge (062g sections 4 and 5): statement
-/

open MeasureTheory Set
namespace BridgeIntegral

/-- `R = √(1 + p² + q²)`. -/
noncomputable def R (p q : ℝ) : ℝ := √(1 + p ^ 2 + q ^ 2)

/-- `L = R (1 - u) / (q (1 + u) + v (1 - p))`. -/
noncomputable def lo (p q u v : ℝ) : ℝ := R p q * (1 - u) / (q * (1 + u) + v * (1 - p))
/-- `U = (q + v - p - u) / (R (u + v))`. -/
noncomputable def up (p q u v : ℝ) : ℝ := (q + v - p - u) / (R p q * (u + v))

open Classical in
/-- How many of the two orientations allow the tangent `t`: those with `L < t < U`, `1/U < t < 1/L`. -/
noncomputable def cnt (t p q u v : ℝ) : ℝ :=
  (if lo p q u v < t ∧ t < up p q u v then 1 else 0) + (if 1 / up p q u v < t ∧ t < 1 / lo p q u v then 1 else 0)

/-- `q = 1 - w p u` and `v = (1 - p u) / q`; here `z = (p, u, w)`. -/
noncomputable def qq (z : ℝ × ℝ × ℝ) : ℝ := 1 - z.2.2 * z.1 * z.2.1
noncomputable def vv (z : ℝ × ℝ × ℝ) : ℝ := (1 - z.1 * z.2.1) / qq z

/-- **The integral of 062g (hypothesis)**, `gap_bridge.cpp` prints 28892: for all tangents `t`, `s` in `[0, 1]`,
with the weight 1/4 for each of the four pairs of orientations. -/
def IntegralB : Prop := ∀ t s : ℝ, 0 ≤ t → t ≤ 1 → 0 ≤ s → s ≤ 1 →
  12 / Real.pi ^ 2 * ∫ z in Ioo (0 : ℝ) (1 / 2) ×ˢ (Ioo (0 : ℝ) (1 / 2) ×ˢ Ioo (0 : ℝ) 1),
    z.1 * z.2.1 / (qq z * R z.1 (qq z) ^ 2 * R z.2.1 (vv z) ^ 2) *
      (cnt t z.1 (qq z) z.2.1 (vv z) * cnt s z.2.1 (vv z) z.1 (qq z) / 4) ≤ 0.00028892

end BridgeIntegral
