import Mathlib

/-!
The measure and the constants used to discharge the measure hypotheses of the
ten-bases inequality.  Directions are sampled by Lebesgue measure on the unit ball
of `ℝ³` (all events are cones, so this is the uniform measure on the sphere up to
the factor `4π/3`).
-/

open MeasureTheory

namespace TenBases

/-- Euclidean 3-space. -/
abbrev E := EuclideanSpace ℝ (Fin 3)

/-- Lebesgue measure restricted to the open unit ball; total mass `4π/3`. -/
noncomputable def ballMeasure : Measure E := volume.restrict (Metric.ball (0 : E) 1)

/-- The threshold. -/
noncomputable def t0 : ℝ := 607 / 1250

/-- Upper bound for the volume of `{u ∈ ball : ⟪u,a⟫² > t0 ‖u‖² ∧ ⟪u,b⟫² > t0 ‖u‖²}`,
`a ⟂ b` unit vectors.  About `0.0089456`, i.e. `0.0021356 * (4π/3)`. -/
noncomputable def Q0 : ℝ := 4 / 77 * Real.sqrt (18 / 607)

/-- Upper bound for the volume of `{u ∈ ball : all three ⟪u,·⟫² ≤ t0 ‖u‖²}`. -/
noncomputable def Z0 : ℝ := 4 / 3 * Real.pi * (3 * Real.sqrt t0 - 2) + 3 * Q0

end TenBases
