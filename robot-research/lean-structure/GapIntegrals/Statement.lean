import IndependentHoles.Statement

/-!
# The certified integrals (062c section 3, 062f section 3): statements

Functions and integrals as in the texts; the numbers are what the programs print, in units of 1e-8.
-/

open MeasureTheory Set
namespace GapIntegrals

/-- `A(s) = atan √(1 - 2 s²)` for `s < 1/√2`, else 0. -/
noncomputable def A (s : ℝ) : ℝ := if 2 * s ^ 2 < 1 then Real.arctan √(1 - 2 * s ^ 2) else 0

/-- `M(s)`: 0 for `s ≤ 1/√3`, then `π/4 - atan √(1/s² - 2)`, and `π/4` for `s ≥ 1/√2`. -/
noncomputable def M (s : ℝ) : ℝ :=
  if 3 * s ^ 2 ≤ 1 then 0 else if 2 * s ^ 2 < 1 then Real.pi / 4 - Real.arctan √(1 / s ^ 2 - 2) else Real.pi / 4

/-- `L(U, V, h) = max (0, min (2U, 2V, U + V - h))`: the overlap of two intervals with half-widths `U`, `V` and centres `h` apart. -/
noncomputable def L (U V h : ℝ) : ℝ := max 0 (min (2 * U) (min (2 * V) (U + V - h)))

/-- The heights `a`, `b` of 062c, for the height `d` of the common perpendicular and the angle `φ`. -/
noncomputable def ha (d φ : ℝ) : ℝ := √(1 - d ^ 2) * Real.cos φ
noncomputable def hb (d φ : ℝ) : ℝ := √(1 - d ^ 2) * Real.sin φ

/-- `H = L(M(a), M(b), γ) + L(M(a), M(b), π/2 - γ)`, `γ = atan (ab/d)`. -/
noncomputable def H (a b d : ℝ) : ℝ := L (M a) (M b) (Real.arctan (a * b / d)) + L (M a) (M b) (Real.pi / 2 - Real.arctan (a * b / d))

/-- **The integral `P` (hypothesis)**, 062c section 3, `gap_angles.cpp` prints `P 2167577 2167752`; the upper end is used. -/
def IntegralP : Prop := 24 / Real.pi ^ 2 * ∫ s in Ioo (0 : ℝ) √(1 / 2), M s * A s ≤ 0.02167752

/-- **The integral `q` (hypothesis)**, 062c (3), `gap_angles.cpp` prints for it 680846 and 683267; the upper end is used. -/
def IntegralQ : Prop := 24 / Real.pi ^ 2 * ∫ z in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) (Real.pi / 4),
  (if 2 * ha z.1 z.2 ^ 2 < 1 then H (ha z.1 z.2) (hb z.1 z.2) z.1 else 0) ≤ 0.00683267

/-- The half-width `U(d) = π/4 - atan √(1 - 2 d²)` of 062f section 3. -/
noncomputable def U (d : ℝ) : ℝ := Real.pi / 4 - Real.arctan √(1 - 2 * d ^ 2)

/-- **The integral of 062f (hypothesis)**, `gap_third.cpp` prints 175258; variables `d` and `t = tan φ`, `b = t √(1 - d²) / √(1 + t²)`. -/
def IntegralF : Prop := 24 / Real.pi ^ 2 * ∫ z in Ioo (0 : ℝ) (1 / √3) ×ˢ Ioo (0 : ℝ) 1,
  L (U z.1) (M (√(1 - z.1 ^ 2) * (z.2 / √(1 + z.2 ^ 2)))) (Real.arctan (z.1 * z.2)) / (1 + z.2 ^ 2) ≤ 0.00175258

end GapIntegrals
