import GapIntegrals.Main

/-! # Controls -/

open MeasureTheory Set TriangleRules FrameCover
open IndependentHoles (Same)
open scoped InnerProductSpace
namespace GapIntegrals

/-- The three branches of `M` meet: at `s² = 1/3` the middle formula gives 0. -/
example (s : ℝ) (h : 3 * s ^ 2 = 1) : Real.pi / 4 - Real.arctan √(1 / s ^ 2 - 2) = 0 := by
  have : 1 / s ^ 2 = 3 := by rw [show s ^ 2 = 1 / 3 by linarith]; norm_num
  rw [this, show (3 : ℝ) - 2 = 1 by norm_num, Real.sqrt_one, Real.arctan_one, sub_self]

/-- At `s² = 1/2` it gives `π/4`. -/
example (s : ℝ) (h : 2 * s ^ 2 = 1) : Real.pi / 4 - Real.arctan √(1 / s ^ 2 - 2) = Real.pi / 4 := by
  have : 1 / s ^ 2 = 2 := by rw [show s ^ 2 = 1 / 2 by linarith]; norm_num
  rw [this, sub_self, Real.sqrt_zero, Real.arctan_zero, sub_zero]

/-- `L` is the overlap: equal intervals, and intervals that touch. -/
example (w : ℝ) (h : 0 ≤ w) : L w w 0 = 2 * w := by
  unfold L; rw [sub_zero, ← two_mul, min_self, min_self, max_eq_right (by linarith)]
example (v w : ℝ) : L v w (v + w) = 0 := by
  unfold L; exact max_eq_left ((min_le_right _ _).trans ((min_le_right _ _).trans (by linarith)))

/-- The printed numbers give the constant of `EdgeChance` exactly, and that of `FlagChance` with 42e-8 to spare. -/
example : 2 * 0.02167752 + 0.00683267 = (0.05018771 : ℝ) := by norm_num
example : (0.001753 : ℝ) - 0.00175258 = 42 / 10 ^ 8 := by norm_num

/-- The bound holds in an actual uniform frame (there is one), with no hypothesis at all. -/
example : ∃ μ : Measure (Fin 3 → E), Uniform μ ∧ ∀ u v : E, u ≠ 0 → v ≠ 0 → ⟪u, v⟫_ℝ = 0 →
    μ.real {e | Same e u v} ≤ 2 * (24 / Real.pi ^ 2 * ∫ s in Ioo (0 : ℝ) √(1 / 2), M s * A s) +
      24 / Real.pi ^ 2 * ∫ z in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) (Real.pi / 4),
        (if 2 * ha z.1 z.2 ^ 2 < 1 then H (ha z.1 z.2) (hb z.1 z.2) z.1 else 0) := by
  obtain ⟨μ, hμ⟩ := exists_uniform
  exact ⟨μ, hμ, fun u v hu hv h => edge_bound hμ hu hv h⟩

end GapIntegrals
