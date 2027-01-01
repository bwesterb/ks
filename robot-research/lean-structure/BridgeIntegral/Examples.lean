import BridgeIntegral.Main

/-! # Controls -/

open MeasureTheory Set TriangleRules FrameCover GapIntegrals
open IndependentHoles (Same)
open scoped InnerProductSpace
namespace BridgeIntegral

/-- The conditions can be met: at `p = u = 1/4`, `q = v = √(15/16)` (so `pu + qv = 1`) the tangent `7/10` is allowed by one orientation. -/
example : lo (1 / 4) √(15 / 16) (1 / 4) √(15 / 16) < 7 / 10 ∧ 7 / 10 < up (1 / 4) √(15 / 16) (1 / 4) √(15 / 16) := by
  have q := Real.sq_sqrt (show (0 : ℝ) ≤ 15 / 16 by norm_num)
  have q0 : 968 / 1000 < √(15 / 16) := Real.lt_sqrt_of_sq_lt (by norm_num)
  have q1 : √(15 / 16) < 969 / 1000 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have r := R_sq (1 / 4) √(15 / 16)
  have r0 := R_pos (1 / 4) √(15 / 16)
  unfold lo up
  generalize R (1 / 4) √(15 / 16) = w at *
  generalize √(15 / 16 : ℝ) = s at *
  have w1 : w < 142 / 100 := by nlinarith
  rw [div_lt_iff₀ (by linarith), lt_div_iff₀ (by positivity)]
  constructor
  · linarith
  · nlinarith [mul_pos r0 (show 0 < 969 / 1000 - s by linarith)]

/-- The printed number leaves 8e-8 at the constant used in 062g. -/
example : (0.000289 : ℝ) - 0.00028892 = 8 / 10 ^ 8 := by norm_num

/-- Reversing `t` to `1/t` exchanges the two orientations. -/
example (t p q u v : ℝ) (ht : 0 < t) (l : 0 < lo p q u v) (h : 0 < up p q u v) : cnt (1 / t) p q u v = cnt t p q u v := by
  unfold cnt
  rw [add_comm]
  congr 1 <;> refine if_congr ?_ rfl rfl
  · rw [one_div_lt_one_div h ht, one_div_lt_one_div ht l, and_comm]
  · rw [lt_one_div l ht, one_div_lt ht h, and_comm]

/-- With no hypothesis at all, in a uniform frame that exists. -/
example : ∃ μ : Measure (Fin 3 → E), Uniform μ ∧ ∀ x y f g h j : E, x ≠ 0 → y ≠ 0 → f ≠ 0 → g ≠ 0 → h ≠ 0 → j ≠ 0 →
    ⟪x, y⟫_ℝ = 0 → ⟪f, g⟫_ℝ = 0 → ⟪h, j⟫_ℝ = 0 → ⟪x, f⟫_ℝ = 0 → ⟪x, g⟫_ℝ = 0 → ⟪y, h⟫_ℝ = 0 → ⟪y, j⟫_ℝ = 0 →
    ∃ t s : ℝ, (0 ≤ t ∧ t ≤ 1) ∧ (0 ≤ s ∧ s ≤ 1) ∧ μ.real {e | Same e x y ∧ Same e f g ∧ Same e h j} ≤ 12 / Real.pi ^ 2 * ∫ z in box, i0 t s z := by
  obtain ⟨μ, hμ⟩ := exists_uniform
  exact ⟨μ, hμ, fun x y f g h j a b c d e k l m n o p q r => bridge_bound hμ a b c d e k l m n o p q r⟩

end BridgeIntegral
