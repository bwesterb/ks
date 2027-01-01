import OneTrigger.Main

/-! # Controls -/

open scoped InnerProductSpace NNReal
open TriangleRules Exchange Cutting ThreeSquares

namespace OneTrigger
open IndividualDescents

variable {V : Type} {x : V → E} {v : V} {T : Finset (Finset V)}

/-- An admissible trigger exists only at a strong side: the new test is at least as strict as the old one. -/
example {t : Finset V} {y : V} (h : Admissible x v T t y) : Strong x v t := fun u hu fu k hk fk up => by
  obtain ⟨z, h1, h2, h3, h4, -⟩ := h u hu fu k hk fk up
  exact ⟨z, h1, h2, h3, h4⟩

/-- An active ray has a positive oriented product with itself, so `y' = y` is allowed in the second condition. -/
theorem pos_self (hx : IsRays x) {a : V} (h : ¬Flat x v a) : Pos x v a a := by
  have h : ⟪x v, x a⟫_ℝ ≠ 0 := h
  have := norm_pos_iff.2 (hx.ne_zero a)
  unfold Pos; rw [real_inner_self_eq_norm_sq]; exact mul_pos (mul_self_pos.2 h) (by positivity)

/-- Rays at a right angle never have a positive oriented product. -/
example {a b : V} (h : ⟪x a, x b⟫_ℝ = 0) : ¬Pos x v a b := by unfold Pos; rw [h, mul_zero]; exact lt_irrefl _

/-- `δ₊ ≤ δ`. -/
theorem deltaA_le (t : Finset V) : deltaA x v T t ≤ delta x v T t := by
  classical exact Finset.sum_le_sum fun u _ => dropA_le t u

/-- The number of the text, with one digit more; 0.0005 is not reached. -/
example : 0.000492 < (2 * (6 * 86784169238787 - 5 * 100000000000012) - 3 * (100000000000012 - 86210633706120)) / (85066184569716 : ℝ) ∧
    (2 * (6 * 86784169238787 - 5 * 100000000000012) - 3 * (100000000000012 - 86210633706120)) / (85066184569716 : ℝ) < 0.000493 := by norm_num

end OneTrigger
