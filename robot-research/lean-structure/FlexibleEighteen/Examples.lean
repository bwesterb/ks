import FlexibleEighteen.Main

/-! # Controls -/

open Polynomial IntermediateField

namespace FlexibleEighteen

/-- The centre is the point of the text: `x = 4/5`, `y = 4/9`, `z = (-20 + √211)/42`, and `v = √211/16`. -/
example : xOf (5 / 4) = 4 / 5 ∧ yOf (5 / 4) = 4 / 9 ∧ zOf (5 / 4) = (-20 + √211) / 42 ∧ √(f (5 / 4)) = √211 / 16 := by
  refine ⟨by norm_num [xOf], by norm_num [yOf], ?_, sqrt_f_at⟩
  rw [zOf, sqrt_f_at]; ring

/-- The strict conditions can be met: they hold at the centre. -/
example : Good (5 / 4) := good_at

/-- Without "no square root in `ℚ(t)`" the degree does not double: `ℚ(0, 1)` has degree 1. -/
example : Module.finrank ℚ ℚ⟮(0 : ℝ), (1 : ℝ)⟯ ≠ 2 * Module.finrank ℚ ℚ⟮(0 : ℝ)⟯ := by
  have b : ℚ⟮(0 : ℝ)⟯ = ⊥ := adjoin_simple_eq_bot_iff.2 (zero_mem _)
  rw [adjoin_mem (one_mem _), b, IntermediateField.finrank_bot]; norm_num

/-- The irreducibility criterion needs the odd degree: `9X² - 1 = (3X - 1)(3X + 1)` meets every other condition for `p = 3`. -/
example : ¬Irreducible (C 9 * X ^ 2 - 1 : ℤ[X]) := by
  intro h
  have e : (C 9 * X ^ 2 - 1 : ℤ[X]) = (C 3 * X - 1) * (C 3 * X + 1) := by
    rw [show (C 9 : ℤ[X]) = C 3 * C 3 by rw [← C_mul]; norm_num]; ring
  have d1 : (C 3 * X - 1 : ℤ[X]).natDegree = 1 := by compute_degree!
  have d2 : (C 3 * X + 1 : ℤ[X]).natDegree = 1 := by compute_degree!
  rcases h.isUnit_or_isUnit e with u | u
  · have := natDegree_eq_zero_of_isUnit u; omega
  · have := natDegree_eq_zero_of_isUnit u; omega

end FlexibleEighteen
