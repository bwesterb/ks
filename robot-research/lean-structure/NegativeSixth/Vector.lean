import NegativeSixth.Statement

/-! # The degree-six vector

`YY p` is the evaluation vector of the real spherical harmonics of degree six at the direction of `p`, in 13 explicit coordinates
(`Statement.lean`).  The only property used later is `YY_inner`: `Y(p)·Y(q) = P₆(cos)`. -/

open MeasureTheory
open scoped InnerProductSpace
open TriangleRules Classical

namespace NegativeSixth

open ExceptionalTurn (leg)
open PatternRule (dir)

theorem wei_nonneg (k : Fin 13) : 0 ≤ wei k := by fin_cases k <;> simp [wei] <;> norm_num

/-- The addition formula, homogeneous form. -/
theorem addition (x y z a b c : ℝ) : ∑ k, wei k * (har x y z k * har a b c k) =
    (231 * (x * a + y * b + z * c) ^ 6 - 315 * (x * a + y * b + z * c) ^ 4 * ((x ^ 2 + y ^ 2 + z ^ 2) * (a ^ 2 + b ^ 2 + c ^ 2))
      + 105 * (x * a + y * b + z * c) ^ 2 * ((x ^ 2 + y ^ 2 + z ^ 2) * (a ^ 2 + b ^ 2 + c ^ 2)) ^ 2
      - 5 * ((x ^ 2 + y ^ 2 + z ^ 2) * (a ^ 2 + b ^ 2 + c ^ 2)) ^ 3) / 16 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, wei, har, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.succ_zero_eq_one]
  ring

theorem leg_three (t : ℝ) : leg 3 t = (231 * t ^ 6 - 315 * t ^ 4 + 105 * t ^ 2 - 5) / 16 := by
  unfold leg
  simp [Finset.sum_range_succ, Nat.factorial]
  ring

/-- **`Y(p)·Y(q) = P₆(cos)`.** -/
theorem YY_inner {p q : E} (hp : p ≠ 0) (hq : q ≠ 0) : ⟪YY p, YY q⟫_ℝ = leg 3 (⟪p, q⟫_ℝ / (‖p‖ * ‖q‖)) := by
  have np := norm_ne_zero_iff.2 hp
  have nq := norm_ne_zero_iff.2 hq
  have sp : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = ‖p‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp
  have sq : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 = ‖q‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp
  have e : ⟪YY p, YY q⟫_ℝ = (∑ k, wei k * (har (p 0) (p 1) (p 2) k * har (q 0) (q 1) (q 2) k)) / (‖p‖ ^ 6 * ‖q‖ ^ 6) := by
    rw [PiLp.inner_apply, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    have := Real.mul_self_sqrt (wei_nonneg k)
    simp only [YY, RCLike.inner_apply, conj_trivial]
    field_simp
    linear_combination (har (p 0) (p 1) (p 2) k * har (q 0) (q 1) (q 2) k) * this
  rw [e, addition, sp, sq, ← TurnsHarmonic.inner_coord, leg_three]
  field_simp

end NegativeSixth
