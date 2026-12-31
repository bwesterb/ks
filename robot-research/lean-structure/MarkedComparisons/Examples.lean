import MarkedComparisons.Main

/-!
# Controls
-/

open TurnsHarmonic TriangleRules

namespace MarkedComparisons

/-- The constant `15850/18000 = 0.88056` of (1) cannot be replaced by a number below 7/8: the identity matrix. -/
theorem sharp_to : Turns.Orth (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧
    7 / 8 ≤ ∑ i, ∑ j, act (1 : Matrix (Fin 3) (Fin 3) ℝ) i j + JJ (1 : Matrix (Fin 3) (Fin 3) ℝ) / 6 := by
  refine ⟨by simp [Turns.Orth], ?_⟩
  have h2 : (0 : ℝ) ≤ ∑ i, ∑ j, act (1 : Matrix (Fin 3) (Fin 3) ℝ) i j :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => act_nonneg _ _
  have h : JJ (1 : Matrix (Fin 3) (Fin 3) ℝ) = 21 / 4 := by
    norm_num [JJ, quart, Fin.sum_univ_three, Matrix.one_apply]
  rw [h]; linarith

/-- (1) is false without orthogonality: twice the identity matrix. -/
theorem needs_orth : ¬∀ R : Matrix (Fin 3) (Fin 3) ℝ, ∑ i, ∑ j, act R i j + JJ R / 6 ≤ 15850 / 18000 := by
  intro h
  have h1 := h (Matrix.diagonal fun _ => 2)
  have h2 : (0 : ℝ) ≤ ∑ i, ∑ j, act (Matrix.diagonal fun _ : Fin 3 => (2 : ℝ)) i j :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => act_nonneg _ _
  have h3 : JJ (Matrix.diagonal fun _ : Fin 3 => (2 : ℝ)) = 1617 / 8 := by
    norm_num [JJ, quart, Fin.sum_univ_three, Matrix.diagonal_apply]
  rw [h3] at h1; linarith

/-- The reward and the penalty at the ends: a turn of a right angle is worth 1; a blocker on a mate costs 1, a blocker
halfway costs nothing. -/
theorem ends : rew 0 (Real.pi / 2) = 1 ∧ pen 0 = 1 ∧ pen (Real.pi / 4) = 0 := by
  refine ⟨by simp [rew, gg], by simp [pen, pn], ?_⟩
  rw [pen, show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two]
  have : (1 : ℝ) ≤ √2 := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  simp [pn, this]

/-- The counting is not void at the next value: with 36 extra pairs the inequality of line 6 holds with room. -/
theorem margins : (25 : ℝ) * 289060 + 44920 * (2 * 35 - 50) + 15850 * (51 - 35) + 86625 + 4295 + (361490 * 4 + 40595 * 2)
      < 10 ^ 7 ∧
    10 ^ 7 < (25 : ℝ) * 289060 + 44920 * (2 * 36 - 50) + 15850 * (51 - 36) + 86625 + (361490 * 4 + 40595 * 2) := by
  constructor <;> norm_num

end MarkedComparisons
