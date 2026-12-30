import TangentTurns.Main

/-!
# Controls
-/

namespace TangentTurns

open TurnsHarmonic

/-- The left side of (1) is 7/8 at the identity matrix: the bound `8/9` cannot be replaced by a number below 7/8. -/
theorem matrix_at_one : Turns.Orth (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧
    7 / 8 ≤ ∑ i, ∑ j, act (1 : Matrix (Fin 3) (Fin 3) ℝ) i j + 1 / 6 * JJ (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  refine ⟨by simp [Turns.Orth], ?_⟩
  have h : JJ (1 : Matrix (Fin 3) (Fin 3) ℝ) = 21 / 4 := by
    norm_num [JJ, quart, Fin.sum_univ_three, Matrix.one_apply]
  have h2 : (0 : ℝ) ≤ ∑ i, ∑ j, act (1 : Matrix (Fin 3) (Fin 3) ℝ) i j :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => act_nonneg _ _
  rw [h]; linarith

/-- (1) is false for matrices that are not orthogonal: twice the identity. -/
theorem matrix_needs_orth : ¬∀ R : Matrix (Fin 3) (Fin 3) ℝ, ∑ i, ∑ j, act R i j + 1 / 6 * JJ R ≤ 8 / 9 := by
  intro h
  have h1 := h (Matrix.diagonal fun _ => 2)
  have h2 : (0 : ℝ) ≤ ∑ i, ∑ j, act (Matrix.diagonal fun _ : Fin 3 => (2 : ℝ)) i j :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => act_nonneg _ _
  have h3 : JJ (Matrix.diagonal fun _ : Fin 3 => (2 : ℝ)) = 1617 / 8 := by
    norm_num [JJ, quart, Fin.sum_univ_three, Matrix.diagonal]
  rw [h3] at h1; linarith

/-- The penalty in angles: `(1 - √2 tan β)₊` for `|β| ≤ 45°`. -/
theorem penalty_tan {β : ℝ} (h : |β| ≤ Real.pi / 4) : pen β = max 0 (1 - √2 * Real.tan |β|) := pen_eq h

/-- The product inequality of the text. -/
theorem product_inequality {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    max 0 (1 - r * s) ≤ max 0 (1 - r) + max 0 (1 - s) := by
  have h1 := le_max_left 0 (1 - r)
  have h2 := le_max_left 0 (1 - s)
  have h3 := le_max_right 0 (1 - r)
  have h4 := le_max_right 0 (1 - s)
  refine max_le (by linarith) ?_
  rcases le_total 1 r with h | h
  · nlinarith
  · rcases le_total 1 s with h' | h'
    · nlinarith
    · nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h')]

/-- **The checker refuses a false bound**: the stream of the row `m = 1`, `q = 0`, with the bound 148000 in place of 152100 (the
largest value found by a search is 148298). -/
theorem checker_refuses : p10.prog [([0], [(0, 0, 10)], 0x80800000808000808080500000000)] = true ∧
    ({p10 with cap := 384 * 148000 + 1386000 * 1} : Task).prog [([0], [(0, 0, 10)], 0x80800000808000808080500000000)] = false := by
  constructor <;> decide +kernel

/-- A run that covers only half of the positions does not count as complete. -/
theorem half_refused : full p10.cs [0] [([0], [(0, 0, 9)])] = false ∧ full p10.cs [0] [([0], [(0, 0, 10)])] = true := by
  constructor <;> decide +kernel

end TangentTurns
