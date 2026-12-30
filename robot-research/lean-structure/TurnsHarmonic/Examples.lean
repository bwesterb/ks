import TurnsHarmonic.Main

/-!
# Controls
-/

namespace TurnsHarmonic

/-- The bound (1) cannot be improved below 0.21: the identity matrix. -/
theorem joint_at_one : Turns.Orth (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧
    21 / 100 ≤ ∑ i, ∑ j, max 0 (1 / 3 - Turns.L (209 / 400) (1 : Matrix (Fin 3) (Fin 3) ℝ) i j)
      + JJ (1 : Matrix (Fin 3) (Fin 3) ℝ) / 25 := by
  refine ⟨by simp [Turns.Orth], ?_⟩
  have h : JJ (1 : Matrix (Fin 3) (Fin 3) ℝ) = 21 / 4 := by
    norm_num [JJ, quart, Fin.sum_univ_three, Matrix.one_apply]
  have h2 : (0 : ℝ) ≤ ∑ i, ∑ j, max 0 (1 / 3 - Turns.L (209 / 400) (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => le_max_left _ _
  rw [h]; linarith

/-- (1) is false for matrices that are not orthogonal: the zero matrix. -/
theorem joint_needs_orth : ¬∀ R : Matrix (Fin 3) (Fin 3) ℝ,
    ∑ i, ∑ j, max 0 (1 / 3 - Turns.L (209 / 400) R i j) + JJ R / 25 ≤ 1 / 4 := by
  intro h
  have := h 0
  norm_num [JJ, quart, Fin.sum_univ_three, Turns.L, Turns.tt, Turns.rowImb, Turns.colImb] at this

/-- The energy of one base with itself, the constant of (2). -/
theorem JJ_one : JJ (1 : Matrix (Fin 3) (Fin 3) ℝ) = 21 / 4 := by
  norm_num [JJ, quart, Fin.sum_univ_three, Matrix.one_apply]

/-- A right-angled frame. -/
theorem frame_std : Polygon.Frame (EuclideanSpace.single 0 1 : TriangleRules.E) (EuclideanSpace.single 1 1) (EuclideanSpace.single 2 1) := by
  constructor <;> simp [EuclideanSpace.inner_single_left]

/-- The entry 6300 of the table for the centres cannot be made smaller (no centre mate, no extra neighbour, `α = 0`). -/
theorem centre_empty_sharp (s : Fin 0 → Bool) (r : ℝ) {cap : ℝ} (h : CentreBound 0 s r cap) : 6300 ≤ cap := by
  obtain ⟨M, -, h⟩ := h _ _ _ frame_std 0 fun i => i.elim0
  have e : M = ∅ := Finset.eq_empty_of_forall_notMem fun p _ => by rcases p.1 with i | i <;> exact i.elim0
  have p : 0 ≤ PatternRule.dir.real (WeightedWinners.WLoss (EuclideanSpace.single 0 1 : TriangleRules.E) (EuclideanSpace.single 1 1)
    (EuclideanSpace.single 2 1) ![0, 0] (azi 0 fun i : Fin 0 => i.elim0) (rat 0 s r)) := MeasureTheory.measureReal_nonneg
  have j : js (F2 0) = 42 / 8 := by norm_num [js, F2]
  rw [e, j] at h
  simp at h
  linarith

/-- The checker does not accept everything: the stream that proves the bound 301068 (`p22_ok`) is refused for 190000. -/
theorem checker_refuses : ({ p22 with cap := 384 * 190000 } : Task).prog [([0], 0x8000800010808010008010008010001080108010008010808010008080108080805010001000100)] = false := by decide +kernel

end TurnsHarmonic
