import NegativeSixth.Main
import Exchange.Examples

/-! # Controls -/

open MeasureTheory TriangleRules Classical
open scoped InnerProductSpace

namespace NegativeSixth.Examples

open ExceptionalTurn (JK Mat)
open PatternRule (dir)
open Polygon (Frame)

/-- **(4) at the identity matrix**: both sides are 0. -/
theorem identity_one : 11 / 4 - JK kap (1 : Mat) = 0 ∧ 385 / 4 * ∑ i, (1 : Mat) i 0 ^ 2 * (1 : Mat) i 1 ^ 2 * (1 : Mat) i 2 ^ 2 = 0 := by
  have h : 385 / 4 * ∑ i, (1 : Mat) i 0 ^ 2 * (1 : Mat) i 1 ^ 2 * (1 : Mat) i 2 ^ 2 = 0 := by
    simp [Fin.sum_univ_three, Matrix.one_apply]
  exact ⟨by rw [productIdentity 1 (by intro i; fin_cases i <;> simp [Matrix.one_apply]), h], h⟩

/-- (4) at a matrix with all entries `±1/3, ±2/3`: `D - J = 1540/243`, so `J` is negative there. -/
theorem identity_thirds : 11 / 4 - JK kap (!![1/3, 2/3, 2/3; 2/3, 1/3, -2/3; 2/3, -2/3, 1/3] : Mat) = 1540 / 243 := by
  rw [productIdentity _ (by intro i; fin_cases i <;> norm_num [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one])]
  norm_num [Fin.sum_univ_three]

/-- **Unit rows are needed** in (4): the zero matrix. -/
theorem rows_needed : 11 / 4 - JK kap (0 : Mat) ≠ 385 / 4 * ∑ i, (0 : Mat) i 0 ^ 2 * (0 : Mat) i 1 ^ 2 * (0 : Mat) i 2 ^ 2 := by
  norm_num [JK, kap_eq, Fin.sum_univ_three]

theorem VV_le (S : Set E) : ‖VV S‖ ≤ 1 := by
  refine (norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) fun p _ => YY_norm_le p).trans ?_
  rw [one_mul]; exact measureReal_le_one

/-- **The shape of the hypothesis (2) can be met**: crude numbers. -/
theorem quarter_crude : QuarterEstimate 3 0 := by
  intro a b c Y _ _
  have h1 : dir.real (QW a b c Y) ≤ 1 := measureReal_le_one
  have h2 := norm_sub_le (VV (QW a b c Y)) (VV (QW a b c {bis b c}))
  have h3 := VV_le (QW a b c Y)
  have h4 := VV_le (QW a b c {bis b c})
  linarith

open Exchange.Examples (ck ck_isKS) in
/-- **An uncolourable list exists**, so the moment bound is not empty; and (5) holds for this list. -/
theorem ck_moment : ∃ T : Finset (Finset (Fin 31)), BowTies.IsRays ck ∧ Turns.Bases ck T ∧ GraphUncolourable (orthGraph ck) T ∧
    cc * √(EE ck T) ≤ 6 * T.card * 3 + 0 * (LL ck T - 6 * T.card) - 1 ∧
    (∑ q ∈ T.offDiag, (11 / 4 - ExceptionalTurn.JB kap ck q.1 q.2)) / 2 ≤ 11 / 4 * (T.card : ℝ) ^ 2 / 2 + 5 * EE ck T / 4 := by
  have hT : Turns.Bases ck ((orthGraph ck).cliqueFinset 3) := fun B hB => SimpleGraph.mem_cliqueFinset_iff.1 hB
  have hG := Exchange.noColouring_iff_graphUncolourable.1 (Exchange.ks_noColouring ck_isKS)
  exact ⟨_, ck_isKS.isRays, hT, hG, momentBound le_rfl quarter_crude ck _ ck_isKS.isRays hT hG, inequalityFive ck _ ck_isKS.ne_zero hT⟩

/-- **The local bound (7) without marks** is a theorem: the score is 0. -/
theorem local_zero (a b c : E) (y u v : Fin 0 → E) : scoreL a b c y u v ∅ ≤ 27085 + 6535 * (((0 : ℕ) : ℝ) - 2) := by
  have : Wloc a b c y u v = ∅ := by
    ext p; simp only [Wloc, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨-, -, i, -⟩; exact i.elim0
  rw [scoreL, this]; norm_num

/-- **`Local` can be met with two marks** in the two quarters. -/
theorem local_two : Local (m := 2) !₂[(0:ℝ), 0, 1] !₂[(1:ℝ), 0, 0] !₂[(0:ℝ), 1, 0] ![!₂[(3/5:ℝ), 4/5, 0], !₂[(12/13:ℝ), -5/13, 0]]
    ![!₂[(-16/25:ℝ), 12/25, 3/5], !₂[(3/13:ℝ), 36/65, 4/5]] ![!₂[(12/25:ℝ), -9/25, 4/5], !₂[(-4/13:ℝ), -48/65, 3/5]] where
  base := by constructor <;> norm_num [EuclideanSpace.norm_eq, PiLp.inner_apply, Fin.sum_univ_three]
  opp i := by fin_cases i <;> constructor <;> norm_num [EuclideanSpace.norm_eq, PiLp.inner_apply, Fin.sum_univ_three]
  orth i := by fin_cases i <;> norm_num [PiLp.inner_apply, Fin.sum_univ_three]
  off i := by fin_cases i <;> norm_num [PiLp.inner_apply, Fin.sum_univ_three]
  ne i j h := by
    have k : ∀ p q : E, p 0 ^ 2 ≠ q 0 ^ 2 → p ≠ q ∧ p ≠ -q := fun p q h => ⟨fun e => h (by rw [e]), fun e => h (by rw [e]; simp)⟩
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | (apply k; norm_num)
  full i j h := by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | norm_num [PiLp.inner_apply, Fin.sum_univ_three]

end NegativeSixth.Examples
