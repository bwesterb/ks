import ForcedZeroBound.Main

/-! # Controls -/

open scoped InnerProductSpace
open TriangleRules (E)

namespace ForcedZeroBound.Examples

/-- The number `z` of 091 exists. -/
theorem root_exists : ∃ z : ℝ, 0 < z ∧ z ^ 6 = z ^ 2 + 4 := by
  have c : ContinuousOn (fun z : ℝ => z ^ 6 - z ^ 2) (Set.Icc 1 2) := by fun_prop
  obtain ⟨z, hz, e⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2) c (show (4 : ℝ) ∈ Set.Icc _ _ by constructor <;> norm_num)
  exact ⟨z, by linarith [hz.1], by simp only at e; linarith⟩

/-- **The obstruction is real**: the four pairs of 091 are at right angles and their planes contain the pole (the normal of each pair is at a right angle to it). -/
theorem planes {z : ℝ} (hz : z ^ 6 = z ^ 2 + 4) : (D z 0 1 = 0 ∧ det z 0 1 18 = 0) ∧ (D z 2 3 = 0 ∧ det z 2 3 18 = 0) ∧ (D z 4 5 = 0 ∧ det z 4 5 18 = 0) ∧ D z 6 7 = 0 ∧ det z 6 7 18 = 0 := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
    simp only [D, det, row_0, row_1, row_2, row_3, row_4, row_5, row_6, row_7, row_18]
  · ring
  · ring
  · ring
  · ring
  · linear_combination (0 : ℝ) * hz
  · linear_combination (1 - z ^ 4) * hz
  · linear_combination (0 : ℝ) * hz
  · linear_combination (-3 * z - z ^ 5) * hz

end ForcedZeroBound.Examples
