import OrdinaryStars.General
import ThreeStars.Examples

/-!
# Controls

No family with at most thirty rays is known, so `Twelve x` and `Stars x h` have no known instance.  Shown here: the bounds on the
numbers of rays and bases are needed; the margins of section 6 and the rows where they are attained; without the forced rays of
section 3 the inequality gives no contradiction.
-/

open Classical TriangleRules

namespace OrdinaryStars.Examples

open EndPrices

/-- **The bounds on the numbers of rays and bases are needed**: the 33 rays of Peres are uncolourable and ray-critical, and three of
them are in three or more bases. -/
theorem peres : IsKS SixResidual.Peres.ray ∧ EssentialBases.RayCritical SixResidual.Peres.ray (SixResidual.allBases SixResidual.Peres.ray) ∧
    3 ≤ (Finset.univ.filter fun v => 3 ≤ numBases (orthGraph SixResidual.Peres.ray) v).card := ThreeStars.Examples.peres

/-- The right side of the final inequality (`Stars.bound`) with the costs 530000, 715000 of 056q; `d = A + F`. -/
noncomputable def right (s p b T d E : ℕ) : ℝ :=
  3 * 530000 + 185000 * ((T : ℝ) - p) + 44725 * s + 76225 * p + capH s b p
    + (25 * 289060 + 44920 * (2 * E - (6 + T - s - p) - b - 50) + 7875 * ((6 + T - s - p : ℝ) - p) - 92040 * d)
    + 15850 * (56 - 2 * s - E - 2 * (6 + T - s - p) - b - 2 * p) + 94500

/-- **The margins** in the three cases: 130700 as in the text; 78410 (text 77135, coarser rounding); 198995 (text 10570, which counts
185000 for the high extra neighbour of `h`, not needed). -/
theorem margins : right 0 0 3 0 0 32 = 10 ^ 7 - 130700 ∧ right 1 0 2 1 3 33 = 10 ^ 7 - 78410 ∧
    right 1 1 1 1 2 32 = 10 ^ 7 - 198995 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [right, capH, MarkedComparisons.capC]

/-- **The forced rays are needed**: without the ray forced at `s = 1`, `b = 2`, or the three at `s = 0`, `b = 4`, no contradiction. -/
theorem forced_needed : (10 : ℝ) ^ 7 < right 1 0 2 1 2 33 ∧ (10 : ℝ) ^ 7 < right 0 0 4 0 0 32 := by
  constructor <;> norm_num [right, capH, MarkedComparisons.capC]

/-- **(1) is needed**: with two extra pairs more than (1) allows there is no contradiction in the second row of `margins`. -/
theorem extra_needed : (10 : ℝ) ^ 7 < right 1 0 2 1 3 35 := by norm_num [right, capH, MarkedComparisons.capC]

/-- **The centre costs are real conditions** (from 056q). -/
theorem cost_real : ¬ThreeStars.CentreBound 2 50000 := ThreeStars.Examples.cost_real

end OrdinaryStars.Examples
