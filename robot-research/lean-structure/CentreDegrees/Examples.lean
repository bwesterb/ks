import CentreDegrees.Main

/-!
# Controls

`Sys G x` has no known example (math-model 026g says that there is none, by a computation), so the theorems cannot be
tested on a system.  These controls are about the numbers.
-/

namespace CentreDegrees

open WeightedWinners (phi)

/-- `hyp e D a10 a11 a20 a21 a22 a30 a31 a40`: the first inequality with the side conditions.  It does not exclude 3333
at 34 without CC and without deficient ray; the table keeps that row. -/
example : hyp 34 0 0 0 0 0 0 4 0 0 = true ∧ con 34 0 0 0 0 4 0 = true := by decide +kernel

/-- It excludes the same row at 32, and 2222 at 34. -/
example : hyp 32 0 0 0 0 0 0 4 0 0 = false ∧ hyp 34 0 0 0 4 0 0 0 0 0 = false := by decide +kernel

/-- **The second step is needed**: the first inequality alone allows 3334 at 34 and 2334 with one CC at 35. -/
example : hyp 34 1 0 0 0 0 0 3 0 1 = true ∧ hyp 35 1 0 0 0 1 0 1 1 1 = true := by decide +kernel

/-- Without the deficient wing of a centre of degree four the inequality would allow 3344 at 34. -/
example : 2 * 10 ^ 7 + 52480 * 14 + 25 * (4 * 26240) ≤
    25 * (2 * 311049) + 104960 * 34 + 68151 * 6 + 2 * (437737 * 2 + 622096 * 2) := by norm_num

/-- The bound `k + k' ≤ 7` is needed for the budget: two ends with `k = 4` have a positive price. -/
example : 0 < PP 4 + PP 4 := by decide

/-- `1/3` in `gain_out` cannot be improved from the three squared cosines alone. -/
example : phi (1 / 3) + phi (1 / 3) + phi (1 / 3) = 1 / 3 := by unfold phi; norm_num

/-- `0.058` in `phi_in` cannot be raised to `0.08` (the text has `0.075`). -/
example : ∃ a b c d r : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a ≤ 1 ∧ b ≤ 1 ∧ a + b + r = 1 ∧ (1 - a) * (1 - c) = r ∧
    (1 - b) * (1 - d) = r ∧ phi c + phi d + phi r < 8 / 100 := by
  refine ⟨303 / 1000, 303 / 1000, 303 / 697, 303 / 697, 394 / 1000, ?_⟩
  unfold phi; norm_num

end CentreDegrees
