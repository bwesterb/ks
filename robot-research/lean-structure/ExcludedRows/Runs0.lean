import ExcludedRows.Strict

/-!
# The checks on the square for line 1
-/

namespace ExcludedRows

open Classical TriangleRules SinksCandidates BlockedCandidates TwentyFiveExtra
open NoFourfold (Covered Shared through)
open FlatBudget
open ReflectedRepairs (surplus ex)
open ElevenThrough28 (deg dec gr lv6 lv7)

set_option maxRecDepth 100000

/-- A square from its four quarters. -/
lemma run_four {ch : List (ℕ × ℕ)} {r : Rw} {f d u v : ℕ} (h1 : runS ch r f (d + 1) (2 * u) (2 * v) = true) (h2 : runS ch r f (d + 1) (2 * u) (2 * v + 1) = true)
    (h3 : runS ch r f (d + 1) (2 * u + 1) (2 * v) = true) (h4 : runS ch r f (d + 1) (2 * u + 1) (2 * v + 1) = true) : runS ch r (f + 1) d u v = true := by
  rw [runS_eq] at *; rw [run, h1, h2, h3, h4]; simp

theorem q0_0_0_0 : runS ch1 (rw1 0) 11 0 0 0 = true := by decide +kernel
theorem q1_0_0_0 : runS ch1 (rw1 1) 11 0 0 0 = true := by decide +kernel
theorem q2_0_0_0 : runS ch1 (rw1 2) 11 0 0 0 = true := by decide +kernel
theorem q3_0_0_0 : runS ch1 (rw1 3) 11 0 0 0 = true := by decide +kernel
theorem q4_0_0_0 : runS ch1 (rw1 4) 11 0 0 0 = true := by decide +kernel
theorem q5_0_0_0 : runS ch1 (rw1 5) 11 0 0 0 = true := by decide +kernel
theorem q6_2_0_0 : runS ch1 (rw1 6) 9 2 0 0 = true := by decide +kernel
theorem q6_2_0_1 : runS ch1 (rw1 6) 9 2 0 1 = true := by decide +kernel
theorem q6_2_1_0 : runS ch1 (rw1 6) 9 2 1 0 = true := by decide +kernel
theorem q6_3_2_2 : runS ch1 (rw1 6) 8 3 2 2 = true := by decide +kernel
theorem q6_3_2_3 : runS ch1 (rw1 6) 8 3 2 3 = true := by decide +kernel
theorem q6_3_3_2 : runS ch1 (rw1 6) 8 3 3 2 = true := by decide +kernel
theorem q6_4_6_6 : runS ch1 (rw1 6) 7 4 6 6 = true := by decide +kernel
theorem q6_4_6_7 : runS ch1 (rw1 6) 7 4 6 7 = true := by decide +kernel
theorem q6_4_7_6 : runS ch1 (rw1 6) 7 4 7 6 = true := by decide +kernel
theorem q6_4_7_7 : runS ch1 (rw1 6) 7 4 7 7 = true := by decide +kernel
theorem q6_3_3_3 : runS ch1 (rw1 6) 8 3 3 3 = true := run_four q6_4_6_6 q6_4_6_7 q6_4_7_6 q6_4_7_7
theorem q6_2_1_1 : runS ch1 (rw1 6) 9 2 1 1 = true := run_four q6_3_2_2 q6_3_2_3 q6_3_3_2 q6_3_3_3
theorem q6_1_0_0 : runS ch1 (rw1 6) 10 1 0 0 = true := run_four q6_2_0_0 q6_2_0_1 q6_2_1_0 q6_2_1_1
theorem q6_1_0_1 : runS ch1 (rw1 6) 10 1 0 1 = true := by decide +kernel
theorem q6_1_1_0 : runS ch1 (rw1 6) 10 1 1 0 = true := by decide +kernel
theorem q6_1_1_1 : runS ch1 (rw1 6) 10 1 1 1 = true := by decide +kernel
theorem q6_0_0_0 : runS ch1 (rw1 6) 11 0 0 0 = true := run_four q6_1_0_0 q6_1_0_1 q6_1_1_0 q6_1_1_1
theorem q7_0_0_0 : runS ch1 (rw1 7) 11 0 0 0 = true := by decide +kernel
theorem q8_0_0_0 : runS ch1 (rw1 8) 11 0 0 0 = true := by decide +kernel
theorem q9_2_0_0 : runS ch1 (rw1 9) 9 2 0 0 = true := by decide +kernel
theorem q9_2_0_1 : runS ch1 (rw1 9) 9 2 0 1 = true := by decide +kernel
theorem q9_2_1_0 : runS ch1 (rw1 9) 9 2 1 0 = true := by decide +kernel
theorem q9_2_1_1 : runS ch1 (rw1 9) 9 2 1 1 = true := by decide +kernel
theorem q9_1_0_0 : runS ch1 (rw1 9) 10 1 0 0 = true := run_four q9_2_0_0 q9_2_0_1 q9_2_1_0 q9_2_1_1
theorem q9_1_0_1 : runS ch1 (rw1 9) 10 1 0 1 = true := by decide +kernel
theorem q9_1_1_0 : runS ch1 (rw1 9) 10 1 1 0 = true := by decide +kernel
theorem q9_1_1_1 : runS ch1 (rw1 9) 10 1 1 1 = true := by decide +kernel
theorem q9_0_0_0 : runS ch1 (rw1 9) 11 0 0 0 = true := run_four q9_1_0_0 q9_1_0_1 q9_1_1_0 q9_1_1_1
theorem q10_1_0_0 : runS ch1 (rw1 10) 10 1 0 0 = true := by decide +kernel
theorem q10_1_0_1 : runS ch1 (rw1 10) 10 1 0 1 = true := by decide +kernel
theorem q10_1_1_0 : runS ch1 (rw1 10) 10 1 1 0 = true := by decide +kernel
theorem q10_1_1_1 : runS ch1 (rw1 10) 10 1 1 1 = true := by decide +kernel
theorem q10_0_0_0 : runS ch1 (rw1 10) 11 0 0 0 = true := run_four q10_1_0_0 q10_1_0_1 q10_1_1_0 q10_1_1_1

end ExcludedRows
