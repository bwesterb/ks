import ExcludedRows.Runs0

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

theorem q11_0_0_0 : runS ch1 (rw1 11) 11 0 0 0 = true := by decide +kernel
theorem q12_1_0_0 : runS ch1 (rw1 12) 10 1 0 0 = true := by decide +kernel
theorem q12_1_0_1 : runS ch1 (rw1 12) 10 1 0 1 = true := by decide +kernel
theorem q12_1_1_0 : runS ch1 (rw1 12) 10 1 1 0 = true := by decide +kernel
theorem q12_1_1_1 : runS ch1 (rw1 12) 10 1 1 1 = true := by decide +kernel
theorem q12_0_0_0 : runS ch1 (rw1 12) 11 0 0 0 = true := run_four q12_1_0_0 q12_1_0_1 q12_1_1_0 q12_1_1_1
theorem q13_1_0_0 : runS ch1 (rw1 13) 10 1 0 0 = true := by decide +kernel
theorem q13_1_0_1 : runS ch1 (rw1 13) 10 1 0 1 = true := by decide +kernel
theorem q13_1_1_0 : runS ch1 (rw1 13) 10 1 1 0 = true := by decide +kernel
theorem q13_1_1_1 : runS ch1 (rw1 13) 10 1 1 1 = true := by decide +kernel
theorem q13_0_0_0 : runS ch1 (rw1 13) 11 0 0 0 = true := run_four q13_1_0_0 q13_1_0_1 q13_1_1_0 q13_1_1_1
theorem q14_0_0_0 : runS ch1 (rw1 14) 11 0 0 0 = true := by decide +kernel
theorem q15_0_0_0 : runS ch1 (rw1 15) 11 0 0 0 = true := by decide +kernel
theorem q16_0_0_0 : runS ch1 (rw1 16) 11 0 0 0 = true := by decide +kernel
theorem q17_1_0_0 : runS ch1 (rw1 17) 10 1 0 0 = true := by decide +kernel
theorem q17_1_0_1 : runS ch1 (rw1 17) 10 1 0 1 = true := by decide +kernel
theorem q17_1_1_0 : runS ch1 (rw1 17) 10 1 1 0 = true := by decide +kernel
theorem q17_1_1_1 : runS ch1 (rw1 17) 10 1 1 1 = true := by decide +kernel
theorem q17_0_0_0 : runS ch1 (rw1 17) 11 0 0 0 = true := run_four q17_1_0_0 q17_1_0_1 q17_1_1_0 q17_1_1_1
theorem q18_1_0_0 : runS ch1 (rw1 18) 10 1 0 0 = true := by decide +kernel
theorem q18_1_0_1 : runS ch1 (rw1 18) 10 1 0 1 = true := by decide +kernel
theorem q18_1_1_0 : runS ch1 (rw1 18) 10 1 1 0 = true := by decide +kernel
theorem q18_1_1_1 : runS ch1 (rw1 18) 10 1 1 1 = true := by decide +kernel
theorem q18_0_0_0 : runS ch1 (rw1 18) 11 0 0 0 = true := run_four q18_1_0_0 q18_1_0_1 q18_1_1_0 q18_1_1_1
theorem q19_0_0_0 : runS ch1 (rw1 19) 11 0 0 0 = true := by decide +kernel
theorem q20_0_0_0 : runS ch1 (rw1 20) 11 0 0 0 = true := by decide +kernel
theorem q21_0_0_0 : runS ch1 (rw1 21) 11 0 0 0 = true := by decide +kernel
theorem q22_0_0_0 : runS ch1 (rw1 22) 11 0 0 0 = true := by decide +kernel
theorem q23_0_0_0 : runS ch1 (rw1 23) 11 0 0 0 = true := by decide +kernel

end ExcludedRows
