import ExcludedRows.Runs1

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

theorem q24_0_0_0 : runS ch1 (rw1 24) 11 0 0 0 = true := by decide +kernel
theorem q25_1_0_0 : runS ch1 (rw1 25) 10 1 0 0 = true := by decide +kernel
theorem q25_1_0_1 : runS ch1 (rw1 25) 10 1 0 1 = true := by decide +kernel
theorem q25_1_1_0 : runS ch1 (rw1 25) 10 1 1 0 = true := by decide +kernel
theorem q25_1_1_1 : runS ch1 (rw1 25) 10 1 1 1 = true := by decide +kernel
theorem q25_0_0_0 : runS ch1 (rw1 25) 11 0 0 0 = true := run_four q25_1_0_0 q25_1_0_1 q25_1_1_0 q25_1_1_1
theorem q26_2_0_0 : runS ch1 (rw1 26) 9 2 0 0 = true := by decide +kernel
theorem q26_2_0_1 : runS ch1 (rw1 26) 9 2 0 1 = true := by decide +kernel
theorem q26_2_1_0 : runS ch1 (rw1 26) 9 2 1 0 = true := by decide +kernel
theorem q26_3_2_2 : runS ch1 (rw1 26) 8 3 2 2 = true := by decide +kernel
theorem q26_3_2_3 : runS ch1 (rw1 26) 8 3 2 3 = true := by decide +kernel
theorem q26_3_3_2 : runS ch1 (rw1 26) 8 3 3 2 = true := by decide +kernel
theorem q26_3_3_3 : runS ch1 (rw1 26) 8 3 3 3 = true := by decide +kernel
theorem q26_2_1_1 : runS ch1 (rw1 26) 9 2 1 1 = true := run_four q26_3_2_2 q26_3_2_3 q26_3_3_2 q26_3_3_3
theorem q26_1_0_0 : runS ch1 (rw1 26) 10 1 0 0 = true := run_four q26_2_0_0 q26_2_0_1 q26_2_1_0 q26_2_1_1
theorem q26_1_0_1 : runS ch1 (rw1 26) 10 1 0 1 = true := by decide +kernel
theorem q26_2_2_0 : runS ch1 (rw1 26) 9 2 2 0 = true := by decide +kernel
theorem q26_2_2_1 : runS ch1 (rw1 26) 9 2 2 1 = true := by decide +kernel
theorem q26_2_3_0 : runS ch1 (rw1 26) 9 2 3 0 = true := by decide +kernel
theorem q26_2_3_1 : runS ch1 (rw1 26) 9 2 3 1 = true := by decide +kernel
theorem q26_1_1_0 : runS ch1 (rw1 26) 10 1 1 0 = true := run_four q26_2_2_0 q26_2_2_1 q26_2_3_0 q26_2_3_1
theorem q26_1_1_1 : runS ch1 (rw1 26) 10 1 1 1 = true := by decide +kernel
theorem q26_0_0_0 : runS ch1 (rw1 26) 11 0 0 0 = true := run_four q26_1_0_0 q26_1_0_1 q26_1_1_0 q26_1_1_1
theorem q27_0_0_0 : runS ch1 (rw1 27) 11 0 0 0 = true := by decide +kernel
theorem q28_0_0_0 : runS ch1 (rw1 28) 11 0 0 0 = true := by decide +kernel
theorem q29_0_0_0 : runS ch1 (rw1 29) 11 0 0 0 = true := by decide +kernel
theorem q30_0_0_0 : runS ch1 (rw1 30) 11 0 0 0 = true := by decide +kernel
theorem q31_1_0_0 : runS ch1 (rw1 31) 10 1 0 0 = true := by decide +kernel
theorem q31_1_0_1 : runS ch1 (rw1 31) 10 1 0 1 = true := by decide +kernel
theorem q31_1_1_0 : runS ch1 (rw1 31) 10 1 1 0 = true := by decide +kernel
theorem q31_1_1_1 : runS ch1 (rw1 31) 10 1 1 1 = true := by decide +kernel
theorem q31_0_0_0 : runS ch1 (rw1 31) 11 0 0 0 = true := run_four q31_1_0_0 q31_1_0_1 q31_1_1_0 q31_1_1_1
theorem q32_1_0_0 : runS ch1 (rw1 32) 10 1 0 0 = true := by decide +kernel
theorem q32_1_0_1 : runS ch1 (rw1 32) 10 1 0 1 = true := by decide +kernel
theorem q32_1_1_0 : runS ch1 (rw1 32) 10 1 1 0 = true := by decide +kernel
theorem q32_1_1_1 : runS ch1 (rw1 32) 10 1 1 1 = true := by decide +kernel
theorem q32_0_0_0 : runS ch1 (rw1 32) 11 0 0 0 = true := run_four q32_1_0_0 q32_1_0_1 q32_1_1_0 q32_1_1_1
theorem q33_2_0_0 : runS ch1 (rw1 33) 9 2 0 0 = true := by decide +kernel
theorem q33_2_0_1 : runS ch1 (rw1 33) 9 2 0 1 = true := by decide +kernel
theorem q33_2_1_0 : runS ch1 (rw1 33) 9 2 1 0 = true := by decide +kernel
theorem q33_3_2_2 : runS ch1 (rw1 33) 8 3 2 2 = true := by decide +kernel
theorem q33_3_2_3 : runS ch1 (rw1 33) 8 3 2 3 = true := by decide +kernel
theorem q33_4_6_4 : runS ch1 (rw1 33) 7 4 6 4 = true := by decide +kernel
theorem q33_4_6_5 : runS ch1 (rw1 33) 7 4 6 5 = true := by decide +kernel
theorem q33_4_7_4 : runS ch1 (rw1 33) 7 4 7 4 = true := by decide +kernel
theorem q33_5_14_10 : runS ch1 (rw1 33) 6 5 14 10 = true := by decide +kernel
theorem q33_5_14_11 : runS ch1 (rw1 33) 6 5 14 11 = true := by decide +kernel
theorem q33_5_15_10 : runS ch1 (rw1 33) 6 5 15 10 = true := by decide +kernel
theorem q33_5_15_11 : runS ch1 (rw1 33) 6 5 15 11 = true := by decide +kernel
theorem q33_4_7_5 : runS ch1 (rw1 33) 7 4 7 5 = true := run_four q33_5_14_10 q33_5_14_11 q33_5_15_10 q33_5_15_11
theorem q33_3_3_2 : runS ch1 (rw1 33) 8 3 3 2 = true := run_four q33_4_6_4 q33_4_6_5 q33_4_7_4 q33_4_7_5
theorem q33_4_6_6 : runS ch1 (rw1 33) 7 4 6 6 = true := by decide +kernel
theorem q33_4_6_7 : runS ch1 (rw1 33) 7 4 6 7 = true := by decide +kernel
theorem q33_5_14_12 : runS ch1 (rw1 33) 6 5 14 12 = true := by decide +kernel
theorem q33_5_14_13 : runS ch1 (rw1 33) 6 5 14 13 = true := by decide +kernel
theorem q33_5_15_12 : runS ch1 (rw1 33) 6 5 15 12 = true := by decide +kernel
theorem q33_5_15_13 : runS ch1 (rw1 33) 6 5 15 13 = true := by decide +kernel
theorem q33_4_7_6 : runS ch1 (rw1 33) 7 4 7 6 = true := run_four q33_5_14_12 q33_5_14_13 q33_5_15_12 q33_5_15_13
theorem q33_4_7_7 : runS ch1 (rw1 33) 7 4 7 7 = true := by decide +kernel
theorem q33_3_3_3 : runS ch1 (rw1 33) 8 3 3 3 = true := run_four q33_4_6_6 q33_4_6_7 q33_4_7_6 q33_4_7_7
theorem q33_2_1_1 : runS ch1 (rw1 33) 9 2 1 1 = true := run_four q33_3_2_2 q33_3_2_3 q33_3_3_2 q33_3_3_3
theorem q33_1_0_0 : runS ch1 (rw1 33) 10 1 0 0 = true := run_four q33_2_0_0 q33_2_0_1 q33_2_1_0 q33_2_1_1
theorem q33_1_0_1 : runS ch1 (rw1 33) 10 1 0 1 = true := by decide +kernel
theorem q33_2_2_0 : runS ch1 (rw1 33) 9 2 2 0 = true := by decide +kernel

end ExcludedRows
