import ExcludedRows.Runs7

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

theorem q63_5_15_13 : runS ch1 (rw1 63) 6 5 15 13 = true := by decide +kernel
theorem q63_4_7_6 : runS ch1 (rw1 63) 7 4 7 6 = true := run_four q63_5_14_12 q63_5_14_13 q63_5_15_12 q63_5_15_13
theorem q63_5_14_14 : runS ch1 (rw1 63) 6 5 14 14 = true := by decide +kernel
theorem q63_5_14_15 : runS ch1 (rw1 63) 6 5 14 15 = true := by decide +kernel
theorem q63_5_15_14 : runS ch1 (rw1 63) 6 5 15 14 = true := by decide +kernel
theorem q63_5_15_15 : runS ch1 (rw1 63) 6 5 15 15 = true := by decide +kernel
theorem q63_4_7_7 : runS ch1 (rw1 63) 7 4 7 7 = true := run_four q63_5_14_14 q63_5_14_15 q63_5_15_14 q63_5_15_15
theorem q63_3_3_3 : runS ch1 (rw1 63) 8 3 3 3 = true := run_four q63_4_6_6 q63_4_6_7 q63_4_7_6 q63_4_7_7
theorem q63_2_1_1 : runS ch1 (rw1 63) 9 2 1 1 = true := run_four q63_3_2_2 q63_3_2_3 q63_3_3_2 q63_3_3_3
theorem q63_1_0_0 : runS ch1 (rw1 63) 10 1 0 0 = true := run_four q63_2_0_0 q63_2_0_1 q63_2_1_0 q63_2_1_1
theorem q63_1_0_1 : runS ch1 (rw1 63) 10 1 0 1 = true := by decide +kernel
theorem q63_2_2_0 : runS ch1 (rw1 63) 9 2 2 0 = true := by decide +kernel
theorem q63_3_4_2 : runS ch1 (rw1 63) 8 3 4 2 = true := by decide +kernel
theorem q63_4_8_6 : runS ch1 (rw1 63) 7 4 8 6 = true := by decide +kernel
theorem q63_4_8_7 : runS ch1 (rw1 63) 7 4 8 7 = true := by decide +kernel
theorem q63_4_9_6 : runS ch1 (rw1 63) 7 4 9 6 = true := by decide +kernel
theorem q63_4_9_7 : runS ch1 (rw1 63) 7 4 9 7 = true := by decide +kernel
theorem q63_3_4_3 : runS ch1 (rw1 63) 8 3 4 3 = true := run_four q63_4_8_6 q63_4_8_7 q63_4_9_6 q63_4_9_7
theorem q63_3_5_2 : runS ch1 (rw1 63) 8 3 5 2 = true := by decide +kernel
theorem q63_3_5_3 : runS ch1 (rw1 63) 8 3 5 3 = true := by decide +kernel
theorem q63_2_2_1 : runS ch1 (rw1 63) 9 2 2 1 = true := run_four q63_3_4_2 q63_3_4_3 q63_3_5_2 q63_3_5_3
theorem q63_2_3_0 : runS ch1 (rw1 63) 9 2 3 0 = true := by decide +kernel
theorem q63_2_3_1 : runS ch1 (rw1 63) 9 2 3 1 = true := by decide +kernel
theorem q63_1_1_0 : runS ch1 (rw1 63) 10 1 1 0 = true := run_four q63_2_2_0 q63_2_2_1 q63_2_3_0 q63_2_3_1
theorem q63_1_1_1 : runS ch1 (rw1 63) 10 1 1 1 = true := by decide +kernel
theorem q63_0_0_0 : runS ch1 (rw1 63) 11 0 0 0 = true := run_four q63_1_0_0 q63_1_0_1 q63_1_1_0 q63_1_1_1

end ExcludedRows
