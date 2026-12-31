import ExcludedRows.Runs6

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

theorem q54_1_0_0 : runS ch1 (rw1 54) 10 1 0 0 = true := by decide +kernel
theorem q54_1_0_1 : runS ch1 (rw1 54) 10 1 0 1 = true := by decide +kernel
theorem q54_1_1_0 : runS ch1 (rw1 54) 10 1 1 0 = true := by decide +kernel
theorem q54_1_1_1 : runS ch1 (rw1 54) 10 1 1 1 = true := by decide +kernel
theorem q54_0_0_0 : runS ch1 (rw1 54) 11 0 0 0 = true := run_four q54_1_0_0 q54_1_0_1 q54_1_1_0 q54_1_1_1
theorem q55_1_0_0 : runS ch1 (rw1 55) 10 1 0 0 = true := by decide +kernel
theorem q55_1_0_1 : runS ch1 (rw1 55) 10 1 0 1 = true := by decide +kernel
theorem q55_1_1_0 : runS ch1 (rw1 55) 10 1 1 0 = true := by decide +kernel
theorem q55_1_1_1 : runS ch1 (rw1 55) 10 1 1 1 = true := by decide +kernel
theorem q55_0_0_0 : runS ch1 (rw1 55) 11 0 0 0 = true := run_four q55_1_0_0 q55_1_0_1 q55_1_1_0 q55_1_1_1
theorem q56_1_0_0 : runS ch1 (rw1 56) 10 1 0 0 = true := by decide +kernel
theorem q56_1_0_1 : runS ch1 (rw1 56) 10 1 0 1 = true := by decide +kernel
theorem q56_1_1_0 : runS ch1 (rw1 56) 10 1 1 0 = true := by decide +kernel
theorem q56_1_1_1 : runS ch1 (rw1 56) 10 1 1 1 = true := by decide +kernel
theorem q56_0_0_0 : runS ch1 (rw1 56) 11 0 0 0 = true := run_four q56_1_0_0 q56_1_0_1 q56_1_1_0 q56_1_1_1
theorem q57_2_0_0 : runS ch1 (rw1 57) 9 2 0 0 = true := by decide +kernel
theorem q57_2_0_1 : runS ch1 (rw1 57) 9 2 0 1 = true := by decide +kernel
theorem q57_2_1_0 : runS ch1 (rw1 57) 9 2 1 0 = true := by decide +kernel
theorem q57_2_1_1 : runS ch1 (rw1 57) 9 2 1 1 = true := by decide +kernel
theorem q57_1_0_0 : runS ch1 (rw1 57) 10 1 0 0 = true := run_four q57_2_0_0 q57_2_0_1 q57_2_1_0 q57_2_1_1
theorem q57_1_0_1 : runS ch1 (rw1 57) 10 1 0 1 = true := by decide +kernel
theorem q57_1_1_0 : runS ch1 (rw1 57) 10 1 1 0 = true := by decide +kernel
theorem q57_1_1_1 : runS ch1 (rw1 57) 10 1 1 1 = true := by decide +kernel
theorem q57_0_0_0 : runS ch1 (rw1 57) 11 0 0 0 = true := run_four q57_1_0_0 q57_1_0_1 q57_1_1_0 q57_1_1_1
theorem q58_0_0_0 : runS ch1 (rw1 58) 11 0 0 0 = true := by decide +kernel
theorem q59_0_0_0 : runS ch1 (rw1 59) 11 0 0 0 = true := by decide +kernel
theorem q60_0_0_0 : runS ch1 (rw1 60) 11 0 0 0 = true := by decide +kernel
theorem q61_1_0_0 : runS ch1 (rw1 61) 10 1 0 0 = true := by decide +kernel
theorem q61_1_0_1 : runS ch1 (rw1 61) 10 1 0 1 = true := by decide +kernel
theorem q61_1_1_0 : runS ch1 (rw1 61) 10 1 1 0 = true := by decide +kernel
theorem q61_1_1_1 : runS ch1 (rw1 61) 10 1 1 1 = true := by decide +kernel
theorem q61_0_0_0 : runS ch1 (rw1 61) 11 0 0 0 = true := run_four q61_1_0_0 q61_1_0_1 q61_1_1_0 q61_1_1_1
theorem q62_1_0_0 : runS ch1 (rw1 62) 10 1 0 0 = true := by decide +kernel
theorem q62_1_0_1 : runS ch1 (rw1 62) 10 1 0 1 = true := by decide +kernel
theorem q62_1_1_0 : runS ch1 (rw1 62) 10 1 1 0 = true := by decide +kernel
theorem q62_1_1_1 : runS ch1 (rw1 62) 10 1 1 1 = true := by decide +kernel
theorem q62_0_0_0 : runS ch1 (rw1 62) 11 0 0 0 = true := run_four q62_1_0_0 q62_1_0_1 q62_1_1_0 q62_1_1_1
theorem q63_2_0_0 : runS ch1 (rw1 63) 9 2 0 0 = true := by decide +kernel
theorem q63_2_0_1 : runS ch1 (rw1 63) 9 2 0 1 = true := by decide +kernel
theorem q63_2_1_0 : runS ch1 (rw1 63) 9 2 1 0 = true := by decide +kernel
theorem q63_3_2_2 : runS ch1 (rw1 63) 8 3 2 2 = true := by decide +kernel
theorem q63_3_2_3 : runS ch1 (rw1 63) 8 3 2 3 = true := by decide +kernel
theorem q63_4_6_4 : runS ch1 (rw1 63) 7 4 6 4 = true := by decide +kernel
theorem q63_4_6_5 : runS ch1 (rw1 63) 7 4 6 5 = true := by decide +kernel
theorem q63_4_7_4 : runS ch1 (rw1 63) 7 4 7 4 = true := by decide +kernel
theorem q63_5_14_10 : runS ch1 (rw1 63) 6 5 14 10 = true := by decide +kernel
theorem q63_5_14_11 : runS ch1 (rw1 63) 6 5 14 11 = true := by decide +kernel
theorem q63_5_15_10 : runS ch1 (rw1 63) 6 5 15 10 = true := by decide +kernel
theorem q63_5_15_11 : runS ch1 (rw1 63) 6 5 15 11 = true := by decide +kernel
theorem q63_4_7_5 : runS ch1 (rw1 63) 7 4 7 5 = true := run_four q63_5_14_10 q63_5_14_11 q63_5_15_10 q63_5_15_11
theorem q63_3_3_2 : runS ch1 (rw1 63) 8 3 3 2 = true := run_four q63_4_6_4 q63_4_6_5 q63_4_7_4 q63_4_7_5
theorem q63_5_12_12 : runS ch1 (rw1 63) 6 5 12 12 = true := by decide +kernel
theorem q63_5_12_13 : runS ch1 (rw1 63) 6 5 12 13 = true := by decide +kernel
theorem q63_5_13_12 : runS ch1 (rw1 63) 6 5 13 12 = true := by decide +kernel
theorem q63_5_13_13 : runS ch1 (rw1 63) 6 5 13 13 = true := by decide +kernel
theorem q63_4_6_6 : runS ch1 (rw1 63) 7 4 6 6 = true := run_four q63_5_12_12 q63_5_12_13 q63_5_13_12 q63_5_13_13
theorem q63_4_6_7 : runS ch1 (rw1 63) 7 4 6 7 = true := by decide +kernel
theorem q63_5_14_12 : runS ch1 (rw1 63) 6 5 14 12 = true := by decide +kernel
theorem q63_5_14_13 : runS ch1 (rw1 63) 6 5 14 13 = true := by decide +kernel
theorem q63_5_15_12 : runS ch1 (rw1 63) 6 5 15 12 = true := by decide +kernel

end ExcludedRows
