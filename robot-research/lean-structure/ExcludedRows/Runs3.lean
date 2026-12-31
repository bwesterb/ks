import ExcludedRows.Runs2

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

theorem q33_4_8_4 : runS ch1 (rw1 33) 7 4 8 4 = true := by decide +kernel
theorem q33_5_16_10 : runS ch1 (rw1 33) 6 5 16 10 = true := by decide +kernel
theorem q33_5_16_11 : runS ch1 (rw1 33) 6 5 16 11 = true := by decide +kernel
theorem q33_5_17_10 : runS ch1 (rw1 33) 6 5 17 10 = true := by decide +kernel
theorem q33_5_17_11 : runS ch1 (rw1 33) 6 5 17 11 = true := by decide +kernel
theorem q33_4_8_5 : runS ch1 (rw1 33) 7 4 8 5 = true := run_four q33_5_16_10 q33_5_16_11 q33_5_17_10 q33_5_17_11
theorem q33_4_9_4 : runS ch1 (rw1 33) 7 4 9 4 = true := by decide +kernel
theorem q33_4_9_5 : runS ch1 (rw1 33) 7 4 9 5 = true := by decide +kernel
theorem q33_3_4_2 : runS ch1 (rw1 33) 8 3 4 2 = true := run_four q33_4_8_4 q33_4_8_5 q33_4_9_4 q33_4_9_5
theorem q33_5_16_12 : runS ch1 (rw1 33) 6 5 16 12 = true := by decide +kernel
theorem q33_5_16_13 : runS ch1 (rw1 33) 6 5 16 13 = true := by decide +kernel
theorem q33_5_17_12 : runS ch1 (rw1 33) 6 5 17 12 = true := by decide +kernel
theorem q33_5_17_13 : runS ch1 (rw1 33) 6 5 17 13 = true := by decide +kernel
theorem q33_4_8_6 : runS ch1 (rw1 33) 7 4 8 6 = true := run_four q33_5_16_12 q33_5_16_13 q33_5_17_12 q33_5_17_13
theorem q33_4_8_7 : runS ch1 (rw1 33) 7 4 8 7 = true := by decide +kernel
theorem q33_4_9_6 : runS ch1 (rw1 33) 7 4 9 6 = true := by decide +kernel
theorem q33_4_9_7 : runS ch1 (rw1 33) 7 4 9 7 = true := by decide +kernel
theorem q33_3_4_3 : runS ch1 (rw1 33) 8 3 4 3 = true := run_four q33_4_8_6 q33_4_8_7 q33_4_9_6 q33_4_9_7
theorem q33_3_5_2 : runS ch1 (rw1 33) 8 3 5 2 = true := by decide +kernel
theorem q33_3_5_3 : runS ch1 (rw1 33) 8 3 5 3 = true := by decide +kernel
theorem q33_2_2_1 : runS ch1 (rw1 33) 9 2 2 1 = true := run_four q33_3_4_2 q33_3_4_3 q33_3_5_2 q33_3_5_3
theorem q33_2_3_0 : runS ch1 (rw1 33) 9 2 3 0 = true := by decide +kernel
theorem q33_2_3_1 : runS ch1 (rw1 33) 9 2 3 1 = true := by decide +kernel
theorem q33_1_1_0 : runS ch1 (rw1 33) 10 1 1 0 = true := run_four q33_2_2_0 q33_2_2_1 q33_2_3_0 q33_2_3_1
theorem q33_1_1_1 : runS ch1 (rw1 33) 10 1 1 1 = true := by decide +kernel
theorem q33_0_0_0 : runS ch1 (rw1 33) 11 0 0 0 = true := run_four q33_1_0_0 q33_1_0_1 q33_1_1_0 q33_1_1_1
theorem q34_2_0_0 : runS ch1 (rw1 34) 9 2 0 0 = true := by decide +kernel
theorem q34_2_0_1 : runS ch1 (rw1 34) 9 2 0 1 = true := by decide +kernel
theorem q34_2_1_0 : runS ch1 (rw1 34) 9 2 1 0 = true := by decide +kernel
theorem q34_3_2_2 : runS ch1 (rw1 34) 8 3 2 2 = true := by decide +kernel
theorem q34_3_2_3 : runS ch1 (rw1 34) 8 3 2 3 = true := by decide +kernel
theorem q34_4_6_4 : runS ch1 (rw1 34) 7 4 6 4 = true := by decide +kernel
theorem q34_4_6_5 : runS ch1 (rw1 34) 7 4 6 5 = true := by decide +kernel
theorem q34_4_7_4 : runS ch1 (rw1 34) 7 4 7 4 = true := by decide +kernel
theorem q34_4_7_5 : runS ch1 (rw1 34) 7 4 7 5 = true := by decide +kernel
theorem q34_3_3_2 : runS ch1 (rw1 34) 8 3 3 2 = true := run_four q34_4_6_4 q34_4_6_5 q34_4_7_4 q34_4_7_5
theorem q34_4_6_6 : runS ch1 (rw1 34) 7 4 6 6 = true := by decide +kernel
theorem q34_4_6_7 : runS ch1 (rw1 34) 7 4 6 7 = true := by decide +kernel
theorem q34_5_14_12 : runS ch1 (rw1 34) 6 5 14 12 = true := by decide +kernel
theorem q34_5_14_13 : runS ch1 (rw1 34) 6 5 14 13 = true := by decide +kernel
theorem q34_5_15_12 : runS ch1 (rw1 34) 6 5 15 12 = true := by decide +kernel
theorem q34_5_15_13 : runS ch1 (rw1 34) 6 5 15 13 = true := by decide +kernel
theorem q34_4_7_6 : runS ch1 (rw1 34) 7 4 7 6 = true := run_four q34_5_14_12 q34_5_14_13 q34_5_15_12 q34_5_15_13
theorem q34_5_14_14 : runS ch1 (rw1 34) 6 5 14 14 = true := by decide +kernel
theorem q34_5_14_15 : runS ch1 (rw1 34) 6 5 14 15 = true := by decide +kernel
theorem q34_5_15_14 : runS ch1 (rw1 34) 6 5 15 14 = true := by decide +kernel
theorem q34_5_15_15 : runS ch1 (rw1 34) 6 5 15 15 = true := by decide +kernel
theorem q34_4_7_7 : runS ch1 (rw1 34) 7 4 7 7 = true := run_four q34_5_14_14 q34_5_14_15 q34_5_15_14 q34_5_15_15
theorem q34_3_3_3 : runS ch1 (rw1 34) 8 3 3 3 = true := run_four q34_4_6_6 q34_4_6_7 q34_4_7_6 q34_4_7_7
theorem q34_2_1_1 : runS ch1 (rw1 34) 9 2 1 1 = true := run_four q34_3_2_2 q34_3_2_3 q34_3_3_2 q34_3_3_3
theorem q34_1_0_0 : runS ch1 (rw1 34) 10 1 0 0 = true := run_four q34_2_0_0 q34_2_0_1 q34_2_1_0 q34_2_1_1
theorem q34_2_0_2 : runS ch1 (rw1 34) 9 2 0 2 = true := by decide +kernel
theorem q34_2_0_3 : runS ch1 (rw1 34) 9 2 0 3 = true := by decide +kernel
theorem q34_2_1_2 : runS ch1 (rw1 34) 9 2 1 2 = true := by decide +kernel
theorem q34_2_1_3 : runS ch1 (rw1 34) 9 2 1 3 = true := by decide +kernel
theorem q34_1_0_1 : runS ch1 (rw1 34) 10 1 0 1 = true := run_four q34_2_0_2 q34_2_0_3 q34_2_1_2 q34_2_1_3
theorem q34_2_2_0 : runS ch1 (rw1 34) 9 2 2 0 = true := by decide +kernel
theorem q34_3_4_2 : runS ch1 (rw1 34) 8 3 4 2 = true := by decide +kernel
theorem q34_4_8_6 : runS ch1 (rw1 34) 7 4 8 6 = true := by decide +kernel
theorem q34_5_16_14 : runS ch1 (rw1 34) 6 5 16 14 = true := by decide +kernel
theorem q34_5_16_15 : runS ch1 (rw1 34) 6 5 16 15 = true := by decide +kernel
theorem q34_5_17_14 : runS ch1 (rw1 34) 6 5 17 14 = true := by decide +kernel
theorem q34_5_17_15 : runS ch1 (rw1 34) 6 5 17 15 = true := by decide +kernel
theorem q34_4_8_7 : runS ch1 (rw1 34) 7 4 8 7 = true := run_four q34_5_16_14 q34_5_16_15 q34_5_17_14 q34_5_17_15
theorem q34_4_9_6 : runS ch1 (rw1 34) 7 4 9 6 = true := by decide +kernel
theorem q34_4_9_7 : runS ch1 (rw1 34) 7 4 9 7 = true := by decide +kernel
theorem q34_3_4_3 : runS ch1 (rw1 34) 8 3 4 3 = true := run_four q34_4_8_6 q34_4_8_7 q34_4_9_6 q34_4_9_7
theorem q34_3_5_2 : runS ch1 (rw1 34) 8 3 5 2 = true := by decide +kernel
theorem q34_3_5_3 : runS ch1 (rw1 34) 8 3 5 3 = true := by decide +kernel
theorem q34_2_2_1 : runS ch1 (rw1 34) 9 2 2 1 = true := run_four q34_3_4_2 q34_3_4_3 q34_3_5_2 q34_3_5_3
theorem q34_2_3_0 : runS ch1 (rw1 34) 9 2 3 0 = true := by decide +kernel
theorem q34_2_3_1 : runS ch1 (rw1 34) 9 2 3 1 = true := by decide +kernel
theorem q34_1_1_0 : runS ch1 (rw1 34) 10 1 1 0 = true := run_four q34_2_2_0 q34_2_2_1 q34_2_3_0 q34_2_3_1
theorem q34_4_8_8 : runS ch1 (rw1 34) 7 4 8 8 = true := by decide +kernel
theorem q34_4_8_9 : runS ch1 (rw1 34) 7 4 8 9 = true := by decide +kernel
theorem q34_4_9_8 : runS ch1 (rw1 34) 7 4 9 8 = true := by decide +kernel
theorem q34_4_9_9 : runS ch1 (rw1 34) 7 4 9 9 = true := by decide +kernel
theorem q34_3_4_4 : runS ch1 (rw1 34) 8 3 4 4 = true := run_four q34_4_8_8 q34_4_8_9 q34_4_9_8 q34_4_9_9
theorem q34_3_4_5 : runS ch1 (rw1 34) 8 3 4 5 = true := by decide +kernel
theorem q34_3_5_4 : runS ch1 (rw1 34) 8 3 5 4 = true := by decide +kernel
theorem q34_3_5_5 : runS ch1 (rw1 34) 8 3 5 5 = true := by decide +kernel
theorem q34_2_2_2 : runS ch1 (rw1 34) 9 2 2 2 = true := run_four q34_3_4_4 q34_3_4_5 q34_3_5_4 q34_3_5_5
theorem q34_2_2_3 : runS ch1 (rw1 34) 9 2 2 3 = true := by decide +kernel
theorem q34_2_3_2 : runS ch1 (rw1 34) 9 2 3 2 = true := by decide +kernel
theorem q34_2_3_3 : runS ch1 (rw1 34) 9 2 3 3 = true := by decide +kernel
theorem q34_1_1_1 : runS ch1 (rw1 34) 10 1 1 1 = true := run_four q34_2_2_2 q34_2_2_3 q34_2_3_2 q34_2_3_3
theorem q34_0_0_0 : runS ch1 (rw1 34) 11 0 0 0 = true := run_four q34_1_0_0 q34_1_0_1 q34_1_1_0 q34_1_1_1
theorem q35_1_0_0 : runS ch1 (rw1 35) 10 1 0 0 = true := by decide +kernel
theorem q35_1_0_1 : runS ch1 (rw1 35) 10 1 0 1 = true := by decide +kernel
theorem q35_1_1_0 : runS ch1 (rw1 35) 10 1 1 0 = true := by decide +kernel
theorem q35_1_1_1 : runS ch1 (rw1 35) 10 1 1 1 = true := by decide +kernel
theorem q35_0_0_0 : runS ch1 (rw1 35) 11 0 0 0 = true := run_four q35_1_0_0 q35_1_0_1 q35_1_1_0 q35_1_1_1
theorem q36_0_0_0 : runS ch1 (rw1 36) 11 0 0 0 = true := by decide +kernel

end ExcludedRows
