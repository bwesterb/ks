import ExcludedRows.Runs5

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

theorem q53_6_27_26 : runS ch1 (rw1 53) 5 6 27 26 = true := by decide +kernel
theorem q53_6_27_27 : runS ch1 (rw1 53) 5 6 27 27 = true := by decide +kernel
theorem q53_5_13_13 : runS ch1 (rw1 53) 6 5 13 13 = true := run_four q53_6_26_26 q53_6_26_27 q53_6_27_26 q53_6_27_27
theorem q53_4_6_6 : runS ch1 (rw1 53) 7 4 6 6 = true := run_four q53_5_12_12 q53_5_12_13 q53_5_13_12 q53_5_13_13
theorem q53_4_6_7 : runS ch1 (rw1 53) 7 4 6 7 = true := by decide +kernel
theorem q53_7_56_48 : runS ch1 (rw1 53) 4 7 56 48 = true := by decide +kernel
theorem q53_7_56_49 : runS ch1 (rw1 53) 4 7 56 49 = true := by decide +kernel
theorem q53_7_57_48 : runS ch1 (rw1 53) 4 7 57 48 = true := by decide +kernel
theorem q53_7_57_49 : runS ch1 (rw1 53) 4 7 57 49 = true := by decide +kernel
theorem q53_6_28_24 : runS ch1 (rw1 53) 5 6 28 24 = true := run_four q53_7_56_48 q53_7_56_49 q53_7_57_48 q53_7_57_49
theorem q53_7_56_50 : runS ch1 (rw1 53) 4 7 56 50 = true := by decide +kernel
theorem q53_7_56_51 : runS ch1 (rw1 53) 4 7 56 51 = true := by decide +kernel
theorem q53_7_57_50 : runS ch1 (rw1 53) 4 7 57 50 = true := by decide +kernel
theorem q53_7_57_51 : runS ch1 (rw1 53) 4 7 57 51 = true := by decide +kernel
theorem q53_6_28_25 : runS ch1 (rw1 53) 5 6 28 25 = true := run_four q53_7_56_50 q53_7_56_51 q53_7_57_50 q53_7_57_51
theorem q53_6_29_24 : runS ch1 (rw1 53) 5 6 29 24 = true := by decide +kernel
theorem q53_6_29_25 : runS ch1 (rw1 53) 5 6 29 25 = true := by decide +kernel
theorem q53_5_14_12 : runS ch1 (rw1 53) 6 5 14 12 = true := run_four q53_6_28_24 q53_6_28_25 q53_6_29_24 q53_6_29_25
theorem q53_7_56_52 : runS ch1 (rw1 53) 4 7 56 52 = true := by decide +kernel
theorem q53_7_56_53 : runS ch1 (rw1 53) 4 7 56 53 = true := by decide +kernel
theorem q53_7_57_52 : runS ch1 (rw1 53) 4 7 57 52 = true := by decide +kernel
theorem q53_7_57_53 : runS ch1 (rw1 53) 4 7 57 53 = true := by decide +kernel
theorem q53_6_28_26 : runS ch1 (rw1 53) 5 6 28 26 = true := run_four q53_7_56_52 q53_7_56_53 q53_7_57_52 q53_7_57_53
theorem q53_6_28_27 : runS ch1 (rw1 53) 5 6 28 27 = true := by decide +kernel
theorem q53_7_58_52 : runS ch1 (rw1 53) 4 7 58 52 = true := by decide +kernel
theorem q53_7_58_53 : runS ch1 (rw1 53) 4 7 58 53 = true := by decide +kernel
theorem q53_7_59_52 : runS ch1 (rw1 53) 4 7 59 52 = true := by decide +kernel
theorem q53_7_59_53 : runS ch1 (rw1 53) 4 7 59 53 = true := by decide +kernel
theorem q53_6_29_26 : runS ch1 (rw1 53) 5 6 29 26 = true := run_four q53_7_58_52 q53_7_58_53 q53_7_59_52 q53_7_59_53
theorem q53_6_29_27 : runS ch1 (rw1 53) 5 6 29 27 = true := by decide +kernel
theorem q53_5_14_13 : runS ch1 (rw1 53) 6 5 14 13 = true := run_four q53_6_28_26 q53_6_28_27 q53_6_29_26 q53_6_29_27
theorem q53_6_30_24 : runS ch1 (rw1 53) 5 6 30 24 = true := by decide +kernel
theorem q53_6_30_25 : runS ch1 (rw1 53) 5 6 30 25 = true := by decide +kernel
theorem q53_6_31_24 : runS ch1 (rw1 53) 5 6 31 24 = true := by decide +kernel
theorem q53_6_31_25 : runS ch1 (rw1 53) 5 6 31 25 = true := by decide +kernel
theorem q53_5_15_12 : runS ch1 (rw1 53) 6 5 15 12 = true := run_four q53_6_30_24 q53_6_30_25 q53_6_31_24 q53_6_31_25
theorem q53_6_30_26 : runS ch1 (rw1 53) 5 6 30 26 = true := by decide +kernel
theorem q53_6_30_27 : runS ch1 (rw1 53) 5 6 30 27 = true := by decide +kernel
theorem q53_6_31_26 : runS ch1 (rw1 53) 5 6 31 26 = true := by decide +kernel
theorem q53_6_31_27 : runS ch1 (rw1 53) 5 6 31 27 = true := by decide +kernel
theorem q53_5_15_13 : runS ch1 (rw1 53) 6 5 15 13 = true := run_four q53_6_30_26 q53_6_30_27 q53_6_31_26 q53_6_31_27
theorem q53_4_7_6 : runS ch1 (rw1 53) 7 4 7 6 = true := run_four q53_5_14_12 q53_5_14_13 q53_5_15_12 q53_5_15_13
theorem q53_6_28_28 : runS ch1 (rw1 53) 5 6 28 28 = true := by decide +kernel
theorem q53_6_28_29 : runS ch1 (rw1 53) 5 6 28 29 = true := by decide +kernel
theorem q53_6_29_28 : runS ch1 (rw1 53) 5 6 29 28 = true := by decide +kernel
theorem q53_6_29_29 : runS ch1 (rw1 53) 5 6 29 29 = true := by decide +kernel
theorem q53_5_14_14 : runS ch1 (rw1 53) 6 5 14 14 = true := run_four q53_6_28_28 q53_6_28_29 q53_6_29_28 q53_6_29_29
theorem q53_5_14_15 : runS ch1 (rw1 53) 6 5 14 15 = true := by decide +kernel
theorem q53_5_15_14 : runS ch1 (rw1 53) 6 5 15 14 = true := by decide +kernel
theorem q53_5_15_15 : runS ch1 (rw1 53) 6 5 15 15 = true := by decide +kernel
theorem q53_4_7_7 : runS ch1 (rw1 53) 7 4 7 7 = true := run_four q53_5_14_14 q53_5_14_15 q53_5_15_14 q53_5_15_15
theorem q53_3_3_3 : runS ch1 (rw1 53) 8 3 3 3 = true := run_four q53_4_6_6 q53_4_6_7 q53_4_7_6 q53_4_7_7
theorem q53_2_1_1 : runS ch1 (rw1 53) 9 2 1 1 = true := run_four q53_3_2_2 q53_3_2_3 q53_3_3_2 q53_3_3_3
theorem q53_1_0_0 : runS ch1 (rw1 53) 10 1 0 0 = true := run_four q53_2_0_0 q53_2_0_1 q53_2_1_0 q53_2_1_1
theorem q53_2_0_2 : runS ch1 (rw1 53) 9 2 0 2 = true := by decide +kernel
theorem q53_2_0_3 : runS ch1 (rw1 53) 9 2 0 3 = true := by decide +kernel
theorem q53_2_1_2 : runS ch1 (rw1 53) 9 2 1 2 = true := by decide +kernel
theorem q53_2_1_3 : runS ch1 (rw1 53) 9 2 1 3 = true := by decide +kernel
theorem q53_1_0_1 : runS ch1 (rw1 53) 10 1 0 1 = true := run_four q53_2_0_2 q53_2_0_3 q53_2_1_2 q53_2_1_3
theorem q53_2_2_0 : runS ch1 (rw1 53) 9 2 2 0 = true := by decide +kernel
theorem q53_3_4_2 : runS ch1 (rw1 53) 8 3 4 2 = true := by decide +kernel
theorem q53_5_16_12 : runS ch1 (rw1 53) 6 5 16 12 = true := by decide +kernel
theorem q53_5_16_13 : runS ch1 (rw1 53) 6 5 16 13 = true := by decide +kernel
theorem q53_5_17_12 : runS ch1 (rw1 53) 6 5 17 12 = true := by decide +kernel
theorem q53_5_17_13 : runS ch1 (rw1 53) 6 5 17 13 = true := by decide +kernel
theorem q53_4_8_6 : runS ch1 (rw1 53) 7 4 8 6 = true := run_four q53_5_16_12 q53_5_16_13 q53_5_17_12 q53_5_17_13
theorem q53_4_8_7 : runS ch1 (rw1 53) 7 4 8 7 = true := by decide +kernel
theorem q53_4_9_6 : runS ch1 (rw1 53) 7 4 9 6 = true := by decide +kernel
theorem q53_4_9_7 : runS ch1 (rw1 53) 7 4 9 7 = true := by decide +kernel
theorem q53_3_4_3 : runS ch1 (rw1 53) 8 3 4 3 = true := run_four q53_4_8_6 q53_4_8_7 q53_4_9_6 q53_4_9_7
theorem q53_3_5_2 : runS ch1 (rw1 53) 8 3 5 2 = true := by decide +kernel
theorem q53_3_5_3 : runS ch1 (rw1 53) 8 3 5 3 = true := by decide +kernel
theorem q53_2_2_1 : runS ch1 (rw1 53) 9 2 2 1 = true := run_four q53_3_4_2 q53_3_4_3 q53_3_5_2 q53_3_5_3
theorem q53_2_3_0 : runS ch1 (rw1 53) 9 2 3 0 = true := by decide +kernel
theorem q53_2_3_1 : runS ch1 (rw1 53) 9 2 3 1 = true := by decide +kernel
theorem q53_1_1_0 : runS ch1 (rw1 53) 10 1 1 0 = true := run_four q53_2_2_0 q53_2_2_1 q53_2_3_0 q53_2_3_1
theorem q53_1_1_1 : runS ch1 (rw1 53) 10 1 1 1 = true := by decide +kernel
theorem q53_0_0_0 : runS ch1 (rw1 53) 11 0 0 0 = true := run_four q53_1_0_0 q53_1_0_1 q53_1_1_0 q53_1_1_1

end ExcludedRows
