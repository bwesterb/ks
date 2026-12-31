import ExcludedRows.Runs4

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

theorem q46_0_0_0 : runS ch1 (rw1 46) 11 0 0 0 = true := by decide +kernel
theorem q47_0_0_0 : runS ch1 (rw1 47) 11 0 0 0 = true := by decide +kernel
theorem q48_0_0_0 : runS ch1 (rw1 48) 11 0 0 0 = true := by decide +kernel
theorem q49_0_0_0 : runS ch1 (rw1 49) 11 0 0 0 = true := by decide +kernel
theorem q50_1_0_0 : runS ch1 (rw1 50) 10 1 0 0 = true := by decide +kernel
theorem q50_1_0_1 : runS ch1 (rw1 50) 10 1 0 1 = true := by decide +kernel
theorem q50_1_1_0 : runS ch1 (rw1 50) 10 1 1 0 = true := by decide +kernel
theorem q50_1_1_1 : runS ch1 (rw1 50) 10 1 1 1 = true := by decide +kernel
theorem q50_0_0_0 : runS ch1 (rw1 50) 11 0 0 0 = true := run_four q50_1_0_0 q50_1_0_1 q50_1_1_0 q50_1_1_1
theorem q51_1_0_0 : runS ch1 (rw1 51) 10 1 0 0 = true := by decide +kernel
theorem q51_1_0_1 : runS ch1 (rw1 51) 10 1 0 1 = true := by decide +kernel
theorem q51_1_1_0 : runS ch1 (rw1 51) 10 1 1 0 = true := by decide +kernel
theorem q51_1_1_1 : runS ch1 (rw1 51) 10 1 1 1 = true := by decide +kernel
theorem q51_0_0_0 : runS ch1 (rw1 51) 11 0 0 0 = true := run_four q51_1_0_0 q51_1_0_1 q51_1_1_0 q51_1_1_1
theorem q52_2_0_0 : runS ch1 (rw1 52) 9 2 0 0 = true := by decide +kernel
theorem q52_2_0_1 : runS ch1 (rw1 52) 9 2 0 1 = true := by decide +kernel
theorem q52_2_1_0 : runS ch1 (rw1 52) 9 2 1 0 = true := by decide +kernel
theorem q52_3_2_2 : runS ch1 (rw1 52) 8 3 2 2 = true := by decide +kernel
theorem q52_3_2_3 : runS ch1 (rw1 52) 8 3 2 3 = true := by decide +kernel
theorem q52_3_3_2 : runS ch1 (rw1 52) 8 3 3 2 = true := by decide +kernel
theorem q52_4_6_6 : runS ch1 (rw1 52) 7 4 6 6 = true := by decide +kernel
theorem q52_4_6_7 : runS ch1 (rw1 52) 7 4 6 7 = true := by decide +kernel
theorem q52_4_7_6 : runS ch1 (rw1 52) 7 4 7 6 = true := by decide +kernel
theorem q52_4_7_7 : runS ch1 (rw1 52) 7 4 7 7 = true := by decide +kernel
theorem q52_3_3_3 : runS ch1 (rw1 52) 8 3 3 3 = true := run_four q52_4_6_6 q52_4_6_7 q52_4_7_6 q52_4_7_7
theorem q52_2_1_1 : runS ch1 (rw1 52) 9 2 1 1 = true := run_four q52_3_2_2 q52_3_2_3 q52_3_3_2 q52_3_3_3
theorem q52_1_0_0 : runS ch1 (rw1 52) 10 1 0 0 = true := run_four q52_2_0_0 q52_2_0_1 q52_2_1_0 q52_2_1_1
theorem q52_1_0_1 : runS ch1 (rw1 52) 10 1 0 1 = true := by decide +kernel
theorem q52_2_2_0 : runS ch1 (rw1 52) 9 2 2 0 = true := by decide +kernel
theorem q52_3_4_2 : runS ch1 (rw1 52) 8 3 4 2 = true := by decide +kernel
theorem q52_4_8_6 : runS ch1 (rw1 52) 7 4 8 6 = true := by decide +kernel
theorem q52_4_8_7 : runS ch1 (rw1 52) 7 4 8 7 = true := by decide +kernel
theorem q52_4_9_6 : runS ch1 (rw1 52) 7 4 9 6 = true := by decide +kernel
theorem q52_4_9_7 : runS ch1 (rw1 52) 7 4 9 7 = true := by decide +kernel
theorem q52_3_4_3 : runS ch1 (rw1 52) 8 3 4 3 = true := run_four q52_4_8_6 q52_4_8_7 q52_4_9_6 q52_4_9_7
theorem q52_3_5_2 : runS ch1 (rw1 52) 8 3 5 2 = true := by decide +kernel
theorem q52_3_5_3 : runS ch1 (rw1 52) 8 3 5 3 = true := by decide +kernel
theorem q52_2_2_1 : runS ch1 (rw1 52) 9 2 2 1 = true := run_four q52_3_4_2 q52_3_4_3 q52_3_5_2 q52_3_5_3
theorem q52_2_3_0 : runS ch1 (rw1 52) 9 2 3 0 = true := by decide +kernel
theorem q52_2_3_1 : runS ch1 (rw1 52) 9 2 3 1 = true := by decide +kernel
theorem q52_1_1_0 : runS ch1 (rw1 52) 10 1 1 0 = true := run_four q52_2_2_0 q52_2_2_1 q52_2_3_0 q52_2_3_1
theorem q52_1_1_1 : runS ch1 (rw1 52) 10 1 1 1 = true := by decide +kernel
theorem q52_0_0_0 : runS ch1 (rw1 52) 11 0 0 0 = true := run_four q52_1_0_0 q52_1_0_1 q52_1_1_0 q52_1_1_1
theorem q53_2_0_0 : runS ch1 (rw1 53) 9 2 0 0 = true := by decide +kernel
theorem q53_2_0_1 : runS ch1 (rw1 53) 9 2 0 1 = true := by decide +kernel
theorem q53_2_1_0 : runS ch1 (rw1 53) 9 2 1 0 = true := by decide +kernel
theorem q53_3_2_2 : runS ch1 (rw1 53) 8 3 2 2 = true := by decide +kernel
theorem q53_3_2_3 : runS ch1 (rw1 53) 8 3 2 3 = true := by decide +kernel
theorem q53_4_6_4 : runS ch1 (rw1 53) 7 4 6 4 = true := by decide +kernel
theorem q53_5_12_10 : runS ch1 (rw1 53) 6 5 12 10 = true := by decide +kernel
theorem q53_5_12_11 : runS ch1 (rw1 53) 6 5 12 11 = true := by decide +kernel
theorem q53_5_13_10 : runS ch1 (rw1 53) 6 5 13 10 = true := by decide +kernel
theorem q53_5_13_11 : runS ch1 (rw1 53) 6 5 13 11 = true := by decide +kernel
theorem q53_4_6_5 : runS ch1 (rw1 53) 7 4 6 5 = true := run_four q53_5_12_10 q53_5_12_11 q53_5_13_10 q53_5_13_11
theorem q53_4_7_4 : runS ch1 (rw1 53) 7 4 7 4 = true := by decide +kernel
theorem q53_5_14_10 : runS ch1 (rw1 53) 6 5 14 10 = true := by decide +kernel
theorem q53_6_28_22 : runS ch1 (rw1 53) 5 6 28 22 = true := by decide +kernel
theorem q53_6_28_23 : runS ch1 (rw1 53) 5 6 28 23 = true := by decide +kernel
theorem q53_6_29_22 : runS ch1 (rw1 53) 5 6 29 22 = true := by decide +kernel
theorem q53_6_29_23 : runS ch1 (rw1 53) 5 6 29 23 = true := by decide +kernel
theorem q53_5_14_11 : runS ch1 (rw1 53) 6 5 14 11 = true := run_four q53_6_28_22 q53_6_28_23 q53_6_29_22 q53_6_29_23
theorem q53_5_15_10 : runS ch1 (rw1 53) 6 5 15 10 = true := by decide +kernel
theorem q53_5_15_11 : runS ch1 (rw1 53) 6 5 15 11 = true := by decide +kernel
theorem q53_4_7_5 : runS ch1 (rw1 53) 7 4 7 5 = true := run_four q53_5_14_10 q53_5_14_11 q53_5_15_10 q53_5_15_11
theorem q53_3_3_2 : runS ch1 (rw1 53) 8 3 3 2 = true := run_four q53_4_6_4 q53_4_6_5 q53_4_7_4 q53_4_7_5
theorem q53_5_12_12 : runS ch1 (rw1 53) 6 5 12 12 = true := by decide +kernel
theorem q53_5_12_13 : runS ch1 (rw1 53) 6 5 12 13 = true := by decide +kernel
theorem q53_6_26_24 : runS ch1 (rw1 53) 5 6 26 24 = true := by decide +kernel
theorem q53_6_26_25 : runS ch1 (rw1 53) 5 6 26 25 = true := by decide +kernel
theorem q53_7_54_48 : runS ch1 (rw1 53) 4 7 54 48 = true := by decide +kernel
theorem q53_7_54_49 : runS ch1 (rw1 53) 4 7 54 49 = true := by decide +kernel
theorem q53_7_55_48 : runS ch1 (rw1 53) 4 7 55 48 = true := by decide +kernel
theorem q53_7_55_49 : runS ch1 (rw1 53) 4 7 55 49 = true := by decide +kernel
theorem q53_6_27_24 : runS ch1 (rw1 53) 5 6 27 24 = true := run_four q53_7_54_48 q53_7_54_49 q53_7_55_48 q53_7_55_49
theorem q53_7_54_50 : runS ch1 (rw1 53) 4 7 54 50 = true := by decide +kernel
theorem q53_7_54_51 : runS ch1 (rw1 53) 4 7 54 51 = true := by decide +kernel
theorem q53_7_55_50 : runS ch1 (rw1 53) 4 7 55 50 = true := by decide +kernel
theorem q53_7_55_51 : runS ch1 (rw1 53) 4 7 55 51 = true := by decide +kernel
theorem q53_6_27_25 : runS ch1 (rw1 53) 5 6 27 25 = true := run_four q53_7_54_50 q53_7_54_51 q53_7_55_50 q53_7_55_51
theorem q53_5_13_12 : runS ch1 (rw1 53) 6 5 13 12 = true := run_four q53_6_26_24 q53_6_26_25 q53_6_27_24 q53_6_27_25
theorem q53_6_26_26 : runS ch1 (rw1 53) 5 6 26 26 = true := by decide +kernel
theorem q53_6_26_27 : runS ch1 (rw1 53) 5 6 26 27 = true := by decide +kernel

end ExcludedRows
