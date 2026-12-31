import ExcludedRows.Runs3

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

theorem q37_1_0_0 : runS ch1 (rw1 37) 10 1 0 0 = true := by decide +kernel
theorem q37_1_0_1 : runS ch1 (rw1 37) 10 1 0 1 = true := by decide +kernel
theorem q37_1_1_0 : runS ch1 (rw1 37) 10 1 1 0 = true := by decide +kernel
theorem q37_1_1_1 : runS ch1 (rw1 37) 10 1 1 1 = true := by decide +kernel
theorem q37_0_0_0 : runS ch1 (rw1 37) 11 0 0 0 = true := run_four q37_1_0_0 q37_1_0_1 q37_1_1_0 q37_1_1_1
theorem q38_1_0_0 : runS ch1 (rw1 38) 10 1 0 0 = true := by decide +kernel
theorem q38_1_0_1 : runS ch1 (rw1 38) 10 1 0 1 = true := by decide +kernel
theorem q38_1_1_0 : runS ch1 (rw1 38) 10 1 1 0 = true := by decide +kernel
theorem q38_1_1_1 : runS ch1 (rw1 38) 10 1 1 1 = true := by decide +kernel
theorem q38_0_0_0 : runS ch1 (rw1 38) 11 0 0 0 = true := run_four q38_1_0_0 q38_1_0_1 q38_1_1_0 q38_1_1_1
theorem q39_1_0_0 : runS ch1 (rw1 39) 10 1 0 0 = true := by decide +kernel
theorem q39_1_0_1 : runS ch1 (rw1 39) 10 1 0 1 = true := by decide +kernel
theorem q39_1_1_0 : runS ch1 (rw1 39) 10 1 1 0 = true := by decide +kernel
theorem q39_1_1_1 : runS ch1 (rw1 39) 10 1 1 1 = true := by decide +kernel
theorem q39_0_0_0 : runS ch1 (rw1 39) 11 0 0 0 = true := run_four q39_1_0_0 q39_1_0_1 q39_1_1_0 q39_1_1_1
theorem q40_2_0_0 : runS ch1 (rw1 40) 9 2 0 0 = true := by decide +kernel
theorem q40_2_0_1 : runS ch1 (rw1 40) 9 2 0 1 = true := by decide +kernel
theorem q40_2_1_0 : runS ch1 (rw1 40) 9 2 1 0 = true := by decide +kernel
theorem q40_2_1_1 : runS ch1 (rw1 40) 9 2 1 1 = true := by decide +kernel
theorem q40_1_0_0 : runS ch1 (rw1 40) 10 1 0 0 = true := run_four q40_2_0_0 q40_2_0_1 q40_2_1_0 q40_2_1_1
theorem q40_1_0_1 : runS ch1 (rw1 40) 10 1 0 1 = true := by decide +kernel
theorem q40_1_1_0 : runS ch1 (rw1 40) 10 1 1 0 = true := by decide +kernel
theorem q40_1_1_1 : runS ch1 (rw1 40) 10 1 1 1 = true := by decide +kernel
theorem q40_0_0_0 : runS ch1 (rw1 40) 11 0 0 0 = true := run_four q40_1_0_0 q40_1_0_1 q40_1_1_0 q40_1_1_1
theorem q41_0_0_0 : runS ch1 (rw1 41) 11 0 0 0 = true := by decide +kernel
theorem q42_0_0_0 : runS ch1 (rw1 42) 11 0 0 0 = true := by decide +kernel
theorem q43_1_0_0 : runS ch1 (rw1 43) 10 1 0 0 = true := by decide +kernel
theorem q43_1_0_1 : runS ch1 (rw1 43) 10 1 0 1 = true := by decide +kernel
theorem q43_1_1_0 : runS ch1 (rw1 43) 10 1 1 0 = true := by decide +kernel
theorem q43_1_1_1 : runS ch1 (rw1 43) 10 1 1 1 = true := by decide +kernel
theorem q43_0_0_0 : runS ch1 (rw1 43) 11 0 0 0 = true := run_four q43_1_0_0 q43_1_0_1 q43_1_1_0 q43_1_1_1
theorem q44_1_0_0 : runS ch1 (rw1 44) 10 1 0 0 = true := by decide +kernel
theorem q44_1_0_1 : runS ch1 (rw1 44) 10 1 0 1 = true := by decide +kernel
theorem q44_1_1_0 : runS ch1 (rw1 44) 10 1 1 0 = true := by decide +kernel
theorem q44_1_1_1 : runS ch1 (rw1 44) 10 1 1 1 = true := by decide +kernel
theorem q44_0_0_0 : runS ch1 (rw1 44) 11 0 0 0 = true := run_four q44_1_0_0 q44_1_0_1 q44_1_1_0 q44_1_1_1
theorem q45_2_0_0 : runS ch1 (rw1 45) 9 2 0 0 = true := by decide +kernel
theorem q45_2_0_1 : runS ch1 (rw1 45) 9 2 0 1 = true := by decide +kernel
theorem q45_2_1_0 : runS ch1 (rw1 45) 9 2 1 0 = true := by decide +kernel
theorem q45_3_2_2 : runS ch1 (rw1 45) 8 3 2 2 = true := by decide +kernel
theorem q45_3_2_3 : runS ch1 (rw1 45) 8 3 2 3 = true := by decide +kernel
theorem q45_3_3_2 : runS ch1 (rw1 45) 8 3 3 2 = true := by decide +kernel
theorem q45_4_6_6 : runS ch1 (rw1 45) 7 4 6 6 = true := by decide +kernel
theorem q45_4_6_7 : runS ch1 (rw1 45) 7 4 6 7 = true := by decide +kernel
theorem q45_4_7_6 : runS ch1 (rw1 45) 7 4 7 6 = true := by decide +kernel
theorem q45_4_7_7 : runS ch1 (rw1 45) 7 4 7 7 = true := by decide +kernel
theorem q45_3_3_3 : runS ch1 (rw1 45) 8 3 3 3 = true := run_four q45_4_6_6 q45_4_6_7 q45_4_7_6 q45_4_7_7
theorem q45_2_1_1 : runS ch1 (rw1 45) 9 2 1 1 = true := run_four q45_3_2_2 q45_3_2_3 q45_3_3_2 q45_3_3_3
theorem q45_1_0_0 : runS ch1 (rw1 45) 10 1 0 0 = true := run_four q45_2_0_0 q45_2_0_1 q45_2_1_0 q45_2_1_1
theorem q45_1_0_1 : runS ch1 (rw1 45) 10 1 0 1 = true := by decide +kernel
theorem q45_2_2_0 : runS ch1 (rw1 45) 9 2 2 0 = true := by decide +kernel
theorem q45_3_4_2 : runS ch1 (rw1 45) 8 3 4 2 = true := by decide +kernel
theorem q45_4_8_6 : runS ch1 (rw1 45) 7 4 8 6 = true := by decide +kernel
theorem q45_4_8_7 : runS ch1 (rw1 45) 7 4 8 7 = true := by decide +kernel
theorem q45_4_9_6 : runS ch1 (rw1 45) 7 4 9 6 = true := by decide +kernel
theorem q45_4_9_7 : runS ch1 (rw1 45) 7 4 9 7 = true := by decide +kernel
theorem q45_3_4_3 : runS ch1 (rw1 45) 8 3 4 3 = true := run_four q45_4_8_6 q45_4_8_7 q45_4_9_6 q45_4_9_7
theorem q45_3_5_2 : runS ch1 (rw1 45) 8 3 5 2 = true := by decide +kernel
theorem q45_3_5_3 : runS ch1 (rw1 45) 8 3 5 3 = true := by decide +kernel
theorem q45_2_2_1 : runS ch1 (rw1 45) 9 2 2 1 = true := run_four q45_3_4_2 q45_3_4_3 q45_3_5_2 q45_3_5_3
theorem q45_2_3_0 : runS ch1 (rw1 45) 9 2 3 0 = true := by decide +kernel
theorem q45_2_3_1 : runS ch1 (rw1 45) 9 2 3 1 = true := by decide +kernel
theorem q45_1_1_0 : runS ch1 (rw1 45) 10 1 1 0 = true := run_four q45_2_2_0 q45_2_2_1 q45_2_3_0 q45_2_3_1
theorem q45_1_1_1 : runS ch1 (rw1 45) 10 1 1 1 = true := by decide +kernel
theorem q45_0_0_0 : runS ch1 (rw1 45) 11 0 0 0 = true := run_four q45_1_0_0 q45_1_0_1 q45_1_1_0 q45_1_1_1

end ExcludedRows
