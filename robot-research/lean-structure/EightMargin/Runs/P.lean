import EightMargin.SignCheck

/-! Rows C and D, all four contacts between {0, 1} and {2, 3} of the first kind, by kernel computation (written by `dev/runs.py`) -/

set_option maxRecDepth 100000

namespace EightMargin

theorem rCp4_0_0 : row4p 3 con 4 0 0 = true := by decide +kernel
theorem rCp4_0_2 : row4p 3 con 4 0 2 = true := by decide +kernel
theorem rCp4_1_0 : row4p 3 con 4 1 0 = true := by decide +kernel
theorem rCp4_1_2 : row4p 3 con 4 1 2 = true := by decide +kernel
theorem rCp5_0_0 : row4p 3 con 5 0 0 = true := by decide +kernel
theorem rCp5_0_2 : row4p 3 con 5 0 2 = true := by decide +kernel
theorem rCp5_1_0 : row4p 3 con 5 1 0 = true := by decide +kernel
theorem rCp5_1_2 : row4p 3 con 5 1 2 = true := by decide +kernel
theorem rCp6_0_0 : row4p 3 con 6 0 0 = true := by decide +kernel
theorem rCp6_0_2 : row4p 3 con 6 0 2 = true := by decide +kernel
theorem rCp6_1_0 : row4p 3 con 6 1 0 = true := by decide +kernel
theorem rCp6_1_2 : row4p 3 con 6 1 2 = true := by decide +kernel
theorem rCp7_0_0 : row4p 3 con 7 0 0 = true := by decide +kernel
theorem rCp7_0_2 : row4p 3 con 7 0 2 = true := by decide +kernel
theorem rCp7_1_0 : row4p 3 con 7 1 0 = true := by decide +kernel
theorem rCp7_1_2 : row4p 3 con 7 1 2 = true := by decide +kernel
theorem rCp8_0_0 : row4p 3 con 8 0 0 = true := by decide +kernel
theorem rCp8_0_2 : row4p 3 con 8 0 2 = true := by decide +kernel
theorem rCp8_1_0 : row4p 3 con 8 1 0 = true := by decide +kernel
theorem rCp8_1_2 : row4p 3 con 8 1 2 = true := by decide +kernel
theorem rCp13_0_0 : row4p 3 con 13 0 0 = true := by decide +kernel
theorem rCp13_0_2 : row4p 3 con 13 0 2 = true := by decide +kernel
theorem rCp13_1_0 : row4p 3 con 13 1 0 = true := by decide +kernel
theorem rCp13_1_2 : row4p 3 con 13 1 2 = true := by decide +kernel
theorem rCp14_0_0 : row4p 3 con 14 0 0 = true := by decide +kernel
theorem rCp14_0_2 : row4p 3 con 14 0 2 = true := by decide +kernel
theorem rCp14_1_0 : row4p 3 con 14 1 0 = true := by decide +kernel
theorem rCp14_1_2 : row4p 3 con 14 1 2 = true := by decide +kernel
theorem rDp4_0_0 : row4p 4 non 4 0 0 = true := by decide +kernel
theorem rDp4_0_2 : row4p 4 non 4 0 2 = true := by decide +kernel
theorem rDp4_1_0 : row4p 4 non 4 1 0 = true := by decide +kernel
theorem rDp4_1_2 : row4p 4 non 4 1 2 = true := by decide +kernel
theorem rDp5_0_0 : row4p 4 non 5 0 0 = true := by decide +kernel
theorem rDp5_0_2 : row4p 4 non 5 0 2 = true := by decide +kernel
theorem rDp5_1_0 : row4p 4 non 5 1 0 = true := by decide +kernel
theorem rDp5_1_2 : row4p 4 non 5 1 2 = true := by decide +kernel
theorem rDp6_0_0 : row4p 4 non 6 0 0 = true := by decide +kernel
theorem rDp6_0_2 : row4p 4 non 6 0 2 = true := by decide +kernel
theorem rDp6_1_0 : row4p 4 non 6 1 0 = true := by decide +kernel
theorem rDp6_1_2 : row4p 4 non 6 1 2 = true := by decide +kernel
theorem rDp7_0_0 : row4p 4 non 7 0 0 = true := by decide +kernel
theorem rDp7_0_2 : row4p 4 non 7 0 2 = true := by decide +kernel
theorem rDp7_1_0 : row4p 4 non 7 1 0 = true := by decide +kernel
theorem rDp7_1_2 : row4p 4 non 7 1 2 = true := by decide +kernel
theorem rDp8_0_0 : row4p 4 non 8 0 0 = true := by decide +kernel
theorem rDp8_0_2 : row4p 4 non 8 0 2 = true := by decide +kernel
theorem rDp8_1_0 : row4p 4 non 8 1 0 = true := by decide +kernel
theorem rDp8_1_2 : row4p 4 non 8 1 2 = true := by decide +kernel
theorem rDp13_0_0 : row4p 4 non 13 0 0 = true := by decide +kernel
theorem rDp13_0_2 : row4p 4 non 13 0 2 = true := by decide +kernel
theorem rDp13_1_0 : row4p 4 non 13 1 0 = true := by decide +kernel
theorem rDp13_1_2 : row4p 4 non 13 1 2 = true := by decide +kernel
theorem rDp14_0_0 : row4p 4 non 14 0 0 = true := by decide +kernel
theorem rDp14_0_2 : row4p 4 non 14 0 2 = true := by decide +kernel
theorem rDp14_1_0 : row4p 4 non 14 1 0 = true := by decide +kernel
theorem rDp14_1_2 : row4p 4 non 14 1 2 = true := by decide +kernel

end EightMargin
