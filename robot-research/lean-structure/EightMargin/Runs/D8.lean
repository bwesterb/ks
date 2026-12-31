import EightMargin.SignCheck

/-! Row D, first matrix 8, by kernel computation (written by `dev/runs.py`) -/

set_option maxRecDepth 100000

namespace EightMargin

theorem rD8_0_0 : row4 4 non 8 9 0 0 = true := by decide +kernel
theorem rD8_0_2 : row4 4 non 8 9 0 2 = true := by decide +kernel
theorem rD8_0_9 : row4 4 non 8 9 0 9 = true := by decide +kernel
theorem rD8_0_11 : row4 4 non 8 9 0 11 = true := by decide +kernel
theorem rD8_1_0 : row4 4 non 8 9 1 0 = true := by decide +kernel
theorem rD8_1_2 : row4 4 non 8 9 1 2 = true := by decide +kernel
theorem rD8_1_9 : row4 4 non 8 9 1 9 = true := by decide +kernel
theorem rD8_1_11 : row4 4 non 8 9 1 11 = true := by decide +kernel
theorem rD8_9_0 : row4 4 non 8 9 9 0 = true := by decide +kernel
theorem rD8_9_2 : row4 4 non 8 9 9 2 = true := by decide +kernel
theorem rD8_9_9 : row4 4 non 8 9 9 9 = true := by decide +kernel
theorem rD8_9_11 : row4 4 non 8 9 9 11 = true := by decide +kernel
theorem rD8_10_0 : row4 4 non 8 9 10 0 = true := by decide +kernel
theorem rD8_10_2 : row4 4 non 8 9 10 2 = true := by decide +kernel
theorem rD8_10_9 : row4 4 non 8 9 10 9 = true := by decide +kernel
theorem rD8_10_11 : row4 4 non 8 9 10 11 = true := by decide +kernel

end EightMargin
