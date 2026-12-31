import EightMargin.SignCheck

/-! Row C, part 1, by kernel computation (written by `dev/runs.py`) -/

set_option maxRecDepth 100000

namespace EightMargin

theorem rC6_0_0 : row4 3 con 6 9 0 0 = true := by decide +kernel
theorem rC6_0_2 : row4 3 con 6 9 0 2 = true := by decide +kernel
theorem rC6_0_9 : row4 3 con 6 9 0 9 = true := by decide +kernel
theorem rC6_0_11 : row4 3 con 6 9 0 11 = true := by decide +kernel
theorem rC6_1_0 : row4 3 con 6 9 1 0 = true := by decide +kernel
theorem rC6_1_2 : row4 3 con 6 9 1 2 = true := by decide +kernel
theorem rC6_1_9 : row4 3 con 6 9 1 9 = true := by decide +kernel
theorem rC6_1_11 : row4 3 con 6 9 1 11 = true := by decide +kernel
theorem rC6_9_0 : row4 3 con 6 9 9 0 = true := by decide +kernel
theorem rC6_9_2 : row4 3 con 6 9 9 2 = true := by decide +kernel
theorem rC6_9_9 : row4 3 con 6 9 9 9 = true := by decide +kernel
theorem rC6_9_11 : row4 3 con 6 9 9 11 = true := by decide +kernel
theorem rC6_10_0 : row4 3 con 6 9 10 0 = true := by decide +kernel
theorem rC6_10_2 : row4 3 con 6 9 10 2 = true := by decide +kernel
theorem rC6_10_9 : row4 3 con 6 9 10 9 = true := by decide +kernel
theorem rC6_10_11 : row4 3 con 6 9 10 11 = true := by decide +kernel
theorem rC7_0_0 : row4 3 con 7 9 0 0 = true := by decide +kernel
theorem rC7_0_2 : row4 3 con 7 9 0 2 = true := by decide +kernel
theorem rC7_0_9 : row4 3 con 7 9 0 9 = true := by decide +kernel
theorem rC7_0_11 : row4 3 con 7 9 0 11 = true := by decide +kernel
theorem rC7_1_0 : row4 3 con 7 9 1 0 = true := by decide +kernel
theorem rC7_1_2 : row4 3 con 7 9 1 2 = true := by decide +kernel
theorem rC7_1_9 : row4 3 con 7 9 1 9 = true := by decide +kernel
theorem rC7_1_11 : row4 3 con 7 9 1 11 = true := by decide +kernel
theorem rC7_9_0 : row4 3 con 7 9 9 0 = true := by decide +kernel
theorem rC7_9_2 : row4 3 con 7 9 9 2 = true := by decide +kernel
theorem rC7_9_9 : row4 3 con 7 9 9 9 = true := by decide +kernel
theorem rC7_9_11 : row4 3 con 7 9 9 11 = true := by decide +kernel
theorem rC7_10_0 : row4 3 con 7 9 10 0 = true := by decide +kernel
theorem rC7_10_2 : row4 3 con 7 9 10 2 = true := by decide +kernel
theorem rC7_10_9 : row4 3 con 7 9 10 9 = true := by decide +kernel
theorem rC7_10_11 : row4 3 con 7 9 10 11 = true := by decide +kernel

end EightMargin
