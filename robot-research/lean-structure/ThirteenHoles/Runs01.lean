import ThirteenHoles.Check

/-! # The integer check of 052f, run by the kernel (file written by num/gen_runs.py) -/

namespace ThirteenHoles.Check
set_option maxRecDepth 100000
theorem run1_000 : part 1 243 0 = true := by decide +kernel
theorem run2_000 : part 2 22 0 = true := by decide +kernel
theorem run2_022 : part 2 15 22 = true := by decide +kernel
theorem run2_037 : part 2 6 37 = true := by decide +kernel
theorem run2_043 : part 2 6 43 = true := by decide +kernel
theorem run2_049 : part 2 9 49 = true := by decide +kernel
theorem run2_058 : part 2 13 58 = true := by decide +kernel
theorem run2_071 : part 2 14 71 = true := by decide +kernel
theorem run2_085 : part 2 3 85 = true := by decide +kernel
theorem run2_088 : part 2 4 88 = true := by decide +kernel
theorem run2_092 : part 2 2 92 = true := by decide +kernel
theorem run2_094 : part 2 1 94 = true := by decide +kernel

end ThirteenHoles.Check
