import ThirteenHoles.Check

/-! # The integer check of 052f, run by the kernel (file written by num/gen_runs.py) -/

namespace ThirteenHoles.Check
set_option maxRecDepth 100000
theorem run4_081 : part 4 21 81 = true := by decide +kernel
theorem run4_102 : part 4 20 102 = true := by decide +kernel
theorem run4_122 : part 4 26 122 = true := by decide +kernel
theorem run4_148 : part 4 38 148 = true := by decide +kernel
theorem run4_186 : part 4 33 186 = true := by decide +kernel
theorem run4_219 : part 4 24 219 = true := by decide +kernel
theorem run5_000 : part 5 32 0 = true := by decide +kernel
theorem run5_032 : part 5 37 32 = true := by decide +kernel
theorem run5_069 : part 5 34 69 = true := by decide +kernel
theorem run5_103 : part 5 45 103 = true := by decide +kernel

end ThirteenHoles.Check
