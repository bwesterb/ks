import ThirteenHoles.Check

/-! # The integer check of 052f, run by the kernel (file written by num/gen_runs.py) -/

namespace ThirteenHoles.Check
set_option maxRecDepth 100000
theorem run5_148 : part 5 44 148 = true := by decide +kernel
theorem run5_192 : part 5 51 192 = true := by decide +kernel
theorem run6_000 : part 6 22 0 = true := by decide +kernel
theorem run6_022 : part 6 23 22 = true := by decide +kernel
theorem run6_045 : part 6 24 45 = true := by decide +kernel
theorem run6_069 : part 6 23 69 = true := by decide +kernel
theorem run6_092 : part 6 24 92 = true := by decide +kernel
theorem run6_116 : part 6 28 116 = true := by decide +kernel
theorem run6_144 : part 6 27 144 = true := by decide +kernel
theorem run6_171 : part 6 25 171 = true := by decide +kernel

end ThirteenHoles.Check
