import ThirteenHoles.Check

/-! # The integer check of 052f, run by the kernel (file written by num/gen_runs.py) -/

namespace ThirteenHoles.Check
set_option maxRecDepth 100000
theorem run6_196 : part 6 29 196 = true := by decide +kernel
theorem run6_225 : part 6 18 225 = true := by decide +kernel
theorem run7_000 : part 7 22 0 = true := by decide +kernel
theorem run7_022 : part 7 23 22 = true := by decide +kernel
theorem run7_045 : part 7 24 45 = true := by decide +kernel
theorem run7_069 : part 7 23 69 = true := by decide +kernel
theorem run7_092 : part 7 24 92 = true := by decide +kernel
theorem run7_116 : part 7 28 116 = true := by decide +kernel
theorem run7_144 : part 7 27 144 = true := by decide +kernel
theorem run7_171 : part 7 25 171 = true := by decide +kernel

end ThirteenHoles.Check
