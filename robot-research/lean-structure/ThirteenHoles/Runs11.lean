import ThirteenHoles.Check

/-! # The integer check of 052f, run by the kernel (file written by num/gen_runs.py) -/

namespace ThirteenHoles.Check
set_option maxRecDepth 100000
theorem run7_196 : part 7 29 196 = true := by decide +kernel
theorem run7_225 : part 7 18 225 = true := by decide +kernel

end ThirteenHoles.Check
