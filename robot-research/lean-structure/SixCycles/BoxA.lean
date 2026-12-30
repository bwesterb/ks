import SixCycles.BoxCells

/-! # Boxes around the smallest value, part A -/

namespace SixCycles

theorem p0 : part 0 274 = true := by decide +kernel
theorem p1 : part 274 16 = true := by decide +kernel
theorem p2 : part 290 2 = true := by decide +kernel
theorem p3 : part 292 1 = true := by decide +kernel
theorem p4 : part 293 110 = true := by decide +kernel
theorem p5 : part 403 4 = true := by decide +kernel
theorem p6 : part 407 14 = true := by decide +kernel

end SixCycles
