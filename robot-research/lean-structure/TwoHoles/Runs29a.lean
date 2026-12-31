import TwoHoles.Second

/-! # The second check, run by the kernel: 29 rays -/

namespace TwoHoles.Check
set_option maxRecDepth 100000
theorem sec29_00 : second false 7 22 1208 0 0 = true := by decide +kernel

end TwoHoles.Check
