import EightMargin.SignCheck

/-! Rows A and B, by kernel computation (written by `dev/runs.py`) -/

set_option maxRecDepth 100000

namespace EightMargin

theorem rA0 : rowA 0 = true := by decide +kernel
theorem rA9 : rowA 9 = true := by decide +kernel
theorem rB4 : rowB 4 = true := by decide +kernel
theorem rB5 : rowB 5 = true := by decide +kernel
theorem rB6 : rowB 6 = true := by decide +kernel
theorem rB7 : rowB 7 = true := by decide +kernel
theorem rB8 : rowB 8 = true := by decide +kernel
theorem rB13 : rowB 13 = true := by decide +kernel
theorem rB14 : rowB 14 = true := by decide +kernel

end EightMargin
