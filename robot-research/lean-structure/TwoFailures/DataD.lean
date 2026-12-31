import TwoFailures.DataC

/-! The checks for the control `datD`, by the kernel. -/

set_option maxRecDepth 100000

namespace TwoFailures.Control

theorem chkD : Chk datD := by
  constructor
  case sub | degrees | rule_B =>
    intro t ht
    simp only [datD, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  all_goals decide +kernel

end TwoFailures.Control
