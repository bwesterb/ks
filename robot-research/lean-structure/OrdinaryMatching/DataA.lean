import OrdinaryMatching.Data

/-! The checks for the control `datA`, by the kernel. -/

set_option maxRecDepth 100000

namespace OrdinaryMatching.Control

theorem chkA : Chk datA := by
  constructor
  case sub | degrees | rule_B =>
    intro t ht
    simp only [datA, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  all_goals decide +kernel

end OrdinaryMatching.Control
