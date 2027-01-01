import ThreeNeighbours.Data

/-! The checks for the control `datC`, by the kernel. -/

set_option maxRecDepth 100000

open OrdinaryMatching.Control

namespace ThreeNeighbours.Control

theorem chkC : Chk datC := by
  constructor
  case sub | degrees | rule_B =>
    intro t ht
    simp only [datC, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  all_goals decide +kernel

end ThreeNeighbours.Control
