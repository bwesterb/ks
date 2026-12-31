import ThirteenThreefold.Check3

/-! The checks for the control of case D, by the kernel. -/

set_option maxRecDepth 100000

open TwoThreefold hiding sides triples
open QuadrantSwitches.Examples (Z3 sys raysOK isRays)

namespace ThirteenThreefold.Control

open Place

theorem chk4 : Chk dat4 := by
  constructor
  case sub =>
    intro t ht
    simp only [dat4, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  all_goals decide +kernel
lemma ray4 : raysOK rays4 30 = true ∧ ∀ v w : Fin 30, QuadrantSwitches.Examples.ob rays4 v w = dat4.A v w := by constructor <;> decide +kernel
lemma colours4 : colOK dat4 col4 := by
  refine ⟨by decide +kernel, fun t ht => ?_⟩
  simp only [dat4, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end ThirteenThreefold.Control
