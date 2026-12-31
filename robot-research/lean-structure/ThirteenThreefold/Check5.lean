import ThirteenThreefold.Check4

/-! The checks for the control of case E, by the kernel. -/

set_option maxRecDepth 100000

open TwoThreefold hiding sides triples
open QuadrantSwitches.Examples (Z3 sys raysOK isRays)

namespace ThirteenThreefold.Control

open Place

theorem chk5 : Chk dat5 := by
  constructor
  case sub =>
    intro t ht
    simp only [dat5, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  all_goals decide +kernel
lemma ray5 : raysOK rays5 30 = true ∧ ∀ v w : Fin 30, QuadrantSwitches.Examples.ob rays5 v w = dat5.A v w := by constructor <;> decide +kernel
lemma colours5 : colOK dat5 col5 := by
  refine ⟨by decide +kernel, fun t ht => ?_⟩
  simp only [dat5, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end ThirteenThreefold.Control
