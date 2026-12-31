import ThirteenThreefold.Check6

/-! The checks for the control of case G, by the kernel. -/

set_option maxRecDepth 100000

open TwoThreefold hiding sides triples
open QuadrantSwitches.Examples (Z3 sys raysOK isRays)

namespace ThirteenThreefold.Control

open Place

theorem chk7 : Chk dat7 := by
  constructor
  case sub =>
    intro t ht
    simp only [dat7, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  all_goals decide +kernel
lemma ray7 : raysOK rays7 30 = true ∧ ∀ v w : Fin 30, QuadrantSwitches.Examples.ob rays7 v w = dat7.A v w := by constructor <;> decide +kernel
lemma colours7 : colOK dat7 col7 := by
  refine ⟨by decide +kernel, fun t ht => ?_⟩
  simp only [dat7, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end ThirteenThreefold.Control
