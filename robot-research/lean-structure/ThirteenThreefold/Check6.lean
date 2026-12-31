import ThirteenThreefold.Check5

/-! The checks for the control of case F, by the kernel. -/

set_option maxRecDepth 100000

open TwoThreefold hiding sides triples
open QuadrantSwitches.Examples (Z3 sys raysOK isRays)

namespace ThirteenThreefold.Control

open Place

theorem chk6 : Chk dat6 := by
  constructor
  case sub =>
    intro t ht
    simp only [dat6, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  all_goals decide +kernel
lemma ray6 : raysOK rays6 30 = true ∧ ∀ v w : Fin 30, QuadrantSwitches.Examples.ob rays6 v w = dat6.A v w := by constructor <;> decide +kernel
lemma colours6 : colOK dat6 col6 := by
  refine ⟨by decide +kernel, fun t ht => ?_⟩
  simp only [dat6, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end ThirteenThreefold.Control
