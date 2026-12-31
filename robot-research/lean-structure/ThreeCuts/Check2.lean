import ThreeCuts.Check0

/-! The checks for the control of case 2, by the kernel. -/

set_option maxRecDepth 100000

open TwoThreefold hiding sides triples
open QuadrantSwitches.Examples (Z3 sys raysOK isRays)

namespace ThreeCuts.Control

open Place

theorem chk2 : Chk dat2 := by
  constructor
  case sub =>
    intro t ht
    simp only [dat2, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  all_goals decide +kernel
lemma ray2 : raysOK rays2 30 = true ∧ ∀ v w : Fin 30, QuadrantSwitches.Examples.ob rays2 v w = dat2.A v w := by constructor <;> decide +kernel
lemma colours2 : colOK dat2 col2 := by
  refine ⟨by decide +kernel, fun t ht => ?_⟩
  simp only [dat2, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end ThreeCuts.Control
