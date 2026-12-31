import ThreeCuts.Check0

/-! The checks for the control of case 1, by the kernel. -/

set_option maxRecDepth 100000

open TwoThreefold hiding sides triples
open QuadrantSwitches.Examples (Z3 sys raysOK isRays)

namespace ThreeCuts.Control

open Place

theorem chk1 : Chk dat1 := by
  constructor
  case sub =>
    intro t ht
    simp only [dat1, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  all_goals decide +kernel
lemma ray1 : raysOK rays1 29 = true ∧ ∀ v w : Fin 29, QuadrantSwitches.Examples.ob rays1 v w = dat1.A v w := by constructor <;> decide +kernel
lemma colours1 : colOK dat1 col1 := by
  refine ⟨by decide +kernel, fun t ht => ?_⟩
  simp only [dat1, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end ThreeCuts.Control
