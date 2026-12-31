import ThreeCuts.Check0

/-! The checks for the control of case 3, by the kernel. -/

set_option maxRecDepth 100000

open TwoThreefold hiding sides triples
open QuadrantSwitches.Examples (Z3 sys raysOK isRays)

namespace ThreeCuts.Control

open Place

theorem chk3 : Chk dat3 := by
  constructor
  case sub =>
    intro t ht
    simp only [dat3, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  all_goals decide +kernel
lemma ray3 : raysOK rays3 30 = true ∧ ∀ v w : Fin 30, QuadrantSwitches.Examples.ob rays3 v w = dat3.A v w := by constructor <;> decide +kernel
lemma colours3 : colOK dat3 col3 := by
  refine ⟨by decide +kernel, fun t ht => ?_⟩
  simp only [dat3, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end ThreeCuts.Control
