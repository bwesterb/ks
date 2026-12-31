import ThreeCuts.Data
import CommonMate.Examples

/-! The checks for the control of case 0, by the kernel. -/

set_option maxRecDepth 100000

open TwoThreefold hiding sides triples
open QuadrantSwitches.Examples (Z3 sys raysOK isRays)

namespace ThreeCuts.Control

open Place

/-- A colouring: no right angle in `c`, every base is met. -/
def colOK {n : ℕ} (D : Dat n) (c : Finset (Fin n)) : Prop := (∀ v ∈ c, ∀ w ∈ c, D.A v w = false) ∧ ∀ t ∈ D.B, ∃ v ∈ t, v ∈ c

theorem chk0 : Chk dat0 := by
  constructor
  case sub =>
    intro t ht
    simp only [dat0, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  all_goals decide +kernel
lemma ray0 : raysOK rays0 29 = true ∧ ∀ v w : Fin 29, QuadrantSwitches.Examples.ob rays0 v w = dat0.A v w := by constructor <;> decide +kernel
lemma colours0 : colOK dat0 col0 := by
  refine ⟨by decide +kernel, fun t ht => ?_⟩
  simp only [dat0, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end ThreeCuts.Control
