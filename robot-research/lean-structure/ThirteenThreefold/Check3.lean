import ThirteenThreefold.Data
import CommonMate.Examples

/-! The checks for the control of case C, by the kernel. -/

set_option maxRecDepth 100000

open TwoThreefold hiding sides triples
open QuadrantSwitches.Examples (Z3 sys raysOK isRays)

namespace ThirteenThreefold.Control

open Place

/-- A colouring: no right angle in `c`, every base is met. -/
def colOK {n : ℕ} (D : Dat n) (c : Finset (Fin n)) : Prop := (∀ v ∈ c, ∀ w ∈ c, D.A v w = false) ∧ ∀ t ∈ D.B, ∃ v ∈ t, v ∈ c

theorem chk3 : Chk dat3 := by
  constructor
  case sub =>
    intro t ht
    simp only [dat3, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  all_goals decide +kernel
lemma ray3 : raysOK rays3 29 = true ∧ ∀ v w : Fin 29, QuadrantSwitches.Examples.ob rays3 v w = dat3.A v w := by constructor <;> decide +kernel
lemma colours3 : colOK dat3 col3 := by
  refine ⟨by decide +kernel, fun t ht => ?_⟩
  simp only [dat3, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end ThirteenThreefold.Control
