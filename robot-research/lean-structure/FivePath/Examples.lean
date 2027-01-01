import FivePath.DataC
import FivePath.Falls

/-!
# Controls

* `rules_met`: right angles for the twelve bases of line 33 that satisfy ALL rules, with whole numbers for the logarithms, and have a colouring.  So the rules are not contradictory, and "no colouring" cannot be left out of the
  search (`colouring_needed`).
* `shape_met`: the list has the graph of the text.
-/

set_option maxRecDepth 100000

open TriangleRules (GraphUncolourable)
open TwoThreefold

namespace FivePath.Control

theorem chk : Chk dat := by
  constructor
  case sub | degrees | rule_B =>
    intro t ht
    simp only [Dat.B, list33, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  all_goals decide +kernel

/-- A set without a right angle that meets every base shows that there is a colouring. -/
theorem coloured : ¬GraphUncolourable (graph chk) (bases (graph chk)) := fun hU => by
  obtain ⟨t, ht, m⟩ := hU {v | v ∈ col} fun v hv w hw o => by
    have o : dat.A v w = true := o
    have h1 : ∀ v, v ∈ col → ∀ w, w ∈ col → dat.A v w = false := by decide +kernel
    rw [h1 v hv w hw] at o; cases o
  rw [bases_eq] at ht
  have h2 : (list33.all fun t => (List.finRange 29).any fun v => decide (v ∈ t) && decide (v ∈ col)) = true := by decide +kernel
  obtain ⟨v, -, h⟩ := List.any_eq_true.1 (List.all_eq_true.1 h2 t (List.mem_toFinset.1 ht))
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  exact m v h.1 h.2

/-- **All rules can be met**, by a graph with a colouring. -/
theorem rules_met : ∃ (G : SimpleGraph (Fin 29)) (place : Fin 29 → Place) (l : Fin 3 → Fin 29 → ℝ), Rules G place l ∧ ¬GraphUncolourable G (bases G) := ⟨graph chk, _, _, rules chk, coloured⟩

/-- So "no colouring" is needed: the rules alone are not contradictory. -/
theorem colouring_needed : ¬∀ (G : SimpleGraph (Fin 29)) (place : Fin 29 → Place) (l : Fin 3 → Fin 29 → ℝ), ¬Rules G place l := fun h => by
  obtain ⟨G, place, l, R, -⟩ := rules_met
  exact h G place l R

/-- This graph falls under one of the 42,809 forms, as `start_of_rules` says. -/
theorem start_met : ∃ f g : Form, Describes dat.place f ∧ g ∈ starts ∧ Same g f := start_of_rules (rules chk)

/-- **The list has the graph of the text**: number the bases in the order `A, U, F, V, B`, the three pairs, the isolated base; two are joined in `shape` exactly if they are different and share a ray. -/
theorem shape_met : ∀ a b : Fin 12, (a.val, b.val) ∈ [(0, 1), (1, 0), (1, 2), (2, 1), (2, 3), (3, 2), (3, 4), (4, 3), (5, 6), (6, 5), (7, 8), (8, 7), (9, 10), (10, 9)] ↔
    a ≠ b ∧ ∃ v, v ∈ list33.getD (([3, 1, 0, 2, 4, 5, 6, 7, 8, 9, 10, 11] : List ℕ).getD a 0) ∅ ∧ v ∈ list33.getD (([3, 1, 0, 2, 4, 5, 6, 7, 8, 9, 10, 11] : List ℕ).getD b 0) ∅ := by decide +kernel

end FivePath.Control
