import OrdinaryInteriors.Data

/-!
# Controls

* `rules_met₀`, `rules_met₁`, `rules_met₂`: with no, one and two ordinary interiors an explicit incidence structure on 29 rays with exactly twelve bases satisfies ALL rules
  of the search (whole numbers in place of the logarithms) and has a colouring.  So `Rules` is not contradictory, and in the searches the condition "no
  colouring" cannot be left out (`colouring_needed`).
* `remaining_stay` (in `Lists.lean`): the 33 remaining lines do not fall by the theorem, at any base; `fall1`, `fall2`: the entries 1 and 2 of the table are exact.
* That "no colouring" does not contradict the rules of the frame is `ThreeWings.geometry_met` (the 31 rays of Conway and Kochen).
There is no control for the hypothesis `FlatSystem x`: no uncolourable family of at most thirty rays is known.
-/

set_option maxRecDepth 100000

open TriangleRules (GraphUncolourable)
open TwoThreefold

namespace OrdinaryInteriors.Control

theorem chk₀ : Chk dat0 0 := by
  constructor
  case sub | degrees | rule_B =>
    intro t ht
    simp only [dat0, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  all_goals decide +kernel

theorem chk₁ : Chk dat1 1 := by
  constructor
  case sub | degrees | rule_B =>
    intro t ht
    simp only [dat1, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  all_goals decide +kernel

theorem chk₂ : Chk dat2 2 := by
  constructor
  case sub | degrees | rule_B =>
    intro t ht
    simp only [dat2, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  all_goals decide +kernel

/-- A set without an edge that meets every base shows that there is a colouring. -/
theorem coloured {n k : ℕ} {D : Dat n} (H : Chk D k) (c : Finset (Fin n)) (h1 : ∀ v ∈ c, ∀ w ∈ c, D.A v w = false) (h2 : ∀ t ∈ D.B, ∃ v ∈ t, v ∈ c) :
    ¬GraphUncolourable (graph H) (bases (graph H)) := fun hU => by
  obtain ⟨t, ht, m⟩ := hU {v | v ∈ c} fun v hv w hw o => by
    have o : D.A v w = true := o
    rw [h1 v hv w hw] at o; cases o
  rw [bases_eq] at ht
  obtain ⟨v, h1, h2⟩ := h2 t ht
  exact m v h1 h2

/-- **All rules can be met without ordinary interiors**, by a structure with a colouring. -/
theorem rules_met₀ : ∃ (G : SimpleGraph (Fin 29)) (place : Fin 29 → Place) (p : Fin 3 → Fin 29) (l : Fin 3 → Fin 29 → ℝ),
    Rules G place p l 29 0 ∧ ¬GraphUncolourable G (bases G) :=
  ⟨graph chk₀, _, _, _, rules chk₀, coloured chk₀ col0 (by decide +kernel) (by
    intro t ht
    simp only [dat0, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel)⟩

/-- **All rules can be met with one ordinary interior**, by a structure with a colouring. -/
theorem rules_met₁ : ∃ (G : SimpleGraph (Fin 29)) (place : Fin 29 → Place) (p : Fin 3 → Fin 29) (l : Fin 3 → Fin 29 → ℝ),
    Rules G place p l 29 1 ∧ ¬GraphUncolourable G (bases G) :=
  ⟨graph chk₁, _, _, _, rules chk₁, coloured chk₁ col1 (by decide +kernel) (by
    intro t ht
    simp only [dat1, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel)⟩

/-- **All rules can be met with two ordinary interiors**, by a structure with a colouring. -/
theorem rules_met₂ : ∃ (G : SimpleGraph (Fin 29)) (place : Fin 29 → Place) (p : Fin 3 → Fin 29) (l : Fin 3 → Fin 29 → ℝ),
    Rules G place p l 29 2 ∧ ¬GraphUncolourable G (bases G) :=
  ⟨graph chk₂, _, _, _, rules chk₂, coloured chk₂ col2 (by decide +kernel) (by
    intro t ht
    simp only [dat2, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel)⟩

/-- **"No colouring" cannot be left out of the searches at order 29.** -/
theorem colouring_needed : ∀ k, k = 0 ∨ k = 1 ∨ k = 2 →
    ¬∀ {V : Type} [Fintype V] (G : SimpleGraph V) (place : V → Place) (p : Fin 3 → V) (l : Fin 3 → V → ℝ), ¬Rules G place p l 29 k := by
  rintro k (rfl | rfl | rfl) h
  · obtain ⟨G, place, p, l, R, -⟩ := rules_met₀; exact h G place p l R
  · obtain ⟨G, place, p, l, R, -⟩ := rules_met₁; exact h G place p l R
  · obtain ⟨G, place, p, l, R, -⟩ := rules_met₂; exact h G place p l R

end OrdinaryInteriors.Control
