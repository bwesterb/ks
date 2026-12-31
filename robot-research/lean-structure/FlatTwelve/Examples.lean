import FlatTwelve.Data

/-!
# Controls

* `rules_met₂`, `rules_met₃`: for `b = 2` and for `b = 3` an explicit incidence structure on 29 rays with exactly twelve bases satisfies ALL rules of the search
  (two ordinary mates of `X`, fifteen interior rays, whole numbers in place of the logarithms) and has a colouring.  So `Rules` is not contradictory, and in
  both searches the condition "no colouring" cannot be left out (`colouring_needed`).
* That "no colouring" does not contradict the rules of the frame is `ThreeWings.geometry_met` (the 31 rays of Conway and Kochen).
There is no control for the hypothesis `Twelve x` with 29 rays: no such family is known, and it is the aim of these texts to exclude them.
-/

set_option maxRecDepth 100000

open TriangleRules (GraphUncolourable)
open TwoThreefold

namespace FlatTwelve.Control

theorem chk₂ : Chk dat2 2 := by
  constructor
  case sub | degrees | rule_B | single | best | widest =>
    intro t ht
    simp only [dat2, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  all_goals decide +kernel

theorem chk₃ : Chk dat3 3 := by
  constructor
  case sub | degrees | rule_B | single | best | widest =>
    intro t ht
    simp only [dat3, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  all_goals decide +kernel

/-- A set without an edge that meets every base shows that there is a colouring. -/
theorem coloured {n b : ℕ} {D : Dat n} (H : Chk D b) (c : Finset (Fin n)) (h1 : ∀ v ∈ c, ∀ w ∈ c, D.A v w = false) (h2 : ∀ t ∈ D.B, ∃ v ∈ t, v ∈ c) :
    ¬GraphUncolourable (graph H) (bases (graph H)) := fun hU => by
  obtain ⟨t, ht, m⟩ := hU {v | v ∈ c} fun v hv w hw o => by
    have o : D.A v w = true := o
    rw [h1 v hv w hw] at o; cases o
  rw [bases_eq] at ht
  obtain ⟨v, h1, h2⟩ := h2 t ht
  exact m v h1 h2

/-- **All rules can be met for `b = 2`**, by a structure with a colouring. -/
theorem rules_met₂ : ∃ (G : SimpleGraph (Fin 29)) (place : Fin 29 → Place) (p : Fin 3 → Fin 29) (l : Fin 3 → Fin 29 → ℝ),
    Rules G place p l 29 2 2 15 ∧ ¬GraphUncolourable G (bases G) :=
  ⟨graph chk₂, _, _, _, rules chk₂, coloured chk₂ col2 (by decide +kernel) (by
    intro t ht
    simp only [dat2, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel)⟩

/-- **All rules can be met for `b = 3`**, by a structure with a colouring. -/
theorem rules_met₃ : ∃ (G : SimpleGraph (Fin 29)) (place : Fin 29 → Place) (p : Fin 3 → Fin 29) (l : Fin 3 → Fin 29 → ℝ),
    Rules G place p l 29 2 3 15 ∧ ¬GraphUncolourable G (bases G) :=
  ⟨graph chk₃, _, _, _, rules chk₃, coloured chk₃ col3 (by decide +kernel) (by
    intro t ht
    simp only [dat3, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel)⟩

/-- **"No colouring" cannot be left out of the two searches.** -/
theorem colouring_needed : ∀ b, b = 2 ∨ b = 3 →
    ¬∀ {V : Type} [Fintype V] (G : SimpleGraph V) (place : V → Place) (p : Fin 3 → V) (l : Fin 3 → V → ℝ), ¬Rules G place p l 29 2 b 15 := by
  rintro b (rfl | rfl) h
  · obtain ⟨G, place, p, l, R, -⟩ := rules_met₂; exact h G place p l R
  · obtain ⟨G, place, p, l, R, -⟩ := rules_met₃; exact h G place p l R

end FlatTwelve.Control
