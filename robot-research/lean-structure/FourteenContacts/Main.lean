import FourteenContacts.Section5

/-!
# Fourteen different contacts: main theorems (math-model 056bp45)

READ THIS.  No theorem here has a hypothesis.
* `fourteen_or_sixteen`: nine different bases with `J = 31` and `J ≤ 25` on every eight have `E ≥ 16`, or `E = 14` and they are the figure of section 5.
* `every_figure_ok`: every such figure has `J = 31`, `J ≤ 25` on every eight and `E = 14`.
* `product_obstruction_ok`: section 3 by itself.
-/

open scoped InnerProductSpace
open Classical TriangleRules SevenAndThree StrongLinks Finset

namespace FourteenContacts

theorem fourteen_or_sixteen : FourteenOrSixteen := fun V x e h => by
  rcases normal h with h6 | ⟨-, σ, X, Y, Z, N⟩
  · exact .inl h6
  · obtain ⟨f, σ', F, G⟩ := figure_of h.bases N
    exact .inr ⟨(every_figure V x e f σ' h.bases F G).2, f, σ', F, G⟩

theorem every_figure_ok : EveryFigure := every_figure

theorem product_obstruction_ok : ProductObstruction := product_obstruction

/-- 15 does not occur, and less than 14 does not. -/
theorem not_fifteen {V : Type} {x : V → E} {e : Fin 9 → Fin 3 → V} (h : Extreme x e) : (contacts x e).card ≠ 15 ∧ 14 ≤ (contacts x e).card := by
  rcases fourteen_or_sixteen V x e h with k | ⟨k, -⟩ <;> omega

end FourteenContacts
