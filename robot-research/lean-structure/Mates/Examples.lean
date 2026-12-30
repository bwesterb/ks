import Mates.Main
import Mates.Area
import ThreeLoose.Examples

/-!
# Uses and controls

* `more_shapes`: other shapes: 30 for five loose bases and three bow-ties (30 rays, 11 bases).
* `table_two`: for two neighbours per ray Theorem C is the exact value `best` of `Polygon`.
* `d_one`: with one neighbour `Q*` is larger than the regular polygon.
* `uncolourable_needed`: without "no colouring" the count is false.
-/

open scoped InnerProductSpace
open Classical TriangleRules

namespace Mates

/-- Five loose bases and three bow-ties: at least 30 extra right angles. -/
theorem more_shapes {V : Type} [Fintype V] {x : V → E} (h : IsKS x) {L : Fin 5 → Fin 3 → V}
    {W : Fin 3 → Fin 5 → V} (hP : ThreeLoose.Pieces x L W) :
    30 ≤ ThreeLoose.numExtra (orthGraph x) := by
  have := extra_ge h hP
  omega

/-- With eleven bases (of the kind `Stars`) there are at least as many extra right angles as rays. -/
theorem eleven {V : Type} [Fintype V] {x : V → E} (h : IsKS x) (hS : Stars x)
    (hT : ((orthGraph x).cliqueFinset 3).card = 11) :
    Fintype.card V ≤ ThreeLoose.numExtra (orthGraph x) := by
  have := count h hS
  omega

theorem table_two : 1 - ∑ _i : Fin 3, Qstar 2 = Polygon.best := by
  rw [← Polygon.two_q, show Qstar 2 = Polygon.q 4 from Qstar_even 1]
  simp

/-- `Q*(1) = 0.3177…`; the regular polygon with 6 sides has `q 3 = 0.3098…` -/
theorem d_one : Qstar 1 = 1 / 6 + (1 - Polygon.best) / 6 := by
  rw [Qstar_eq, show 1 / 2 = 0 from rfl, show 1 - 0 = 1 from rfl, s_zero, s_one]

theorem d_one' : 0.3177 < Qstar 1 := by
  rw [d_one]; linarith [Polygon.number.2]

/-- Without "no colouring" the count is false: one loose base and one bow-tie on 8 rays. -/
theorem uncolourable_needed : ∃ (x : Fin 8 → E) (L : Fin 1 → Fin 3 → Fin 8)
    (W : Fin 1 → Fin 5 → Fin 8), BowTies.IsRays x ∧ ThreeLoose.Pieces x L W ∧ Stars x ∧
    ¬33 ≤ 1 + ThreeLoose.numExtra (orthGraph x) := by
  obtain ⟨x, L, W, hx, hP, -⟩ := ThreeLoose.Examples.uncolourable_needed
  refine ⟨x, L, W, hx, hP, stars_of_pieces hx hP, ?_⟩
  have h : ThreeLoose.numExtra (orthGraph x) ≤ (Fintype.card (Fin 8)).choose 2 :=
    SimpleGraph.card_edgeFinset_le_card_choose_two
  have e : (Fintype.card (Fin 8)).choose 2 = 28 := by decide
  omega

end Mates
