import FourStarts.Graph
import FourStarts.Table
import FourStarts.Statement

/-!
# Four starting rays with eleven bases on 29 or 30 rays (math-model 034f): the theorem

`four`: the theorem.  `four_critical`: all right angles and all bases, every ray needed.  `four_smallest`: a
Kochen-Specker system with the smallest number of rays.
-/

open scoped InnerProductSpace

namespace FourStarts

open Classical TriangleRules NoFourfold SevenStarts SixStarts FiveStarts

/-- **The theorem for the graph**: `G` in space, `Rich`, without a colouring, 29 or 30 vertices, eleven triangles. -/
theorem four_graph {V : Type} [Fintype V] {G : SimpleGraph V} {x : V → E} (hx : TakeOver.Position G x) (hG : Rich G)
    (hN : NoSquare G) (hU : GraphUncolourable G (G.cliqueFinset 3))
    (hn : Fintype.card V = 29 ∨ Fintype.card V = 30) (hT : (G.cliqueFinset 3).card = 11) {B : Finset V}
    (hB : G.IsNClique 3 B) : ∃ D : Finset V, D.card ≤ 4 ∧ (∀ v ∈ D, Interior G B v) ∧
      ∀ v, Built G (B ∪ D : Set V) v :=
  four_graph_of all_facts small_facts hx hG hN hU hn hT hB

/-- **At most four further starting rays, all interior** (math-model 034f). -/
theorem four : FourTheorem := by
  intro V _ x H T hx hH hT hn h11 B hB
  obtain ⟨b, -⟩ := Finset.card_pos.1 (by rw [hB.card_eq]; norm_num : 0 < B.card)
  have : Nonempty V := ⟨b⟩
  rw [baseCount_eq] at h11
  obtain ⟨D, h1, h2, h3⟩ := four_graph (position hx) (hT.rich.mono hH) (noSquare hx) (uncol_mono hT hH) hn h11 hB
  exact ⟨D, h1, fun v hv => (interior_iff hB).1 (h2 v hv), h3⟩

/-- All right angles and all bases, every ray needed. -/
theorem four_critical {V : Type} [Fintype V] (x : V → E) (hx : BowTies.IsRays x)
    (h : Critical (orthGraph x)) (hn : Fintype.card V = 29 ∨ Fintype.card V = 30) (h11 : baseCount x = 11)
    (B : Finset V) (hB : (orthGraph x).IsNClique 3 B) : ∃ D : Finset V, D.card ≤ 4 ∧
      (∀ v ∈ D, ∀ b ∈ B, ⟪x v, x b⟫_ℝ ≠ 0) ∧ ∀ v, Built (orthGraph x) (B ∪ D : Set V) v :=
  four x _ _ hx le_rfl (listed_of_critical h) hn h11 B hB

/-- A Kochen-Specker system with the smallest number of rays. -/
theorem four_smallest {V : Type} [Fintype V] (x : V → E) (h : IsSmallestKS x)
    (hn : Fintype.card V = 29 ∨ Fintype.card V = 30) (h11 : baseCount x = 11) (B : Finset V)
    (hB : (orthGraph x).IsNClique 3 B) : ∃ D : Finset V, D.card ≤ 4 ∧
      (∀ v ∈ D, ∀ b ∈ B, ⟪x v, x b⟫_ℝ ≠ 0) ∧ ∀ v, Built (orthGraph x) (B ∪ D : Set V) v :=
  four_critical x ⟨h.ks.ne_zero, h.ks.not_parallel⟩ h.critical hn h11 B hB

end FourStarts
