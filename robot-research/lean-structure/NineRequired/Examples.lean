import NineRequired.Main
import CapCircles.Examples

/-!
# Controls
-/

open TriangleRules Exchange Exchange.Examples CapCircles

namespace NineRequired.Examples

/-- **The hypotheses can be met.**  A list of 22 bases that force a ray to 0. -/
theorem met : ∃ (x : Fin 64 → E) (F : Finset (Finset (Fin 64))), Cutting.IsRays x ∧ (∀ t ∈ F, IsBase x t ∧ 0 ∉ t) ∧
    Cutting.Forces x F 0 ∧ F.card = 22 := by
  obtain ⟨x, F, h1, h2, h3, h4, h5, _⟩ := CapCircles.Examples.cover22
  exact ⟨x, F, h1, h2, h3, h5⟩

/-- **The number cannot be raised at will**: a forced 0 does not need 23 bases. -/
theorem not_23 : ¬Cutting.BasePrice 23 := fun h => by
  obtain ⟨x, F, h1, h2, h3, h5⟩ := met
  have := h x 0 F h1 h2 h3
  omega

/-- **The triples must be bases**: one empty "base" forces everything. -/
theorem bases_needed : Cutting.Forces Cutting.Examples.axes (({∅} : Finset (Finset (Fin 3))) : Set (Finset (Fin 3))) 0 ∧
    ({∅} : Finset (Finset (Fin 3))).card = 1 :=
  ⟨fun _ _ _ => ⟨∅, by simp, fun _ h => absurd h (by simp)⟩, rfl⟩

/-- **The sign search does not refuse everything**: with one full triple fewer each of the rows A, B, C, D has
matrices that it accepts. -/
theorem search_finds : refute 3 3 (arr3 0 0 0) = false ∧ refute 3 4 (arr3 4 0 0) = false ∧
    refute 4 2 (arr4 4 0 0 0 0 1) = false ∧ refute 4 3 (arr4 4 0 0 0 0 5) = false := by decide +kernel

/-- **The test of the tables refuses** a chance that is too good by 3 in 10^11. -/
theorem table_refuses : table3.knotsOK (89418754550 + 3) 88546262452 485674784 = false ∧
    table4.knotsOK 89000341586 (88788620592 + 3) 445812166 = false ∧ table5.knotsOK 87405088695 89216867955 (314758474 - 1) = false := by
  decide +kernel

end NineRequired.Examples
