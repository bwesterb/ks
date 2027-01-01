import MissThree.Main
import StarFilling.Examples
import SharedRays.Examples

/-! # Controls -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SevenApart SharedRays StarFilling

namespace MissThree.Examples

open Classical in
/-- **An instance**: in the list of Peres (33 rays, 13 bases, no colouring) four rays without a right angle are together in at most ten bases, three in at most nine. -/
theorem peres (h5 : FiveMissTwo) {S : Finset (Fin 33)} (hS : Sel SixResidual.Peres.ray S) :
    (S.card = 4 → ∑ s ∈ S, mult SixResidual.Peres.T13 s ≤ 10) ∧ (S.card = 3 → ∑ s ∈ S, mult SixResidual.Peres.T13 s ≤ 9) := by
  obtain ⟨h1, h2, -⟩ := sums h5 StarFilling.Examples.met hS
  rw [SixResidual.Peres.sharp_thirteen.2.2.2.1] at h1 h2
  exact ⟨fun c => by have := h2 c; omega, fun c => by have := h1 c; omega⟩

/-- **Uncolourable is needed**: four rays without a right angle and two bases, of which they miss just one. -/
theorem uncol_needed : ∃ F : Finset (Finset (Fin 30)), IsRays SharedRays.ex ∧ (∀ t ∈ F, IsBase SharedRays.ex t) ∧
    ∃ S, Sel SharedRays.ex S ∧ S.card = 4 ∧ (missed F S).card = 1 := by
  obtain ⟨h1, h2, -, h3, -⟩ := SharedRays.six_needed
  have sub : ({{0, 6, 7}, {4, 22, 23}} : Finset (Finset (Fin 30))) ⊆ SharedRays.exF := by decide +kernel
  refine ⟨{{0, 6, 7}, {4, 22, 23}}, h1, fun t ht => h2 t (sub ht), {0, 1, 2, 3}, ?_, by decide, ?_⟩
  · have sb : ({0, 1, 2, 3} : Finset (Fin 30)) ⊆ SharedRays.centres := by decide
    exact fun a ha b hb n => h3 a (sb ha) b (sb hb) n
  · have : missed ({{0, 6, 7}, {4, 22, 23}} : Finset (Finset (Fin 30))) {0, 1, 2, 3} = {{4, 22, 23}} := by
      ext t; rw [mem_missed, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, h⟩
        · exact absurd (by decide) (h 0 (by decide))
        · rfl
      · rintro rfl; exact ⟨Or.inr rfl, by decide⟩
    rw [this]; rfl

/-- **The numbers of 096b, section 2 occur**: the conditions of `slopes_two` can be met. -/
theorem slopes_met : ∃ p q α e m : ℝ, 0 < p ∧ 0 < q ∧ 1 < α ∧ 1 < e ∧ p * m = -(α * q) ∧ (1 + p ^ 2 + q ^ 2) * (1 + α / p ^ 2 + e / q ^ 2) = α * e :=
  ⟨1, 1, 4, 15, -4, by norm_num⟩

end MissThree.Examples
