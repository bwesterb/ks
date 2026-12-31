import AnyDeletion.Main
import AnyDeletion.Signs
import OneCut.Examples

/-!
# Controls for 064j and 064k
-/

open scoped InnerProductSpace
open TriangleRules LinearRelations CosineField OneFailure SignField SevenPairs

namespace AnyDeletion

/-- **The hypotheses can be met**: a ray-critical system of at most 31 rays exists; each of its rays `v` has a deletion colouring `S`, and both theorems apply to it. -/
theorem instance_exists : ∃ (V : Type) (_ : Fintype V) (x : V → E), OneCut.RayCritical x ∧ Fintype.card V ≤ 31 ∧
    ∀ v, ∃ S, DeletionColouring (orthGraph x) S v ∧ 12 ≤ (reached x (insert v S)).ncard ∧ OneRoot (partField x S) (signField (partField x S) x S) := by
  obtain ⟨V, i, x, hc, n, -⟩ := OneCut.Examples.exists_critical
  refine ⟨V, i, x, hc, n, fun v => ?_⟩
  obtain ⟨S, d⟩ := exists_deletion hc v
  exact ⟨S, d, twelve hc d, signs_one_root hc.ks d le_rfl⟩

/-- **064k needs the deletion colouring**: for a set of rays that only has no right angles the degree can be 4 (the six rays of 049l). -/
theorem degree_four_without_deletion : Selection six Set.univ ∧ ¬OneRoot (partField six Set.univ) (signField (partField six Set.univ) six Set.univ) :=
  ⟨six_selection, fun h => by
    have := six_degree.2
    rcases h.degree with e | e <;> rw [this] at e <;> omega⟩

end AnyDeletion
