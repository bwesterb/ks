import StarFilling.Main
import SixResidual.Peres

/-! # Controls: the hypothesis can be met, and it is needed -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SevenApart SharedRays

namespace StarFilling.Examples

open Classical in
theorem mem_all {V : Type} [Fintype V] {x : V → E} {t : Finset V} : t ∈ SixResidual.allBases x ↔ (orthGraph x).IsNClique 3 t :=
  SimpleGraph.mem_cliqueFinset_iff

/-- **The hypothesis can be met**: the 33 rays of Peres with thirteen bases. -/
theorem met : System SixResidual.Peres.ray SixResidual.Peres.T13 := by
  have b : ∀ t ∈ SixResidual.Peres.T13, IsBase SixResidual.Peres.ray t := by
    intro t ht
    exact mem_all.1 (SixResidual.Peres.sharp_thirteen.1 ht)
  have r : IsRays SixResidual.Peres.ray := ⟨SixResidual.Peres.isKS.ne_zero, SixResidual.Peres.isKS.not_parallel⟩
  have u : Uncolourable SixResidual.Peres.ray SixResidual.Peres.T13 := by
    intro s hs
    obtain ⟨t, ht, h⟩ := SixResidual.Peres.sharp_thirteen.2.2.1 s (fun v hv w hw n => hs v hv w hw n)
    exact ⟨t, ht, h⟩
  exact ⟨r, b, u⟩

open Classical in
/-- So every four rays of it without a right angle are together in at most eleven of the thirteen bases. -/
theorem eleven {S : Finset (Fin 33)} (hS : Sel SixResidual.Peres.ray S) (h : S.card ≤ 4) :
    ∑ s ∈ S, mult SixResidual.Peres.T13 s ≤ 11 := by
  have := (multiplicities met hS).1 h
  rw [SixResidual.Peres.sharp_thirteen.2.2.2.1] at this; omega

open Classical in
/-- **Uncolourable is needed**: one base of that list, and one ray of another base that is not in it. -/
theorem uncol_needed : ∃ F : Finset (Finset (Fin 33)), (∀ t ∈ F, IsBase SixResidual.Peres.ray t) ∧
    ∃ S, Sel SixResidual.Peres.ray S ∧ S.card = 1 ∧ (missed F S).card = 1 := by
  refine ⟨{{0, 5, 24}}, ?_, {1}, ?_, rfl, ?_⟩
  · intro t ht
    rw [Finset.mem_singleton.1 ht]
    exact met.base _ (by decide +kernel)
  · intro a ha b hb n
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
    exact absurd (ha.trans hb.symm) n
  · have : missed ({{0, 5, 24}} : Finset (Finset (Fin 33))) {1} = {{0, 5, 24}} := by
      ext t; rw [mem_missed, Finset.mem_singleton]
      constructor
      · exact fun h => h.1
      · rintro rfl; refine ⟨rfl, ?_⟩; intro a ha h
        rw [Finset.mem_singleton.1 h] at ha; revert ha; decide
    rw [this]; rfl

end StarFilling.Examples
