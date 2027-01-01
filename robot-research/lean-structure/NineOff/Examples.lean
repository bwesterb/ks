import NineOff.Thirteen
import StarFilling.Examples

/-! # Controls: the 33 rays of Peres with their sixteen bases -/

open scoped InnerProductSpace
open TriangleRules
open TwoThreefold (bases mul)

namespace NineOff.Examples

open Classical in
/-- Multiplicities from a list of bases. -/
theorem of_list {V : Type} [Fintype V] {x : V → E} {T : Finset (Finset V)} (h : ∀ t, t ∈ bases (orthGraph x) ↔ t ∈ T) :
    numB x = T.card ∧ (∀ v, mul (orthGraph x) v = (T.filter fun t => v ∈ t).card) ∧
      ∀ s, ((bases (orthGraph x)).filter fun t => Disjoint t s).card = (T.filter fun t => Disjoint t s).card := by
  have e : bases (orthGraph x) = T := Finset.ext h
  refine ⟨by rw [numB, e], fun v => by rw [mul_eq, e], fun s => by rw [e]⟩

open Classical in
theorem mem_bases' {V : Type} [Fintype V] {x : V → E} {t : Finset V} : t ∈ bases (orthGraph x) ↔ t ∈ SixResidual.allBases x := by
  rw [StarFilling.Examples.mem_all, bases, SimpleGraph.mem_cliqueFinset_iff]

open Classical in
theorem avoid_list {V : Type} [Fintype V] {x : V → E} {T A : Finset (Finset V)} {e : Fin 3 → E} (h : SixResidual.allBases x = T)
    (hA : ∀ t, t ∈ A ↔ t ∈ T ∧ ∀ v ∈ t, ¬OnAxis x e v) : numB x = T.card ∧ (avoid x e).card = A.card := by
  have b : ∀ t, t ∈ bases (orthGraph x) ↔ t ∈ T := fun t => by rw [mem_bases', h]
  exact ⟨(of_list b).1, congrArg _ (Finset.ext fun t => by rw [avoid, Finset.mem_filter, b, hA])⟩

open SixResidual.Peres in
/-- **The bound on the order is needed**: 33 rays without a colouring and with sixteen bases, and an orthogonal frame that only six bases avoid. -/
theorem order_needed : IsKS ray ∧ Fintype.card (Fin 33) = 33 ∧ numB ray = 16 ∧ Orthonormal ℝ frame ∧ (avoid ray frame).card = 6 := by
  have key : ∀ v i, (∀ j, j ≠ i → od (axis j) v = true) → v = axis i := by decide +kernel
  have own : ∀ i j, j ≠ i → ⟪frame j, ray (axis i)⟫_ℝ = 0 := fun i j n => frame_orthonormal.2 n
  obtain ⟨h1, h2⟩ := avoid_list (x := ray) (e := frame) (A := T16.filter fun t => ∀ i, axis i ∉ t) allBases_eq (by
    intro t
    rw [Finset.mem_filter]
    refine and_congr_right fun _ => ⟨fun h v hv o => ?_, fun h i hi => h _ hi ⟨i, own i⟩⟩
    obtain ⟨i, hi⟩ := o
    exact h i (by rw [← key v i fun j hj => orth.1 (hi j hj)]; exact hv))
  exact ⟨isKS, by simp, h1.trans count.1, frame_orthonormal, h2.trans count.2.2.1⟩

end NineOff.Examples
