import LargePairs.Main
import NineOff.Examples

/-! # Controls: the 33 rays of Peres with their sixteen bases -/

open scoped InnerProductSpace
open TriangleRules
open TwoThreefold (bases mul)
open NineOff (numB)

namespace LargePairs.Examples

/-- The thresholds are consistent: the five pairs of multiplicities are exactly those with `T = p + q + 6`, `p ≤ T - 9`, `p ≤ 5`, except `(4, 3)` at thirteen bases. -/
theorem profiles : ((Finset.Icc 1 5 ×ˢ Finset.Icc 1 5).filter fun q : ℕ × ℕ => q.2 ≤ q.1 ∧ q.1 + 9 ≤ q.1 + q.2 + 6) = {(3, 3), (4, 3), (4, 4), (5, 3), (5, 4), (5, 5)} := by
  decide +kernel

/-- The count (1) by 037b: at most 22 rays are left in every case but the threefold centre of (5,3). -/
theorem left : (∀ q ∈ ({4, 5} : Finset ℕ), 30 ≤ 2 * q + 22) ∧ 28 ≤ 2 * 3 + 22 ∧ ¬30 ≤ 2 * 3 + 22 := by decide

open SixResidual.Peres in
/-- At 33 rays: two rays at a right angle that only eight of the sixteen bases miss are possible, and some pair reaches `r(u) + r(v) = 8 = T - 8`; so the bound `T - 7` is not
far from the truth there. -/
theorem peres : numB ray = 16 ∧ ∃ u v, u ≠ v ∧ mul (orthGraph ray) u + mul (orthGraph ray) v = 8 := by
  have b : ∀ t, t ∈ bases (orthGraph ray) ↔ t ∈ T16 := fun t => by rw [NineOff.Examples.mem_bases', allBases_eq]
  obtain ⟨h1, h2, -⟩ := NineOff.Examples.of_list b
  have h3 : ∃ u v : Fin 33, u ≠ v ∧ (T16.filter fun t => u ∈ t).card + (T16.filter fun t => v ∈ t).card = 8 := by decide +kernel
  refine ⟨by rw [h1]; decide +kernel, ?_⟩
  obtain ⟨u, v, n, e⟩ := h3
  refine ⟨u, v, n, ?_⟩
  rw [h2, h2, ← e]; congr <;> exact Subsingleton.elim _ _

end LargePairs.Examples
