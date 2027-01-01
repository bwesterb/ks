import EightOffFrame.Main
import NineOff.Examples

/-! # Controls: the 33 rays of Peres -/

open scoped InnerProductSpace
open TriangleRules
open TwoThreefold (bases mul)
open NineOff (numB avoid)

namespace EightOffFrame.Examples

open SixResidual.Peres in
/-- The bound on the number of rays is needed: at 33 rays a frame can leave just six bases. -/
theorem order_needed : ¬∀ {V : Type} [Fintype V] (x : V → E), IsKS x → Fintype.card V ≤ 33 → ∀ e : Fin 3 → E, Orthonormal ℝ e → 8 ≤ (avoid x e).card := by
  intro H
  obtain ⟨h1, h2, -, h3, h4⟩ := NineOff.Examples.order_needed
  have := H ray h1 h2.le frame h3
  omega

/-- The profiles of the table: exactly these multiplicities are left by the counts of section 1 (a present frame: `a + b + c = T - 5`, `a ≤ T - 9`, `2 T + 2 ≤ N ≤ 30`,
all multiplicities at least 1, at most three through 13 bases, at least two at 14 bases). -/
theorem profiles : ((Finset.Icc 12 14 ×ˢ Finset.Icc 1 5 ×ˢ Finset.Icc 1 5 ×ˢ Finset.Icc 1 5).filter fun (q : ℕ × ℕ × ℕ × ℕ) => q.2.1 + q.2.2.1 + q.2.2.2 + 5 = q.1 ∧
    q.2.2.1 ≤ q.2.1 ∧ q.2.2.2 ≤ q.2.2.1 ∧ (q.1 ≤ 13 → q.2.1 ≤ 3) ∧ (q.1 = 14 → 2 ≤ q.2.2.2)) =
    {(12, 3, 3, 1), (12, 3, 2, 2), (13, 3, 3, 2), (14, 3, 3, 3), (14, 4, 3, 2), (14, 5, 2, 2)} := by decide +kernel

end EightOffFrame.Examples
