import OrdinaryPairsExtend.Main

/-!
# The eighteen rays over the field of the square root of six (math-model 107za, sections 1 and 2): statements

`lists`, `contacts`: the nine lists and the right angles of 107za, section 1, as in M641. -/

open scoped InnerProductSpace
open Finset TriangleRules OrdinaryPairsExtend

namespace SqrtSixException

/-- **The exception exists and defeats eight lists**: eighteen different real rays with exactly the right angles `contacts`, such that an independent choice meets at most seven of the nine lists; seven are possible. -/
def Example : Prop := ∃ x : Fin 18 → E, BowTies.IsRays x ∧ (∀ a b, a < b → ((orthGraph x).Adj a b ↔ (a, b) ∈ contacts)) ∧
  (∀ I : Finset (Fin 18), (∀ a ∈ I, ∀ b ∈ I, ¬(orthGraph x).Adj a b) → #{j | ∃ v ∈ lists j, v ∈ I} ≤ 7) ∧
  ∃ I : Finset (Fin 18), (∀ a ∈ I, ∀ b ∈ I, ¬(orthGraph x).Adj a b) ∧ #{j | ∃ v ∈ lists j, v ∈ I} = 7

/-- The number `t = 2 + √6`, a root of `t² = 4t + 2`. -/
noncomputable def t : ℝ := 2 + Real.sqrt 6

/-- The coordinates `p + q t`, as pairs `(p, q)`. -/
def vec : Fin 18 → Fin 3 → ℤ × ℤ := ![![(1, 0), (-1, 0), (1, 0)], ![(1, 0), (1, 0), (-1, 0)], ![(-2, -1), (2, -1), (0, -2)], ![(1, 0), (1, 0), (1, 0)], ![(1, 1), (1, -1), (-2, 0)], ![(-1, 0), (1, 0), (1, 0)], ![(-2, -1), (-2, -3), (0, 2)], ![(0, 0), (1, 0), (-1, 0)], ![(0, 0), (1, 0), (1, 0)], ![(1, 0), (0, 0), (0, 0)], ![(1, 0), (0, 0), (1, 0)], ![(1, 0), (0, 0), (-1, 0)], ![(0, 0), (1, 0), (0, 0)], ![(1, 0), (-1, 0), (0, 0)], ![(0, 0), (0, 0), (1, 0)], ![(1, 0), (-1, 0), (0, 1)], ![(0, 1), (0, -1), (-2, 0)], ![(1, 0), (1, 0), (0, 0)]]

end SqrtSixException
