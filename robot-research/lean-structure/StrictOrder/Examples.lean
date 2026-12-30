import StrictOrder.Main
import StrictOrder.Force22

/-!
# Controls

* `ten`: a graph with 10 vertices and 15 edges (three triangles) with a closed walk of three arrows.  It has no
  embedding (`ten_not`), but nonzero vectors with all its right angles do exist if two vertices may share a line
  (`ten_vectors`): "different rays" cannot be left out of `noCycle`.
* `Force22.force22`: the hypotheses of `oneUntouched` can be met (22 bases, one untouched).
* `force22_ten`: `oneUntouched` applied to it.
-/

open scoped InnerProductSpace
open TriangleRules

namespace StrictOrder

/-- `v = 0`; `1, 2, 3` its neighbours; triangles `1 5 6`, `2 7 8`, `3 9 4`; and `4 5`, `6 7`, `8 9`. -/
def tenAdj (i j : Fin 10) : Bool :=
  [(0, 1), (0, 2), (0, 3), (1, 5), (1, 6), (5, 6), (2, 7), (2, 8), (7, 8), (3, 9), (3, 4), (4, 9), (4, 5), (6, 7),
    (8, 9)].any fun p => (p.1 == i.val && p.2 == j.val) || (p.1 == j.val && p.2 == i.val)

def ten : SimpleGraph (Fin 10) where
  Adj i j := tenAdj i j = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel ten.Adj := fun i j => inferInstanceAs (Decidable (tenAdj i j = true))

theorem ten_walk : Relation.TransGen (Arrow ten 0) 4 4 := by
  have a : Arrow ten 0 4 6 := ⟨by decide, 5, by decide, by decide, by decide, 1, by decide, by decide, by decide, by decide⟩
  have b : Arrow ten 0 6 8 := ⟨by decide, 7, by decide, by decide, by decide, 2, by decide, by decide, by decide, by decide⟩
  have c : Arrow ten 0 8 4 := ⟨by decide, 9, by decide, by decide, by decide, 3, by decide, by decide, by decide, by decide⟩
  exact .head a (.head b (.single c))

theorem ten_not : ¬∃ x : Fin 10 → E, IsEmbedding ten x := noCycle_real ten 0 4 ten_walk

/-- No ring of four in `ten`: two vertices have at most one common neighbour. -/
theorem ten_no_square : ∀ i j a b : Fin 10, i ≠ j → ten.Adj i a → ten.Adj j a → ten.Adj i b → ten.Adj j b → a = b := by
  decide +kernel

/-- The axis of a vertex: 0 is orthogonal to 1, and so on. -/
def axis (i : Fin 10) : Fin 3 := ![0, 1, 1, 1, 2, 0, 2, 0, 2, 0] i

theorem ten_vectors : ∃ x : Fin 10 → E, (∀ i, x i ≠ 0) ∧ ∀ i j, ten.Adj i j → ⟪x i, x j⟫_ℝ = 0 := by
  refine ⟨fun i => EuclideanSpace.single (axis i) 1, fun i => by simp, fun i j h => ?_⟩
  have : ∀ i j, ten.Adj i j → axis i ≠ axis j := by decide
  have h' := this i j h
  rw [EuclideanSpace.inner_single_left]
  simp [h']

/-- The theorem on one untouched base says something about an existing list. -/
theorem force22_ten : 10 ≤ Force22.F.card :=
  oneUntouched Force22.x 0 Force22.F Force22.force22.1 Force22.force22.2.1
    (le_trans (le_of_eq (by congr)) Force22.force22.2.2.1.le) Force22.force22.2.2.2.1

end StrictOrder
