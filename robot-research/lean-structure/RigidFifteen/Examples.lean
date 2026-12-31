import RigidFifteen.Apart

/-! # Controls -/

open scoped InnerProductSpace
open TriangleRules ThreeSquares
open SevenAndThree (RealRays NoSquare)

namespace RigidFifteen.Examples

/-- **The premises of the enumeration can be met**, by both graphs that come from rays: without a four-cycle, least degree three, a minimal failure, and the equations have a solution.
So `Enumeration` with an empty list, or with only one of the two, would be false. -/
theorem premises (t : ℝ) (ht : IsRoot t) : (NoSquare graph15 ∧ (∀ v, 3 ≤ (graph15.neighborSet v).ncard) ∧ Critical graph15 ∧ ∃ c, CosSystem graph15 c) ∧
    NoSquare graph13 ∧ (∀ v, 3 ≤ (graph13.neighborSet v).ncard) ∧ Critical graph13 ∧ ∃ c, CosSystem graph13 c :=
  ⟨⟨by rw [← orth15 ht]; exact noSquare (rays15 ht), critical15.degree, critical15, _, by rw [← orth15 ht]; exact cosSystem (rays15 ht)⟩,
    by rw [← orth13]; exact noSquare rays13, critical13.degree, critical13, _, by rw [← orth13]; exact cosSystem rays13⟩

/-- The size of `t`. -/
theorem t_bounds (t : ℝ) (ht : IsRoot t) : 1.324 < t ∧ t < 1.325 := by
  obtain ⟨h0, h1⟩ := ht
  constructor
  · by_contra k
    push Not at k
    nlinarith [mul_nonneg h0.le (sub_nonneg.2 k), mul_nonneg (mul_nonneg h0.le h0.le) (sub_nonneg.2 k)]
  · by_contra k
    push Not at k
    nlinarith [mul_nonneg h0.le (sub_nonneg.2 k), mul_nonneg (mul_nonneg h0.le h0.le) (sub_nonneg.2 k)]

/-- **The premises of 049zzg without its size bound can be met one at a time**: a covered family with a copy of the rigid fifteen exists, on nineteen rays. -/
theorem covered_nineteen (t : ℝ) (ht : IsRoot t) : RealRays (nineteen t) ∧ ∀ v, InBase (orthGraph (nineteen t)) v := ⟨(four_enough ht).1, (four_enough ht).2.2⟩

end RigidFifteen.Examples
