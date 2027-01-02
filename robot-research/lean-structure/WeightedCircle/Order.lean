import WeightedCircle.Statement

/-!
# The order inequality (077f, section 1)
-/

open scoped InnerProductSpace
open Classical

namespace WeightedCircle

open TriangleRules (E)

variable {V : Type} [Fintype V]

/-- **Section 1.**  For any real `g` (the strength): an independent set of weight at least `∑ (w v - ∑ w y)₊`, `y` over the neighbours at least as strong. -/
theorem order_inequality (x : V → E) (w : V → ℕ) (g : V → ℝ) :
    ∃ S : Finset V, Indep x S ∧ ∑ v, (w v - ∑ y ∈ (nbrs x v).filter (fun y => y ≠ v ∧ g v ≤ g y), w y) ≤ ∑ v ∈ S, w v := by
  suffices h : ∀ U : Finset V, ∃ S ⊆ U, Indep x S ∧
      ∑ v ∈ U, (w v - ∑ y ∈ (nbrs x v).filter (fun y => y ≠ v ∧ g v ≤ g y), w y) ≤ ∑ v ∈ S, w v by
    obtain ⟨S, -, h⟩ := h Finset.univ; exact ⟨S, h⟩
  intro U
  induction U using Finset.induction_on_min_value g with
  | empty => exact ⟨∅, le_rfl, by simp [Indep], by simp⟩
  | insert a U ha hmin ih =>
    obtain ⟨S, SU, iS, hS⟩ := ih
    rw [Finset.sum_insert ha]
    set D := (nbrs x a).filter (fun y => y ≠ a ∧ g a ≤ g y) with hD
    rcases Nat.eq_zero_or_pos (w a - ∑ y ∈ D, w y) with z | z
    · exact ⟨S, SU.trans (Finset.subset_insert _ _), iS, by omega⟩
    · have aS : a ∉ S.filter (fun y => ⟪x a, x y⟫_ℝ ≠ 0) := fun h => ha (SU (Finset.mem_filter.1 h).1)
      refine ⟨insert a (S.filter fun y => ⟪x a, x y⟫_ℝ ≠ 0), Finset.insert_subset_insert _ ((Finset.filter_subset _ _).trans SU), ?_, ?_⟩
      · intro u hu v hv n
        rcases Finset.mem_insert.1 hu with rfl | hu <;> rcases Finset.mem_insert.1 hv with rfl | hv
        · exact absurd rfl n
        · exact (Finset.mem_filter.1 hv).2
        · rw [real_inner_comm]; exact (Finset.mem_filter.1 hu).2
        · exact iS u (Finset.mem_filter.1 hu).1 v (Finset.mem_filter.1 hv).1 n
      · rw [Finset.sum_insert aS]
        have sp := Finset.sum_filter_add_sum_filter_not S (fun y => ⟪x a, x y⟫_ℝ ≠ 0) w
        have le : ∑ y ∈ S.filter (fun y => ¬⟪x a, x y⟫_ℝ ≠ 0), w y ≤ ∑ y ∈ D, w y := by
          refine Finset.sum_le_sum_of_subset fun y hy => ?_
          obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hy
          exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, not_not.1 h2⟩, fun e => ha (e ▸ SU h1), hmin y (SU h1)⟩
        omega

end WeightedCircle
