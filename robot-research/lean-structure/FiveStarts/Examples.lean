import FiveStarts.Fort
import SevenStarts.Examples

/-! # Controls -/

open scoped InnerProductSpace

namespace FiveStarts

open TriangleRules SevenStarts

lemma free8_lone (k : Fin 8) (w : Fin 3 ⊕ Fin 8) : ⟪free8 (.inr k), free8 w⟫_ℝ ≠ 0 := by
  rcases w with i | j
  · fin_cases i <;> simp [free8, BowTies.inner_coord] <;> positivity
  · simp only [free8, BowTies.inner_coord]
    simp
    positivity

open Classical in
/-- **Criticality is needed** in `FiveTheorem`: eleven rays with one base need eight starts, not five. -/
theorem critical_needed : ∃ (V : Type) (_ : Fintype V) (x : V → E) (B : Finset V), BowTies.IsRays x ∧
    Fintype.card V ≤ 30 ∧ baseCount x ≤ 12 ∧ (orthGraph x).IsNClique 3 B ∧
    ∀ D : Finset V, (∀ v, Built (orthGraph x) (B ∪ D : Set V) v) → ¬D.card ≤ 5 := by
  obtain ⟨h1, h2, h3⟩ := SevenStarts.critical_needed
  refine ⟨_, inferInstance, free8, _, h1, by simp, ?_, h2, fun D h => by have := h3 D h; omega⟩
  have one : {t : Finset (Fin 3 ⊕ Fin 8) | (orthGraph free8).IsNClique 3 t} ⊆
      {Finset.univ.image Sum.inl} := by
    intro t ht
    have ht : (orthGraph free8).IsNClique 3 t := ht
    refine Set.mem_singleton_iff.2 (Finset.eq_of_subset_of_card_le (fun v hv => ?_) (by rw [ht.card_eq, h2.card_eq]))
    rcases v with i | k
    · simp
    · obtain ⟨w, hw, wk⟩ := Finset.exists_mem_ne (by rw [ht.card_eq]; norm_num : 1 < t.card) (Sum.inr k)
      exact absurd (ht.isClique hv hw wk.symm).2 (free8_lone k w)
  have := Set.ncard_le_ncard one (Set.finite_singleton _)
  rw [Set.ncard_singleton] at this
  exact this.trans (by norm_num)

open Classical in
/-- **The hypothesis `RayCritical` can be met by rays of real space** (36 rays; none with at most 30 is known). -/
theorem critical_met : ∃ (x : Fin 36 → E) (T : Finset (Finset (Fin 36))), BowTies.IsRays x ∧
    RayCritical (orthGraph x) T :=
  ⟨_, _, ⟨three_can_be_needed.1.ne_zero, three_can_be_needed.1.not_parallel⟩, listed_of_critical critical36⟩

end FiveStarts
