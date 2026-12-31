import DenseFifteen.Checks
import DenseFifteen.CertAll

/-! The covering test in the setting `Conf`. -/

namespace DenseFifteen

open FourLoose

/-- **A selection for the fifteen bases.** -/
theorem con15 {X : ℕ → TriangleRules.E} {y : Fin 4 → Fin 3 → TriangleRules.E} {u : ℝ} {L : TriangleRules.E ≃ₗ[ℝ] V3} (h : Conf X y u L) : Con15 X y := by
  obtain ⟨l0, l1, l2, l3⟩ := sel_len
  by_cases h0 : ∃ m, Has X (y m) 2 10 11 2 17
  · obtain ⟨m, hm⟩ := h0
    exact head_sound ok0 (by decide) (by decide) rows0 sok0 (by rw [l1]; exact heads0) h m hm
  by_cases h1 : ∃ m, Has X (y m) 2 1 4 9 14
  · obtain ⟨m, hm⟩ := h1
    exact head_sound ok1 (by decide) (by decide) rows1 sok1 (by rw [l2]; exact heads1) h m hm
  by_cases h2 : ∃ m, Has X (y m) 2 0 3 12 13
  · obtain ⟨m, hm⟩ := h2
    exact head_sound ok2 (by decide) (by decide) rows2 sok2 (by rw [l3]; exact heads2) h m hm
  refine main_sound ok0 rowsA sokA (by rw [l0]; exact trees) h fun b hb m hm => ?_
  simp only [heads3, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  · exact h0 ⟨m, hm⟩
  · exact h1 ⟨m, hm⟩
  · exact h2 ⟨m, hm⟩

end DenseFifteen
