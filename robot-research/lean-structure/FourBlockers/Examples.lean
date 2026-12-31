import FourBlockers.Main

/-!
# Controls for 057m
-/

open scoped InnerProductSpace

namespace FourBlockers

open TriangleRules (E)
open Polygon (Frame)

/-- `Missing k 0` is empty: the hypotheses 057h and 057k are the numbers 2 and 4. -/
example (k : ℕ) : Missing k 0 := fun _ _ _ _ _ _ _ _ => Nat.zero_le _

/-- `Bases12` can be met, by one base and by two. -/
theorem bases12_exists : ∃ (u : E) (B : Fin 1 → E × E) (D : Fin 2 → E × E), Bases12 u B ∧ Bases12 u D := by
  obtain ⟨b, hb⟩ : ∃ b : E, ‖b‖ = 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨c, hc⟩ : ∃ c : E, ‖c‖ = 1 ∧ ⟪b, c⟫_ℝ = 0 := by
    have h1 : Frame (EuclideanSpace.single 0 1 : E) (EuclideanSpace.single 1 1) (EuclideanSpace.single 2 1) := by
      constructor <;> simp [EuclideanSpace.inner_single_left]
    obtain ⟨c, -, hc⟩ : ∃ c : E, True ∧ (‖c‖ = 1 ∧ ⟪b, c⟫_ℝ = 0) := by
      have hf : Module.finrank ℝ (ℝ ∙ b)ᗮ = 2 := by
        have := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ b)
        rw [finrank_span_singleton (by rintro rfl; simp at hb), finrank_euclideanSpace_fin] at this; omega
      have : Nontrivial (ℝ ∙ b)ᗮ := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
      obtain ⟨x, hx⟩ := exists_norm_eq (ℝ ∙ b)ᗮ zero_le_one
      exact ⟨x, trivial, hx, Submodule.mem_orthogonal_singleton_iff_inner_right.1 x.2⟩
    exact ⟨c, hc⟩
  obtain ⟨a, F⟩ := Polygon.exists_third hb hc.1 hc.2
  exact ⟨a, fun _ => (b, c), fun _ => (b, c), ⟨Or.inl rfl, fun _ => F⟩, ⟨Or.inr rfl, fun _ => F⟩⟩

set_option maxRecDepth 100000
/-- **Without the missing contacts (057h, 057k) the last table does not close**: there are graphs with three to six right angles for which the inequality can hold
(for six: with two centres among `y₁, y₂`).  For seven the table closes without them. -/
theorem contacts_needed : (graphs3.any fun G => !fails 3 G.1 0 []) = true ∧ (graphs4.any fun G => !fails 4 G.1 0 []) = true ∧
    (graphs5.any fun G => !fails 5 G.1 0 []) = true ∧
    (graphs6.any fun G => (edges G.1).any fun p => (edges G.1).any fun q => far G.1 p q && !fails 6 G.1 0 [p, q]) = true := by decide +kernel

/-- **The number 4 of 057k is used**: with 2 missing contacts for eight disjoint bases the table does not close. -/
theorem eight_needed : (graphs3.any fun G => decide (G.2.length = 8) && !fails 3 G.1 2 []) = true := by decide +kernel

/-- Two missing contacts are not enough for three disjoint right angles with two centres. -/
theorem third_contact_needed : ((edges special).any fun p => (edges special).any fun q => !(p == q) && !fails 3 special 2 [p, q]) = true := by decide +kernel

end FourBlockers
