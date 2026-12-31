import OneCopy.Main

/-! # Controls -/

open TriangleRules BowTies BalancedCuts
open scoped Classical InnerProductSpace

namespace OneCopy

/-- The final position exists, and the two copies are different: the case left by 049zze is not empty. -/
theorem final_different : copy (LinearIsometryEquiv.refl ℝ E) ≠ copy matrixR := fun e => by
  have h := (final_numbers final_exists).1
  rw [← e, Finset.inter_self, card_copy] at h
  norm_num at h

/-- It has the first description, so the hypothesis `Positions` speaks about it. -/
theorem final_first : First (LinearIsometryEquiv.refl ℝ E) matrixR := by
  have h := (final_numbers final_exists).1
  obtain ⟨a, b, ha, hb, ab⟩ := Finset.one_lt_card_iff.1 (show 1 < (copy (LinearIsometryEquiv.refl ℝ E) ∩ copy matrixR).card by omega)
  obtain ⟨a1, a2⟩ := Finset.mem_inter.1 ha
  obtain ⟨b1, b2⟩ := Finset.mem_inter.1 hb
  obtain ⟨q, hq, o, qa⟩ := two_neighbours (copy_big b2) a
  exact ⟨a, copy_big a1, copy_big a2, b, copy_big b1, q, hq, o, ab.symm, qa⟩

/-- The position of `R` is that of a listed matrix. -/
theorem final_listed : ∃ W, Listed W ∧ Rel base matrixR base W := listed (Or.inl final_first)

/-- `R` has the absolute values that the program looks for, and `Y` itself does not. -/
theorem alike_control : Alike (mat matrixR) matR ∧ ¬Alike (mat base) matR := by
  refine ⟨⟨1, 1, Or.inl fun i j => by rw [mat_matrixR]; rfl⟩, fun h => ?_⟩
  rw [← mat_matrixR] at h
  exact final_different (by
    obtain ⟨g, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := alike_rel h
    exacts [h1.trans h2.symm, h2.trans h1.symm])

/-- Its budget: `k = 4` for `J = ∅`, `31 = 23 + 4 + 4`. -/
theorem final_budget : (copy (LinearIsometryEquiv.refl ℝ E) ∪ copy matrixR).card + (loose (LinearIsometryEquiv.refl ℝ E) matrixR (copy (LinearIsometryEquiv.refl ℝ E) ∪ copy matrixR)).card + 4 = 31 := by
  obtain ⟨-, h1, h2, -⟩ := final_numbers final_exists
  have := h2 ∅ (by simp)
  rw [Finset.union_empty] at this
  omega

/-- `Z` has 25 rays. -/
theorem card_big (U : E ≃ₗᵢ[ℝ] E) : (big U).card = 25 := card_rays good_Z (by decide +kernel)

/-- Fact 1 is only about bodies: a ray outside `Y` can meet two members of `Y`. -/
theorem fact_one_needs_bodies (U : E ≃ₗᵢ[ℝ] E) : ∃ r, r ∉ copy U ∧ ∃ p ∈ copy U, ∃ q ∈ copy U, p ≠ q ∧ Orth rep r p ∧ Orth rep r q := by
  have m : whole (1, 1, 2) ∈ CV := by decide +kernel
  have h : pt U (whole (1, 1, 2)) ∈ rays U CV := mem_rays.2 ⟨_, m, rfl⟩
  obtain ⟨b, hb, f, hf, -, o, all⟩ := C_two h
  exact ⟨_, C_outside h, b, body_copy hb, f, hf, perp_ne o, (all b (body_copy hb)).2 (Or.inl rfl), (all f hf).2 (Or.inr rfl)⟩

/-- The bound in `weights` is sharp. -/
theorem weights_sharp : ∃ (D D' : ℕ → Finset ℕ), (∀ i ∈ ({0, 1} : Finset ℕ), D i ⊆ Finset.range 4 ∧ (D i).card = 2) ∧ (∀ i ∈ ({0, 1} : Finset ℕ), D' i ⊆ Finset.range 4 ∧ (D' i).card = 2) ∧
    Disjoint (D 0) (D 1) ∧ Disjoint (D' 0) (D' 1) ∧ ({0, 1} : Finset ℕ).card + ({0, 1} : Finset ℕ).card = (Finset.range 4).card :=
  ⟨fun i => {2 * i, 2 * i + 1}, fun i => {2 * i, 2 * i + 1}, by decide, by decide, by decide, by decide, by decide⟩

/-- **A pair at a loose body is one unit, two single rays are two.** -/
theorem unit_count {p x y : Ray} (B : Base rep p x y) : Units {p} {x, y} 1 ∧ ¬Units ∅ {x, y} 1 := by
  have c := Finset.card_pair (perp_ne B.2.2)
  constructor
  · refine ⟨{p}, subset_rfl, fun _ => x, fun _ => y, fun q hq => ?_, fun q hq r hr k => absurd ((Finset.mem_singleton.1 hq).trans (Finset.mem_singleton.1 hr).symm) k, by simp [c]⟩
    rw [Finset.mem_singleton.1 hq]; exact ⟨B, by simp, by simp⟩
  · rintro ⟨P, hP, a, b, -, -, h⟩
    rw [Finset.subset_empty.1 hP, c] at h
    simp at h

end OneCopy
