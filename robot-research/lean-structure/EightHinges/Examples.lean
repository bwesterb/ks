import EightHinges.Field
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Analysis.Real.Cardinality

/-! # Controls -/

open Matrix Hinges

namespace EightHinges.Examples

/-! ### The count of section 2 is sharp, and the picture with six hinges is possible for the count alone -/

/-- **The count alone does not give more than eight**: two disjoint blocks with four hinges, joined by four pairs. -/
def cube : Finset (Finset (Fin 8)) := {{0, 1, 2, 3}, {4, 5, 6, 7}, {0, 4}, {1, 5}, {2, 6}, {3, 7}}

theorem cube_family : Family Finset.univ cube := by
  constructor
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-- **Section 3 is needed**: six hinges satisfy all conditions of the count. -/
def prism : Finset (Finset (Fin 6)) := {{0, 1, 2}, {3, 4, 5}, {0, 3}, {1, 4}, {2, 5}}

theorem prism_family : Family Finset.univ prism := by
  constructor
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-! ### The hypotheses `Moving` of the library `Hinges` can be met -/

theorem exists_transcendental : ∃ c : ℝ, 0 < c ∧ c < 1 ∧ Transcendental (⊥ : Subfield ℝ) c := by
  by_contra h
  push Not at h
  have hc : Countable (⊥ : Subfield ℝ) := by
    have e : ((⊥ : Subfield ℝ) : Set ℝ) = Set.range ((↑) : ℚ → ℝ) := by
      rw [Subfield.bot_eq_of_charZero]; rfl
    exact (e ▸ Set.countable_range _ : ((⊥ : Subfield ℝ) : Set ℝ).Countable).to_subtype
  have := (Algebraic.countable (⊥ : Subfield ℝ) ℝ).mono (s₁ := Set.Ioo 0 1) fun c hc => by
    have := h c hc.1 hc.2
    rwa [Transcendental, not_not] at this
  have := this.le_aleph0
  rw [Cardinal.mk_Ioo_real zero_lt_one] at this
  exact absurd this (not_le.2 Cardinal.aleph0_lt_continuum)

/-- Five rays in a ring of right angles; `c`, `s` with `c² + s² = 1`, `w` with `w² (16 c² + 9) = 25`. -/
noncomputable def ring5 (c s w : ℝ) : Fin 5 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![0, c, s], ![3 / 5, -(4 / 5 * s), 4 / 5 * c], ![-(4 / 5 * c * w), 0, 3 / 5 * w], ![0, 1, 0]]

/-- The ring as a graph. -/
def C5 : SimpleGraph (Fin 5) where
  Adj i j := j = i + 1 ∨ i = j + 1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by decide⟩

instance : DecidableRel C5.Adj := fun i j => by unfold C5; infer_instance

theorem ring5_moving {c s w : ℝ} (c0 : 0 < c) (s0 : 0 < s) (w0 : 0 < w) (cs : c * c + s * s = 1)
    (cw : w * w * (16 * (c * c) + 9) = 25) {D : Derivation ℤ ℝ ℝ} (hD : D c ≠ 0) : Moving (ring5 c s w) D := by
  have le : C5 ≤ perp (ring5 c s w) := by
    have k : ∀ i : Fin 5, ring5 c s w i ⬝ᵥ ring5 c s w (i + 1) = 0 := by
      intro i
      fin_cases i <;> simp [ring5, dotProduct, Fin.sum_univ_three] <;> ring
    have n : ∀ i : Fin 5, i ≠ i + 1 := by decide
    rintro i j (rfl | rfl)
    · exact ⟨n i, k i⟩
    · exact ⟨(n j).symm, by rw [dotProduct_comm]; exact k j⟩
  have conn : C5.Connected := by decide +kernel
  refine ⟨?_, ?_, conn.mono le, fun h => ?_, fun v => ⟨v + 1, le (Or.inl rfl)⟩, 1, 4, ?_⟩
  · intro i
    fin_cases i <;> simp [ring5, dotProduct, Fin.sum_univ_three]
    · exact cs
    · linear_combination (16 / 25 : ℝ) * cs
    · linear_combination (1 / 25 : ℝ) * cw
  · have lt : ∀ i j : Fin 5, i < j → ring5 c s w i ⨯₃ ring5 c s w j ≠ 0 := by
      intro i j ij e
      have e0 := congrFun e 0
      have e1 := congrFun e 1
      have e2 := congrFun e 2
      fin_cases i <;> fin_cases j <;> first | exact absurd ij (by decide) | skip
      all_goals simp [ring5, cross_apply, c0.ne', s0.ne', w0.ne'] at e0 e1 e2
    intro i j ne
    rcases lt_or_gt_of_ne ne with h | h
    · exact lt i j h
    · rw [cross_swap]; exact neg_ne_zero.2 (lt j i h)
  · have k : (C5.induce {h}ᶜ).Connected := by revert h; decide +kernel
    exact k.mono fun a b hab => le hab
  · simpa [ring5, dotProduct, Fin.sum_univ_three] using hD

/-- **The hypotheses of the library `Hinges` are not contradictory**: a ring of five right angles that moves, with a derivation of `ℝ`. -/
theorem moving_exists : ∃ (x : Fin 5 → Fin 3 → ℝ) (D : Derivation ℤ ℝ ℝ), Moving x D := by
  obtain ⟨c, c0, c1, hc⟩ := exists_transcendental
  obtain ⟨D, hD⟩ := exists_derivation ⊥ hc
  have h1 : 0 < 1 - c * c := by nlinarith
  have h2 : 0 < 25 / (16 * (c * c) + 9) := by positivity
  refine ⟨ring5 c (Real.sqrt (1 - c * c)) (Real.sqrt (25 / (16 * (c * c) + 9))), D.restrictScalars ℤ,
    ring5_moving c0 (Real.sqrt_pos.2 h1) (Real.sqrt_pos.2 h2) ?_ ?_ ?_⟩
  · rw [Real.mul_self_sqrt h1.le]; ring
  · rw [Real.mul_self_sqrt h2.le]; field_simp
  · change D c ≠ 0
    rw [hD]; exact one_ne_zero

/-- **Eight needs more than `Moving`**: this ring has at most five hinges. -/
theorem moving_few : ∃ (x : Fin 5 → Fin 3 → ℝ) (D : Derivation ℤ ℝ ℝ), Moving x D ∧ {v | Hinge x D v}.ncard ≤ 5 := by
  obtain ⟨x, D, h⟩ := moving_exists
  exact ⟨x, D, h, (Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)).trans (by simp [Set.ncard_univ])⟩

end EightHinges.Examples
