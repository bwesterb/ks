import SmallDegreeZeros.Main

/-! Controls for `SmallDegreeZeros`. -/

namespace SmallDegreeZeros

open MvPolynomial

/-- The case the text is after: `x² + y² = 0` has the isolated real zero `(0, 0)`, which lies on two
complex lines.  The hypotheses of the isolated theorem are met. -/
theorem singular_isolated :
    IsolatedZero (K := ℚ) (fun _ : Fin 1 => (X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) ℚ)) 0 ∧
      (X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) ℚ).totalDegree ≤ 2 := by
  refine ⟨⟨fun _ => by simp, 1, one_pos, fun b hb _ => ?_⟩, ?_⟩
  · have h : b 0 ^ 2 + b 1 ^ 2 = 0 := by simpa using hb 0
    ext i
    fin_cases i
    · simpa using (by nlinarith [sq_nonneg (b 0), sq_nonneg (b 1)] : b 0 ^ 2 = 0)
    · simpa using (by nlinarith [sq_nonneg (b 0), sq_nonneg (b 1)] : b 1 ^ 2 = 0)
  · refine (totalDegree_add _ _).trans ?_
    simp [totalDegree_X_pow]

/-- A zero that is not isolated need not have finite degree itself: with no equation at all (the zero
polynomial) the point may be transcendental, and then no bound `M` holds for it. -/
theorem flexible_zero_can_be_transcendental : ∃ a : Fin 1 → ℝ,
    CommonZero (K := ℚ) (fun _ : Fin 1 => (0 : MvPolynomial (Fin 1) ℚ)) a ∧
      ∀ M, ¬JointDegreeLE ℚ a M := by
  have hT : Transcendental ℤ (liouvilleNumber ((2 : ℕ) : ℝ)) :=
    transcendental_liouvilleNumber (le_refl 2)
  refine ⟨fun _ => liouvilleNumber ((2 : ℕ) : ℝ), fun _ => by simp, fun M h => ?_⟩
  have := h.1
  have h1 : IsAlgebraic ℚ (⟨liouvilleNumber ((2 : ℕ) : ℝ),
      IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩⟩ :
        IntermediateField.adjoin ℚ (Set.range fun _ : Fin 1 => liouvilleNumber ((2 : ℕ) : ℝ))) :=
    Algebra.IsAlgebraic.isAlgebraic _
  have h2 : IsAlgebraic ℚ (liouvilleNumber ((2 : ℕ) : ℝ)) := h1.algebraMap (A := ℝ)
  exact hT ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).2 h2)

end SmallDegreeZeros
