import AbsoluteDegree.Main
import OneCut.Examples

/-! Controls for `AbsoluteDegree`. -/

open TriangleRules

namespace AbsoluteDegree

/-- **The hypotheses can be met**: there is a ray-critical system with at most 31 rays (a smallest one, by
the 31 rays of Conway and Kochen). -/
theorem hypotheses_met : ∃ (V : Type) (_ : Fintype V) (x : V → E),
    OneCut.RayCritical x ∧ Fintype.card V ≤ 31 := by
  obtain ⟨V, i, x, h1, h2, -⟩ := OneCut.Examples.exists_critical
  exact ⟨V, i, x, h1, h2⟩

/-- So there is a KS system with at most 31 rays and all coordinates in one number field of degree at most
`3 ^ 37`.  (Known: the 31 rays of Conway and Kochen are rational.) -/
theorem small_field : ∃ (V : Type) (_ : Fintype V) (y : V → E),
    IsKS y ∧ Fintype.card V ≤ 31 ∧ CoordDegreeLE y (3 ^ 37) := by
  obtain ⟨V, i, x, h1, h2⟩ := hypotheses_met
  obtain ⟨e, R, s, -, -, h⟩ := degree_37 x h1 h2
  obtain ⟨y, h3, -, h4⟩ := h 1 one_pos
  exact ⟨V, i, y, h3.isKS h1.ks, h2, h4⟩

/-- **"One can choose" cannot become "every"**: a coordinate vector need not have finite degree, whatever the
bound `M`.  (The property `CoordDegreeLE` says something.) -/
theorem not_always : ∃ y : Unit → E, ∀ M, ¬CoordDegreeLE y M := by
  refine ⟨fun _ => WithLp.toLp 2 fun _ => liouvilleNumber ((2 : ℕ) : ℝ), fun M ⟨K, h1, _, h3⟩ => ?_⟩
  have h4 : liouvilleNumber ((2 : ℕ) : ℝ) ∈ K := h3 () 0
  have h5 : IsAlgebraic ℚ (⟨_, h4⟩ : K) := Algebra.IsAlgebraic.isAlgebraic _
  have h6 : IsAlgebraic ℚ (liouvilleNumber ((2 : ℕ) : ℝ)) := h5.algebraMap (A := ℝ)
  exact transcendental_liouvilleNumber (le_refl 2) ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).2 h6)

end AbsoluteDegree
