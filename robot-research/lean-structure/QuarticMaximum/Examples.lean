import QuarticMaximum.Main

/-!
# Controls

* `r4_isQuartic` : the hypotheses can be met by a quartic that is not harmonic, `|s|⁴` (three times its
  polarisation); the theorems apply to it.
* `mono_isQuartic`, `step_fails_without_maximum` : for the quartic `s₀ s₁³` and the standard triple the first
  identity is false (`Re Q(x,m,m,m) = 1/4`), so the maximum cannot be left out; `standard_not_maximiser`.
* `mono_axis` : the conclusion for `s₀ s₁³`, from the theorem.
-/

open scoped InnerProductSpace
open TriangleRules (E)

namespace QuarticMaximum

/-- `|s|⁴`, polarised (times three): symmetric and four-linear, not harmonic. -/
theorem r4_isQuartic : IsQuartic (traceForm fun u v : E => ⟪u, v⟫_ℝ) := by
  refine ⟨fun x x' y z w => ?_, fun r x y z w => ?_, fun x y z w => ?_, fun x y z w => ?_, fun x y z w => ?_⟩
  · simp only [traceForm, inner_add_left]; ring
  · simp only [traceForm, inner_smul_left, conj_trivial]; ring
  · simp only [traceForm, real_inner_comm x y]; ring
  · simp only [traceForm, real_inner_comm z y]; ring
  · simp only [traceForm, real_inner_comm w z]; ring

/-- Its value at a unit vector is 6, so it is not the zero form. -/
theorem r4_value : traceForm (fun u v : E => ⟪u, v⟫_ℝ) (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)
    (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) = 6 := by
  simp [traceForm]; norm_num

/-- The polarisation of the quartic `s₀ s₁³`. -/
noncomputable def mono4 : E → E → E → E → ℝ := fun x y z w =>
  (x 0 * y 1 * z 1 * w 1 + x 1 * y 0 * z 1 * w 1 + x 1 * y 1 * z 0 * w 1 + x 1 * y 1 * z 1 * w 0) / 4

theorem mono_isQuartic : IsQuartic mono4 := by
  refine ⟨fun x x' y z w => ?_, fun r x y z w => ?_, fun x y z w => ?_, fun x y z w => ?_, fun x y z w => ?_⟩
  · simp only [mono4, PiLp.add_apply]; ring
  · simp only [mono4, PiLp.smul_apply, smul_eq_mul]; ring
  · simp only [mono4]; ring
  · simp only [mono4]; ring
  · simp only [mono4]; ring

theorem standard_isTriple :
    IsTriple (EuclideanSpace.single 0 1 : E) (EuclideanSpace.single 1 1) (EuclideanSpace.single 2 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [EuclideanSpace.inner_single_left]

/-- **The maximum cannot be left out**: at the standard triple, an orthonormal triple that is no
maximiser, `Re Q(x,m,m,m) = 1/4` for the quartic `s₀ s₁³`. -/
theorem step_fails_without_maximum :
    re3 mono4 (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) (EuclideanSpace.single 2 1) = 1 / 4 := by
  simp [re3, mono4]

theorem standard_not_maximiser :
    ¬IsMaximiser mono4 (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) (EuclideanSpace.single 2 1) := by
  intro h
  have k := (maximum_step_onTurns mono_isQuartic h.onTurns).1
  rw [step_fails_without_maximum] at k
  norm_num at k

/-- The theorem applied to `s₀ s₁³`. -/
theorem mono_axis : ∃ x a b, IsTriple x a b ∧
    mono4 x a a a - 3 * mono4 x a b b = 0 ∧ 3 * mono4 x a a b - mono4 x b b b = 0 ∧ mono4 a a a b = mono4 a b b b ∧
      0 ≤ mono4 a a a a - 6 * mono4 a a b b + mono4 b b b b :=
  exists_axis mono_isQuartic

end QuarticMaximum
