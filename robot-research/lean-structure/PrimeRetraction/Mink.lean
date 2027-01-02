import Mathlib

/-!
# A short integer vector for a ternary form (Minkowski)
-/

open MeasureTheory Matrix

namespace PrimeRetraction

/-- The open ball of radius `√2` in coordinates. -/
def ball2 : Set (Fin 3 → ℝ) := {y | y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 < 2}

theorem ball2_eq : ball2 = (WithLp.toLp 2) ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (√2) := by
  ext y
  simp only [ball2, Set.mem_setOf_eq, Set.mem_preimage, Metric.mem_ball, dist_zero_right]
  rw [EuclideanSpace.norm_eq, Real.sqrt_lt_sqrt_iff (by positivity), Fin.sum_univ_three]
  simp

theorem volume_ball2 : volume ball2 = ENNReal.ofReal (√2 ^ 3 * (Real.pi * 4 / 3)) := by
  rw [ball2_eq, (PiLp.volume_preserving_toLp (Fin 3)).measure_preimage measurableSet_ball.nullMeasurableSet, EuclideanSpace.volume_ball_fin_three,
    ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), ← ENNReal.ofReal_mul (by positivity)]

theorem ball2_convex : Convex ℝ ball2 := by
  rw [ball2_eq]
  exact (convex_ball _ _).is_linear_preimage (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap.isLinear

/-- **Minkowski**: for a real matrix of determinant at most `√2` (and not zero) some nonzero integer vector has an image of squared length less than two. -/
theorem short (C : Matrix (Fin 3) (Fin 3) ℝ) (h0 : C.det ≠ 0) (h : |C.det| ≤ √2) :
    ∃ c : Fin 3 → ℤ, c ≠ 0 ∧ (C *ᵥ fun j => (c j : ℝ)) ∈ ball2 := by
  have fund := ZSpan.isAddFundamentalDomain' (Pi.basisFun ℝ (Fin 3)) volume
  have V : volume ((Matrix.toLin' C) ⁻¹' ball2) = ENNReal.ofReal (|C.det⁻¹| * (√2 ^ 3 * (Real.pi * 4 / 3))) := by
    rw [Measure.addHaar_preimage_linearMap volume (by rw [LinearMap.det_toLin']; exact h0), LinearMap.det_toLin', volume_ball2, ← ENNReal.ofReal_mul (abs_nonneg _)]
  have s2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have sp : 0 < √2 := by positivity
  have big : (8 : ℝ) < |C.det⁻¹| * (√2 ^ 3 * (Real.pi * 4 / 3)) := by
    have d : 0 < |C.det| := abs_pos.2 h0
    rw [abs_inv, inv_mul_eq_div, lt_div_iff₀ d]
    have : √2 ^ 3 = 2 * √2 := by rw [pow_succ, s2]
    rw [this]
    nlinarith [Real.pi_gt_three, mul_pos sp (sub_pos.2 Real.pi_gt_three)]
  haveI : Countable (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 3)))).toAddSubgroup :=
    inferInstanceAs (Countable (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 3)))))
  obtain ⟨⟨z, hz⟩, z0, zs⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure (s := (Matrix.toLin' C) ⁻¹' ball2) fund
    (fun y hy => by
      have e : Matrix.toLin' C (-y) = -Matrix.toLin' C y := map_neg _ _
      simp only [Set.mem_preimage, ball2, Set.mem_setOf_eq] at hy ⊢
      rw [e]; simpa using hy)
    (ball2_convex.linear_preimage _)
    (by
      rw [V, ZSpan.fundamentalDomain_pi_basisFun, volume_pi, Measure.pi_pi]
      simp only [Real.volume_Ico, sub_zero, ENNReal.ofReal_one, Finset.prod_const_one, one_mul, Module.finrank_fin_fun]
      rw [show (2 : ENNReal) ^ 3 = ENNReal.ofReal 8 by norm_num [ENNReal.ofReal_ofNat]]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 big)
  have hz' : z ∈ Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 3))) := hz
  rw [Module.Basis.mem_span_iff_repr_mem ℤ (Pi.basisFun ℝ (Fin 3))] at hz'
  choose c hc using hz'
  have e : (fun j => (c j : ℝ)) = z := by
    funext j; have := hc j; simpa using this
  refine ⟨c, fun h => z0 (Subtype.ext ?_), ?_⟩
  · change z = 0
    rw [← e, h]; funext j; simp
  · rw [e]; exact zs

end PrimeRetraction
