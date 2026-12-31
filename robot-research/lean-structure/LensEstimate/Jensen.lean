import LensEstimate.Overlap

/-!
# `Φ` is convex and nonincreasing; the lower bound without integrals
-/

open MeasureTheory Set

namespace LensEstimate

lemma Phi_deriv (t : ℝ) : HasDerivAt Phi (-(2 * √(1 - t ^ 2))) t := by
  have c : Continuous fun v : ℝ => √(1 - v ^ 2) := by fun_prop
  have h := (intervalIntegral.integral_hasDerivAt_left (c.intervalIntegrable t 1) (c.stronglyMeasurableAtFilter _ _)
    c.continuousAt).const_mul 2
  rw [mul_neg] at h; exact h

lemma Phi_one : Phi 1 = 0 := by simp [Phi]

lemma Phi_anti : Antitone Phi := by
  refine antitone_of_deriv_nonpos (fun t => (Phi_deriv t).differentiableAt) fun t => ?_
  rw [(Phi_deriv t).deriv]
  have := Real.sqrt_nonneg (1 - t ^ 2)
  linarith

lemma Phi_nonneg (t : ℝ) : 0 ≤ Phi t := by
  rcases le_total t 1 with h | h
  · rw [← Phi_one]; exact Phi_anti h
  · unfold Phi
    rw [intervalIntegral.integral_symm, intervalIntegral.integral_congr (g := fun _ => 0) fun v hv => ?_, intervalIntegral.integral_zero]
    · simp
    · rw [uIcc_of_le h] at hv
      exact Real.sqrt_eq_zero_of_nonpos (by nlinarith [hv.1])

/-- The tangent at `u ≥ 0` lies below `Φ`: convexity on the positive numbers. -/
theorem Phi_tangent {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) : Phi u - 2 * √(1 - u ^ 2) * (t - u) ≤ Phi t := by
  let g : ℝ → ℝ := fun t => Phi t + 2 * √(1 - u ^ 2) * t
  have dg : ∀ t, HasDerivAt g (-(2 * √(1 - t ^ 2)) + 2 * √(1 - u ^ 2)) t := fun t => by
    have := (Phi_deriv t).add ((hasDerivAt_id t).const_mul (2 * √(1 - u ^ 2)))
    rw [mul_one] at this; exact this
  have cg : Continuous g := continuous_iff_continuousAt.2 fun t => (dg t).continuousAt
  have key : g u ≤ g t := by
    rcases le_total u t with h | h
    · refine monotoneOn_of_deriv_nonneg (convex_Icc u t) cg.continuousOn (fun s _ => (dg s).differentiableAt.differentiableWithinAt)
        (fun s hs => ?_) (left_mem_Icc.2 h) (right_mem_Icc.2 h) h
      rw [interior_Icc] at hs
      rw [(dg s).deriv]
      have : √(1 - s ^ 2) ≤ √(1 - u ^ 2) := Real.sqrt_le_sqrt (by nlinarith [hs.1])
      linarith
    · refine antitoneOn_of_deriv_nonpos (convex_Icc t u) cg.continuousOn (fun s _ => (dg s).differentiableAt.differentiableWithinAt)
        (fun s hs => ?_) (left_mem_Icc.2 h) (right_mem_Icc.2 h) h
      rw [interior_Icc] at hs
      rw [(dg s).deriv]
      have : √(1 - u ^ 2) ≤ √(1 - s ^ 2) := Real.sqrt_le_sqrt (by nlinarith [hs.1, hs.2])
      linarith
  simp only [g] at key
  linarith

/-- **Jensen**, with weights, and with a larger mean. -/
theorem jensen {ι : Type*} (s : Finset ι) (w t : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (ht : ∀ i ∈ s, 0 ≤ t i) {u : ℝ} (hu : 0 ≤ u)
    (hm : ∑ i ∈ s, w i * t i ≤ (∑ i ∈ s, w i) * u) : (∑ i ∈ s, w i) * Phi u ≤ ∑ i ∈ s, w i * Phi (t i) := by
  have h : ∀ i ∈ s, w i * Phi u - 2 * √(1 - u ^ 2) * (w i * t i - w i * u) ≤ w i * Phi (t i) := fun i hi => by
    have := mul_le_mul_of_nonneg_left (Phi_tangent hu (ht i hi)) (hw i hi)
    linarith
  have h2 := Finset.sum_le_sum h
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul] at h2
  have := mul_nonneg (Real.sqrt_nonneg (1 - u ^ 2)) (sub_nonneg.2 hm)
  linarith

/-- `Φ(u) ≥ (4/3) (1 - u) √(1 - u²)` for `0 ≤ u ≤ 1` (the text: `(4/3) √((1-u)³(1+u))`). -/
theorem Phi_ge {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : 4 / 3 * ((1 - u) * √(1 - u ^ 2)) ≤ Phi u := by
  have c : Continuous fun v : ℝ => √(1 - v ^ 2) := by fun_prop
  have i1 : ∫ v in u..1, √(1 + u) * √(1 - v) = √(1 + u) * (2 / 3 * ((1 - u) * √(1 - u))) := by
    rw [intervalIntegral.integral_const_mul]
    congr 1
    have := intervalIntegral.integral_comp_sub_left (a := u) (b := 1) (fun v => √v) 1
    rw [this, sub_self]
    have e : ∀ v : ℝ, √v = v ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow
    simp only [e]
    rw [integral_rpow (Or.inl (by norm_num))]
    have h2 : 0 ≤ 1 - u := by linarith
    rw [Real.zero_rpow (by norm_num), show (1 / 2 : ℝ) + 1 = 1 + 1 / 2 by ring, Real.rpow_add' h2 (by norm_num), Real.rpow_one]
    ring
  have i2 : ∫ v in u..1, √(1 + u) * √(1 - v) ≤ ∫ v in u..1, √(1 - v ^ 2) := by
    refine intervalIntegral.integral_mono_on h1 ((by fun_prop : Continuous fun v : ℝ => √(1 + u) * √(1 - v)).intervalIntegrable _ _)
      (c.intervalIntegrable _ _) fun v hv => ?_
    rw [← Real.sqrt_mul (by linarith)]
    refine Real.sqrt_le_sqrt ?_
    nlinarith [mul_nonneg (sub_nonneg.2 hv.1) (sub_nonneg.2 hv.2)]
  rw [i1] at i2
  have e : √(1 - u ^ 2) = √(1 + u) * √(1 - u) := by rw [← Real.sqrt_mul (by linarith)]; congr 1; ring
  rw [e]; unfold Phi; linarith

/-- `Φ(0) = π/2`. -/
theorem Phi_zero : Phi 0 = Real.pi / 2 := by
  have c : Continuous fun v : ℝ => √(1 - v ^ 2) := by fun_prop
  have h := integral_sqrt_one_sub_sq
  rw [← intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable (-1) 0) (c.intervalIntegrable 0 1)] at h
  have e : ∫ v in (-1:ℝ)..0, √(1 - v ^ 2) = ∫ v in (0:ℝ)..1, √(1 - v ^ 2) := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := 1) fun v : ℝ => √(1 - v ^ 2)
    simp only [even_two.neg_pow, neg_zero] at this
    exact this.symm
  unfold Phi; linarith

end LensEstimate
