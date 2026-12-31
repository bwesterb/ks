import NegativeSixth.Vector

/-! # Size, symmetry and mean of the degree-six vector -/

open MeasureTheory
open scoped InnerProductSpace
open TriangleRules Classical

namespace NegativeSixth

open ExceptionalTurn (leg)
open PatternRule (dir)

theorem YY_zero : YY 0 = 0 := by
  ext k; simp [YY]

theorem YY_norm {p : E} (hp : p ≠ 0) : ‖YY p‖ = 1 := by
  have h := YY_inner hp hp
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_mul_norm, div_self (by simpa using hp), leg_three] at h
  have : ‖YY p‖ ^ 2 = 1 := by rw [h]; norm_num
  nlinarith [norm_nonneg (YY p)]

theorem YY_norm_le (p : E) : ‖YY p‖ ≤ 1 := by
  by_cases h : p = 0
  · rw [h, YY_zero]; simp
  · exact (YY_norm h).le

/-- The products depend on the angle only. -/
theorem YY_iso (L : E ≃ₗᵢ[ℝ] E) (p q : E) : ⟪YY (L p), YY (L q)⟫_ℝ = ⟪YY p, YY q⟫_ℝ := by
  by_cases hp : p = 0
  · simp [hp, YY_zero]
  by_cases hq : q = 0
  · simp [hq, YY_zero]
  rw [YY_inner hp hq, YY_inner (by simpa using hp) (by simpa using hq)]; simp

/-- `Y` is a function of the line. -/
theorem YY_smul {r : ℝ} (hr : r ≠ 0) (p : E) : YY (r • p) = YY p := by
  by_cases hp : p = 0
  · simp [hp]
  have hrp : r • p ≠ 0 := smul_ne_zero hr hp
  have np := norm_ne_zero_iff.2 hp
  have e : ⟪YY (r • p), YY p⟫_ℝ = 1 := by
    rw [YY_inner hrp hp, norm_smul, real_inner_smul_left, real_inner_self_eq_norm_mul_norm, Real.norm_eq_abs, leg_three]
    have : r * (‖p‖ * ‖p‖) / (|r| * ‖p‖ * ‖p‖) = r / |r| := by have := abs_ne_zero.2 hr; field_simp
    rw [this]
    rcases abs_choice r with h | h <;> rw [h]
    · rw [div_self hr]; norm_num
    · rw [div_neg, div_self hr]; norm_num
  exact (inner_eq_one_iff_of_norm_eq_one (YY_norm hrp) (YY_norm hp)).1 e

theorem measurable_har (k : Fin 13) : Measurable fun p : E => har (p 0) (p 1) (p 2) k := by
  have h : ∀ i : Fin 3, Measurable fun p : E => p i := fun i => by fun_prop
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  fin_cases k <;> simp only [har, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one] <;> fun_prop

theorem measurable_YY : Measurable YY := by
  have : Measurable fun p : E => (fun k => √(wei k) * har (p 0) (p 1) (p 2) k / ‖p‖ ^ 6 : Fin 13 → ℝ) :=
    by
    refine measurable_pi_iff.2 fun k => ?_
    exact ((measurable_har k).const_mul (√(wei k))).div (show Measurable fun p : E => ‖p‖ ^ 6 by fun_prop)
  exact (PiLp.continuous_toLp 2 _).measurable.comp this

theorem integrable_YY {μ : Measure E} [IsFiniteMeasure μ] : Integrable YY μ :=
  Integrable.of_bound measurable_YY.aestronglyMeasurable 1 (Filter.Eventually.of_forall YY_norm_le)

theorem VV_inner (S : Set E) (v : H) : ⟪VV S, v⟫_ℝ = ∫ p in S, ⟪YY p, v⟫_ℝ ∂dir := by
  unfold VV
  rw [real_inner_comm, ← integral_inner integrable_YY v]
  simp only [real_inner_comm]

theorem inner_VV (S : Set E) (v : H) : ⟪v, VV S⟫_ℝ = ∫ p in S, ⟪v, YY p⟫_ℝ ∂dir := by
  rw [real_inner_comm, VV_inner]; simp only [real_inner_comm]

/-- Six edge directions and three axes: a weighted sum of `Y` that vanishes. -/
theorem design : ∃ (q : Fin 9 → E) (w : Fin 9 → ℝ), (∀ i, q i ≠ 0) ∧ (∀ i, 0 < w i) ∧ ∑ i, w i • YY (q i) = 0 := by
  let q : Fin 9 → E := ![!₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1], !₂[1, 1, 0], !₂[1, -1, 0], !₂[1, 0, 1], !₂[1, 0, -1], !₂[0, 1, 1], !₂[0, 1, -1]]
  let w : Fin 9 → ℝ := ![13 / 4, 13 / 4, 13 / 4, 1, 1, 1, 1, 1, 1]
  have n : ∀ i, ‖q i‖ ^ 6 = (![1, 1, 1, 8, 8, 8, 8, 8, 8] : Fin 9 → ℝ) i := by
    intro i
    rw [show ‖q i‖ ^ 6 = (‖q i‖ ^ 2) ^ 3 by ring, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    fin_cases i <;> simp [q] <;> norm_num
  refine ⟨q, w, fun i h => ?_, fun i => by fin_cases i <;> simp [w], ?_⟩
  · have := n i
    rw [h] at this
    fin_cases i <;> simp at this
  · ext k
    have e : (∑ i, w i • YY (q i)) k = √(wei k) * ∑ i, w i * (har (q i 0) (q i 1) (q i 2) k / (![1, 1, 1, 8, 8, 8, 8, 8, 8] : Fin 9 → ℝ) i) := by
      rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [PiLp.smul_apply, YY, smul_eq_mul, n]; ring
    rw [e]
    have : ∑ i, w i * (har (q i 0) (q i 1) (q i 2) k / (![1, 1, 1, 8, 8, 8, 8, 8, 8] : Fin 9 → ℝ) i) = 0 := by
      fin_cases k <;> simp [Fin.sum_univ_succ, w, q, har] <;> norm_num
    rw [this]; simp

/-- **The mean of `Y` is 0.** -/
theorem mean_zero : ∫ p, YY p ∂dir = 0 := by
  have hV : VV Set.univ = ∫ p, YY p ∂dir := by unfold VV; rw [Measure.restrict_univ]
  rw [← hV]
  set m := VV Set.univ with hm
  -- the product with `Y(q)` is the same for all `q`
  have norm_eq : ∀ q, YY q = YY ((‖q‖⁻¹) • q) := fun q => by
    by_cases h : q = 0
    · simp [h]
    · exact (YY_smul (inv_ne_zero (norm_ne_zero_iff.2 h)) q).symm
  have key : ∀ q r : E, q ≠ 0 → r ≠ 0 → ⟪m, YY q⟫_ℝ = ⟪m, YY r⟫_ℝ := by
    intro q r hq hr
    rw [norm_eq q, norm_eq r]
    set u := (‖q‖⁻¹) • q
    set v := (‖r‖⁻¹) • r
    have h1 : ‖u‖ = ‖v‖ := by
      simp only [u, v, norm_smul, norm_inv, norm_norm]
      rw [inv_mul_cancel₀ (norm_ne_zero_iff.2 hq), inv_mul_cancel₀ (norm_ne_zero_iff.2 hr)]
    let L : E ≃ₗᵢ[ℝ] E := (ℝ ∙ (u - v))ᗮ.reflection
    have hL : L u = v := Submodule.reflection_sub h1
    rw [hm, VV_inner, VV_inner, ← PatternRule.dir_integral L Set.univ (fun p => ⟪YY p, YY v⟫_ℝ), Set.preimage_univ]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    change ⟪YY p, YY u⟫_ℝ = ⟪YY (L p), YY v⟫_ℝ
    rw [← hL, YY_iso]
  obtain ⟨q, w, hq, hw, h0⟩ := design
  have h1 : (∑ i, w i) * ⟪m, YY (q 0)⟫_ℝ = 0 := by
    have : ⟪m, ∑ i, w i • YY (q i)⟫_ℝ = 0 := by rw [h0, inner_zero_right]
    rw [inner_sum] at this
    rw [Finset.sum_mul, ← this]
    exact Finset.sum_congr rfl fun i _ => by rw [inner_smul_right, key (q 0) (q i) (hq 0) (hq i)]
  have h2 : ⟪m, YY (q 0)⟫_ℝ = 0 := (mul_eq_zero.1 h1).resolve_left (Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty).ne'
  have h3 : ⟪m, m⟫_ℝ = 0 := by
    nth_rw 2 [hm]
    rw [inner_VV]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun p => ?_)
    change ⟪m, YY p⟫_ℝ = 0
    by_cases hp : p = 0
    · rw [hp, YY_zero, inner_zero_right]
    · rw [key p (q 0) hp (hq 0), h2]
  exact inner_self_eq_zero.1 h3

end NegativeSixth
