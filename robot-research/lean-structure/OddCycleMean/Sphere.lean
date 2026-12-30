import OddCycleMean.Statement

/-! # The mean over height and azimuth, with signs -/

open MeasureTheory Set TriangleRules
open Polygon StarBases PatternRule
open scoped InnerProductSpace ENNReal

namespace OddCycleMean
variable {a b c : E}

open Independent (ht an measurable_ht measurable_an ball_cyl)

lemma dir_ne : ∀ᵐ p : E ∂dir, p ≠ 0 := TakeOver.dir_ac.ae_le (Measure.ae_ne volume 0)

/-- The unit vector with height `z` and azimuth `u`, in the coordinates `a, b, c`. -/
noncomputable def pt (z u : ℝ) : ℝ × ℝ × ℝ := (z, √(1 - z ^ 2) * Real.cos u, √(1 - z ^ 2) * Real.sin u)

lemma pt_eq (h : Frame a b c) {p : E} (hp : p ≠ 0) :
    ⟪p, a⟫_ℝ = ‖p‖ * ht a p ∧ ⟪p, b⟫_ℝ = ‖p‖ * (√(1 - ht a p ^ 2) * Real.cos (an b c p)) ∧
    ⟪p, c⟫_ℝ = ‖p‖ * (√(1 - ht a p ^ 2) * Real.sin (an b c p)) := by
  have n := norm_pos_iff.2 hp
  have e1 : ⟪p, a⟫_ℝ = ‖p‖ * ht a p := by unfold ht; field_simp
  set w : ℂ := ⟨⟪p, b⟫_ℝ, ⟪p, c⟫_ℝ⟩ with hw
  have b1 : ⟪p, b⟫_ℝ = ‖w‖ * Real.cos (an b c p) := (Complex.norm_mul_cos_arg w).symm
  have c1 : ⟪p, c⟫_ℝ = ‖w‖ * Real.sin (an b c p) := (Complex.norm_mul_sin_arg w).symm
  have r2 : ‖w‖ ^ 2 = ⟪p, b⟫_ℝ ^ 2 + ⟪p, c⟫_ℝ ^ 2 := by
    rw [b1, c1]; linear_combination -‖w‖ ^ 2 * Real.sin_sq_add_cos_sq (an b c p)
  have sq := h.norm_sq p
  have r : ‖w‖ = ‖p‖ * √(1 - ht a p ^ 2) := by
    nth_rewrite 1 [← Real.sqrt_sq n.le]
    rw [← Real.sqrt_mul (sq_nonneg _), ← Real.sqrt_sq (norm_nonneg w)]
    congr 1; rw [e1] at sq; linarith
  exact ⟨e1, by rw [b1, r]; ring, by rw [c1, r]; ring⟩

lemma dir_apply (A : Set E) : dir A = (ENNReal.ofReal (4 / 3 * Real.pi))⁻¹ * TenBases.ballMeasure A := by
  simp [dir]

/-- The law of height and azimuth on the half space above. -/
lemma map_cyl (h : Frame a b c) : (dir.restrict {p | 0 < ⟪p, a⟫_ℝ}).map (fun p => (ht a p, an b c p)) =
    ENNReal.ofReal (1 / (4 * Real.pi)) • (volume.restrict (Ioo (0:ℝ) 1)).prod (volume.restrict (Ioo (-Real.pi) Real.pi)) := by
  have hπ := Real.pi_pos
  have mm : Measurable fun p : E => (ht a p, an b c p) := (measurable_ht a).prodMk (measurable_an b c)
  ext P hP
  rw [Measure.map_apply mm hP, Measure.restrict_apply (mm hP), Measure.prod_restrict, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply hP, ← Measure.volume_eq_prod, dir_apply]
  have e : (fun p : E => (ht a p, an b c p)) ⁻¹' P ∩ {p | 0 < ⟪p, a⟫_ℝ} = {p | 0 < ⟪p, a⟫_ℝ ∧ (ht a p, an b c p) ∈ P} := by
    ext p; exact and_comm
  rw [e, ball_cyl h hP, ← mul_assoc, ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 2; field_simp

/-- **The mean of an even function**, as an iterated integral. -/
theorem mean_cyl (h : Frame a b c) {f : E → ℝ} (mf : Measurable f) (ev : ∀ p, f (-p) = f p) (f0 : ∀ p, 0 ≤ f p) {Φ : ℝ × ℝ → ℝ}
    (cΦ : Continuous Φ) (Φ0 : ∀ q, 0 ≤ Φ q) (hf : ∀ p, 0 < ⟪p, a⟫_ℝ → f p = Φ (ht a p, an b c p)) :
    ∫ p, f p ∂dir = 1 / (2 * Real.pi) * ∫ u in (-Real.pi)..Real.pi, ∫ z in (0:ℝ)..1, Φ (z, u) := by
  have hπ := Real.pi_pos
  have mm : Measurable fun p : E => (ht a p, an b c p) := (measurable_ht a).prodMk (measurable_an b c)
  have a0 : a ≠ 0 := by rintro rfl; simpa using h.na
  let A : Set E := {p | 0 < ⟪p, a⟫_ℝ}
  have mA : MeasurableSet A := measurableSet_lt measurable_const (by fun_prop)
  have mg : Measurable fun p => ENNReal.ofReal (f p) := mf.ennreal_ofReal
  -- the two halves
  have half : ∫⁻ p, ENNReal.ofReal (f p) ∂dir = 2 * ∫⁻ p in A, ENNReal.ofReal (f p) ∂dir := by
    have s1 := lintegral_add_compl (μ := dir) (fun p => ENNReal.ofReal (f p)) mA
    have null : dir {p : E | ⟪p, a⟫_ℝ = 0} = 0 := by
      refine TakeOver.dir_ac ?_
      have : {p : E | ⟪p, a⟫_ℝ = 0} = ((ℝ ∙ a)ᗮ : Submodule ℝ E) := by
        ext p; simp [Submodule.mem_orthogonal_singleton_iff_inner_left]
      rw [this]
      refine Measure.addHaar_submodule _ _ fun ht => a0 ?_
      have : a ∈ (ℝ ∙ a)ᗮ := ht ▸ Submodule.mem_top
      simpa using Submodule.mem_orthogonal_singleton_iff_inner_left.1 this
    have s2 : ∫⁻ p in Aᶜ, ENNReal.ofReal (f p) ∂dir = ∫⁻ p in {p : E | -p ∈ A}, ENNReal.ofReal (f p) ∂dir := by
      refine setLIntegral_congr ?_
      have : ∀ᵐ p ∂dir, ⟪p, a⟫_ℝ ≠ 0 := by rw [ae_iff]; simpa using null
      filter_upwards [this] with p hp
      apply propext
      show ¬(0 < ⟪p, a⟫_ℝ) ↔ 0 < ⟪-p, a⟫_ℝ
      rw [inner_neg_left, not_lt, neg_pos]; exact ⟨fun h => lt_of_le_of_ne h hp, le_of_lt⟩
    have s3 : ∫⁻ p in {p : E | -p ∈ A}, ENNReal.ofReal (f p) ∂dir = ∫⁻ p in A, ENNReal.ofReal (f p) ∂dir := by
      have P := dir_preserving (LinearIsometryEquiv.neg ℝ (E := E))
      have := P.setLIntegral_comp_preimage mA mg
      simpa [ev, preimage] using this
    rw [← s1, s2, s3, two_mul]
  -- height and azimuth
  have cyl : ∫⁻ p in A, ENNReal.ofReal (f p) ∂dir = ENNReal.ofReal (1 / (4 * Real.pi)) *
      ∫⁻ u in Ioo (-Real.pi) Real.pi, ∫⁻ z in Ioo (0:ℝ) 1, ENNReal.ofReal (Φ (z, u)) := by
    rw [setLIntegral_congr_fun mA (g := fun p => ENNReal.ofReal (Φ (ht a p, an b c p))) fun p hp => by simp only [hf p hp]]
    rw [← lintegral_map (f := fun q => ENNReal.ofReal (Φ q)) cΦ.measurable.ennreal_ofReal mm, map_cyl h, lintegral_smul_measure, smul_eq_mul,
      lintegral_prod_symm _ cΦ.measurable.ennreal_ofReal.aemeasurable]
  have inner : ∀ u, ∫⁻ z in Ioo (0:ℝ) 1, ENNReal.ofReal (Φ (z, u)) = ENNReal.ofReal (∫ z in (0:ℝ)..1, Φ (z, u)) := by
    intro u
    have cz : Continuous fun z => Φ (z, u) := by fun_prop
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, ofReal_integral_eq_lintegral_ofReal
      (cz.integrableOn_Icc.mono_set Ioo_subset_Icc_self) (.of_forall fun z => Φ0 _)]
  have cI : Continuous fun u => ∫ z in (0:ℝ)..1, Φ (z, u) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun u z => Φ (z, u)) (by fun_prop) 0 1
  have I0 : ∀ u, 0 ≤ ∫ z in (0:ℝ)..1, Φ (z, u) := fun u => intervalIntegral.integral_nonneg zero_le_one fun _ _ => Φ0 _
  simp only [inner] at cyl
  rw [← ofReal_integral_eq_lintegral_ofReal (cI.integrableOn_Icc.mono_set Ioo_subset_Icc_self) (.of_forall I0),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)] at cyl
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall f0) mf.aestronglyMeasurable, half, cyl, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg (by linarith) fun u _ => I0 u)]
  simp; ring

end OddCycleMean
