import OddHoles.Local
import TwoAverages.Height
import OddCycles.Ring

/-!
# The average over all directions (052, section 3)

`eleven_of`: from a bound `β` for the mean of the smallest squared cosine on an odd hole to a bound for the number of odd holes.
`mean_two`: for two orthogonal rays the mean of the smaller squared cosine is exactly `1/3 - 2/(3π) = 0.1211…`.
-/

open MeasureTheory Set TriangleRules
open Polygon Mates SharedWinner WeightedWinners StarBases PatternRule TwoAverages
open scoped InnerProductSpace ENNReal

namespace OddHoles

/-! ### 1. Means in terms of height and azimuth -/

lemma lintegral_shift {f : ℝ → ℝ≥0∞} (per : ∀ u, f (u + Real.pi) = f u) (α : ℝ) :
    ∫⁻ u in Ioc 0 Real.pi, f (u - α) = ∫⁻ u in Ioc 0 Real.pi, f u := by
  have hπ := Real.pi_pos
  have perz : ∀ (n : ℤ) u, f (u + n * Real.pi) = f u := by
    intro n
    induction n using Int.induction_on with
    | zero => simp
    | succ k ih => intro u; rw [← ih u, ← per (u + (k:ℤ) * Real.pi)]; push_cast; ring_nf
    | pred k ih =>
      intro u
      rw [← ih u, ← per (u + ((-(k:ℤ) - 1 : ℤ) : ℝ) * Real.pi)]; push_cast; ring_nf
  have h1 := (measurePreserving_sub_right (volume : Measure ℝ) α).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.subRight α).measurableEmbedding f (Ioc (0 - α) (Real.pi - α))
  have h2 : (fun u : ℝ => u - α) ⁻¹' Ioc (0 - α) (Real.pi - α) = Ioc 0 Real.pi := by ext u; simp
  rw [h2] at h1
  rw [h1]
  have F1 := isAddFundamentalDomain_Ioc hπ (0 - α)
  have F2 := isAddFundamentalDomain_Ioc hπ 0
  rw [show 0 - α + Real.pi = Real.pi - α by ring] at F1
  rw [zero_add] at F2
  refine F1.setLIntegral_eq F2 f ?_
  rintro ⟨g, hg⟩ u
  obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hg
  show f (n • Real.pi + u) = f u
  rw [zsmul_eq_mul, add_comm]; exact perz n u

variable {a b c : E}

/-- **The mean of a function of height and azimuth.** -/
theorem polar_fun (h : Frame a b c) {f : E → ℝ≥0∞} (mf : Measurable f) {Φ : ℝ × ℝ → ℝ≥0∞} (mΦ : Measurable Φ)
    (per : ∀ z u, Φ (z, u + Real.pi) = Φ (z, u)) (char : ∀ p ≠ 0, ∀ α, Az a b c p α → f p = Φ (ht a p, α)) :
    ENNReal.ofReal Real.pi * ∫⁻ p, f p ∂dir = ∫⁻ u in Ioc 0 Real.pi, ∫⁻ z in Icc 0 1, Φ (z, u) := by
  have hne : ∀ᵐ p ∂dir, p ≠ 0 := TakeOver.dir_ac.ae_le (Measure.ae_ne volume 0)
  have mQ : Measurable fun q : E × ℝ => Φ (ht a q.1, q.2 - azim b c q.1) :=
    mΦ.comp (((measurable_ht a).comp measurable_fst).prodMk (measurable_snd.sub (measurable_azim.comp measurable_fst)))
  have e : ∀ τ : ℝ, ∫⁻ p, Φ (ht a p, τ - azim b c p) ∂dir = ∫⁻ p, f p ∂dir := by
    intro τ
    rw [← (dir_preserving (refl (at' b c (τ / 2)))).lintegral_comp mf]
    refine lintegral_congr_ae ?_
    filter_upwards [hne] with p hp
    have n : ‖refl (at' b c (τ / 2)) p‖ = ‖p‖ := LinearIsometryEquiv.norm_map _ _
    have hh : ht a (refl (at' b c (τ / 2)) p) = ht a p := by unfold ht; rw [n, inner_refl_pole h]
    have hr : refl (at' b c (τ / 2)) p ≠ 0 := by rw [← norm_ne_zero_iff, n]; exact norm_ne_zero_iff.2 hp
    have := char _ hr (τ - azim b c p) (fun t => by
      rw [inner_refl_at h, neg_sq, az_azim h hp, n, hh,
        show τ - t - azim b c p = -(t - (τ - azim b c p)) by ring, Real.cos_neg])
    rw [hh] at this
    exact this.symm
  have sw := lintegral_lintegral_swap (μ := volume.restrict (Ioc 0 Real.pi)) (ν := dir)
    (f := fun τ p => Φ (ht a p, τ - azim b c p)) (mQ.comp measurable_swap).aemeasurable
  simp only [e, lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero] at sw
  rw [mul_comm, sw]
  have e2 : ∀ p : E, ∫⁻ τ in Ioc 0 Real.pi, Φ (ht a p, τ - azim b c p) = ∫⁻ u in Ioc 0 Real.pi, Φ (ht a p, u) := fun p =>
    lintegral_shift (f := fun u => Φ (ht a p, u)) (fun u => per _ _) (azim b c p)
  simp only [e2]
  have mG : Measurable fun z => ∫⁻ u in Ioc 0 Real.pi, Φ (z, u) := mΦ.lintegral_prod_right'
  rw [← lintegral_map mG (measurable_ht a), map_ht h.na]
  exact lintegral_lintegral_swap mΦ.aemeasurable

/-! ### 2. Two orthogonal rays -/

lemma abs_cos_int : ∫ u in (0:ℝ)..Real.pi, |Real.cos (2 * u)| = 2 := by
  have hπ := Real.pi_pos
  have hc : Continuous fun u : ℝ => |Real.cos (2 * u)| := by fun_prop
  have I : ∀ s t : ℝ, IntervalIntegrable (fun u : ℝ => |Real.cos (2 * u)|) volume s t := fun s t => hc.intervalIntegrable s t
  have J : ∀ s t : ℝ, ∫ u in s..t, Real.cos (2 * u) = (Real.sin (2 * t) - Real.sin (2 * s)) / 2 := by
    intro s t
    rw [intervalIntegral.integral_comp_mul_left (fun u => Real.cos u) two_ne_zero, integral_cos, smul_eq_mul]; ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (I 0 (Real.pi / 4)) (I _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (I (Real.pi / 4) (3 * Real.pi / 4)) (I _ _)]
  have h1 : ∫ u in (0:ℝ)..(Real.pi / 4), |Real.cos (2 * u)| = 1 / 2 := by
    rw [intervalIntegral.integral_congr (g := fun u => Real.cos (2 * u))]
    · rw [J, show 2 * (Real.pi / 4) = Real.pi / 2 by ring]; simp
    · intro u hu
      rw [uIcc_of_le (by linarith)] at hu
      exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  have h2 : ∫ u in (Real.pi / 4)..(3 * Real.pi / 4), |Real.cos (2 * u)| = 1 := by
    rw [intervalIntegral.integral_congr (g := fun u => -Real.cos (2 * u))]
    · rw [intervalIntegral.integral_neg, J, show 2 * (Real.pi / 4) = Real.pi / 2 by ring, show 2 * (3 * Real.pi / 4) = Real.pi / 2 + Real.pi by ring,
        Real.sin_add_pi]; simp; norm_num
    · intro u hu
      rw [uIcc_of_le (by linarith)] at hu
      exact abs_of_nonpos (Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [hu.1]) (by linarith [hu.2]))
  have h3 : ∫ u in (3 * Real.pi / 4)..Real.pi, |Real.cos (2 * u)| = 1 / 2 := by
    rw [intervalIntegral.integral_congr (g := fun u => Real.cos (2 * u))]
    · rw [J, show 2 * (3 * Real.pi / 4) = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi, Real.sin_two_pi]; simp
    · intro u hu
      rw [uIcc_of_le (by linarith)] at hu
      refine abs_of_nonneg ?_
      rw [← Real.cos_sub_two_pi]
      exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [hu.1], by linarith [hu.2]⟩
  rw [h1, h2, h3]; norm_num

/-- The smaller squared cosine with two orthogonal unit vectors. -/
noncomputable def low2 (b c p : E) : ℝ := min (⟪p, b⟫_ℝ ^ 2) (⟪p, c⟫_ℝ ^ 2) / ‖p‖ ^ 2

lemma measurable_low2 : Measurable (low2 b c) := by unfold low2; fun_prop

/-- **Two orthogonal rays**: the mean of the smaller squared cosine is `1/3 - 2/(3π)`. -/
theorem mean_two (h : Frame a b c) : ∫ p, low2 b c p ∂dir = 1 / 3 - 2 / (3 * Real.pi) := by
  have hπ := Real.pi_pos
  let g : ℝ × ℝ → ℝ := fun q => (1 - q.1 ^ 2) * (1 / 2 - |Real.cos (2 * q.2)| / 2)
  have cg : Continuous g := by fun_prop
  have cs : ∀ α : ℝ, min (Real.cos α ^ 2) (Real.sin α ^ 2) = 1 / 2 - |Real.cos (2 * α)| / 2 := by
    intro α
    have := Real.sin_sq_add_cos_sq α
    rw [Real.cos_two_mul]
    rcases le_total (Real.cos α ^ 2) (Real.sin α ^ 2) with h | h
    · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right h, abs_of_nonneg (by linarith)]; linarith
  have H := polar_fun h (f := fun p => ENNReal.ofReal (low2 b c p)) measurable_low2.ennreal_ofReal (Φ := fun q => ENNReal.ofReal (g q))
    cg.measurable.ennreal_ofReal (fun z u => by
      simp only [g]; rw [show 2 * (u + Real.pi) = 2 * u + 2 * Real.pi by ring, Real.cos_add_two_pi]) (by
      intro p hp α hα
      have n := norm_pos_iff.2 hp
      have z := ht_mem h.na p
      have e1 := hα 0
      have e2 := hα (Real.pi / 2)
      rw [inner_at, Real.cos_zero, Real.sin_zero, zero_sub, Real.cos_neg] at e1
      rw [inner_at, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi_div_two_sub] at e2
      simp only [one_mul, zero_mul, add_zero, zero_add] at e1 e2
      congr 1
      simp only [low2, g]
      have z2 : 0 ≤ 1 - ht a p ^ 2 := by nlinarith [z.1, z.2]
      rw [e1, e2, ← mul_assoc, ← mul_assoc, ← mul_min_of_nonneg _ _ (by positivity), cs]; field_simp)
  have inner : ∀ u, ∫⁻ z in Icc (0:ℝ) 1, ENNReal.ofReal (g (z, u)) = ENNReal.ofReal (2 / 3 * (1 / 2 - |Real.cos (2 * u)| / 2)) := by
    intro u
    have h0 : 0 ≤ 1 / 2 - |Real.cos (2 * u)| / 2 := by have := Real.abs_cos_le_one (2 * u); linarith
    have cz : Continuous fun z => g (z, u) := by fun_prop
    rw [← ofReal_integral_eq_lintegral_ofReal cz.integrableOn_Icc]
    · congr 1
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
      simp only [g]
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_sub (by simp) (by simp)]
      simp; norm_num
    · refine (ae_restrict_iff' measurableSet_Icc).2 (.of_forall fun z hz => ?_)
      exact mul_nonneg (by nlinarith [hz.1, hz.2]) h0
  simp only [inner] at H
  have co : Continuous fun u : ℝ => 2 / 3 * (1 / 2 - |Real.cos (2 * u)| / 2) := by fun_prop
  have pos : ∀ u : ℝ, 0 ≤ 2 / 3 * (1 / 2 - |Real.cos (2 * u)| / 2) := fun u => by have := Real.abs_cos_le_one (2 * u); linarith
  rw [← ofReal_integral_eq_lintegral_ofReal co.integrableOn_Ioc (.of_forall pos)] at H
  have v2 : ∫ u in (0:ℝ)..Real.pi, |Real.cos (2 * u)| / 2 = 1 := by rw [intervalIntegral.integral_div, abs_cos_int]; norm_num
  have val : ∫ u in Ioc 0 Real.pi, 2 / 3 * (1 / 2 - |Real.cos (2 * u)| / 2) = Real.pi / 3 - 2 / 3 := by
    rw [← intervalIntegral.integral_of_le hπ.le, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (by simp)
      ((by fun_prop : Continuous fun u : ℝ => |Real.cos (2 * u)| / 2).intervalIntegrable _ _), v2]
    simp; ring
  rw [val] at H
  have l0 : ∀ p, 0 ≤ low2 b c p := fun p => by unfold low2; positivity
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall l0) measurable_low2.aestronglyMeasurable]
  have := congrArg ENNReal.toReal H
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hπ.le, ENNReal.toReal_ofReal (by linarith [Real.pi_gt_three])] at this
  field_simp
  linarith

end OddHoles
