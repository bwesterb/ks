import EdgeAdditions.Corner

/-!
# The share of the region (math-model 077, section 3, with a cruder density)
-/

open MeasureTheory Set
open scoped InnerProductSpace ENNReal
open Classical

namespace EdgeAdditions

open TriangleRules (E)
open Independent Polygon StarBases CapRule
open TenBases (ballMeasure)

variable {f₁ f₂ f₃ : E} {U W γ δ : ℝ}

theorem region_iff (p : E) : p ∈ Region f₁ f₂ f₃ U W γ δ ↔ ⟪p, f₁⟫_ℝ ≠ 0 ∧ 1 < ⟪p, f₂⟫_ℝ / ⟪p, f₁⟫_ℝ ∧
    W + (⟪p, f₂⟫_ℝ / ⟪p, f₁⟫_ℝ - 1) * δ < ⟪p, f₃⟫_ℝ / ⟪p, f₁⟫_ℝ ∧ ⟪p, f₃⟫_ℝ / ⟪p, f₁⟫_ℝ < U - (⟪p, f₂⟫_ℝ / ⟪p, f₁⟫_ℝ - 1) * γ := by
  constructor
  · rintro ⟨h, t, r0, e1, e2, h0, h1, h2⟩
    have a : ⟪p, f₂⟫_ℝ / ⟪p, f₁⟫_ℝ = 1 + h := by rw [e1]; field_simp
    have b : ⟪p, f₃⟫_ℝ / ⟪p, f₁⟫_ℝ = t := by rw [e2]; field_simp
    rw [a, b, add_sub_cancel_left]; exact ⟨r0, by linarith, h1, h2⟩
  · rintro ⟨r0, h0, h1, h2⟩
    exact ⟨_, _, r0, by field_simp; ring, by field_simp, by linarith, h1, h2⟩

theorem measurable_region (f₁ f₂ f₃ : E) (U W γ δ : ℝ) : MeasurableSet (Region f₁ f₂ f₃ U W γ δ) := by
  have e : Region f₁ f₂ f₃ U W γ δ = {p | ⟪p, f₁⟫_ℝ ≠ 0} ∩ ({p | 1 < ⟪p, f₂⟫_ℝ / ⟪p, f₁⟫_ℝ} ∩
    ({p | W + (⟪p, f₂⟫_ℝ / ⟪p, f₁⟫_ℝ - 1) * δ < ⟪p, f₃⟫_ℝ / ⟪p, f₁⟫_ℝ} ∩ {p | ⟪p, f₃⟫_ℝ / ⟪p, f₁⟫_ℝ < U - (⟪p, f₂⟫_ℝ / ⟪p, f₁⟫_ℝ - 1) * γ})) := by
    ext p; exact region_iff p
  rw [e]
  refine ((measurableSet_eq_fun (by fun_prop) measurable_const).compl).inter ((measurableSet_lt measurable_const (by fun_prop)).inter
    ((measurableSet_lt (by fun_prop) (by fun_prop)).inter (measurableSet_lt (by fun_prop) (by fun_prop))))

/-- The planar triangle. -/
def Tri (U W γ δ d : ℝ) : Set (ℝ × ℝ) := regionBetween (fun y => W + (y - 1) * δ) (fun y => U - (y - 1) * γ) (Ioo 1 (1 + d))

theorem measurable_tri (U W γ δ d : ℝ) : MeasurableSet (Tri U W γ δ d) :=
  measurableSet_regionBetween (by fun_prop) (by fun_prop) measurableSet_Ioo

theorem volume_tri {d : ℝ} (hd : 0 ≤ d) (e : d * (γ + δ) = U - W) (g : 0 ≤ γ + δ) : volume (Tri U W γ δ d) = ENNReal.ofReal ((U - W) * d / 2) := by
  unfold Tri
  have i : ∀ k m : ℝ, IntegrableOn (fun y => k + (y - 1) * m) (Ioo 1 (1 + d)) := fun k m =>
    (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self
  rw [Measure.volume_eq_prod, volume_regionBetween_eq_integral (i W δ) (by simpa only [sub_eq_add_neg, neg_mul, mul_neg] using i U (-γ)) measurableSet_Ioo fun y hy => by
    have : (y - 1) * (γ + δ) ≤ d * (γ + δ) := by gcongr; linarith [hy.2]
    linarith]
  congr 1
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)]
  have h : ∀ y ∈ uIcc 1 (1 + d), HasDerivAt (fun y => (U - W) * y - (γ + δ) * (y - 1) ^ 2 / 2) ((fun y => U - (y - 1) * γ) y - (fun y => W + (y - 1) * δ) y) y := by
    intro y _
    have h1 := ((hasDerivAt_id y).const_mul (U - W)).sub ((((hasDerivAt_id y).sub_const 1).pow 2).const_mul ((γ + δ) / 2))
    refine (h1.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
    · simp; ring
    · simp; ring
  have j := intervalIntegral.integral_eq_sub_of_hasDerivAt h (Continuous.intervalIntegrable (by fun_prop) _ _)
  simp only [Pi.sub_apply] at j ⊢
  rw [j]; linear_combination (-d / 2) * e

/-- **The share**, from the part of the cone in the ball with first coordinate below `r`. -/
theorem share {f₁ f₂ f₃ : E} (F : Frame f₁ f₂ f₃) {r d : ℝ} (r0 : 0 < r) (hW : 0 < W) (hU : W < U) (g0 : 0 < γ) (g1 : 0 < δ) (hd : 0 < d) (e : d * (γ + δ) = U - W)
    (hr : r ^ 2 * (1 + (1 + d) ^ 2 + U ^ 2) ≤ 1) : r ^ 3 * ((U - W) * d) / (4 * Real.pi) ≤ sh (Region f₁ f₂ f₃ U W γ δ) := by
  have hπ := Real.pi_pos
  let D : Set (ℝ × ℝ × ℝ) := {q | q.1 ∈ Ioo 0 r ∧ q.1⁻¹ • q.2 ∈ Tri U W γ δ d}
  have mD : MeasurableSet D := (measurable_fst measurableSet_Ioo).inter
    ((show Measurable fun q : ℝ × ℝ × ℝ => q.1⁻¹ • q.2 by fun_prop) (measurable_tri U W γ δ d))
  set K := (U - W) * d / 2 with hK
  have K0 : 0 ≤ K := by rw [hK]; have : 0 < U - W := by linarith
                        positivity
  have vD : volume D = ENNReal.ofReal (r ^ 3 / 3 * K) := by
    rw [Measure.volume_eq_prod, Measure.prod_apply mD]
    have s : ∀ s : ℝ, volume (Prod.mk s ⁻¹' D) = (Ioo 0 r).indicator (fun s => ENNReal.ofReal (s ^ 2 * K)) s := by
      intro s
      by_cases hs : s ∈ Ioo 0 r
      · rw [indicator_of_mem hs]
        have e1 : Prod.mk s ⁻¹' D = (fun q : ℝ × ℝ => s⁻¹ • q) ⁻¹' Tri U W γ δ d := by
          ext q; exact ⟨fun h => h.2, fun h => ⟨hs, h⟩⟩
        rw [e1, Measure.addHaar_preimage_smul _ (inv_ne_zero hs.1.ne'), volume_tri hd.le e (by linarith), ← ENNReal.ofReal_mul (abs_nonneg _)]
        congr 2
        simp only [Module.finrank_prod, Module.finrank_self, inv_pow, inv_inv]
        exact abs_of_nonneg (sq_nonneg s)
      · rw [indicator_of_notMem hs]
        have e1 : Prod.mk s ⁻¹' D = ∅ := by ext q; exact ⟨fun h => hs h.1, fun h => h.elim⟩
        rw [e1, measure_empty]
    simp only [s]
    rw [lintegral_indicator measurableSet_Ioo, ← ofReal_integral_eq_lintegral_ofReal
      ((Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self) (Filter.Eventually.of_forall fun s => mul_nonneg (sq_nonneg s) K0)]
    congr 1
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le r0.le, intervalIntegral.integral_mul_const, integral_pow]
    norm_num
  let A : Set E := {p | co f₁ f₂ f₃ p ∈ D}
  have mA : MeasurableSet A := (co_preserving F).measurable mD
  have vA : volume A = ENNReal.ofReal (r ^ 3 / 3 * K) := by rw [← vD]; exact (co_preserving F).measure_preimage mD.nullMeasurableSet
  have inA : ∀ p ∈ A, 0 < ⟪p, f₁⟫_ℝ ∧ ‖p‖ < 1 ∧ p ∈ Region f₁ f₂ f₃ U W γ δ := by
    rintro p ⟨⟨h0, h1⟩, ⟨h2, h3⟩, h4, h5⟩
    simp only [co, smul_eq_mul, Prod.smul_mk] at h0 h1 h2 h3 h4 h5
    set s := ⟪p, f₁⟫_ℝ with hs
    have a : ⟪p, f₂⟫_ℝ = s * (s⁻¹ * ⟪p, f₂⟫_ℝ) := by field_simp
    have b : ⟪p, f₃⟫_ℝ = s * (s⁻¹ * ⟪p, f₃⟫_ℝ) := by field_simp
    refine ⟨h0, ?_, ?_⟩
    · have n := F.norm_sq p
      set y := s⁻¹ * ⟪p, f₂⟫_ℝ
      set t := s⁻¹ * ⟪p, f₃⟫_ℝ
      have t0 : 0 < t := lt_trans (by have : 0 < (y - 1) * δ := mul_pos (by linarith) g1
                                      linarith) h4
      have tU : t ≤ U := h5.le.trans (by have : 0 < (y - 1) * γ := mul_pos (by linarith) g0
                                         linarith)
      have y2 : y ^ 2 ≤ (1 + d) ^ 2 := by gcongr
      have t2 : t ^ 2 ≤ U ^ 2 := by gcongr
      have lt : ‖p‖ ^ 2 < 1 := by
        rw [n, ← hs, a, b]
        calc s ^ 2 + (s * y) ^ 2 + (s * t) ^ 2 = s ^ 2 * (1 + y ^ 2 + t ^ 2) := by ring
          _ < r ^ 2 * (1 + y ^ 2 + t ^ 2) := by gcongr
          _ ≤ r ^ 2 * (1 + (1 + d) ^ 2 + U ^ 2) := by gcongr
          _ ≤ 1 := hr
      exact (sq_lt_one_iff₀ (norm_nonneg _)).1 lt
    · rw [region_iff]
      simp only [div_eq_inv_mul, ← hs]
      exact ⟨h0.ne', h2, h4, h5⟩
  have bA : ballMeasure A = ENNReal.ofReal (r ^ 3 / 3 * K) := by
    rw [ballMeasure, Measure.restrict_apply mA, inter_eq_left.2, vA]
    intro p hp; simpa using (inA p hp).2.1
  have sA : sh A = r ^ 3 * ((U - W) * d) / (8 * Real.pi) := by
    rw [sh_eq] at bA
    have := (ENNReal.ofReal_eq_ofReal_iff (mul_nonneg (by positivity) (sh_nonneg _)) (by positivity)).1 bA
    rw [hK] at this
    rw [eq_div_iff (by positivity)]; linarith
  have sub : A ∪ {p | -p ∈ A} ⊆ Region f₁ f₂ f₃ U W γ δ := by
    rintro p (hp | hp)
    · exact (inA p hp).2.2
    · have := (inA _ hp).2.2
      rw [region_iff] at this ⊢
      simpa only [inner_neg_left, neg_div_neg_eq, ne_eq, neg_eq_zero] using this
  have mA' : MeasurableSet {p : E | -p ∈ A} := measurable_neg mA
  have := sh_mono sub
  rw [sh_union (disjoint_left.2 fun p h1 h2 => by
    have := (inA _ h2).1; rw [inner_neg_left] at this; linarith [(inA p h1).1]) mA', sh_neg, sA] at this
  refine le_trans (le_of_eq ?_) this
  field_simp; ring

end EdgeAdditions
