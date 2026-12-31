import ThirtyFiveContacts.Slice
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# The area of the orthogonal projection bounds the share of the sphere

`proj_area`: if the points of the upper half sphere over a set `D` of the unit disc lie in a cone `S` (symmetric in the
centre), then `area D ≤ 2 π Pr[S]`.
-/

open MeasureTheory Set
open scoped InnerProductSpace ENNReal
open TriangleRules

namespace LensEstimate
open Polygon (Frame)
open PatternRule (dir)
open ThirtyFiveContacts (pnt mean_dir measurable_pnt)

/-- The point of the upper half sphere over `(x, y)`. -/
noncomputable def up (a b c : E) (q : ℝ × ℝ) : E := √(1 - q.1 ^ 2 - q.2 ^ 2) • a + q.1 • b + q.2 • c

/-- The heights replaced by the distances from the axis. -/
lemma height_radius {F : ℝ → ℝ≥0∞} : ∫⁻ r in Ioo (0:ℝ) 1, ENNReal.ofReal r * F √(1 - r ^ 2) ≤ ∫⁻ t in Ioo (0:ℝ) 1, F t := by
  have p : ∀ r ∈ Ioo (0:ℝ) 1, 0 < 1 - r ^ 2 := fun r h => by nlinarith [h.1, h.2]
  have im : (fun r : ℝ => √(1 - r ^ 2)) '' Ioo 0 1 = Ioo 0 1 := by
    ext t
    constructor
    · rintro ⟨r, h, rfl⟩
      have := h.1
      exact ⟨Real.sqrt_pos.2 (p r h), by rw [Real.sqrt_lt' one_pos]; nlinarith⟩
    · intro h
      refine ⟨√(1 - t ^ 2), ⟨Real.sqrt_pos.2 (p t h), by rw [Real.sqrt_lt' one_pos]; nlinarith [h.1]⟩, ?_⟩
      show √(1 - √(1 - t ^ 2) ^ 2) = t
      rw [Real.sq_sqrt (p t h).le, sub_sub_cancel, Real.sqrt_sq h.1.le]
  have der : ∀ r ∈ Ioo (0:ℝ) 1, HasDerivWithinAt (fun r : ℝ => √(1 - r ^ 2)) (-(2 * r) / (2 * √(1 - r ^ 2))) (Ioo 0 1) r := by
    intro r h
    have h1 : HasDerivAt (fun r : ℝ => 1 - r ^ 2) (-(2 * r)) r := by simpa using ((hasDerivAt_pow 2 r).const_sub 1)
    exact (h1.sqrt (p r h).ne').hasDerivWithinAt
  have inj : InjOn (fun r : ℝ => √(1 - r ^ 2)) (Ioo 0 1) := by
    intro r hr s hs e
    have e' : √(1 - r ^ 2) = √(1 - s ^ 2) := e
    have := (Real.sqrt_inj (p r hr).le (p s hs).le).1 e'
    exact (sq_eq_sq₀ hr.1.le hs.1.le).1 (by linarith)
  have key := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo der inj F
  rw [im] at key
  rw [key]
  refine setLIntegral_mono' measurableSet_Ioo fun r h => ?_
  gcongr
  have s0 := Real.sqrt_pos.2 (p r h)
  have s1 : √(1 - r ^ 2) ≤ 1 := Real.sqrt_le_one.2 (by nlinarith [sq_nonneg r])
  rw [neg_div, abs_neg, mul_div_mul_left _ _ two_ne_zero, abs_of_nonneg (div_nonneg h.1.le s0.le), le_div_iff₀ s0]
  exact mul_le_of_le_one_right h.1.le s1

theorem proj_area {a b c : E} (h : Frame a b c) {S : Set E} (mS : MeasurableSet S)
    (hS : ∀ (r : ℝ) p, r ≠ 0 → (r • p ∈ S ↔ p ∈ S)) {D : Set (ℝ × ℝ)} (mD : MeasurableSet D)
    (hD : ∀ q ∈ D, q.1 ^ 2 + q.2 ^ 2 < 1 ∧ up a b c q ∈ S) : volume D ≤ ENNReal.ofReal (2 * Real.pi) * dir S := by
  have hπ := Real.pi_pos
  let g : E → ℝ≥0∞ := S.indicator fun _ => 1
  have mg : Measurable g := measurable_const.indicator mS
  have hg : ∀ (r : ℝ) p, r ≠ 0 → g (r • p) = g p := fun r q hr => by
    by_cases hq : q ∈ S
    · simp only [g]; rw [indicator_of_mem hq, indicator_of_mem ((hS r q hr).2 hq)]
    · simp only [g]; rw [indicator_of_notMem hq, indicator_of_notMem fun k => hq ((hS r q hr).1 k)]
  have e := mean_dir h mg hg
  rw [ThirtyFiveContacts.lintegral_one _ mS] at e
  have e2 : ENNReal.ofReal (2 * Real.pi) * dir S = ∫⁻ t in Ioo (0:ℝ) 1, ∫⁻ s in Ioo (-Real.pi) Real.pi, g (pnt a b c t s) := by
    rw [e, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_one_div_cancel (by positivity)]; simp
  rw [e2]
  refine le_trans ?_ height_radius
  have mD' : Measurable (D.indicator fun _ => (1:ℝ≥0∞)) := measurable_const.indicator mD
  rw [← ThirtyFiveContacts.lintegral_one volume mD, ← lintegral_comp_polarCoord_symm, polarCoord_target,
    Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ (by
      refine Measurable.aemeasurable ?_
      have : Measurable fun p : ℝ × ℝ => polarCoord.symm p := by
        simp only [polarCoord_symm_apply]; fun_prop
      exact (measurable_fst.ennreal_ofReal).smul (mD'.comp this))]
  -- outside the disc there is nothing
  have ptw : ∀ r ∈ Ioi (0:ℝ), ∫⁻ s in Ioo (-Real.pi) Real.pi, ENNReal.ofReal r • D.indicator (fun _ => (1:ℝ≥0∞)) (polarCoord.symm (r, s)) ≤
      (Ioo (0:ℝ) 1).indicator (fun r => ENNReal.ofReal r * ∫⁻ s in Ioo (-Real.pi) Real.pi, g (pnt a b c √(1 - r ^ 2) s)) r := by
    intro r hr
    have hr : 0 < r := hr
    by_cases h1 : r < 1
    · rw [indicator_of_mem (show r ∈ Ioo (0:ℝ) 1 from ⟨hr, h1⟩), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun s => ?_
      rw [smul_eq_mul]
      gcongr
      by_cases hq : polarCoord.symm (r, s) ∈ D
      · obtain ⟨-, k⟩ := hD _ hq
        have : up a b c (polarCoord.symm (r, s)) = pnt a b c √(1 - r ^ 2) s := by
          have q : 1 - (r * Real.cos s) ^ 2 - (r * Real.sin s) ^ 2 = 1 - r ^ 2 := by
            linear_combination -r ^ 2 * Real.sin_sq_add_cos_sq s
          simp only [up, pnt, polarCoord_symm_apply]
          rw [q, Real.sq_sqrt (by nlinarith), sub_sub_cancel, Real.sqrt_sq hr.le]
        rw [this] at k
        rw [indicator_of_mem hq]; simp only [g]; rw [indicator_of_mem k]
      · rw [indicator_of_notMem hq]; exact zero_le
    · have : ∀ s, D.indicator (fun _ => (1:ℝ≥0∞)) (polarCoord.symm (r, s)) = 0 := by
        intro s
        refine indicator_of_notMem (fun hq => h1 ?_) _
        have k := (hD _ hq).1
        simp only [polarCoord_symm_apply] at k
        have e3 : (r * Real.cos s) ^ 2 + (r * Real.sin s) ^ 2 = r ^ 2 := by
          linear_combination r ^ 2 * Real.sin_sq_add_cos_sq s
        rw [e3] at k
        nlinarith
      simp only [this, smul_zero, lintegral_zero]; exact zero_le
  refine (setLIntegral_mono' measurableSet_Ioi ptw).trans ?_
  rw [setLIntegral_indicator measurableSet_Ioo, inter_eq_left.2 Ioo_subset_Ioi_self]

end LensEstimate
