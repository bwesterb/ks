import OddCycleMean.Sphere

/-!
# The three integrals of section 2

`D = {p : |⟪p,a⟫| ≤ |⟪p,b⟫|, |⟪p,c⟫|}`, the directions where `a` has the least absolute coordinate.  With `Q = (1 - 1/√3)/π`:
`mean 1_D = 1/3`, `mean 1_D a² = 1/9 - 2Q/3 = F₀/3`, `mean 1_D |a|(|b| + |c|) = 2Q/3`.
-/

open MeasureTheory Set TriangleRules
open Polygon StarBases PatternRule Mates SharedWinner WeightedWinners TwoAverages OddHoles
open scoped InnerProductSpace ENNReal

namespace OddCycleMean
variable {a b c : E}

/-- `Q` of the text. -/
noncomputable def Q : ℝ := (1 - 1 / √3) / Real.pi

lemma basisMean_eq : basisMean = 1 / 3 - 2 * Q := by unfold basisMean Q; ring

/-- `min(|cos u|, |sin u|)` -/
noncomputable def mm (u : ℝ) : ℝ := min |Real.cos u| |Real.sin u|

/-- The largest height in `D` at azimuth `u`. -/
noncomputable def hh (u : ℝ) : ℝ := mm u / √(1 + mm u ^ 2)

lemma mm_nonneg (u : ℝ) : 0 ≤ mm u := le_min (abs_nonneg _) (abs_nonneg _)
lemma hh_nonneg (u : ℝ) : 0 ≤ hh u := div_nonneg (mm_nonneg u) (Real.sqrt_nonneg _)
lemma one_sub_hh (u : ℝ) : 1 - hh u ^ 2 = 1 / (1 + mm u ^ 2) := by
  have : (0:ℝ) < 1 + mm u ^ 2 := by positivity
  rw [hh, div_pow, Real.sq_sqrt this.le]; field_simp; ring
lemma hh_le (u : ℝ) : hh u ≤ 1 := by
  have h := one_sub_hh u
  have : 0 < 1 / (1 + mm u ^ 2) := by positivity
  nlinarith [hh_nonneg u]
lemma continuous_mm : Continuous mm := by unfold mm; fun_prop
lemma continuous_hh : Continuous hh := by
  unfold hh; exact continuous_mm.div (by have := continuous_mm; fun_prop) fun u => by positivity

lemma mm_add (u : ℝ) : mm (u + Real.pi / 2) = mm u := by
  unfold mm; rw [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, abs_neg, min_comm]
lemma mm_sub (u : ℝ) : mm (Real.pi / 2 - u) = mm u := by
  unfold mm; rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, min_comm]

/-- In terms of the height: `z ≤ hh u` iff `z² ≤ (1 - z²) cos²u` and `z² ≤ (1 - z²) sin²u`. -/
lemma le_hh {z u : ℝ} (h0 : 0 ≤ z) (_ : z ≤ 1) :
    z ≤ hh u ↔ z ^ 2 ≤ (1 - z ^ 2) * Real.cos u ^ 2 ∧ z ^ 2 ≤ (1 - z ^ 2) * Real.sin u ^ 2 := by
  have p : (0:ℝ) < 1 + mm u ^ 2 := by positivity
  have e : z ≤ hh u ↔ z ^ 2 * (1 + mm u ^ 2) ≤ mm u ^ 2 := by
    rw [← pow_le_pow_iff_left₀ h0 (hh_nonneg u) two_ne_zero, hh, div_pow, Real.sq_sqrt p.le, le_div_iff₀ p]
  rw [e]
  rcases le_total |Real.cos u| |Real.sin u| with h | h
  · have hm : mm u ^ 2 = Real.cos u ^ 2 := by rw [mm, min_eq_left h, sq_abs]
    have := sq_le_sq.2 h
    rw [hm]
    exact ⟨fun k => ⟨by linarith, by nlinarith⟩, fun k => by linarith [k.1]⟩
  · have hm : mm u ^ 2 = Real.sin u ^ 2 := by rw [mm, min_eq_right h, sq_abs]
    have := sq_le_sq.2 h
    rw [hm]
    exact ⟨fun k => ⟨by nlinarith, by linarith⟩, fun k => by linarith [k.2]⟩

/-- `a` has the least absolute coordinate. -/
def D (a b c : E) : Set E := {p | ⟪p, a⟫_ℝ ^ 2 ≤ ⟪p, b⟫_ℝ ^ 2 ∧ ⟪p, a⟫_ℝ ^ 2 ≤ ⟪p, c⟫_ℝ ^ 2}

lemma measurableSet_D : MeasurableSet (D a b c) := by
  have m1 : MeasurableSet {p : E | ⟪p, a⟫_ℝ ^ 2 ≤ ⟪p, b⟫_ℝ ^ 2} := measurableSet_le (by fun_prop) (by fun_prop)
  have m2 : MeasurableSet {p : E | ⟪p, a⟫_ℝ ^ 2 ≤ ⟪p, c⟫_ℝ ^ 2} := measurableSet_le (by fun_prop) (by fun_prop)
  exact m1.inter m2

/-- Mean over `D` of a function of height and azimuth. -/
lemma mean_D (h : Frame a b c) {f : E → ℝ} (mf : Measurable f) (f0 : ∀ p, 0 ≤ f p) {k : ℝ × ℝ → ℝ} (ck : Continuous k)
    (k0 : ∀ q, 0 ≤ q.1 → q.1 ≤ 1 → 0 ≤ k q) (per : ∀ z u, k (z, u + Real.pi) = k (z, u))
    (char : ∀ p ≠ 0, ∀ α, Az a b c p α → f p = k (ht a p, α)) {J : ℝ → ℝ} (cJ : Continuous J)
    (hJ : ∀ u, ∫ z in (0:ℝ)..hh u, k (z, u) = J u) :
    ∫ p, (D a b c).indicator f p ∂dir = 1 / Real.pi * ∫ u in (0:ℝ)..Real.pi, J u := by
  classical
  have hπ := Real.pi_pos
  let S : Set (ℝ × ℝ) := {q | q.1 ≤ hh q.2}
  have mS : MeasurableSet S := measurableSet_le measurable_fst (continuous_hh.measurable.comp measurable_snd)
  have hhp : ∀ u, hh (u + Real.pi) = hh u := fun u => by
    unfold hh; rw [show u + Real.pi = u + Real.pi / 2 + Real.pi / 2 by ring, mm_add, mm_add]
  have H := polar_fun h (f := fun p => ENNReal.ofReal ((D a b c).indicator f p)) (mf.indicator measurableSet_D).ennreal_ofReal
    (Φ := fun q => ENNReal.ofReal (S.indicator k q)) (ck.measurable.indicator mS).ennreal_ofReal
    (fun z u => by simp only [S, indicator, mem_ofPred_eq, hhp, per]) (by
      intro p hp α hα
      congr 1
      have n := norm_pos_iff.2 hp
      have z := ht_mem h.na p
      have e1 := hα 0
      have e2 := hα (Real.pi / 2)
      rw [inner_at, Real.cos_zero, Real.sin_zero, zero_sub, Real.cos_neg] at e1
      rw [inner_at, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi_div_two_sub] at e2
      simp only [one_mul, zero_mul, add_zero, zero_add] at e1 e2
      have : p ∈ D a b c ↔ (ht a p, α) ∈ S := by
        show _ ∧ _ ↔ ht a p ≤ hh α
        have n2 : 0 < ‖p‖ ^ 2 := by positivity
        rw [le_hh z.1 z.2, ht_sq hp, e1, e2, mul_le_mul_iff_right₀ n2, mul_le_mul_iff_right₀ n2]
      simp only [indicator, this, char p hp α hα])
  have inner : ∀ u, ∫⁻ z in Icc (0:ℝ) 1, ENNReal.ofReal (S.indicator k (z, u)) = ENNReal.ofReal (J u) := by
    intro u
    have e : (fun z => ENNReal.ofReal (S.indicator k (z, u))) = (Iic (hh u)).indicator fun z => ENNReal.ofReal (k (z, u)) := by
      ext z; by_cases hz : z ≤ hh u <;> simp [S, indicator, hz]
    have cz : Continuous fun z => k (z, u) := by fun_prop
    have se : Icc (0:ℝ) 1 ∩ Iic (hh u) = Icc 0 (hh u) := by
      ext z; simp only [mem_inter_iff, mem_Icc, mem_Iic]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans (hh_le u)⟩, h.2⟩⟩
    rw [e, setLIntegral_indicator measurableSet_Iic, inter_comm, se, ← ofReal_integral_eq_lintegral_ofReal cz.integrableOn_Icc,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (hh_nonneg u), hJ]
    exact (ae_restrict_iff' measurableSet_Icc).2 (.of_forall fun z hz => k0 _ hz.1 (hz.2.trans (hh_le u)))
  simp only [inner] at H
  have J0 : ∀ u, 0 ≤ J u := fun u => by
    rw [← hJ]; exact intervalIntegral.integral_nonneg (hh_nonneg u) fun z hz => k0 _ hz.1 (hz.2.trans (hh_le u))
  rw [← ofReal_integral_eq_lintegral_ofReal cJ.integrableOn_Ioc (.of_forall J0), ← intervalIntegral.integral_of_le hπ.le] at H
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun p => indicator_nonneg (fun p _ => f0 p) p)
    (mf.indicator measurableSet_D).aestronglyMeasurable]
  have := congrArg ENNReal.toReal H
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hπ.le, ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg hπ.le fun u _ => J0 u)] at this
  rw [← this]; field_simp

/-- A function with the symmetries of the square: four times the integral over a half quadrant. -/
lemma four_times {J : ℝ → ℝ} (cJ : Continuous J) (h1 : ∀ u, J (u + Real.pi / 2) = J u) (h2 : ∀ u, J (Real.pi / 2 - u) = J u) :
    ∫ u in (0:ℝ)..Real.pi, J u = 4 * ∫ u in (0:ℝ)..(Real.pi / 4), J u := by
  have I : ∀ s t : ℝ, IntervalIntegrable J volume s t := fun s t => cJ.intervalIntegrable s t
  have e1 : ∫ u in (Real.pi / 2)..Real.pi, J u = ∫ u in (0:ℝ)..(Real.pi / 2), J u := by
    have := intervalIntegral.integral_comp_add_right (a := 0) (b := Real.pi / 2) J (Real.pi / 2)
    simp only [h1] at this
    rw [this]; congr 1 <;> ring
  have e2 : ∫ u in (Real.pi / 4)..(Real.pi / 2), J u = ∫ u in (0:ℝ)..(Real.pi / 4), J u := by
    have := intervalIntegral.integral_comp_sub_left (a := 0) (b := Real.pi / 4) J (Real.pi / 2)
    simp only [h2] at this
    rw [this]; congr 1 <;> ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (I 0 (Real.pi / 2)) (I _ _), e1,
    ← intervalIntegral.integral_add_adjacent_intervals (I 0 (Real.pi / 4)) (I _ _), e2]; ring

/-- `√(1 + sin²u)` -/
noncomputable def rr (u : ℝ) : ℝ := √(1 + Real.sin u ^ 2)
lemma rr_pos (u : ℝ) : 0 < rr u := by unfold rr; positivity
lemma rr_sq (u : ℝ) : rr u ^ 2 = 1 + Real.sin u ^ 2 := Real.sq_sqrt (by positivity)
lemma hasDeriv_rr (u : ℝ) : HasDerivAt rr (Real.sin u * Real.cos u / rr u) u := by
  have h : HasDerivAt (fun u => 1 + Real.sin u ^ 2) (2 * Real.sin u ^ 1 * Real.cos u) u := by
    simpa using ((Real.hasDerivAt_sin u).pow 2).const_add 1
  have h2 : HasDerivAt rr (2 * Real.sin u ^ 1 * Real.cos u / (2 * rr u)) u := h.sqrt (by positivity)
  refine h2.congr_deriv ?_
  have := (rr_pos u).ne'
  field_simp

lemma mm_small {u : ℝ} (hu : u ∈ Icc 0 (Real.pi / 4)) : mm u = Real.sin u ∧ 0 ≤ Real.sin u ∧ 0 < Real.cos u := by
  have hπ := Real.pi_pos
  have s0 : 0 ≤ Real.sin u := Real.sin_nonneg_of_nonneg_of_le_pi hu.1 (by linarith [hu.2])
  have c0 : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have : Real.sin u ≤ Real.cos u := by
    rw [← Real.cos_pi_div_two_sub]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hu.1 (by linarith [hu.1]) (by linarith [hu.2])
  exact ⟨by rw [mm, abs_of_nonneg s0, abs_of_pos c0, min_eq_right this], s0, c0⟩

lemma hh_small {u : ℝ} (hu : u ∈ Icc 0 (Real.pi / 4)) : hh u = Real.sin u / rr u := by rw [hh, (mm_small hu).1]; rfl

lemma root32 : rr (Real.pi / 4) = √3 / √2 := by
  rw [rr, Real.sin_pi_div_four, ← Real.sqrt_div (by norm_num)]; congr 1
  rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num

lemma arcs : Real.arcsin (Real.cos (Real.pi / 4) / √2) = Real.pi / 6 ∧ Real.arcsin (Real.cos 0 / √2) = Real.pi / 4 := by
  have hπ := Real.pi_pos
  have s2 : √2 ≠ 0 := by positivity
  constructor
  · rw [Real.cos_pi_div_four, show √2 / 2 / √2 = Real.sin (Real.pi / 6) by rw [Real.sin_pi_div_six]; field_simp]
    exact Real.arcsin_sin (by linarith) (by linarith)
  · rw [Real.cos_zero, show 1 / √2 = Real.sin (Real.pi / 4) by
      rw [Real.sin_pi_div_four]; field_simp; exact (Real.sq_sqrt (by norm_num)).symm]
    exact Real.arcsin_sin (by linarith) (by linarith)

lemma deriv_arc (u : ℝ) : HasDerivAt (fun u => -Real.arcsin (Real.cos u / √2)) (Real.sin u / rr u) u := by
  have s2 : 0 < √2 := by positivity
  have q2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have lt : (Real.cos u / √2) ^ 2 < 1 := by
    rw [div_pow, q2]; have := Real.cos_sq_le_one u; linarith
  have b := abs_lt.1 (sq_lt_one_iff_abs_lt_one _ |>.1 lt)
  have h : HasDerivAt (fun u => -Real.arcsin (Real.cos u / √2)) (-(1 / √(1 - (Real.cos u / √2) ^ 2) * (-Real.sin u / √2))) u :=
    (HasDerivAt.comp (h₂ := Real.arcsin) (h := fun u => Real.cos u / √2) u (Real.hasDerivAt_arcsin b.1.ne' b.2.ne) ((Real.hasDerivAt_cos u).div_const √2)).neg
  refine h.congr_deriv ?_
  have : √(1 - (Real.cos u / √2) ^ 2) = rr u / √2 := by
    rw [rr, ← Real.sqrt_div (by positivity)]; congr 1
    rw [div_pow, q2]; have := Real.sin_sq_add_cos_sq u; linarith
  rw [this]; have := (rr_pos u).ne'; field_simp

/-- `∫ sin/√(1+sin²)` -/
lemma int1 : ∫ u in (0:ℝ)..(Real.pi / 4), hh u = Real.pi / 12 := by
  have hπ := Real.pi_pos
  rw [intervalIntegral.integral_congr (g := fun u => Real.sin u / rr u)]
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => deriv_arc u)
      ((Real.continuous_sin.div (by unfold rr; fun_prop) fun u => (rr_pos u).ne').intervalIntegrable _ _), arcs.1, arcs.2]; ring
  · intro u hu; rw [uIcc_of_le (by linarith)] at hu; exact hh_small hu

lemma deriv_cr (u : ℝ) : HasDerivAt (fun u => Real.cos u / (2 * rr u)) (-(Real.sin u / rr u ^ 3)) u := by
  have r := rr_pos u
  have h : HasDerivAt (fun u => Real.cos u / (2 * rr u)) _ u := (Real.hasDerivAt_cos u).div ((hasDeriv_rr u).const_mul 2) (by positivity)
  refine h.congr_deriv ?_
  have e := rr_sq u
  have := Real.sin_sq_add_cos_sq u
  field_simp
  linear_combination -Real.sin u * (e + this)

lemma deriv_sr (u : ℝ) : HasDerivAt (fun u => Real.sin u / rr u) (Real.cos u / rr u ^ 3) u := by
  have r := rr_pos u
  have h : HasDerivAt (fun u => Real.sin u / rr u) _ u := (Real.hasDerivAt_sin u).div (hasDeriv_rr u) (by positivity)
  refine h.congr_deriv ?_
  have e := rr_sq u
  field_simp
  linear_combination Real.cos u * e

lemma vals : Real.cos (Real.pi / 4) / (2 * rr (Real.pi / 4)) = 1 / (2 * √3) ∧ Real.sin (Real.pi / 4) / rr (Real.pi / 4) = 1 / √3 ∧ rr 0 = 1 := by
  have q2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, by simp [rr]⟩
  · rw [root32, Real.cos_pi_div_four]; field_simp; linarith
  · rw [root32, Real.sin_pi_div_four]; field_simp; linarith

lemma continuous_rr : Continuous rr := by unfold rr; fun_prop

/-- `∫ h³/3` -/
lemma int2 : ∫ u in (0:ℝ)..(Real.pi / 4), hh u ^ 3 / 3 = (Real.pi / 12 + 1 / (2 * √3) - 1 / 2) / 3 := by
  have hπ := Real.pi_pos
  rw [intervalIntegral.integral_congr (g := fun u => (Real.sin u / rr u + -(Real.sin u / rr u ^ 3)) / 3)]
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => ((deriv_arc u).add (deriv_cr u)).div_const 3)
      ((Continuous.div_const ((Real.continuous_sin.div continuous_rr fun u => (rr_pos u).ne').add
        (Real.continuous_sin.div (continuous_rr.pow 3) fun u => (pow_pos (rr_pos u) 3).ne').neg) _).intervalIntegrable _ _)]
    simp only [Pi.add_apply]
    rw [arcs.1, arcs.2, vals.1, vals.2.2, Real.cos_zero]; ring
  · intro u hu; rw [uIcc_of_le (by linarith)] at hu
    simp only [hh_small hu]
    have := (rr_pos u).ne'
    have e := rr_sq u
    field_simp
    linear_combination -Real.sin u * e

/-- `∫ (cos + sin)(1 - (1 - h²)^(3/2))/3` -/
lemma int3 : ∫ u in (0:ℝ)..(Real.pi / 4), (|Real.cos u| + |Real.sin u|) * (1 - √(1 - hh u ^ 2) ^ 3) / 3 = (1 / 2 - 1 / (2 * √3)) / 3 := by
  have hπ := Real.pi_pos
  rw [intervalIntegral.integral_congr (g := fun u => (Real.cos u + Real.sin u - Real.cos u / rr u ^ 3 + -(Real.sin u / rr u ^ 3)) / 3)]
  · have cc : ∀ {f : ℝ → ℝ}, Continuous f → Continuous fun u => f u / rr u ^ 3 := fun hf =>
      hf.div (continuous_rr.pow 3) fun u => (pow_pos (rr_pos u) 3).ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => (Real.sin u + -Real.cos u - Real.sin u / rr u + Real.cos u / (2 * rr u)) / 3)
      (fun u _ => by
        have h : HasDerivAt (fun u => (Real.sin u + -Real.cos u - Real.sin u / rr u + Real.cos u / (2 * rr u)) / 3) _ u :=
          ((((Real.hasDerivAt_sin u).add (Real.hasDerivAt_cos u).neg).sub (deriv_sr u)).add (deriv_cr u)).div_const 3
        rw [neg_neg] at h; exact h)
      (show IntervalIntegrable (fun u => (Real.cos u + Real.sin u - Real.cos u / rr u ^ 3 + -(Real.sin u / rr u ^ 3)) / 3) volume _ _ from
        ((((Real.continuous_cos.add Real.continuous_sin).sub (cc Real.continuous_cos)).add (cc Real.continuous_sin).neg).div_const _
        |>.intervalIntegrable _ _))]
    rw [vals.1, vals.2.1, vals.2.2, Real.cos_zero, Real.sin_zero, Real.cos_pi_div_four, Real.sin_pi_div_four]; ring
  · intro u hu; rw [uIcc_of_le (by linarith)] at hu
    obtain ⟨m, s0, c0⟩ := mm_small hu
    have r := rr_pos u
    have : √(1 - hh u ^ 2) = 1 / rr u := by rw [one_sub_hh, m, Real.sqrt_div zero_le_one, Real.sqrt_one]; rfl
    simp only [this, abs_of_nonneg s0, abs_of_pos c0]
    field_simp; ring

/-! ### The three means -/

lemma mean_one (h : Frame a b c) : ∫ p, (D a b c).indicator (fun _ => (1:ℝ)) p ∂dir = 1 / 3 := by
  have hπ := Real.pi_pos
  rw [mean_D h measurable_const (fun _ => zero_le_one) (k := fun _ => (1:ℝ)) continuous_const (fun _ _ _ => zero_le_one) (fun _ _ => rfl)
    (fun _ _ _ _ => rfl) continuous_hh (fun u => by simp),
    four_times continuous_hh (fun u => by simp only [hh, mm_add]) (fun u => by simp only [hh, mm_sub]), int1]
  field_simp; norm_num

lemma mean_sq (h : Frame a b c) : ∫ p, (D a b c).indicator (fun p => ⟪p, a⟫_ℝ ^ 2 / ‖p‖ ^ 2) p ∂dir = basisMean / 3 := by
  have hπ := Real.pi_pos
  rw [mean_D h (by fun_prop) (fun _ => by positivity) (k := fun q => q.1 ^ 2) (by fun_prop) (fun _ _ _ => by positivity) (fun _ _ => rfl)
    (fun p hp α _ => by have := norm_pos_iff.2 hp; rw [ht_sq hp]; field_simp) (J := fun u => hh u ^ 3 / 3) (by have := continuous_hh; fun_prop)
    (fun u => by simp; norm_num),
    four_times (by have := continuous_hh; fun_prop) (fun u => by simp only [hh, mm_add]) (fun u => by simp only [hh, mm_sub]), int2, basisMean]
  have : √3 ≠ 0 := by positivity
  field_simp; ring

lemma int_height {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : ∫ z in (0:ℝ)..x, z * √(1 - z ^ 2) = (1 - √(1 - x ^ 2) ^ 3) / 3 := by
  have d : ∀ z ∈ Ioo (0:ℝ) x, HasDerivAt (fun z => -(√(1 - z ^ 2) ^ 3) / 3) (z * √(1 - z ^ 2)) z := by
    intro z hz
    have p : 0 < 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
    have e : HasDerivAt (fun z : ℝ => 1 - z ^ 2) (-(2 * z ^ 1 * 1)) z := by simpa using ((hasDerivAt_id z).pow 2).const_sub 1
    have := (((e.sqrt p.ne').pow 3).neg).div_const 3
    refine (this : HasDerivAt (fun z => -(√(1 - z ^ 2) ^ 3) / 3) _ z).congr_deriv ?_
    have := (Real.sqrt_pos.2 p).ne'
    field_simp; norm_num; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h0 (by fun_prop) d (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp; ring

lemma mean_mix (h : Frame a b c) :
    ∫ p, (D a b c).indicator (fun p => |⟪p, a⟫_ℝ| * (|⟪p, b⟫_ℝ| + |⟪p, c⟫_ℝ|) / ‖p‖ ^ 2) p ∂dir = 2 * Q / 3 := by
  have hπ := Real.pi_pos
  have cJ : Continuous fun u => (|Real.cos u| + |Real.sin u|) * (1 - √(1 - hh u ^ 2) ^ 3) / 3 := by have := continuous_hh; fun_prop
  rw [mean_D h (by fun_prop) (fun _ => by positivity) (k := fun q => q.1 * √(1 - q.1 ^ 2) * (|Real.cos q.2| + |Real.sin q.2|)) (by fun_prop)
    (fun _ _ _ => by positivity) (fun z u => by simp [Real.cos_add_pi, Real.sin_add_pi]) ?_ cJ
    (fun u => by simp only []; rw [intervalIntegral.integral_mul_const, int_height (hh_nonneg u) (hh_le u)]; ring),
    four_times cJ (fun u => by
      have : hh (u + Real.pi / 2) = hh u := by simp only [hh, mm_add]
      rw [this, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, abs_neg, add_comm |Real.sin u|]) (fun u => by
      have : hh (Real.pi / 2 - u) = hh u := by simp only [hh, mm_sub]
      rw [this, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, add_comm |Real.sin u|]), int3, Q]
  · have : √3 ≠ 0 := by positivity
    field_simp; norm_num
  · intro p hp α hα
    have n := norm_pos_iff.2 hp
    have z := ht_mem h.na p
    have z2 : 0 ≤ 1 - ht a p ^ 2 := by nlinarith [z.1, z.2]
    have e1 := hα 0
    have e2 := hα (Real.pi / 2)
    rw [inner_at, Real.cos_zero, Real.sin_zero, zero_sub, Real.cos_neg] at e1
    rw [inner_at, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi_div_two_sub] at e2
    simp only [one_mul, zero_mul, add_zero, zero_add] at e1 e2
    have r : ∀ {s t : ℝ}, s ^ 2 = ‖p‖ ^ 2 * ((1 - ht a p ^ 2) * t ^ 2) → |s| = ‖p‖ * (√(1 - ht a p ^ 2) * |t|) := by
      intro s t e
      rw [← Real.sqrt_sq_eq_abs, e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_mul z2, Real.sqrt_sq n.le, Real.sqrt_sq_eq_abs]
    have e0 : |⟪p, a⟫_ℝ| = ‖p‖ * ht a p := by unfold ht; field_simp
    rw [r e1, r e2, e0]; field_simp

end OddCycleMean
