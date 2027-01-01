import RestorationChance.Law

/-! # The volume: from two points of the ball to the integral over `p`, `q`, `u` -/

open TriangleRules FrameCover HoleLimits RestoredHoles MeasureTheory Set
open scoped InnerProductSpace ENNReal

namespace RestorationChance

/-! ### Integrals over space, coordinate by coordinate -/

theorem lint3 {g : (Fin 3 → ℝ) → ℝ≥0∞} (hg : Measurable g) : ∫⁻ w, g w = ∫⁻ x, ∫⁻ y, ∫⁻ z, g ![x, y, z] := by
  have h := ((MeasurePreserving.id (volume : Measure ℝ)).prod (volume_preserving_finTwoArrow ℝ)).comp (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)
  have m : Measurable fun w : ℝ × ℝ × ℝ => g ![w.1, w.2.1, w.2.2] := hg.comp (measurable_pi_iff.2 fun i => by fin_cases i <;> simp <;> fun_prop)
  have k := h.lintegral_comp m
  have e : ∀ w : Fin 3 → ℝ, g w = (fun w : ℝ × ℝ × ℝ => g ![w.1, w.2.1, w.2.2]) ((Prod.map id (MeasurableEquiv.finTwoArrow (α := ℝ)) ∘ (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)) w) := fun w => by
    congr 1; ext i; fin_cases i <;> rfl
  rw [lintegral_congr e, k]
  rw [← Measure.volume_eq_prod, Measure.volume_eq_prod, lintegral_prod _ m.aemeasurable]
  refine lintegral_congr fun x => ?_
  exact lintegral_prod _ (m.comp (measurable_prodMk_left (x := x))).aemeasurable

/-- A point of space from its three coordinates. -/
noncomputable def pt (x y z : ℝ) : E := WithLp.toLp 2 ![x, y, z]

theorem meas_pt {α : Type*} [MeasurableSpace α] {f g h : α → ℝ} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) : Measurable fun w => pt (f w) (g w) (h w) := by
  refine (PiLp.volume_preserving_toLp (Fin 3)).measurable.comp (measurable_pi_iff.2 fun i => ?_)
  fin_cases i
  · exact hf
  · exact hg
  · exact hh

theorem lintE {g : E → ℝ≥0∞} (hg : Measurable g) : ∫⁻ w, g w = ∫⁻ x, ∫⁻ y, ∫⁻ z, g (pt x y z) := by
  rw [← (PiLp.volume_preserving_toLp (Fin 3)).lintegral_comp hg]
  exact lint3 (hg.comp (PiLp.volume_preserving_toLp (Fin 3)).measurable)

/-- Scaling on the line. -/
theorem lint_scale {g : ℝ → ℝ≥0∞} (hg : Measurable g) {c : ℝ} (hc : 0 < c) : ∫⁻ x, g x = ENNReal.ofReal c * ∫⁻ x, g (c * x) := by
  have := Real.smul_map_volume_mul_left hc.ne'
  conv_lhs => rw [← this]
  rw [lintegral_smul_measure, lintegral_map hg (measurable_const_mul c), abs_of_pos hc, smul_eq_mul]

/-- The part `z > 0` in the coordinates `p = x/z`, `q = y/z`. -/
theorem outer {g : E → ℝ≥0∞} (hg : Measurable g) : ∫⁻ p, ∫⁻ q, ∫⁻ s in Ioi (0:ℝ), ENNReal.ofReal (s ^ 2) * g (pt (s * p) (s * q) s) ≤ ∫⁻ w, g w := by
  have m3 : Measurable fun w : ℝ × ℝ × ℝ => g (pt w.1 w.2.1 w.2.2) := hg.comp (meas_pt (by fun_prop) (by fun_prop) (by fun_prop))
  have m4 : Measurable fun w : ℝ × ℝ × ℝ => ENNReal.ofReal (w.2.2 ^ 2) * g (pt (w.2.2 * w.1) (w.2.2 * w.2.1) w.2.2) :=
    Measurable.mul (by fun_prop) (hg.comp (meas_pt (by fun_prop) (by fun_prop) (by fun_prop)))
  have e1 : ∫⁻ w, g w = ∫⁻ z, ∫⁻ x, ∫⁻ y, g (pt x y z) := by
    rw [lintE hg]
    calc _ = ∫⁻ x, ∫⁻ z, ∫⁻ y, g (pt x y z) := lintegral_congr fun x => lintegral_lintegral_swap (m3.comp (measurable_prodMk_left (x := x))).aemeasurable
      _ = _ := lintegral_lintegral_swap (by
        refine Measurable.aemeasurable ?_
        refine Measurable.lintegral_prod_right' (f := fun w : (ℝ × ℝ) × ℝ => g (pt w.1.1 w.2 w.1.2)) ?_
        exact hg.comp (meas_pt (by fun_prop) (by fun_prop) (by fun_prop)))
  have e2 : ∫⁻ p, ∫⁻ q, ∫⁻ s in Ioi (0:ℝ), ENNReal.ofReal (s ^ 2) * g (pt (s * p) (s * q) s) = ∫⁻ s in Ioi (0:ℝ), ∫⁻ p, ∫⁻ q, ENNReal.ofReal (s ^ 2) * g (pt (s * p) (s * q) s) := by
    calc _ = ∫⁻ p, ∫⁻ s in Ioi (0:ℝ), ∫⁻ q, ENNReal.ofReal (s ^ 2) * g (pt (s * p) (s * q) s) := lintegral_congr fun p => lintegral_lintegral_swap (m4.comp (measurable_prodMk_left (x := p))).aemeasurable
      _ = _ := lintegral_lintegral_swap (by
        refine Measurable.aemeasurable ?_
        refine Measurable.lintegral_prod_right' (f := fun w : (ℝ × ℝ) × ℝ => ENNReal.ofReal (w.1.2 ^ 2) * g (pt (w.1.2 * w.1.1) (w.1.2 * w.2) w.1.2)) ?_
        exact Measurable.mul (by fun_prop) (hg.comp (meas_pt (by fun_prop) (by fun_prop) (by fun_prop))))
  rw [e1, e2]
  refine le_trans (le_of_eq ?_) (setLIntegral_le_lintegral (Ioi 0) _)
  refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have hs : 0 < s := hs
  have mx1 : Measurable fun x => ∫⁻ y, g (pt x y s) := by
    refine Measurable.lintegral_prod_right' (f := fun w : ℝ × ℝ => g (pt w.1 w.2 s)) ?_
    exact hg.comp (meas_pt (by fun_prop) (by fun_prop) (by fun_prop))
  have mx2 : Measurable fun x => ∫⁻ y, g (pt (s * x) y s) := mx1.comp (measurable_const_mul s)
  rw [lint_scale mx1 hs, ← lintegral_const_mul _ mx2]
  refine lintegral_congr fun p => ?_
  have my : Measurable fun y => g (pt (s * p) y s) := hg.comp (meas_pt (by fun_prop) (by fun_prop) (by fun_prop))
  have my2 : Measurable fun y => g (pt (s * p) (s * y) s) := my.comp (measurable_const_mul s)
  rw [lint_scale my hs, ← mul_assoc, ← ENNReal.ofReal_mul hs.le, ← lintegral_const_mul _ my2, sq]

/-- The second point in the coordinates `ρ`, `u`, `τ` with `b = ρ(-u, -v, 1) + τ(p, q, 1)`. -/
theorem inner3 {g : E → ℝ≥0∞} (hg : Measurable g) {p q : ℝ} (hq : 0 < q) :
    ∫⁻ r in Ioi (0:ℝ), ∫⁻ u, ∫⁻ t, ENNReal.ofReal (r * (RR p q ^ 2 / q)) * g (pt (-(r * u) + t * p) (-(r * vv p q u) + t * q) (r + t)) ≤ ∫⁻ w, g w := by
  have R2 : RR p q ^ 2 = 1 + p ^ 2 + q ^ 2 := Real.sq_sqrt (by positivity)
  have k0 : 0 < RR p q ^ 2 / q := by rw [R2]; positivity
  let M : Matrix (Fin 3) (Fin 3) ℝ := !![0, -1, p; -1 / q, p / q, q; 1, 0, 1]
  have dM : M.det = -(RR p q ^ 2 / q) := by
    rw [R2]; simp only [M, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_fin_one]
    field_simp; ring
  have dM0 : M.det ≠ 0 := by rw [dM]; exact (neg_neg_of_pos k0).ne
  have mL : Measurable fun w : Fin 3 → ℝ => g (WithLp.toLp 2 w) := hg.comp (PiLp.volume_preserving_toLp (Fin 3)).measurable
  have mM : Measurable (Matrix.toLin' M) := (Matrix.toLin' M).continuous_of_finiteDimensional.measurable
  have e1 : ∫⁻ w, g w = ENNReal.ofReal (RR p q ^ 2 / q) * ∫⁻ r, ∫⁻ x, ∫⁻ t, g (pt (-x + t * p) (-((r - p * x) / q) + t * q) (r + t)) := by
    have h := Real.map_matrix_volume_pi_eq_smul_volume_pi dM0
    have h2 : ∫⁻ w, g (WithLp.toLp 2 (Matrix.toLin' M w)) = ENNReal.ofReal (|M.det⁻¹|) * ∫⁻ w, g w := by
      rw [← lintegral_map mL mM, h, lintegral_smul_measure, (PiLp.volume_preserving_toLp (Fin 3)).lintegral_comp hg, smul_eq_mul]
    have h3 : ∫⁻ w, g (WithLp.toLp 2 (Matrix.toLin' M w)) = ∫⁻ r, ∫⁻ x, ∫⁻ t, g (pt (-x + t * p) (-((r - p * x) / q) + t * q) (r + t)) := by
      refine (lint3 (mL.comp mM)).trans ?_
      refine lintegral_congr fun r => lintegral_congr fun x => lintegral_congr fun t => ?_
      show g (WithLp.toLp 2 _) = g (WithLp.toLp 2 _)
      congr 2; ext i
      rw [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      fin_cases i <;> simp [M] <;> ring
    rw [← h3, h2, ← mul_assoc, ← ENNReal.ofReal_mul k0.le, dM, abs_inv, abs_neg, abs_of_pos k0, mul_inv_cancel₀ k0.ne', ENNReal.ofReal_one, one_mul]
  have mg : ∀ r, Measurable fun x => ∫⁻ t, g (pt (-x + t * p) (-((r - p * x) / q) + t * q) (r + t)) := fun r => by
    refine Measurable.lintegral_prod_right' (f := fun w : ℝ × ℝ => g (pt (-w.1 + w.2 * p) (-((r - p * w.1) / q) + w.2 * q) (r + w.2))) ?_
    exact hg.comp (meas_pt (by fun_prop) (by fun_prop) (by fun_prop))
  rw [e1]
  refine le_trans ?_ (mul_le_mul_right (setLIntegral_le_lintegral (Ioi (0:ℝ)) _) _)
  have mr : Measurable fun r => ∫⁻ x, ∫⁻ t, g (pt (-x + t * p) (-((r - p * x) / q) + t * q) (r + t)) := by
    refine Measurable.lintegral_prod_right' (f := fun w : ℝ × ℝ => ∫⁻ t, g (pt (-w.2 + t * p) (-((w.1 - p * w.2) / q) + t * q) (w.1 + t))) ?_
    refine Measurable.lintegral_prod_right' (f := fun w : (ℝ × ℝ) × ℝ => g (pt (-w.1.2 + w.2 * p) (-((w.1.1 - p * w.1.2) / q) + w.2 * q) (w.1.1 + w.2))) ?_
    exact hg.comp (meas_pt (by fun_prop) (by fun_prop) (by fun_prop))
  rw [← lintegral_const_mul _ mr]
  refine le_of_eq ?_
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr : 0 < r := hr
  have mg2 : Measurable fun x => ∫⁻ t, g (pt (-(r * x) + t * p) (-((r - p * (r * x)) / q) + t * q) (r + t)) := (mg r).comp (measurable_const_mul r)
  rw [lint_scale (mg r) hr, ← mul_assoc, ← ENNReal.ofReal_mul k0.le, ← lintegral_const_mul _ mg2]
  refine lintegral_congr fun u => ?_
  have mt : Measurable fun t => g (pt (-(r * u) + t * p) (-((r - p * (r * u)) / q) + t * q) (r + t)) := hg.comp (meas_pt (by fun_prop) (by fun_prop) (by fun_prop))
  rw [← lintegral_const_mul _ mt]
  refine lintegral_congr fun t => ?_
  have : (r - p * (r * u)) / q = r * vv p q u := by unfold vv; ring
  rw [this, mul_comm r]

/-! ### The two elementary integrals -/

theorem int_s {R : ℝ} (hR : 0 < R) : ENNReal.ofReal (1 / (3 * R ^ 3)) ≤ ∫⁻ s in Ioi (0:ℝ), ENNReal.ofReal (s ^ 2) * (if s * R < 1 then 1 else 0) := by
  have h0 : (0:ℝ) ≤ 1 / R := by positivity
  calc ENNReal.ofReal (1 / (3 * R ^ 3)) = ∫⁻ s in Ioo (0:ℝ) (1 / R), ENNReal.ofReal (s ^ 2) := by
        rw [← ofReal_integral_eq_lintegral_ofReal, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h0, integral_pow]
        · congr 1; rw [div_pow]; norm_num; field_simp
        · exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self
        · exact Filter.Eventually.of_forall fun s => sq_nonneg s
    _ = ∫⁻ s in Ioo (0:ℝ) (1 / R), ENNReal.ofReal (s ^ 2) * (if s * R < 1 then 1 else 0) := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
        have : s * R < 1 := (lt_div_iff₀ hR).1 hs.2
        simp [this]
    _ ≤ _ := lintegral_mono_set fun s hs => hs.1

theorem int_rt {R W : ℝ} (hR : 0 < R) (hW : 0 < W) :
    ENNReal.ofReal (2 / (3 * R * W ^ 2)) ≤ ∫⁻ r in Ioi (0:ℝ), ∫⁻ t, ENNReal.ofReal r * (if (r * W) ^ 2 + (t * R) ^ 2 < 1 then 1 else 0) := by
  have mm : Measurable fun w : ℝ × ℝ => ENNReal.ofReal w.1 * (if (w.1 * W) ^ 2 + (w.2 * R) ^ 2 < 1 then (1:ℝ≥0∞) else 0) :=
    Measurable.mul (by fun_prop) (Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) measurable_const measurable_const)
  rw [lintegral_lintegral_swap mm.aemeasurable]
  have iR : 0 < 1 / R := by positivity
  calc ENNReal.ofReal (2 / (3 * R * W ^ 2)) = ∫⁻ t in Ioo (-(1 / R)) (1 / R), ENNReal.ofReal ((1 - (t * R) ^ 2) / (2 * W ^ 2)) := by
        rw [← ofReal_integral_eq_lintegral_ofReal, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)]
        · congr 1
          have : ∀ t : ℝ, (1 - (t * R) ^ 2) / (2 * W ^ 2) = 1 / (2 * W ^ 2) - R ^ 2 / (2 * W ^ 2) * t ^ 2 := fun t => by ring
          simp only [this]
          rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_pow]
          have i1 : R * (1 / R) = 1 := by field_simp
          have : (1 / R) ^ (2 + 1) - (-(1 / R)) ^ (2 + 1) = 2 * (1 / R) ^ 3 := by ring
          rw [this, smul_eq_mul]; push_cast; field_simp; norm_num
        · exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self
        · refine (ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall fun t ht => ?_)
          have h1 : t * R < 1 := (lt_div_iff₀ hR).1 ht.2
          have h2 : -1 < t * R := by have := mul_lt_mul_of_pos_right ht.1 hR; rwa [neg_mul, one_div_mul_cancel hR.ne'] at this
          exact div_nonneg (by nlinarith) (by positivity)
    _ ≤ ∫⁻ t in Ioo (-(1 / R)) (1 / R), ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal r * (if (r * W) ^ 2 + (t * R) ^ 2 < 1 then 1 else 0) := by
        refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
        have h1 : t * R < 1 := (lt_div_iff₀ hR).1 ht.2
        have h2 : -1 < t * R := by have := mul_lt_mul_of_pos_right ht.1 hR; rwa [neg_mul, one_div_mul_cancel hR.ne'] at this
        have h3 : 0 < 1 - (t * R) ^ 2 := by nlinarith
        have h4 : 0 ≤ √(1 - (t * R) ^ 2) / W := by positivity
        calc ENNReal.ofReal ((1 - (t * R) ^ 2) / (2 * W ^ 2)) = ∫⁻ r in Ioo (0:ℝ) (√(1 - (t * R) ^ 2) / W), ENNReal.ofReal r := by
              rw [← ofReal_integral_eq_lintegral_ofReal, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h4, integral_id]
              · congr 1; rw [div_pow, Real.sq_sqrt h3.le]; field_simp; norm_num
              · exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self
              · exact (ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall fun r hr => hr.1.le)
          _ = ∫⁻ r in Ioo (0:ℝ) (√(1 - (t * R) ^ 2) / W), ENNReal.ofReal r * (if (r * W) ^ 2 + (t * R) ^ 2 < 1 then 1 else 0) := by
              refine setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
              have a : r * W < √(1 - (t * R) ^ 2) := (lt_div_iff₀ hW).1 hr.2
              have b := (Real.lt_sqrt (mul_nonneg hr.1.le hW.le)).1 a
              have : (r * W) ^ 2 + (t * R) ^ 2 < 1 := by linarith
              simp [this]
          _ ≤ _ := lintegral_mono_set fun r hr => hr.1
    _ ≤ _ := setLIntegral_le_lintegral _ _

end RestorationChance
