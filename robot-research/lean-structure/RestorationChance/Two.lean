import RestorationChance.Volume

/-! # The chance for two points of the ball is at least a multiple of the integral -/

open TriangleRules FrameCover HoleLimits RestoredHoles MeasureTheory Set
open scoped InnerProductSpace ENNReal

namespace RestorationChance

variable {a b : ℝ}

/-- The pairs of perpendicular unit vectors whose coordinates lie in the region. -/
def Cs (a b : ℝ) : Set (E × E) :=
  {z | 0 < z.1 2 ∧ 0 < z.2 2 ∧ ‖z.1‖ = 1 ∧ ‖z.2‖ = 1 ∧ ⟪z.1, z.2⟫_ℝ = 0 ∧ Region a b (z.1 0 / z.1 2) (z.1 1 / z.1 2) (-(z.2 0) / z.2 2)}

theorem region_iff (p q u : ℝ) : Region a b p q u ↔ 0 < p ∧ p < q ∧ q < 1 ∧ 0 < vv p q u ∧ vv p q u < u ∧ u < 1 ∧ u + vv p q u < p + q ∧
    (u - (1 - q) / p) * RR p q / (q * (1 + u * ((1 - q) / p) + vv p q u)) < Real.tan a ∧
    (1 - u) * RR p q / (q * (1 + u + vv p q u * ((1 - p) / q))) < Real.tan (Real.pi / 18) ∧ 0 < DD p q u ∧
    (p + q - u - vv p q u) * WW p q u / DD p q u < Real.tan b ∧ Real.tan b < (1 - p) * WW p q u / (q * (1 - u) + vv p q u * (1 + p)) :=
  ⟨fun ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ => ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩,
    fun ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ => ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩⟩

theorem meas_region (a b : ℝ) : MeasurableSet {w : ℝ × ℝ × ℝ | Region a b w.1 w.2.1 w.2.2} := by
  have mp : Measurable fun w : ℝ × ℝ × ℝ => w.1 := by fun_prop
  have mq : Measurable fun w : ℝ × ℝ × ℝ => w.2.1 := by fun_prop
  have mu : Measurable fun w : ℝ × ℝ × ℝ => w.2.2 := by fun_prop
  have mv : Measurable fun w : ℝ × ℝ × ℝ => vv w.1 w.2.1 w.2.2 := by unfold vv; fun_prop
  have mR : Measurable fun w : ℝ × ℝ × ℝ => RR w.1 w.2.1 := by unfold RR; fun_prop
  have mW : Measurable fun w : ℝ × ℝ × ℝ => WW w.1 w.2.1 w.2.2 := by unfold WW; fun_prop
  have mD : Measurable fun w : ℝ × ℝ × ℝ => DD w.1 w.2.1 w.2.2 := by unfold DD; fun_prop
  simp only [region_iff]
  refine MeasurableSet.inter (measurableSet_lt (f := fun w : ℝ × ℝ × ℝ => 0) (g := fun w : ℝ × ℝ × ℝ => w.1) (by fun_prop) (by fun_prop)) ?_
  refine MeasurableSet.inter (measurableSet_lt (f := fun w : ℝ × ℝ × ℝ => w.1) (g := fun w : ℝ × ℝ × ℝ => w.2.1) (by fun_prop) (by fun_prop)) ?_
  refine MeasurableSet.inter (measurableSet_lt (f := fun w : ℝ × ℝ × ℝ => w.2.1) (g := fun w : ℝ × ℝ × ℝ => 1) (by fun_prop) (by fun_prop)) ?_
  refine MeasurableSet.inter (measurableSet_lt (f := fun w : ℝ × ℝ × ℝ => 0) (g := fun w : ℝ × ℝ × ℝ => vv w.1 w.2.1 w.2.2) (by fun_prop) (by fun_prop)) ?_
  refine MeasurableSet.inter (measurableSet_lt (f := fun w : ℝ × ℝ × ℝ => vv w.1 w.2.1 w.2.2) (g := fun w : ℝ × ℝ × ℝ => w.2.2) (by fun_prop) (by fun_prop)) ?_
  refine MeasurableSet.inter (measurableSet_lt (f := fun w : ℝ × ℝ × ℝ => w.2.2) (g := fun w : ℝ × ℝ × ℝ => 1) (by fun_prop) (by fun_prop)) ?_
  refine MeasurableSet.inter (measurableSet_lt (f := fun w : ℝ × ℝ × ℝ => w.2.2 + vv w.1 w.2.1 w.2.2) (g := fun w : ℝ × ℝ × ℝ => w.1 + w.2.1) (by fun_prop) (by fun_prop)) ?_
  refine MeasurableSet.inter (measurableSet_lt (f := fun w : ℝ × ℝ × ℝ => (w.2.2 - (1 - w.2.1) / w.1) * RR w.1 w.2.1 / (w.2.1 * (1 + w.2.2 * ((1 - w.2.1) / w.1) + vv w.1 w.2.1 w.2.2))) (g := fun w : ℝ × ℝ × ℝ => Real.tan a) (by fun_prop) (by fun_prop)) ?_
  refine MeasurableSet.inter (measurableSet_lt (f := fun w : ℝ × ℝ × ℝ => (1 - w.2.2) * RR w.1 w.2.1 / (w.2.1 * (1 + w.2.2 + vv w.1 w.2.1 w.2.2 * ((1 - w.1) / w.2.1)))) (g := fun w : ℝ × ℝ × ℝ => Real.tan (Real.pi / 18)) (by fun_prop) (by fun_prop)) ?_
  refine MeasurableSet.inter (measurableSet_lt (f := fun w : ℝ × ℝ × ℝ => 0) (g := fun w : ℝ × ℝ × ℝ => DD w.1 w.2.1 w.2.2) (by fun_prop) (by fun_prop)) ?_
  refine MeasurableSet.inter (measurableSet_lt (f := fun w : ℝ × ℝ × ℝ => (w.1 + w.2.1 - w.2.2 - vv w.1 w.2.1 w.2.2) * WW w.1 w.2.1 w.2.2 / DD w.1 w.2.1 w.2.2) (g := fun w : ℝ × ℝ × ℝ => Real.tan b) (by fun_prop) (by fun_prop)) ?_
  exact measurableSet_lt (f := fun w : ℝ × ℝ × ℝ => Real.tan b) (g := fun w : ℝ × ℝ × ℝ => (1 - w.1) * WW w.1 w.2.1 w.2.2 / (w.2.1 * (1 - w.2.2) + vv w.1 w.2.1 w.2.2 * (1 + w.1))) (by fun_prop) (by fun_prop)

theorem meas_Cs (a b : ℝ) : MeasurableSet (Cs a b) := by
  have c1 : ∀ i, Measurable fun z : E × E => z.1 i := fun i => by
    have : Continuous fun z : E × E => z.1 i := by fun_prop
    exact this.measurable
  have c2 : ∀ i, Measurable fun z : E × E => z.2 i := fun i => by
    have : Continuous fun z : E × E => z.2 i := by fun_prop
    exact this.measurable
  have ci : Measurable fun z : E × E => ⟪z.1, z.2⟫_ℝ := Measurable.inner (𝕜 := ℝ) measurable_fst measurable_snd
  refine MeasurableSet.inter (measurableSet_lt measurable_const (c1 2)) ?_
  refine MeasurableSet.inter (measurableSet_lt measurable_const (c2 2)) ?_
  refine MeasurableSet.inter (measurableSet_eq_fun measurable_fst.norm measurable_const) ?_
  refine MeasurableSet.inter (measurableSet_eq_fun measurable_snd.norm measurable_const) ?_
  refine MeasurableSet.inter (measurableSet_eq_fun ci measurable_const) ?_
  have m : Measurable fun z : E × E => (z.1 0 / z.1 2, z.1 1 / z.1 2, -(z.2 0) / z.2 2) :=
    ((c1 0).div (c1 2)).prodMk (((c1 1).div (c1 2)).prodMk ((c2 0).neg.div (c2 2)))
  exact m (meas_region a b)

/-! ### The two points in the coordinates -/

theorem pt_in (x y z x' y' z' : ℝ) : ⟪pt x y z, pt x' y' z'⟫_ℝ = x * x' + y * y' + z * z' := by
  simp [pt, PiLp.inner_apply, Fin.sum_univ_three]; ring

theorem pt_norm (x y z : ℝ) : ‖pt x y z‖ = √(x ^ 2 + y ^ 2 + z ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg (pt x y z)), ← real_inner_self_eq_norm_sq, pt_in]; congr 1; ring

theorem nz_smul {k : ℝ} (hk : 0 < k) (v : E) : nz (k • v) = nz v := by
  unfold nz; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hk, smul_smul, mul_inv, mul_assoc, mul_comm _ k, ← mul_assoc, inv_mul_cancel₀ hk.ne', one_mul]

theorem RR_pos (p q : ℝ) : 0 < RR p q := Real.sqrt_pos.2 (by positivity)
theorem WW_pos (p q u : ℝ) : 0 < WW p q u := Real.sqrt_pos.2 (by positivity)
theorem vrel {p q u : ℝ} (hq : 0 < q) : p * u + q * vv p q u = 1 := by unfold vv; field_simp; ring

section
variable {p q u s r t : ℝ}

theorem first : pt (s * p) (s * q) s = s • pt p q 1 := by ext i; fin_cases i <;> simp [pt]
theorem second : pt (-(r * u) + t * p) (-(r * vv p q u) + t * q) (r + t) = r • pt (-u) (-vv p q u) 1 + t • pt p q 1 := by
  ext i; fin_cases i <;> simp [pt]
theorem nx : ‖pt p q 1‖ = RR p q := by rw [pt_norm]; unfold RR; congr 1; ring
theorem ny : ‖pt (-u) (-vv p q u) 1‖ = WW p q u := by rw [pt_norm]; unfold WW; congr 1; ring
theorem oxy (hq : 0 < q) : ⟪pt p q 1, pt (-u) (-vv p q u) 1⟫_ℝ = 0 := by rw [pt_in]; linear_combination -vrel (p := p) (u := u) hq

theorem px_eq (hs : 0 < s) (w : E) : px (pt (s * p) (s * q) s, w) = (RR p q)⁻¹ • pt p q 1 := by
  unfold px; simp only; rw [first, nz_smul hs]; unfold nz; rw [nx]

theorem py_eq (hq : 0 < q) (hs : 0 < s) (hr : 0 < r) :
    py (pt (s * p) (s * q) s, pt (-(r * u) + t * p) (-(r * vv p q u) + t * q) (r + t)) = (WW p q u)⁻¹ • pt (-u) (-vv p q u) 1 := by
  have h := px_eq (p := p) (q := q) hs (pt (-(r * u) + t * p) (-(r * vv p q u) + t * q) (r + t))
  unfold px at h; simp only at h
  unfold py; simp only; rw [h, second]
  have R0 := RR_pos p q
  have e : ⟪(RR p q)⁻¹ • pt p q 1, r • pt (-u) (-vv p q u) 1 + t • pt p q 1⟫_ℝ = t * RR p q := by
    rw [inner_add_right, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, oxy hq, real_inner_self_eq_norm_sq, nx]; field_simp; ring
  rw [e, smul_smul, mul_assoc, mul_inv_cancel₀ R0.ne', mul_one, add_sub_cancel_right, nz_smul hr]; unfold nz; rw [ny]

theorem in_Cs (H : Region a b p q u) (hs : 0 < s) (hr : 0 < r) :
    (px (pt (s * p) (s * q) s, pt (-(r * u) + t * p) (-(r * vv p q u) + t * q) (r + t)),
      py (pt (s * p) (s * q) s, pt (-(r * u) + t * p) (-(r * vv p q u) + t * q) (r + t))) ∈ Cs a b := by
  have hq : 0 < q := H.p0.trans H.pq
  have R0 := RR_pos p q
  have W0 := WW_pos p q u
  rw [px_eq hs, py_eq hq hs hr]
  have c0 : ((RR p q)⁻¹ • pt p q 1 : E) 0 = (RR p q)⁻¹ * p := by simp [pt]
  have c1 : ((RR p q)⁻¹ • pt p q 1 : E) 1 = (RR p q)⁻¹ * q := by simp [pt]
  have c2 : ((RR p q)⁻¹ • pt p q 1 : E) 2 = (RR p q)⁻¹ := by simp [pt]
  have d0 : ((WW p q u)⁻¹ • pt (-u) (-vv p q u) 1 : E) 0 = (WW p q u)⁻¹ * -u := by simp [pt]
  have d2 : ((WW p q u)⁻¹ • pt (-u) (-vv p q u) 1 : E) 2 = (WW p q u)⁻¹ := by simp [pt]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show 0 < ((RR p q)⁻¹ • pt p q 1 : E) 2
    rw [c2]; positivity
  · show 0 < ((WW p q u)⁻¹ • pt (-u) (-vv p q u) 1 : E) 2
    rw [d2]; positivity
  · show ‖(RR p q)⁻¹ • pt p q 1‖ = 1
    rw [norm_smul, nx, norm_inv, Real.norm_eq_abs, abs_of_pos R0, inv_mul_cancel₀ R0.ne']
  · show ‖(WW p q u)⁻¹ • pt (-u) (-vv p q u) 1‖ = 1
    rw [norm_smul, ny, norm_inv, Real.norm_eq_abs, abs_of_pos W0, inv_mul_cancel₀ W0.ne']
  · show ⟪(RR p q)⁻¹ • pt p q 1, (WW p q u)⁻¹ • pt (-u) (-vv p q u) 1⟫_ℝ = 0
    rw [real_inner_smul_left, real_inner_smul_right, oxy hq]; simp
  · simp only [c0, c1, c2, d0, d2]
    have e1 : (RR p q)⁻¹ * p / (RR p q)⁻¹ = p := by field_simp
    have e2 : (RR p q)⁻¹ * q / (RR p q)⁻¹ = q := by field_simp
    have e3 : -((WW p q u)⁻¹ * -u) / (WW p q u)⁻¹ = u := by field_simp
    rw [e1, e2, e3]; exact H

theorem ball1 (hs : 0 < s) (h : s * RR p q < 1) : pt (s * p) (s * q) s ∈ Metric.ball (0 : E) 1 := by
  rw [mem_ball_zero_iff, first, norm_smul, nx, Real.norm_eq_abs, abs_of_pos hs]; exact h

theorem ball2 (hq : 0 < q) (h : (r * WW p q u) ^ 2 + (t * RR p q) ^ 2 < 1) : pt (-(r * u) + t * p) (-(r * vv p q u) + t * q) (r + t) ∈ Metric.ball (0 : E) 1 := by
  rw [mem_ball_zero_iff, second]
  have : ‖r • pt (-u) (-vv p q u) 1 + t • pt p q 1‖ ^ 2 = (r * WW p q u) ^ 2 + (t * RR p q) ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, ny, nx, real_inner_smul_left, real_inner_smul_right, real_inner_comm, oxy hq, mul_pow, mul_pow, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]; ring
  have n := norm_nonneg (r • pt (-u) (-vv p q u) 1 + t • pt p q 1)
  nlinarith
end

/-- The pairs of points whose orthonormal pair lies in the region. -/
def Ks (a b : ℝ) : Set (E × E) := {z | (px z, py z) ∈ Cs a b}
theorem meas_Ks (a b : ℝ) : MeasurableSet (Ks a b) := (meas_px.prodMk meas_py) (meas_Cs a b)

/-- The integral over `u` for fixed `p`, `q`. -/
noncomputable def Qs (a b p q : ℝ) : ℝ≥0∞ := ∫⁻ u, {u | Region a b p q u}.indicator (fun u => ENNReal.ofReal (2 * RR p q / (3 * q * WW p q u ^ 2))) u

theorem second_point {p q s : ℝ} (hs : 0 < s) : Qs a b p q ≤ TenBases.ballMeasure (Prod.mk (pt (s * p) (s * q) s) ⁻¹' Ks a b) := by
  by_cases hq : 0 < q
  swap
  · refine le_trans (le_of_eq ?_) bot_le
    have : {u | Region a b p q u} = ∅ := by ext u; exact iff_of_false (fun H => hq (H.p0.trans H.pq)) id
    unfold Qs; rw [this]; simp
  have R0 := RR_pos p q
  have mP : MeasurableSet (Prod.mk (pt (s * p) (s * q) s) ⁻¹' Ks a b) := measurable_prodMk_left (meas_Ks a b)
  have mB : MeasurableSet (Prod.mk (pt (s * p) (s * q) s) ⁻¹' Ks a b ∩ Metric.ball (0 : E) 1) := mP.inter Metric.isOpen_ball.measurableSet
  let g : E → ℝ≥0∞ := (Prod.mk (pt (s * p) (s * q) s) ⁻¹' Ks a b ∩ Metric.ball (0 : E) 1).indicator 1
  have mg : Measurable g := measurable_one.indicator mB
  have e : TenBases.ballMeasure (Prod.mk (pt (s * p) (s * q) s) ⁻¹' Ks a b) = ∫⁻ w, g w := by
    rw [lintegral_indicator_one mB]; exact Measure.restrict_apply mP
  rw [e]
  refine le_trans ?_ (inner3 mg (p := p) hq)
  have mv : Measurable fun u => vv p q u := by unfold vv; fun_prop
  rw [lintegral_lintegral_swap (by
    refine Measurable.aemeasurable ?_
    refine Measurable.lintegral_prod_right' (f := fun w : (ℝ × ℝ) × ℝ => ENNReal.ofReal (w.1.1 * (RR p q ^ 2 / q)) * g (pt (-(w.1.1 * w.1.2) + w.2 * p) (-(w.1.1 * vv p q w.1.2) + w.2 * q) (w.1.1 + w.2))) ?_
    exact Measurable.mul (by fun_prop) (mg.comp (meas_pt (by fun_prop) (by fun_prop) (by fun_prop))))]
  unfold Qs
  refine lintegral_mono fun u => ?_
  by_cases H : Region a b p q u
  swap
  · rw [indicator_of_notMem (show u ∉ {u | Region a b p q u} from H)]; exact bot_le
  rw [indicator_of_mem (show u ∈ {u | Region a b p q u} from H)]
  have W0 := WW_pos p q u
  have k0 : 0 ≤ RR p q ^ 2 / q := by positivity
  calc ENNReal.ofReal (2 * RR p q / (3 * q * WW p q u ^ 2)) = ENNReal.ofReal (RR p q ^ 2 / q) * ENNReal.ofReal (2 / (3 * RR p q * WW p q u ^ 2)) := by
        rw [← ENNReal.ofReal_mul k0]; congr 1; field_simp
    _ ≤ ENNReal.ofReal (RR p q ^ 2 / q) * ∫⁻ r in Ioi (0:ℝ), ∫⁻ t, ENNReal.ofReal r * (if (r * WW p q u) ^ 2 + (t * RR p q) ^ 2 < 1 then 1 else 0) := mul_le_mul_right (int_rt R0 W0) _
    _ ≤ ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (RR p q ^ 2 / q) * ∫⁻ t, ENNReal.ofReal r * (if (r * WW p q u) ^ 2 + (t * RR p q) ^ 2 < 1 then 1 else 0) := lintegral_const_mul_le _ _
    _ ≤ _ := by
        refine setLIntegral_mono' measurableSet_Ioi fun r hr => (lintegral_const_mul_le _ _).trans (lintegral_mono fun t => ?_)
        have hr : 0 < r := hr
        simp only
        split_ifs with h
        · have : g (pt (-(r * u) + t * p) (-(r * vv p q u) + t * q) (r + t)) = 1 := by
            have k : pt (-(r * u) + t * p) (-(r * vv p q u) + t * q) (r + t) ∈ Prod.mk (pt (s * p) (s * q) s) ⁻¹' Ks a b ∩ Metric.ball (0 : E) 1 := ⟨in_Cs H hs hr, ball2 hq h⟩
            simp only [g]; rw [indicator_of_mem k]; rfl
          rw [this, mul_one, mul_one, ← ENNReal.ofReal_mul k0, mul_comm]
        · simp

/-- **Two points of the ball.** -/
theorem two_lower (a b : ℝ) : ENNReal.ofReal (2 * Real.pi ^ 2 / 27) * integral a b ≤ two (Ks a b) := by
  have := ball_finite
  let f : E → ℝ≥0∞ := fun x => TenBases.ballMeasure (Prod.mk x ⁻¹' Ks a b)
  have mf : Measurable f := measurable_measure_prodMk_left (meas_Ks a b)
  have mg : Measurable ((Metric.ball (0 : E) 1).indicator f) := mf.indicator Metric.isOpen_ball.measurableSet
  have e1 : two (Ks a b) = ∫⁻ x, (Metric.ball (0 : E) 1).indicator f x := by
    unfold two; rw [Measure.prod_apply (meas_Ks a b), lintegral_indicator Metric.isOpen_ball.measurableSet]; rfl
  rw [e1]
  refine le_trans ?_ (outer mg)
  have mv : Measurable fun w : ℝ × ℝ × ℝ => vv w.1 w.2.1 w.2.2 := by unfold vv; fun_prop
  have mR : Measurable fun w : ℝ × ℝ × ℝ => RR w.1 w.2.1 := by unfold RR; fun_prop
  have mW : Measurable fun w : ℝ × ℝ × ℝ => WW w.1 w.2.1 w.2.2 := by unfold WW; fun_prop
  have md : Measurable fun w : ℝ × ℝ × ℝ => density w.1 w.2.1 w.2.2 := by unfold density; fun_prop
  let h : ℝ × ℝ × ℝ → ℝ≥0∞ := {w | Region a b w.1 w.2.1 w.2.2}.indicator fun w => ENNReal.ofReal (density w.1 w.2.1 w.2.2)
  have mh : Measurable h := md.ennreal_ofReal.indicator (meas_region a b)
  have e2 : integral a b = ∫⁻ p, ∫⁻ q, ∫⁻ u, h (p, q, u) := by
    unfold integral
    rw [← lintegral_indicator (meas_region a b), Measure.volume_eq_prod, lintegral_prod _ mh.aemeasurable]
    refine lintegral_congr fun p => ?_
    exact lintegral_prod _ (mh.comp (measurable_prodMk_left (x := p))).aemeasurable
  rw [e2]
  refine (lintegral_const_mul_le _ _).trans (lintegral_mono fun p => (lintegral_const_mul_le _ _).trans (lintegral_mono fun q => ?_))
  have R0 := RR_pos p q
  calc ENNReal.ofReal (2 * Real.pi ^ 2 / 27) * ∫⁻ u, h (p, q, u) ≤ ∫⁻ u, ENNReal.ofReal (2 * Real.pi ^ 2 / 27) * h (p, q, u) := lintegral_const_mul_le _ _
    _ ≤ ENNReal.ofReal (1 / (3 * RR p q ^ 3)) * Qs a b p q := by
        have mq : Measurable fun u => {u | Region a b p q u}.indicator (fun u => ENNReal.ofReal (2 * RR p q / (3 * q * WW p q u ^ 2))) u := by
          have m1 : Measurable fun u : ℝ => (p, q, u) := by fun_prop
          refine Measurable.indicator ?_ (m1 (meas_region a b))
          have := mW.comp m1
          have : Measurable fun u => WW p q u := this
          fun_prop
        unfold Qs
        rw [← lintegral_const_mul _ mq]
        refine lintegral_mono fun u => ?_
        by_cases H : Region a b p q u
        · have hq : 0 < q := H.p0.trans H.pq
          have W0 := WW_pos p q u
          simp only [h]
          rw [indicator_of_mem (show (p, q, u) ∈ {w : ℝ × ℝ × ℝ | Region a b w.1 w.2.1 w.2.2} from H), indicator_of_mem (show u ∈ {u | Region a b p q u} from H),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          refine le_of_eq (congrArg _ ?_)
          have := Real.pi_pos
          unfold density; field_simp; norm_num
        · simp only [h]
          rw [indicator_of_notMem (show (p, q, u) ∉ {w : ℝ × ℝ × ℝ | Region a b w.1 w.2.1 w.2.2} from H), mul_zero]; exact bot_le
    _ ≤ (∫⁻ s in Ioi (0:ℝ), ENNReal.ofReal (s ^ 2) * (if s * RR p q < 1 then 1 else 0)) * Qs a b p q := mul_le_mul_left (int_s R0) _
    _ ≤ ∫⁻ s in Ioi (0:ℝ), ENNReal.ofReal (s ^ 2) * (if s * RR p q < 1 then 1 else 0) * Qs a b p q := lintegral_mul_const_le _ _
    _ ≤ _ := by
        refine setLIntegral_mono' measurableSet_Ioi fun s hs => ?_
        have hs : 0 < s := hs
        split_ifs with k
        · rw [indicator_of_mem (ball1 hs k), mul_one]; exact mul_le_mul_right (second_point hs) _
        · simp

end RestorationChance
