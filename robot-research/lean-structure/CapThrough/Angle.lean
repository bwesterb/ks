import CapThrough.Inner

/-!
# The derivative of the angle at a fixed height, and the circle at a fixed angle (math-model 107zzh, section 1)
-/

open Real MeasureTheory Set

namespace CapThrough

/-- `c = 1 / √2`. -/
noncomputable def c : ℝ := √2 / 2
theorem c_sq : c ^ 2 = 1 / 2 := by unfold c; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
theorem c_pos : 0 < c := by unfold c; positivity
theorem c_lt : c < 1 := by have := sqrt2.2; unfold c; linarith

/-- The threshold for the cosine of the azimuth about `u`, at height `h` and angle `a`. -/
noncomputable def m (h a : ℝ) : ℝ := (c - h * cos a) / (√(1 - h ^ 2) * sin a)
/-- The cosine of the azimuth about `x` of a boundary point at height `h`. -/
noncomputable def w (h a : ℝ) : ℝ := (h / c - cos a) / sin a
/-- The derivative at a fixed height. -/
noncomputable def g (h a : ℝ) : ℝ := w h a / (√(1 - w h a ^ 2) * sin a)
/-- The density in the height. -/
noncomputable def f (h : ℝ) : ℝ := √(h / c - 1)

theorem sin_pos' {a : ℝ} (h0 : 0 < a) (h1 : a ≤ π / 2) : 0 < sin a := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])

theorem w_pos {h a : ℝ} (hc : c < h) (h0 : 0 < a) (h1 : a ≤ π / 2) : 0 < w h a := by
  have : 1 < h / c := (one_lt_div c_pos).2 hc
  exact div_pos (by linarith [Real.cos_le_one a]) (sin_pos' h0 h1)

/-- `1 - m ^ 2` in terms of `w`. -/
theorem one_sub_m {h a : ℝ} (hc : c < h) (h1 : h < 1) (sa : 0 < sin a) : 1 - m h a ^ 2 = c ^ 2 * (1 - w h a ^ 2) / (1 - h ^ 2) := by
  have r : 0 < 1 - h ^ 2 := by nlinarith [c_pos]
  have cp := c_pos
  have hw : h = c * (cos a + sin a * w h a) := by unfold w; field_simp; ring
  have s2 : sin a ^ 2 = 1 - cos a ^ 2 := Real.sin_sq a
  unfold m; rw [div_pow, mul_pow, Real.sq_sqrt r.le]
  have e : (1 - h ^ 2) * sin a ^ 2 - (c - h * cos a) ^ 2 = c ^ 2 * (1 - w h a ^ 2) * sin a ^ 2 := by
    have k : c * (sin a * w h a) = h - c * cos a := by linear_combination -hw
    have : c ^ 2 * (1 - w h a ^ 2) * sin a ^ 2 = c ^ 2 * sin a ^ 2 - (h - c * cos a) ^ 2 := by rw [← k]; ring
    rw [this]; linear_combination (1 - h ^ 2 - c ^ 2) * s2 - 2 * (1 - cos a ^ 2) * c_sq
  field_simp; linarith

theorem m_deriv {h a : ℝ} (h1 : 0 < 1 - h ^ 2) (sa : 0 < sin a) : HasDerivAt (m h) (c * w h a / (√(1 - h ^ 2) * sin a)) a := by
  have r : 0 < √(1 - h ^ 2) := Real.sqrt_pos.2 h1
  have cp := c_pos
  have d := (((Real.hasDerivAt_cos a).const_mul h).const_sub c).div ((Real.hasDerivAt_sin a).const_mul (√(1 - h ^ 2))) (mul_pos r sa).ne'
  refine d.congr_deriv ?_
  have s2 : sin a ^ 2 = 1 - cos a ^ 2 := Real.sin_sq a
  unfold w; field_simp; linear_combination h * s2

/-- **The angle at a fixed height** is at least the integral of its derivative. -/
theorem angle {h a : ℝ} (hc : c < h) (h1 : h < 1) (a0 : 0 < a) (a1 : a < π / 2) :
    (∫⁻ s in Ioo a (π / 2) ∩ {s | w h s < 1}, ENNReal.ofReal (g h s)) ≤ ENNReal.ofReal (arccos (m h a)) := by
  have cp := c_pos
  have hp : 0 < h := cp.trans hc
  have r : 0 < 1 - h ^ 2 := by nlinarith
  set e := arccos h with he
  have ch : cos e = h := Real.cos_arccos (by linarith) h1.le
  have se : sin e = √(1 - h ^ 2) := by rw [he, Real.sin_arccos]
  have e0 : 0 < e := Real.arccos_pos.2 h1
  have cc : cos (π / 4) = c := Real.cos_pi_div_four
  have cs : sin (π / 4) = c := Real.sin_pi_div_four
  have pp := Real.pi_pos
  have e1 : e < π / 4 := by
    by_contra k
    have := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (Real.arccos_le_pi h) (not_lt.1 k)
    rw [cc, ← he, ch] at this; linarith
  -- the range of angles at which the circle is cut
  have range : ∀ s, 0 < s → s < π / 2 → (w h s < 1 ↔ π / 4 - e < s ∧ s < π / 4 + e) := fun s s0 s1 => by
    have ss := sin_pos' s0 s1.le
    have t : cos (s - π / 4) = c * (cos s + sin s) := by rw [Real.cos_sub, cc, cs]; ring
    have i : w h s < 1 ↔ cos e < cos |s - π / 4| := by
      rw [Real.cos_abs, t, ch]; unfold w
      rw [div_lt_one ss, sub_lt_iff_lt_add, div_lt_iff₀ cp]
      constructor <;> intro k <;> linarith
    rw [i, Real.strictAntiOn_cos.lt_iff_gt ⟨e0.le, by linarith⟩ ⟨abs_nonneg _, by rw [abs_le]; constructor <;> linarith⟩, abs_lt]
    constructor <;> rintro ⟨x, y⟩ <;> constructor <;> linarith
  let A := max a (π / 4 - e)
  have set_eq : Ioo a (π / 2) ∩ {s | w h s < 1} = Ioo A (π / 4 + e) := by
    ext s
    simp only [mem_inter_iff, mem_Ioo, mem_ofPred_eq, A, max_lt_iff]
    constructor
    · rintro ⟨⟨x, y⟩, z⟩
      have := (range s (a0.trans x) y).1 z
      exact ⟨⟨x, this.1⟩, this.2⟩
    · rintro ⟨⟨x, y⟩, z⟩
      exact ⟨⟨x, by linarith⟩, (range s (a0.trans x) (by linarith)).2 ⟨y, z⟩⟩
  rw [set_eq]
  rcases le_or_gt (π / 4 + e) A with em | ne
  · rw [Ioo_eq_empty (not_lt.2 em)]; simp
  have A0 : 0 < A := lt_of_lt_of_le a0 (le_max_left _ _)
  have cont : ContinuousOn (fun s => -arccos (m h s)) (Icc A (π / 4 + e)) := by
    refine (Real.continuous_arccos.comp_continuousOn ?_).neg
    intro s hs
    exact (m_deriv r (sin_pos' (A0.trans_le hs.1) (by linarith [hs.2]))).continuousAt.continuousWithinAt
  have inA : ∀ s ∈ Ioo A (π / 4 + e), 0 < s ∧ s < π / 2 ∧ w h s < 1 := fun s hs => by
    have : s ∈ Ioo a (π / 2) ∩ {s | w h s < 1} := by rw [set_eq]; exact hs
    exact ⟨a0.trans this.1.1, this.1.2, this.2⟩
  have der : ∀ s ∈ Ioo A (π / 4 + e), HasDerivAt (fun s => -arccos (m h s)) (g h s) s := fun s hs => by
    obtain ⟨s0, s1, w1⟩ := inA s hs
    have ss := sin_pos' s0 s1.le
    have w0 := w_pos hc s0 s1.le
    have q : 0 < 1 - w h s ^ 2 := by nlinarith
    have om := one_sub_m hc h1 ss
    have omp : 0 < 1 - m h s ^ 2 := by rw [om]; positivity
    have rr : 0 < √(1 - h ^ 2) := Real.sqrt_pos.2 r
    have rt : √(1 - m h s ^ 2) = c * √(1 - w h s ^ 2) / √(1 - h ^ 2) := by
      rw [om, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq cp.le]
    have n1 : m h s ≠ -1 := fun k => by rw [k] at omp; norm_num at omp
    have n2 : m h s ≠ 1 := fun k => by rw [k] at omp; norm_num at omp
    have d := ((Real.hasDerivAt_arccos n1 n2).comp s (m_deriv r ss)).neg
    refine d.congr_deriv ?_
    have q' : 0 < √(1 - w h s ^ 2) := Real.sqrt_pos.2 q
    rw [rt]; unfold g; field_simp
  have pos : ∀ s ∈ Ioo A (π / 4 + e), 0 ≤ g h s := fun s hs => by
    obtain ⟨s0, s1, w1⟩ := inA s hs
    exact div_nonneg (w_pos hc s0 s1.le).le (mul_nonneg (Real.sqrt_nonneg _) (sin_pos' s0 s1.le).le)
  have int := intervalIntegral.integrableOn_deriv_of_nonneg cont der pos
  have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ne.le cont der ((intervalIntegrable_iff_integrableOn_Ioc_of_le ne.le).2 int)
  rw [intervalIntegral.integral_of_le ne.le, integral_Ioc_eq_integral_Ioo] at ftc
  rw [← ofReal_integral_eq_lintegral_ofReal (int.mono_set Ioo_subset_Ioc_self) ((ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall pos)), ftc]
  refine ENNReal.ofReal_le_ofReal ?_
  have n := Real.arccos_nonneg (m h (π / 4 + e))
  have last : arccos (m h A) ≤ arccos (m h a) := by
    rcases le_total (π / 4 - e) a with k | k
    · rw [show A = a from max_eq_left k]
    · have : m h a ≤ -1 := by
        have sa := sin_pos' a0 a1.le
        unfold m
        rw [div_le_iff₀ (mul_pos (Real.sqrt_pos.2 r) sa), ← se]
        have : cos (π / 4) ≤ cos (a + e) := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
        rw [cc, Real.cos_add, ch] at this; linarith
      rw [Real.arccos_of_le_neg_one this]; exact Real.arccos_le_pi _
  linarith

/-- The half-angle parametrisation. -/
theorem half {a : ℝ} (h0 : 0 < a) (h1 : a ≤ π / 2) : 0 < tan (a / 2) ∧ tan (a / 2) ≤ 1 ∧ sin a = 2 * tan (a / 2) / (1 + tan (a / 2) ^ 2) ∧ cos a = (1 - tan (a / 2) ^ 2) / (1 + tan (a / 2) ^ 2) := by
  have pp := Real.pi_pos
  have hc : 0 < cos (a / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hs : 0 < sin (a / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have sq := Real.sin_sq_add_cos_sq (a / 2)
  have s := Real.sin_two_mul (a / 2); rw [mul_div_cancel₀ _ (two_ne_zero)] at s
  have k := Real.cos_two_mul (a / 2); rw [mul_div_cancel₀ _ (two_ne_zero)] at k
  have ck : 0 ≤ cos a := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have le : sin (a / 2) ≤ cos (a / 2) := by nlinarith
  have p : 1 + tan (a / 2) ^ 2 = 1 / cos (a / 2) ^ 2 := by rw [Real.tan_eq_sin_div_cos]; field_simp; linarith
  refine ⟨by rw [Real.tan_eq_sin_div_cos]; positivity, by rw [Real.tan_eq_sin_div_cos, div_le_one hc]; exact le, ?_, ?_⟩
  · rw [p, s, Real.tan_eq_sin_div_cos]; field_simp
  · rw [p, k, Real.tan_eq_sin_div_cos]; field_simp; linarith
end CapThrough
