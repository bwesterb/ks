import CapThrough.Angle

/-!
# The mass of a cap, integrated over the angle (math-model 107zzh, sections 1 and 2)
-/

open Real MeasureTheory Set

namespace CapThrough

/-- The boundary circle at angle `a`, in the variable with `w = 1 - (1 - t) cos ^ 2`. -/
noncomputable def k (a t θ : ℝ) : ℝ := c * (cos a + sin a * (1 - (1 - t) * cos θ ^ 2))

/-- **The circle at a fixed angle.** -/
theorem slice {a : ℝ} (a0 : 0 < a) (a1 : a < π / 2) : ENNReal.ofReal (√(sin a) * (1 - tan (a / 2)) * (π / 4 * H (tan (a / 2)))) ≤
    ∫⁻ h in Ioo c 1 ∩ {h | w h a < 1}, ENNReal.ofReal (f h * g h a) := by
  obtain ⟨t0, t1, es, ec⟩ := half a0 a1.le
  have pp := Real.pi_pos
  have t1' : tan (a / 2) < 1 := by
    rw [← Real.tan_pi_div_four]; exact Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two (by linarith) (by linarith) (by linarith)
  set t := tan (a / 2) with ht
  have sa := sin_pos' a0 a1.le
  have cp := c_pos
  have q : (0 : ℝ) < 1 + t ^ 2 := by positivity
  -- `c (cos a + sin a t) = c`
  have tie : cos a + sin a * t = 1 := by rw [es, ec]; field_simp; ring
  have rng : ∀ θ ∈ Ioo 0 (π / 2), 0 < cos θ ∧ 0 < sin θ ∧ cos θ ^ 2 < 1 := fun θ h => by
    have x : 0 < cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [h.1], h.2⟩
    have y : 0 < sin θ := Real.sin_pos_of_pos_of_lt_pi h.1 (by linarith [h.2])
    exact ⟨x, y, by nlinarith [Real.sin_sq_add_cos_sq θ]⟩
  have wk : ∀ θ, w (k a t θ) a = 1 - (1 - t) * cos θ ^ 2 := fun θ => by unfold w k; field_simp; ring
  have fk : ∀ θ, k a t θ / c - 1 = sin a * ((1 - t) * sin θ ^ 2) := fun θ => by
    have : k a t θ / c = cos a + sin a * (1 - (1 - t) * cos θ ^ 2) := by unfold k; field_simp
    rw [this, Real.cos_sq']; linear_combination tie
  have sub : k a t '' Ioo 0 (π / 2) ⊆ Ioo c 1 ∩ {h | w h a < 1} := by
    rintro _ ⟨θ, hθ, rfl⟩
    obtain ⟨x, y, z⟩ := rng θ hθ
    have f0 := fk θ
    have pos : 0 < sin a * ((1 - t) * sin θ ^ 2) := by have : 0 < 1 - t := by linarith
                                                       positivity
    have w1 : w (k a t θ) a < 1 := by rw [wk]; have : 0 < (1 - t) * cos θ ^ 2 := mul_pos (by linarith) (by positivity)
                                      linarith
    refine ⟨⟨(one_lt_div cp).1 (by linarith), ?_⟩, w1⟩
    have up : (cos a + sin a) ^ 2 ≤ 2 := by nlinarith [Real.sin_sq_add_cos_sq a, sq_nonneg (cos a - sin a)]
    have b : k a t θ < c * (cos a + sin a) := by
      unfold k; refine mul_lt_mul_of_pos_left ?_ cp
      have : 0 < sin a * ((1 - t) * cos θ ^ 2) := mul_pos sa (mul_pos (by linarith) (by positivity))
      linarith
    have b2 : c * (cos a + sin a) ≤ 1 := by
      have : (c * (cos a + sin a)) ^ 2 ≤ 1 := by rw [mul_pow, c_sq]; linarith
      nlinarith [sq_nonneg (c * (cos a + sin a) - 1)]
    linarith
  refine le_trans ?_ (lintegral_mono_set sub)
  have der : ∀ θ ∈ Ioo 0 (π / 2), HasDerivWithinAt (k a t) (2 * c * sin a * (1 - t) * (cos θ * sin θ)) (Ioo 0 (π / 2)) θ := fun θ _ => by
    have d := ((((((Real.hasDerivAt_cos θ).pow 2).const_mul (1 - t)).const_sub 1).const_mul (sin a)).const_add (cos a)).const_mul c
    exact (d.congr_deriv (by simp; ring)).hasDerivWithinAt
  have inj : InjOn (k a t) (Ioo 0 (π / 2)) := fun θ h θ' h' e => by
    have e' : cos θ ^ 2 = cos θ' ^ 2 := by
      have := wk θ; rw [e, wk] at this
      exact (mul_left_cancel₀ (show (1 - t) ≠ 0 by linarith) (by linarith)).symm
    have e2 : cos θ = cos θ' := (pow_left_inj₀ (rng θ h).1.le (rng θ' h').1.le two_ne_zero).1 e'
    exact Real.injOn_cos ⟨h.1.le, by linarith [h.2]⟩ ⟨h'.1.le, by linarith [h'.2]⟩ e2
  rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo der inj]
  -- pointwise lower bound
  have low' : ∀ θ ∈ Ioo 0 (π / 2), ENNReal.ofReal (√(sin a) * (1 - t) * (sin θ ^ 2 * low ((1 - t) * cos θ ^ 2 / 2))) ≤
      ENNReal.ofReal |2 * c * sin a * (1 - t) * (cos θ * sin θ)| * ENNReal.ofReal (f (k a t θ) * g (k a t θ) a) := fun θ h => by
    obtain ⟨x, y, z⟩ := rng θ h
    have ot : 0 < 1 - t := by linarith
    rw [← ENNReal.ofReal_mul (abs_nonneg _), abs_of_pos (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have v0 : 0 ≤ (1 - t) * cos θ ^ 2 / 2 := by positivity
    have v1 : (1 - t) * cos θ ^ 2 / 2 ≤ 1 / 2 := by nlinarith
    have l := low_le v0 v1
    rw [show 1 - 2 * ((1 - t) * cos θ ^ 2 / 2) = 1 - (1 - t) * cos θ ^ 2 by ring] at l
    set W := 1 - (1 - t) * cos θ ^ 2 with hW
    have W0 : 0 < W := by nlinarith
    have rf : f (k a t θ) = √(sin a) * (√(1 - t) * sin θ) := by
      unfold f; rw [fk, Real.sqrt_mul sa.le, Real.sqrt_mul ot.le, Real.sqrt_sq y.le]
    have rg : g (k a t θ) a = W / (√(1 - t) * cos θ * √(1 + W) * sin a) := by
      unfold g; rw [wk, show 1 - W ^ 2 = (1 - t) * cos θ ^ 2 * (1 + W) by rw [hW]; ring, Real.sqrt_mul (by positivity), Real.sqrt_mul ot.le, Real.sqrt_sq x.le]
    have s1 : 0 < √(1 - t) := Real.sqrt_pos.2 ot
    have s2 : 0 < √(1 + W) := Real.sqrt_pos.2 (by linarith)
    have e : 2 * c * sin a * (1 - t) * (cos θ * sin θ) * (f (k a t θ) * g (k a t θ) a) = √(sin a) * (1 - t) * (sin θ ^ 2 * (√2 * (W / √(1 + W)))) := by
      rw [rf, rg]; unfold c; field_simp
    rw [e]
    have s3 : 0 ≤ √(sin a) := Real.sqrt_nonneg _
    gcongr
  refine le_trans ?_ (setLIntegral_mono' measurableSet_Ioo low')
  have cont : Continuous fun θ => √(sin a) * (1 - t) * (sin θ ^ 2 * low ((1 - t) * cos θ ^ 2 / 2)) := by unfold low; fun_prop
  have io : IntegrableOn (fun θ => √(sin a) * (1 - t) * (sin θ ^ 2 * low ((1 - t) * cos θ ^ 2 / 2))) (Ioo 0 (π / 2)) :=
    (cont.integrableOn_Icc (a := 0) (b := π / 2)).mono_set Ioo_subset_Icc_self
  have nn : ∀ θ ∈ Ioo 0 (π / 2), 0 ≤ √(sin a) * (1 - t) * (sin θ ^ 2 * low ((1 - t) * cos θ ^ 2 / 2)) := fun θ h => by
    obtain ⟨x, y, z⟩ := rng θ h
    have v0 : 0 ≤ (1 - t) * cos θ ^ 2 / 2 := by have : 0 < 1 - t := by linarith
                                                positivity
    have v1 : (1 - t) * cos θ ^ 2 / 2 ≤ 1 / 2 := by nlinarith
    have : 0 ≤ low ((1 - t) * cos θ ^ 2 / 2) := by
      generalize (1 - t) * cos θ ^ 2 / 2 = v at *
      have a : v ^ 2 ≤ v / 2 := by nlinarith
      have b : v ^ 3 ≤ v / 4 := by nlinarith [mul_le_mul_of_nonneg_right a v0]
      have e : low v = 1 - 3 * v / 2 - 5 * v ^ 2 / 8 - 3 * v ^ 3 / 4 := rfl
      have : (1 - 2 * v) * (1 + v / 2 + 3 * v ^ 2 / 8) = low v := by rw [e]; ring
      rw [← this]; exact mul_nonneg (by linarith) (by positivity)
    exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (by linarith)) (mul_nonneg (by positivity) this)
  rw [← ofReal_integral_eq_lintegral_ofReal io ((ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall nn))]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_const_mul, integral_low]

/-- The comparison function in the angle. -/
noncomputable def B (a : ℝ) : ℝ := cos a ^ 2 * (11 / 13 + R (tan (a / 2)))

theorem B_ge {a : ℝ} (a0 : 0 < a) (a1 : a ≤ π / 2) : 11 / 13 * cos a ^ 2 ≤ B a := by
  obtain ⟨t0, t1, -, -⟩ := half a0 a1
  have := mul_nonneg (sq_nonneg (cos a)) (R_nonneg t0.le t1)
  unfold B; linarith

theorem B_deriv {a : ℝ} (a0 : 0 < a) (a1 : a ≤ π / 2) : HasDerivAt B (-(2 * sin a * cos a * U (tan (a / 2)))) a := by
  have pp := Real.pi_pos
  obtain ⟨t0, t1, es, ec⟩ := half a0 a1
  have hc : cos (a / 2) ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
  have dt : HasDerivAt (fun a => tan (a / 2)) ((1 + tan (a / 2) ^ 2) / 2) a := by
    have := (Real.hasDerivAt_tan hc).comp a ((hasDerivAt_id a).div_const 2)
    refine this.congr_deriv ?_
    rw [Real.tan_eq_sin_div_cos]; have := Real.sin_sq_add_cos_sq (a / 2); field_simp; linarith
  have d := ((Real.hasDerivAt_cos a).pow 2).mul (((R_deriv _).comp a dt).const_add (11 / 13))
  refine d.congr_deriv ?_
  simp only [Function.comp, Pi.pow_apply]
  generalize tan (a / 2) = t at *
  have q : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
  unfold U; rw [es, ec]
  generalize R t = r; generalize Q t = x
  rw [show (2 : ℕ) - 1 = 1 from rfl]; push_cast
  field_simp; ring

/-- **The mass of the cap about `x`**, at angle `a` from the prescribed direction: more than `B a`, in the units `π J`. -/
theorem mass {a : ℝ} (a0 : 0 < a) (a1 : a < π / 2) : ENNReal.ofReal (π * J * B a) < ∫⁻ h in Ioo c 1, ENNReal.ofReal (f h) * ENNReal.ofReal (arccos (m h a)) := by
  have pp := Real.pi_pos
  let G : ℝ → ℝ → ENNReal := fun h s => if w h s < 1 then ENNReal.ofReal (f h * g h s) else 0
  have mw : Measurable fun p : ℝ × ℝ => w p.1 p.2 := by unfold w; fun_prop
  have mG : Measurable (Function.uncurry G) := by
    refine Measurable.ite (measurableSet_lt mw measurable_const) ?_ measurable_const
    unfold f g; fun_prop
  let Φ : ℝ → ℝ := fun s => √(sin s) * (1 - tan (s / 2)) * (π / 4 * H (tan (s / 2)))
  -- exchange the order of integration
  have low1 : (∫⁻ s in Ioo a (π / 2), ENNReal.ofReal (Φ s)) ≤ ∫⁻ h in Ioo c 1, ENNReal.ofReal (f h) * ENNReal.ofReal (arccos (m h a)) := by
    calc (∫⁻ s in Ioo a (π / 2), ENNReal.ofReal (Φ s)) ≤ ∫⁻ s in Ioo a (π / 2), ∫⁻ h in Ioo c 1, G h s := by
          refine setLIntegral_mono' measurableSet_Ioo fun s hs => (slice (a0.trans hs.1) hs.2).trans (le_of_eq ?_)
          have ms : MeasurableSet {h | w h s < 1} := measurableSet_lt (by unfold w; fun_prop) measurable_const
          rw [inter_comm, ← Measure.restrict_restrict ms, ← lintegral_indicator ms]
          exact lintegral_congr fun h => by simp only [G, indicator, mem_ofPred_eq]
      _ = ∫⁻ h in Ioo c 1, ∫⁻ s in Ioo a (π / 2), G h s := (lintegral_lintegral_swap mG.aemeasurable).symm
      _ ≤ _ := by
          refine setLIntegral_mono' measurableSet_Ioo fun h hh => ?_
          have ms : MeasurableSet {s | w h s < 1} := measurableSet_lt (by unfold w; fun_prop) measurable_const
          have e : (∫⁻ s in Ioo a (π / 2), G h s) = ENNReal.ofReal (f h) * ∫⁻ s in Ioo a (π / 2) ∩ {s | w h s < 1}, ENNReal.ofReal (g h s) := by
            rw [inter_comm, ← Measure.restrict_restrict ms, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator ms]
            refine lintegral_congr fun s => ?_
            simp only [G, indicator, mem_ofPred_eq]
            split_ifs
            · exact ENNReal.ofReal_mul (Real.sqrt_nonneg _)
            · rfl
          rw [e]; gcongr; exact angle hh.1 hh.2 a0 a1
  refine lt_of_lt_of_le ?_ low1
  -- now one real integral over the angle
  have mem : ∀ s ∈ Icc a (π / 2), 0 < s ∧ s ≤ π / 2 := fun s hs => ⟨a0.trans_le hs.1, hs.2⟩
  have tc : ContinuousOn (fun s => tan (s / 2)) (Icc a (π / 2)) := fun s hs => by
    have hc : cos (s / 2) ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith [(mem s hs).1], by linarith [(mem s hs).2]⟩).ne'
    exact (ContinuousAt.comp (f := fun s : ℝ => s / 2) (g := tan) (Real.continuousAt_tan.2 hc) (by fun_prop : ContinuousAt (fun s : ℝ => s / 2) s)).continuousWithinAt
  have Hc : Continuous H := by unfold H; fun_prop
  have Uc : Continuous U := by unfold U R Q; fun_prop
  have c1 : ContinuousOn Φ (Icc a (π / 2)) := by
    have h1 := Hc.comp_continuousOn tc
    have h0 : ContinuousOn (fun s => √(sin s)) (Icc a (π / 2)) := (Real.continuous_sqrt.comp Real.continuous_sin).continuousOn
    exact (h0.mul (continuousOn_const.sub tc)).mul (continuousOn_const.mul h1)
  let Ψ : ℝ → ℝ := fun s => π * J * (2 * sin s * cos s * U (tan (s / 2)))
  have c2 : ContinuousOn Ψ (Icc a (π / 2)) := by
    have h1 := Uc.comp_continuousOn tc
    have h0 : ContinuousOn (fun s => 2 * sin s * cos s) (Icc a (π / 2)) := (by fun_prop : Continuous fun s => 2 * sin s * cos s).continuousOn
    exact continuousOn_const.mul (h0.mul h1)
  have lt' : ∀ s, 0 < s → s < π / 2 → Ψ s < Φ s := fun s s0 s1 => by
    obtain ⟨t0, t1, es, ec⟩ := half s0 s1.le
    have t1' : tan (s / 2) < 1 := by
      rw [← Real.tan_pi_div_four]; exact Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two (by linarith) (by linarith) (by linarith)
    have cmp := compare t0 t1
    have ss := sin_pos' s0 s1.le
    rw [← es] at cmp
    have rs : √(sin s) * √(sin s) = sin s := Real.mul_self_sqrt ss.le
    have rp : 0 < √(sin s) := Real.sqrt_pos.2 ss
    change π * J * (2 * sin s * cos s * U (tan (s / 2))) < √(sin s) * (1 - tan (s / 2)) * (π / 4 * H (tan (s / 2)))
    have e : π * J * (2 * sin s * cos s * U (tan (s / 2))) = √(sin s) * (1 - tan (s / 2)) * (π / 4) * (8 * J * U (tan (s / 2)) * (√(sin s) * ((1 + tan (s / 2)) / (1 + tan (s / 2) ^ 2)))) := by
      have q : (0 : ℝ) < 1 + tan (s / 2) ^ 2 := by positivity
      rw [ec]; nth_rewrite 1 [← rs]; field_simp; ring
    rw [e, ← mul_assoc (√(sin s) * (1 - tan (s / 2)))]
    exact mul_lt_mul_of_pos_left cmp (by have : 0 < 1 - tan (s / 2) := by linarith
                                         positivity)
  have i1 : IntegrableOn Φ (Ioo a (π / 2)) := (c1.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have nn : ∀ s ∈ Ioo a (π / 2), 0 ≤ Φ s := fun s hs => by
    obtain ⟨t0, t1, -, -⟩ := half (a0.trans hs.1) hs.2.le
    exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (by linarith)) (mul_nonneg (by positivity) (H_pos t0.le t1).le)
  rw [← ofReal_integral_eq_lintegral_ofReal i1 ((ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall nn)), ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le a1.le]
  have ftc : (∫ s in a..π / 2, Ψ s) = π * J * B a := by
    have d : ∀ s ∈ uIcc a (π / 2), HasDerivAt (fun s => -(π * J * B s)) (Ψ s) s := fun s hs => by
      rw [uIcc_of_le a1.le] at hs
      exact (((B_deriv (mem s hs).1 (mem s hs).2).const_mul (π * J)).neg).congr_deriv (by simp only [Ψ]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d (by rw [intervalIntegrable_iff_integrableOn_Icc_of_le a1.le]; exact c2.integrableOn_Icc)]
    have : B (π / 2) = 0 := by unfold B; rw [Real.cos_pi_div_two]; ring
    rw [this]; ring
  have strict : (∫ s in a..π / 2, Ψ s) < ∫ s in a..π / 2, Φ s :=
    intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt a1 c2 c1 (fun s hs => by
      rcases hs.2.eq_or_lt with e | e
      · rw [e]; change π * J * (2 * sin (π / 2) * cos (π / 2) * U (tan (π / 2 / 2))) ≤ √(sin (π / 2)) * (1 - tan (π / 2 / 2)) * (π / 4 * H (tan (π / 2 / 2)))
        rw [Real.cos_pi_div_two, show π / 2 / 2 = π / 4 by ring, Real.tan_pi_div_four]; norm_num
      · exact (lt' s (a0.trans hs.1) e).le) ⟨(a + π / 2) / 2, ⟨by linarith, by linarith⟩, lt' _ (by linarith) (by linarith)⟩
  rw [ftc] at strict
  have b0 : 0 ≤ π * J * B a := mul_nonneg (mul_nonneg pp.le J_pos.le) ((by positivity : 0 ≤ 11 / 13 * cos a ^ 2).trans (B_ge a0 a1.le))
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg b0).2 strict
end CapThrough
