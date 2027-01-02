import Mathlib

/-! # The distribution of the height (math-model 107zk, sections 2 and 3)

`sig θ` is the `s` of the text at the tangency angle `θ`, `pp θ` its `p`, `g s = 1/(1+exp 2s)`. -/

open Real MeasureTheory intervalIntegral Set

namespace RotatingSectors

noncomputable def sig (θ : ℝ) : ℝ := ((π - θ) * tan θ - log (cos θ)) / 2
noncomputable def pp (θ : ℝ) : ℝ := π * tan θ
noncomputable def g (s : ℝ) : ℝ := 1 / (1 + exp (2 * s))
noncomputable def g1 (s : ℝ) : ℝ := -(2 * exp (2 * s)) / (1 + exp (2 * s)) ^ 2
noncomputable def g2 (s : ℝ) : ℝ := 4 * exp (2 * s) * (exp (2 * s) - 1) / (1 + exp (2 * s)) ^ 3
noncomputable def sig' (θ : ℝ) : ℝ := (π - θ) / (2 * cos θ ^ 2)

theorem den_pos (s : ℝ) : 0 < 1 + exp (2 * s) := by positivity

theorem exp2 (s : ℝ) : HasDerivAt (fun s => exp (2 * s)) (2 * exp (2 * s)) s := by
  have := ((hasDerivAt_id s).const_mul 2).exp; simpa [mul_comm] using this

theorem g_deriv (s : ℝ) : HasDerivAt g (g1 s) s := by
  have h : HasDerivAt (fun s => (1 + exp (2 * s))⁻¹) _ s := ((exp2 s).const_add 1).inv (den_pos s).ne'
  have e : g = fun s => (1 + exp (2 * s))⁻¹ := by funext s; unfold g; rw [one_div]
  rw [e]; exact h.congr_deriv (by unfold g1; rfl)

theorem g1_deriv (s : ℝ) : HasDerivAt g1 (g2 s) s := by
  have h : HasDerivAt g1 _ s := (((exp2 s).const_mul 2).neg).div (((exp2 s).const_add 1).pow 2) (pow_ne_zero 2 (den_pos s).ne')
  refine h.congr_deriv ?_
  simp only [Pi.neg_apply]; unfold g2; have := (den_pos s).ne'; field_simp; ring

theorem g_cont : Continuous g := continuous_iff_continuousAt.2 fun s => (g_deriv s).continuousAt
theorem g1_cont : Continuous g1 := continuous_iff_continuousAt.2 fun s => (g1_deriv s).continuousAt
theorem g2_cont : Continuous g2 := by
  unfold g2; exact Continuous.div (by fun_prop) (by fun_prop) fun s => pow_ne_zero 3 (den_pos s).ne'

theorem g_pos (s : ℝ) : 0 < g s := by unfold g; positivity
theorem g1_neg (s : ℝ) : g1 s ≤ 0 := by unfold g1; exact div_nonpos_of_nonpos_of_nonneg (by have := exp_pos (2 * s); linarith) (by positivity)
theorem g2_nonneg {s : ℝ} (h : 0 ≤ s) : 0 ≤ g2 s := by
  have : 1 ≤ exp (2 * s) := one_le_exp (by linarith)
  unfold g2; exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)
theorem g_zero : g 0 = 1 / 2 := by unfold g; norm_num
theorem g_anti {s t : ℝ} (h : s ≤ t) : g t ≤ g s := by
  unfold g; exact one_div_le_one_div_of_le (den_pos s) (by have := exp_le_exp.2 (show 2 * s ≤ 2 * t by linarith); linarith)
theorem g_neg (s : ℝ) : g (-s) = 1 - g s := by
  unfold g; rw [show 2 * -s = -(2 * s) by ring, exp_neg]; have := (exp_pos (2 * s)).ne'; have := (den_pos s).ne'; field_simp; ring

/-! ### The tangent -/

theorem cos_pos' {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < π / 2) : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h1⟩

theorem logcos_deriv {θ : ℝ} (h : 0 < cos θ) : HasDerivAt (fun θ => log (cos θ)) (-tan θ) θ := by
  have := (hasDerivAt_cos θ).log h.ne'
  rwa [neg_div, ← tan_eq_sin_div_cos] at this

/-- `log cos` lies below its tangents. -/
theorem tangent {ψ θ : ℝ} (a0 : 0 ≤ ψ) (a1 : ψ < π / 2) (b0 : 0 ≤ θ) (b1 : θ < π / 2) : log (cos ψ) - log (cos θ) ≤ (θ - ψ) * tan θ := by
  have mono : ∀ a b, 0 ≤ a → b < π / 2 → a ≤ b → tan a ≤ tan b := fun a b h1 h2 h => by
    rcases h.eq_or_lt with e | l
    · rw [e]
    · exact (tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith [pi_pos]) h2 l).le
  have mvt : ∀ a b, 0 ≤ a → b < π / 2 → a < b → ∃ c, a < c ∧ c < b ∧ log (cos b) - log (cos a) = -tan c * (b - a) := fun a b h1 h2 h => by
    obtain ⟨c, hc, e⟩ := exists_hasDerivAt_eq_slope (fun θ => log (cos θ)) (fun θ => -tan θ) h
      (fun y hy => (logcos_deriv (cos_pos' (h1.trans hy.1) (lt_of_le_of_lt hy.2 h2))).continuousAt.continuousWithinAt)
      fun y hy => logcos_deriv (cos_pos' (h1.trans hy.1.le) (hy.2.trans h2))
    refine ⟨c, hc.1, hc.2, ?_⟩
    have : b - a ≠ 0 := by linarith
    have e' : -tan c = (log (cos b) - log (cos a)) / (b - a) := e
    rw [e']; field_simp
  rcases lt_trichotomy ψ θ with h | h | h
  · obtain ⟨c, c1, c2, e⟩ := mvt ψ θ a0 b1 h
    have := mono c θ (by linarith) b1 c2.le
    nlinarith
  · rw [h]; simp
  · obtain ⟨c, c1, c2, e⟩ := mvt θ ψ b0 a1 h
    have := mono θ c b0 (by linarith) c1.le
    nlinarith

theorem tan_nonneg' {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < π / 2) : 0 ≤ tan θ := tan_nonneg_of_nonneg_of_le_pi_div_two h0 h1.le

theorem two_sig_le {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < π / 2) : 2 * sig θ ≤ pp θ := by
  have := tangent le_rfl (by linarith [pi_pos]) h0 h1
  rw [cos_zero, log_one] at this; unfold sig pp; linarith

theorem sig_zero : sig 0 = 0 := by unfold sig; simp

theorem sig_ge {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < π / 2) : -log (cos θ) / 2 ≤ sig θ := by
  have := mul_nonneg (show 0 ≤ π - θ by linarith [pi_pos]) (tan_nonneg' h0 h1); unfold sig; linarith

theorem sig_nonneg {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < π / 2) : 0 ≤ sig θ := by
  have := sig_ge h0 h1; have := log_nonpos (cos_pos' h0 h1).le (cos_le_one θ); linarith

theorem sig_deriv {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < π / 2) : HasDerivAt sig (sig' θ) θ := by
  have c := cos_pos' h0 h1
  have h : HasDerivAt sig _ θ := ((((hasDerivAt_id θ).const_sub π).mul (hasDerivAt_tan c.ne')).sub (logcos_deriv c)).div_const 2
  refine h.congr_deriv ?_
  unfold sig'; simp only [id]; field_simp; ring

theorem pp_deriv {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < π / 2) : HasDerivAt pp (π / cos θ ^ 2) θ := by
  have h : HasDerivAt pp _ θ := (hasDerivAt_tan (cos_pos' h0 h1).ne').const_mul π
  exact h.congr_deriv (by ring)

theorem sig_mono {a b : ℝ} (h0 : 0 ≤ a) (h1 : b < π / 2) (h : a ≤ b) : sig a ≤ sig b := by
  refine (monotoneOn_of_deriv_nonneg (convex_Icc a b) (fun y hy => (sig_deriv (h0.trans hy.1) (lt_of_le_of_lt hy.2 h1)).continuousAt.continuousWithinAt) (fun y hy => ?_) fun y hy => ?_) ⟨le_rfl, h⟩ ⟨h, le_rfl⟩ h
  · rw [interior_Icc] at hy; exact (sig_deriv (h0.trans hy.1.le) (hy.2.trans h1)).differentiableAt.differentiableWithinAt
  · rw [interior_Icc] at hy; rw [(sig_deriv (h0.trans hy.1.le) (hy.2.trans h1)).deriv]
    unfold sig'; exact div_nonneg (by linarith [pi_pos, hy.2]) (by positivity)

/-! ### The integrals over `s` -/

/-- The lower bound for `p` times the fraction at the coordinate `v`. -/
noncomputable def kk (v s : ℝ) : ℝ := max 0 (min (2 * s) (s + v))

theorem kk_cont (v : ℝ) : Continuous (kk v) := by unfold kk; fun_prop

theorem int_lin (v a b : ℝ) : ∫ s in a..b, (s + v) * g2 s = ((b + v) * g1 b - g b) - ((a + v) * g1 a - g a) := by
  refine integral_eq_sub_of_hasDerivAt (f := fun s => (s + v) * g1 s - g s) (fun s _ => ?_) ((by have := g2_cont; fun_prop : Continuous fun s => (s + v) * g2 s).intervalIntegrable _ _)
  have h : HasDerivAt (fun s => (s + v) * g1 s - g s) _ s := (((hasDerivAt_id s).add_const v).mul (g1_deriv s)).sub (g_deriv s)
  exact h.congr_deriv (by simp only [id]; ring)

theorem int_two (a b : ℝ) : ∫ s in a..b, 2 * s * g2 s = 2 * (b * g1 b - g b) - 2 * (a * g1 a - g a) := by
  have := int_lin 0 a b
  simp only [add_zero] at this
  simp only [mul_assoc]; rw [intervalIntegral.integral_const_mul, this]; ring

/-- The mass at `v` up to the height `S`. -/
theorem int_kk {v S : ℝ} (h1 : v ≤ S) (h2 : -v ≤ S) : ∫ s in (0 : ℝ)..S, kk v s * g2 s = 1 - g v + ((S + v) * g1 S - g S) := by
  have ii : ∀ a b, IntervalIntegrable (fun s => kk v s * g2 s) volume a b := fun a b => ((kk_cont v).mul g2_cont).intervalIntegrable a b
  rcases le_total 0 v with hv | hv
  · rw [← integral_add_adjacent_intervals (ii 0 v) (ii v S)]
    have e1 : ∫ s in (0 : ℝ)..v, kk v s * g2 s = ∫ s in (0 : ℝ)..v, 2 * s * g2 s := integral_congr fun s hs => by
      rw [uIcc_of_le hv] at hs; simp only [kk]; rw [min_eq_left (by linarith [hs.2]), max_eq_right (by linarith [hs.1])]
    have e2 : ∫ s in v..S, kk v s * g2 s = ∫ s in v..S, (s + v) * g2 s := integral_congr fun s hs => by
      rw [uIcc_of_le h1] at hs; simp only [kk]; rw [min_eq_right (by linarith [hs.1]), max_eq_right (by linarith [hs.1])]
    rw [e1, e2, int_two, int_lin, g_zero]; ring
  · rw [← integral_add_adjacent_intervals (ii 0 (-v)) (ii (-v) S)]
    have e1 : ∫ s in (0 : ℝ)..(-v), kk v s * g2 s = ∫ s in (0 : ℝ)..(-v), (0 : ℝ) := integral_congr fun s hs => by
      rw [uIcc_of_le (by linarith)] at hs; simp only [kk]; rw [max_eq_left ((min_le_right _ _).trans (by linarith [hs.2])), zero_mul]
    have e2 : ∫ s in (-v)..S, kk v s * g2 s = ∫ s in (-v)..S, (s + v) * g2 s := integral_congr fun s hs => by
      rw [uIcc_of_le h2] at hs; simp only [kk]; rw [min_eq_right (by linarith [hs.1]), max_eq_right (by linarith [hs.1])]
    rw [e1, e2, int_lin, g_neg]; simp; ring

/-! ### The total mass -/

/-- The mass density in `θ`. -/
noncomputable def mm (θ : ℝ) : ℝ := g2 (sig θ) * sig' θ

theorem contOn {Θ : ℝ} (h1 : Θ < π / 2) : ContinuousOn sig (Icc 0 Θ) ∧ ContinuousOn sig' (Icc 0 Θ) ∧ ContinuousOn pp (Icc 0 Θ) := by
  refine ⟨fun y hy => (sig_deriv hy.1 (lt_of_le_of_lt hy.2 h1)).continuousAt.continuousWithinAt, ?_, fun y hy => (pp_deriv hy.1 (lt_of_le_of_lt hy.2 h1)).continuousAt.continuousWithinAt⟩
  unfold sig'; exact ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy => by have := cos_pos' hy.1 (lt_of_le_of_lt hy.2 h1); positivity

theorem mm_cont {Θ : ℝ} (h1 : Θ < π / 2) : ContinuousOn mm (Icc 0 Θ) := (g2_cont.comp_continuousOn (contOn h1).1).mul (contOn h1).2.1

theorem mm_nonneg {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < π / 2) : 0 ≤ mm θ :=
  mul_nonneg (g2_nonneg (sig_nonneg h0 h1)) (by unfold sig'; exact div_nonneg (by linarith [pi_pos]) (by positivity))

/-- Change of variable. -/
theorem change {f : ℝ → ℝ} (hf : Continuous f) {Θ : ℝ} (h0 : 0 ≤ Θ) (h1 : Θ < π / 2) : ∫ θ in (0 : ℝ)..Θ, f (sig θ) * mm θ = ∫ s in (0 : ℝ)..sig Θ, f s * g2 s := by
  have := integral_comp_mul_deriv (a := 0) (b := Θ) (f := sig) (f' := sig') (g := fun s => f s * g2 s) (fun y hy => by rw [uIcc_of_le h0] at hy; exact sig_deriv hy.1 (lt_of_le_of_lt hy.2 h1))
    (by rw [uIcc_of_le h0]; exact (contOn h1).2.1) (hf.mul g2_cont)
  rw [sig_zero] at this; rw [← this]
  exact integral_congr fun θ _ => by simp only [mm, Function.comp]; ring

/-- The integrand of section 3. -/
noncomputable def jj (θ : ℝ) : ℝ := 2 * g (sig θ) * (π / (π - θ) ^ 2)

theorem jj_cont {Θ : ℝ} (h1 : Θ < π / 2) : ContinuousOn jj (Icc 0 Θ) := by
  have := g_cont.comp_continuousOn (contOn h1).1
  refine (continuousOn_const.mul this).mul (ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy => ?_)
  have : 0 < π - y := by linarith [hy.2, pi_pos]
  positivity

theorem total {Θ : ℝ} (h0 : 0 ≤ Θ) (h1 : Θ < π / 2) : ∫ θ in (0 : ℝ)..Θ, pp θ * mm θ ≤ 1 + ∫ θ in (0 : ℝ)..Θ, jj θ := by
  have c := contOn h1
  have i1 : IntervalIntegrable (fun θ => pp θ * mm θ) volume 0 Θ := (by rw [uIcc_of_le h0]; exact c.2.2.mul (mm_cont h1) : ContinuousOn _ (uIcc 0 Θ)).intervalIntegrable
  have i2 : IntervalIntegrable jj volume 0 Θ := (by rw [uIcc_of_le h0]; exact jj_cont h1 : ContinuousOn _ (uIcc 0 Θ)).intervalIntegrable
  have e : ∫ θ in (0 : ℝ)..Θ, (pp θ * mm θ - jj θ) = (pp Θ * g1 (sig Θ) - 2 * π / (π - Θ) * g (sig Θ)) - (pp 0 * g1 (sig 0) - 2 * π / (π - 0) * g (sig 0)) := by
    refine integral_eq_sub_of_hasDerivAt (f := fun θ => pp θ * g1 (sig θ) - 2 * π / (π - θ) * g (sig θ)) (fun θ hθ => ?_) (i1.sub i2)
    rw [uIcc_of_le h0] at hθ
    have t0 := hθ.1; have t1 := lt_of_le_of_lt hθ.2 h1
    have q : π - θ ≠ 0 := by linarith [pi_pos]
    have cc := (cos_pos' t0 t1).ne'
    have s := sig_deriv t0 t1
    have a := (pp_deriv t0 t1).mul ((g1_deriv (sig θ)).comp θ s)
    have b := ((hasDerivAt_const θ (2 * π)).div ((hasDerivAt_id θ).const_sub π) q).mul ((g_deriv (sig θ)).comp θ s)
    have h : HasDerivAt (fun θ => pp θ * g1 (sig θ) - 2 * π / (π - θ) * g (sig θ)) _ θ := a.sub b
    refine h.congr_deriv ?_
    simp only [mm, jj, sig', Function.comp, id, Pi.div_apply]; field_simp; ring
  rw [integral_sub i1 i2, sig_zero, g_zero] at e
  have p0 : pp 0 = 0 := by unfold pp; simp
  have z1 : pp Θ * g1 (sig Θ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg pi_pos.le (tan_nonneg' h0 h1)) (g1_neg _)
  have z2 : 0 ≤ 2 * π / (π - Θ) * g (sig Θ) := mul_nonneg (div_nonneg (by positivity) (by linarith [pi_pos])) (g_pos _).le
  have z3 : 2 * π / (π - 0) * (1 / 2 : ℝ) = 1 := by rw [sub_zero]; field_simp
  rw [p0, z3] at e; linarith

end RotatingSectors
