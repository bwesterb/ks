import RotatingSectors.Curve

/-! # Sectors at one height (math-model 107zk, section 1) -/

open Real MeasureTheory Set Metric

namespace RotatingSectors

/-- The fraction of a turn at the coordinate `v`, for the tangent at `θ`. -/
noncomputable def frac (v θ : ℝ) : ℝ := if sig θ < v then 1 else max 0 ((v + sig θ) / pp θ)

theorem frac_nonneg (v θ : ℝ) : 0 ≤ frac v θ := by unfold frac; split_ifs; exacts [zero_le_one, le_max_left _ _]

theorem frac_le_one {v θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < π / 2) : frac v θ ≤ 1 := by
  unfold frac; split_ifs with h
  · exact le_rfl
  · refine max_le zero_le_one (div_le_one_of_le₀ ?_ (mul_nonneg pi_pos.le (tan_nonneg' h0 h1)))
    have := two_sig_le h0 h1; linarith

/-- `p` times the fraction is at least the function of `Curve`. -/
theorem kk_le {v θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < π / 2) : kk v (sig θ) ≤ pp θ * frac v θ := by
  have a := two_sig_le h0 h1; have s0 := sig_nonneg h0 h1
  have p0 : 0 ≤ pp θ := mul_nonneg pi_pos.le (tan_nonneg' h0 h1)
  unfold kk frac; split_ifs with h
  · rw [mul_one]; exact max_le p0 ((min_le_left _ _).trans a)
  · rcases p0.eq_or_lt with e | l
    · rw [← e, zero_mul]; exact max_le le_rfl ((min_le_left _ _).trans (by linarith))
    · refine max_le (mul_nonneg p0 (le_max_left _ _)) ((min_le_right _ _).trans ?_)
      calc sig θ + v = pp θ * ((v + sig θ) / pp θ) := by field_simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) p0

/-- **The tangent inequality for a forbidden pair**: `d` is the distance of the azimuths in turns. -/
theorem far {v w d θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < π / 2) (d0 : 0 ≤ d) (d1 : d ≤ 1 / 2) (c : cos (2 * π * d) = -exp (v + w)) (fv : 0 < frac v θ) (fw : 0 < frac w θ) : frac v θ + frac w θ ≤ 2 * d := by
  have s0 := sig_nonneg h0 h1
  have vw : v + w ≤ 0 := by
    have := neg_one_le_cos (2 * π * d); rw [c] at this
    exact exp_le_one_iff.1 (by linarith)
  have mid : ∀ a b, a + b ≤ 0 → 0 < frac a θ → 0 < frac b θ → ¬sig θ < a := fun a b ab _ fb l => by
    unfold frac at fb
    rw [ite_eq_right (by linarith), max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) (show 0 ≤ pp θ from mul_nonneg pi_pos.le (tan_nonneg' h0 h1)))] at fb
    exact lt_irrefl _ fb
  have m1 := mid v w vw fv fw; have m2 := mid w v (by linarith) fw fv
  have val : ∀ a, ¬sig θ < a → 0 < frac a θ → frac a θ = (a + sig θ) / pp θ := fun a h f => by
    unfold frac at f ⊢; rw [ite_eq_right h] at f ⊢
    exact max_eq_right ((lt_max_iff.1 f).resolve_left (lt_irrefl _)).le
  have ev := val v m1 fv; have ew := val w m2 fw
  rw [ev, ew]; rw [ev] at fv
  have p0 : 0 ≤ pp θ := mul_nonneg pi_pos.le (tan_nonneg' h0 h1)
  have pp0 : 0 < pp θ := p0.lt_of_ne fun e => by rw [← e, div_zero] at fv; exact lt_irrefl _ fv
  have pi0 := pi_pos
  set ψ := π - 2 * π * d with hψ
  have cψ : cos ψ = exp (v + w) := by rw [hψ, cos_pi_sub, c, neg_neg]
  have ψ0 : 0 ≤ ψ := by rw [hψ]; nlinarith
  have ψ1 : ψ < π / 2 := by
    by_contra k
    have := cos_nonpos_of_pi_div_two_le_of_le (not_lt.1 k) (show ψ ≤ π + π / 2 by rw [hψ]; nlinarith)
    rw [cψ] at this; exact absurd this (not_le.2 (exp_pos _))
  have t := tangent ψ0 ψ1 h0 h1
  rw [cψ, log_exp] at t
  rw [← add_div, div_le_iff₀ pp0]
  have e : 2 * d * pp θ = (π - ψ) * tan θ := by unfold pp; rw [hψ]; ring
  rw [e]; unfold sig; nlinarith

/-! ### The average over the azimuth -/

/-- The distance in turns and the cosine. -/
theorem cos_dist (a b : ℝ) : ‖((a / (2 * π) : ℝ) : UnitAddCircle) - ((b / (2 * π) : ℝ) : UnitAddCircle)‖ ≤ 1 / 2 ∧
    cos (2 * π * ‖((a / (2 * π) : ℝ) : UnitAddCircle) - ((b / (2 * π) : ℝ) : UnitAddCircle)‖) = cos (a - b) := by
  rw [← AddCircle.coe_sub, UnitAddCircle.norm_eq]
  refine ⟨abs_sub_round _, ?_⟩
  rw [show 2 * π * |a / (2 * π) - b / (2 * π) - round (a / (2 * π) - b / (2 * π))| = |2 * π * (a / (2 * π) - b / (2 * π) - round (a / (2 * π) - b / (2 * π)))| by rw [abs_mul, abs_of_pos two_pi_pos], cos_abs]
  have : 2 * π * (a / (2 * π) - b / (2 * π) - round (a / (2 * π) - b / (2 * π))) = a - b - (round (a / (2 * π) - b / (2 * π)) : ℤ) * (2 * π) := by field_simp
  rw [this, cos_sub_int_mul_two_pi]

/-- **The average**: open sectors with centres `c i` and lengths `F i ≤ 1`; if every set of indices that have a common point has weight at most `α`, then `∑ w F ≤ α`. -/
theorem average {ι : Type} [Fintype ι] (c : ι → UnitAddCircle) (F w : ι → ℝ) (α : ℝ) (F0 : ∀ i, 0 ≤ F i) (F1 : ∀ i, F i ≤ 1)
    (h : ∀ φ : UnitAddCircle, ∀ S : Finset ι, (∀ i ∈ S, φ ∈ ball (c i) (F i / 2)) → ∑ i ∈ S, w i ≤ α) : ∑ i, w i * F i ≤ α := by
  classical
  have vol : ∀ i, volume.real (ball (c i) (F i / 2)) = F i := fun i => by
    rw [measureReal_def, ← measure_congr AddCircle.closedBall_ae_eq_ball, AddCircle.volume_closedBall, show 2 * (F i / 2) = F i by ring, min_eq_right (F1 i), ENNReal.toReal_ofReal (F0 i)]
  have ii : ∀ i, Integrable (fun φ => w i * (ball (c i) (F i / 2)).indicator (fun _ => (1 : ℝ)) φ) (volume : Measure UnitAddCircle) := fun i =>
    ((integrable_const (1 : ℝ)).indicator measurableSet_ball).const_mul _
  have e : ∫ φ : UnitAddCircle, ∑ i, w i * (ball (c i) (F i / 2)).indicator (fun _ => (1 : ℝ)) φ = ∑ i, w i * F i := by
    rw [integral_finsetSum _ fun i _ => ii i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, mul_one, vol]
  have le : ∫ φ : UnitAddCircle, ∑ i, w i * (ball (c i) (F i / 2)).indicator (fun _ => (1 : ℝ)) φ ≤ ∫ _ : UnitAddCircle, α := by
    refine integral_mono (integrable_finsetSum _ fun i _ => ii i) (integrable_const _) fun φ => ?_
    have := h φ (Finset.univ.filter fun i => φ ∈ ball (c i) (F i / 2)) fun i hi => (Finset.mem_filter.1 hi).2
    rw [Finset.sum_filter] at this
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) this
    by_cases k : φ ∈ ball (c i) (F i / 2)
    · rw [indicator_of_mem k, ite_eq_left k, mul_one]
    · rw [indicator_of_notMem k, ite_eq_right k, mul_zero]
  rw [e, integral_const] at le
  have one : volume.real (univ : Set UnitAddCircle) = 1 := by rw [measureReal_def, AddCircle.measure_univ]; simp
  rwa [one, one_smul] at le

end RotatingSectors
