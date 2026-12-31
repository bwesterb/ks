import HalfTurn.Five
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Rings of five: the sharp bounds for the turning (math-model 060c, section 2) -/

open Real Set

namespace HalfTurn

/-- The turning of a ring of five whose turns all go to the other slot. -/
noncomputable def turnSum (x : Fin 5 → ℝ) : ℝ := ∑ i, arcsin √(x i)

/-! ### The upper bound

The text spreads two of the numbers and compares.  Here: the relation says that the sum of `log (sin θ / cos² θ)` over the
five angles is zero, and on `[30°, 90°)` this function lies above its tangent at the angle of the regular ring. -/

/-- The angle of the regular ring, 38.17... degrees. -/
noncomputable def θ₀ : ℝ := arcsin φ

/-- The slope of the tangent. -/
noncomputable def κ : ℝ := √(5 + 5 * φ)

/-- The function minus its tangent. -/
noncomputable def gap (θ : ℝ) : ℝ := log (sin θ) - 2 * log (cos θ) - κ * (θ - θ₀)

theorem trig₀ : sin θ₀ = φ ∧ cos θ₀ = √φ ∧ 0 < √φ ∧ π / 6 < θ₀ ∧ θ₀ < π / 2 ∧ κ * (√φ * φ) = φ ^ 2 + 1 ∧ 0 < κ := by
  obtain ⟨p1, p2⟩ := φ_bounds
  have s : sin θ₀ = φ := sin_arcsin (by linarith) (by linarith)
  have q : 0 < √φ := sqrt_pos.2 (by linarith)
  have c : cos θ₀ = √φ := by unfold θ₀; rw [cos_arcsin, φ_sq]; congr 1; ring
  refine ⟨s, c, q, ?_, ?_, ?_, sqrt_pos.2 (by linarith)⟩
  · rw [← arcsin_sin (by linarith [pi_pos] : -(π / 2) ≤ π / 6) (by linarith [pi_pos]), sin_pi_div_six]
    exact strictMonoOn_arcsin ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩ (by linarith)
  · unfold θ₀; rw [arcsin_lt_pi_div_two]; linarith
  · rw [← sq_eq_sq₀ (by unfold κ; positivity) (by positivity), mul_pow, mul_pow]
    unfold κ
    rw [sq_sqrt (by linarith), sq_sqrt (by linarith)]
    have a : φ ^ 3 = 2 * φ - 1 := by linear_combination (φ - 1) * φ_sq
    linear_combination (5 + 5 * φ) * a - (φ ^ 2 + 1 + 1 - φ + 2 - 10) * φ_sq

theorem gap₀ : gap θ₀ = 0 := by
  obtain ⟨s, c, q, -⟩ := trig₀
  obtain ⟨p1, -⟩ := φ_bounds
  unfold gap
  rw [s, c, log_sqrt (by linarith), sub_self]; ring

theorem gap₆ : 0 ≤ gap (π / 6) := by
  obtain ⟨s, c, q, h6, h2, -, k0⟩ := trig₀
  obtain ⟨p1, p2⟩ := φ_bounds
  have k1 : 2.8443 ≤ κ := le_sqrt_of_sq_le (by norm_num; linarith)
  have hp := pi_gt_three
  -- the distance of the two angles
  have d1 : 0.1426 ≤ θ₀ - π / 6 := by
    by_contra hn
    push Not at hn
    have h3 : sin (θ₀ - π / 6) < sin 0.1426 := sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) hn
    have h4 := sin_bound (x := 0.1426) (by norm_num [abs_of_pos])
    have h5 := (abs_le.1 h4).2
    rw [abs_of_pos (by norm_num)] at h5
    rw [sin_sub, s, c, cos_pi_div_six, sin_pi_div_six] at h3
    have r3 : (1.73205 : ℝ) < √3 := lt_sqrt_of_sq_lt (by norm_num)
    have rf : √φ < (0.786152 : ℝ) := (sqrt_lt' (by norm_num)).2 (by norm_num; linarith)
    have : (0.618033 : ℝ) * 1.73205 ≤ φ * √3 := by gcongr
    norm_num at h5 this
    linarith
  have e : log (3 / 2) ≤ 0.4055 := by
    rw [log_le_iff_le_exp (by norm_num)]
    refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 7)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have l : log (sin (π / 6)) - 2 * log (cos (π / 6)) = -log (3 / 2) := by
    have l1 : log (√3 / 2) = log 3 / 2 - log 2 := by
      rw [log_div (by positivity) (by norm_num), log_sqrt (by norm_num)]
    have l2 : log (1 / 2) = -log 2 := by rw [one_div, log_inv]
    have l3 : log (3 / 2) = log 3 - log 2 := log_div (by norm_num) (by norm_num)
    rw [sin_pi_div_six, cos_pi_div_six, l1, l2, l3]; ring
  unfold gap
  rw [l]
  have : (2.8443 : ℝ) * 0.1426 ≤ κ * (θ₀ - π / 6) := by gcongr
  norm_num at this
  linarith

theorem gap_deriv {θ : ℝ} (h0 : 0 < θ) (h1 : θ < π / 2) :
    HasDerivAt gap ((√φ * sin θ - φ * cos θ) * (2 * √φ * sin θ - cos θ) / (φ * (sin θ * cos θ))) θ := by
  obtain ⟨-, -, q, -, -, hk, -⟩ := trig₀
  have s : 0 < sin θ := sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have c : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have d := (((hasDerivAt_sin θ).log s.ne').sub (((hasDerivAt_cos θ).log c.ne').const_mul 2)).sub
    (((hasDerivAt_id θ).sub_const θ₀).const_mul κ)
  have q2 : √φ ^ 2 = φ := sq_sqrt (by linarith [φ_bounds.1])
  have f0 : φ ≠ 0 := by linarith [φ_bounds.1]
  have hk' : κ * √φ = φ + 1 + φ := by
    have : (κ * √φ) * φ = (φ + 1 + φ) * φ := by linear_combination hk - φ_sq
    exact mul_right_cancel₀ f0 this
  convert d using 1
  · rfl
  field_simp
  linear_combination (2 * sin θ ^ 2 - κ * (sin θ * cos θ)) * q2 + √φ * (sin θ * cos θ) * hk'

/-- **The function lies above its tangent** from 30 to 90 degrees. -/
theorem gap_nonneg {θ : ℝ} (h6 : π / 6 ≤ θ) (h2 : θ < π / 2) : 0 ≤ gap θ := by
  obtain ⟨s, c, q, i1, i2, -, -⟩ := trig₀
  obtain ⟨p1, p2⟩ := φ_bounds
  have hp := pi_pos
  have q2 : √φ ^ 2 = φ := sq_sqrt (by linarith)
  -- the signs of the two factors
  have fac : ∀ α β : ℝ, sin α * cos β - cos α * sin β = sin (α - β) := fun α β => (sin_sub α β).symm
  have f1 : ∀ θ, √φ * sin θ - φ * cos θ = sin (θ - θ₀) := fun θ => by rw [sin_sub, s, c]; ring
  have pos : ∀ θ, 0 < θ → θ < π / 2 → 0 < φ * (sin θ * cos θ) := fun θ h0 h1 =>
    mul_pos (by linarith) (mul_pos (sin_pos_of_pos_of_lt_pi h0 (by linarith)) (cos_pos_of_mem_Ioo ⟨by linarith, h1⟩))
  have cont : ∀ a b, π / 6 ≤ a → b < π / 2 → ContinuousOn gap (Icc a b) := fun a b ha hb t ht =>
    (gap_deriv (by linarith [ht.1]) (by linarith [ht.2])).continuousAt.continuousWithinAt
  have mono2 : ∀ a b, 0 ≤ a → a ≤ b → b < π / 2 → 2 * √φ * sin a - cos a ≤ 2 * √φ * sin b - cos b := by
    intro a b ha hab hb
    have := sin_le_sin_of_le_of_le_pi_div_two (by linarith) hb.le hab
    have := cos_le_cos_of_nonneg_of_le_pi ha (by linarith) hab
    nlinarith
  rcases le_total θ₀ θ with h | h
  · -- to the right of the regular angle
    have m : MonotoneOn gap (Icc θ₀ θ) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (cont _ _ i1.le h2) ?_ ?_
      · intro t ht; rw [interior_Icc] at ht
        exact (gap_deriv (by linarith [ht.1]) (by linarith [ht.2])).differentiableAt.differentiableWithinAt
      · intro t ht; rw [interior_Icc] at ht
        rw [(gap_deriv (by linarith [ht.1]) (by linarith [ht.2])).deriv, f1]
        refine div_nonneg (mul_nonneg (sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [ht.2])) ?_)
          (pos t (by linarith [ht.1]) (by linarith [ht.2])).le
        have := mono2 θ₀ t (by linarith) ht.1.le (by linarith [ht.2])
        rw [s, c] at this
        nlinarith
    rw [← gap₀]; exact m ⟨le_rfl, h⟩ ⟨h, le_rfl⟩ h
  · rcases le_total 0 (2 * √φ * sin θ - cos θ) with g | g
    · -- between the two zeros of the derivative
      have m : AntitoneOn gap (Icc θ θ₀) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (cont _ _ h6 i2) ?_ ?_
        · intro t ht; rw [interior_Icc] at ht
          exact (gap_deriv (by linarith [ht.1]) (by linarith [ht.2])).differentiableAt.differentiableWithinAt
        · intro t ht; rw [interior_Icc] at ht
          rw [(gap_deriv (by linarith [ht.1]) (by linarith [ht.2])).deriv, f1]
          refine div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg ?_ ?_)
            (pos t (by linarith [ht.1]) (by linarith [ht.2])).le
          · exact sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [ht.2]) (by linarith [ht.1])
          · exact g.trans (mono2 θ t (by linarith) ht.1.le (by linarith [ht.2]))
      rw [← gap₀]; exact m ⟨le_rfl, h⟩ ⟨h, le_rfl⟩ h
    · -- close to 30 degrees
      have m : MonotoneOn gap (Icc (π / 6) θ) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (cont _ _ le_rfl h2) ?_ ?_
        · intro t ht; rw [interior_Icc] at ht
          exact (gap_deriv (by linarith [ht.1]) (by linarith [ht.2])).differentiableAt.differentiableWithinAt
        · intro t ht; rw [interior_Icc] at ht
          rw [(gap_deriv (by linarith [ht.1]) (by linarith [ht.2])).deriv, f1]
          refine div_nonneg (mul_nonneg_of_nonpos_of_nonpos ?_ ?_) (pos t (by linarith [ht.1]) (by linarith [ht.2])).le
          · exact sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [ht.2]) (by linarith [ht.1])
          · exact (mono2 t θ (by linarith [ht.1]) ht.2.le h2).trans g
      exact gap₆.trans (m ⟨le_rfl, h6⟩ ⟨h6, le_rfl⟩ h6)

/-- **The turning is at most `5 arcsin ((√5 - 1) / 2)`**, 190.86... degrees, if all five numbers are at least 1/4 (this
follows if all are at most 1/2). -/
theorem turnSum_le {x : Fin 5 → ℝ} (h : IsFive x) (h4 : ∀ i, 1 / 4 ≤ x i) (h1 : ∀ i, x i < 1) :
    turnSum x ≤ 5 * arcsin ((√5 - 1) / 2) := by
  have hp := pi_pos
  have g : ∀ i, 0 ≤ log (x i) / 2 - log (1 - x i) - κ * (arcsin √(x i) - θ₀) := by
    intro i
    have x0 : 0 < x i := by linarith [h4 i]
    have r1 : √(x i) < 1 := (sqrt_lt' one_pos).2 (by linarith [h1 i])
    have r2 : 1 / 2 ≤ √(x i) := le_sqrt_of_sq_le (by linarith [h4 i])
    have a1 : π / 6 ≤ arcsin √(x i) := by
      rw [← arcsin_sin (by linarith : -(π / 2) ≤ π / 6) (by linarith), sin_pi_div_six]
      exact monotone_arcsin r2
    have := gap_nonneg a1 (arcsin_lt_pi_div_two.2 r1)
    unfold gap at this
    rw [sin_arcsin (by linarith) r1.le, cos_arcsin, sq_sqrt x0.le, log_sqrt x0.le, log_sqrt (by linarith [h1 i])] at this
    linarith
  have l : ∀ i, log (x i) = log (1 - x (i + 2)) + log (1 - x (i + 3)) := fun i => by
    have := h1 (i + 2)
    have := h1 (i + 3)
    conv_lhs => rw [h i]
    exact log_mul (by linarith) (by linarith)
  have l0 : log (x 0) = log (1 - x 2) + log (1 - x 3) := l 0
  have l1 : log (x 1) = log (1 - x 3) + log (1 - x 4) := l 1
  have l2 : log (x 2) = log (1 - x 4) + log (1 - x 0) := l 2
  have l3 : log (x 3) = log (1 - x 0) + log (1 - x 1) := l 3
  have l4 : log (x 4) = log (1 - x 1) + log (1 - x 2) := l 4
  have e : κ * (turnSum x - 5 * θ₀) ≤ 0 := by
    unfold turnSum
    rw [Fin.sum_univ_five]
    linarith [g 0, g 1, g 2, g 3, g 4]
  have := trig₀.2.2.2.2.2.2
  have : turnSum x - 5 * θ₀ ≤ 0 := by
    by_contra hn
    push Not at hn
    linarith [mul_pos this hn]
  show turnSum x ≤ 5 * θ₀
  linarith

end HalfTurn
