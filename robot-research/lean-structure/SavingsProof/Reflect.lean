import SavingsProof.Bounds

/-!
# The bounds of `JJ` by polynomials: near side `near_poly`, far side `far_poly`
-/

open MeasureTheory Set Real

namespace SavingsProof

open TwoAverages SharedWinner WeightedWinners BlockedCandidates

/-- `√2 cos θ` at `θ = π/4 ∓ 2 arctan T`. -/
lemma root_cos (T : ℝ) : √2 * cos (π / 4 - 2 * arctan T) = (1 - T ^ 2) / (1 + T ^ 2) + 2 * T / (1 + T ^ 2) ∧
    √2 * cos (π / 4 + 2 * arctan T) = (1 - T ^ 2) / (1 + T ^ 2) - 2 * T / (1 + T ^ 2) := by
  have r := root2
  constructor
  · rw [cos_sub, cos2, sin2, cos_pi_div_four, sin_pi_div_four]
    linear_combination ((1 - T ^ 2) / (1 + T ^ 2) + 2 * T / (1 + T ^ 2)) / 2 * r
  · rw [cos_add, cos2, sin2, cos_pi_div_four, sin_pi_div_four]
    linear_combination ((1 - T ^ 2) / (1 + T ^ 2) - 2 * T / (1 + T ^ 2)) / 2 * r

lemma cross_val {θ v : ℝ} (h : √2 * cos θ = v) : wave 1 (u0 θ + θ) = (v - 1) / (2 - v) := by
  rw [wave_cross, h, mul_sub, h, ← sq, root2]

/-- The height at the end `π/4` of the arc. -/
lemma wave_end {T : ℝ} (T0 : 0 ≤ T) : wave 1 (π / 4 + (π / 4 - 2 * arctan T)) = 2 * T / √(1 + 6 * T ^ 2 + T ^ 4) ∧
    wave 1 (π / 4 + (π / 4 + 2 * arctan T)) = -(2 * T / √(1 + 6 * T ^ 2 + T ^ 4)) := by
  have e : 0 < 1 + T ^ 2 := by positivity
  have q : 1 + (2 * T / (1 + T ^ 2)) ^ 2 = (1 + 6 * T ^ 2 + T ^ 4) / (1 + T ^ 2) ^ 2 := by field_simp; ring
  have w : 2 * T / (1 + T ^ 2) / √(1 + (2 * T / (1 + T ^ 2)) ^ 2) = 2 * T / √(1 + 6 * T ^ 2 + T ^ 4) := by
    rw [q, sqrt_div (by positivity), sqrt_sq e.le]
    have := sqrt_pos.2 (show 0 < 1 + 6 * T ^ 2 + T ^ 4 by positivity)
    field_simp
  constructor
  · unfold wave
    rw [show π / 4 + (π / 4 - 2 * arctan T) = π / 2 - 2 * arctan T by ring, cos_pi_div_two_sub, sin2, one_mul, w]
  · unfold wave
    rw [show π / 4 + (π / 4 + 2 * arctan T) = 2 * arctan T + π / 2 by ring, cos_add_pi_div_two, sin2, one_mul, neg_sq, neg_div, w]

lemma ph_quarter {σ : ℝ} : Ph σ (π / 4) = 0 := by
  have : u0 (π / 4) = π / 4 := by
    unfold u0
    have r := root2_gt
    rw [sin_pi_div_four, cos_pi_div_four, show √2 - √2 / 2 = √2 / 2 by ring, div_self (by positivity), arctan_one]
  unfold Ph; rw [this]; ring

/-- The two bounds of the root. -/
lemma root_bounds {T : ℝ} (hT : T ∈ Icc 0 TT) : pe rN T / 10 ^ 6 ≤ 1 / √(1 + 6 * T ^ 2 + T ^ 4) ∧ 1 / √(1 + 6 * T ^ 2 + T ^ 4) ≤ pe rF T / 10 ^ 6 := by
  have a := good ok_rN hT
  have b := good ok_rF hT
  simp only [pe_add, pe_mul, pe_sm] at a b
  have x : pe eX T = 1 + 6 * T ^ 2 + T ^ 4 := by simp only [eX, pe_cons, pe_nil]; push_cast; ring
  rw [x] at a b
  have p : 0 < 1 + 6 * T ^ 2 + T ^ 4 := by have := hT.1; positivity
  have q := sqrt_pos.2 p
  have q2 := sq_sqrt p.le
  have F0 : 0 ≤ pe rF T := by
    have : 0 ≤ T := hT.1
    have u : T ^ 2 ≤ 18 / 100 := by
      have : T ≤ 0.4144 := hT.2.trans (by have := TT_lt.2; norm_num at this; linarith)
      nlinarith
    have u0 := sq_nonneg T
    have e : pe rF T = 1000288 - 2994743 * T ^ 2 + T ^ 4 * (12605061 - 51518414 * T ^ 2) + T ^ 8 * (152215638 - 215346937 * T ^ 2) := by
      simp only [rF, pe_cons, pe_nil]; push_cast; ring
    rw [e]
    have k1 : 0 ≤ 12605061 - 51518414 * T ^ 2 := by linarith
    have k2 : 0 ≤ 152215638 - 215346937 * T ^ 2 := by linarith
    have : 0 ≤ T ^ 4 * (12605061 - 51518414 * T ^ 2) := by positivity
    have : 0 ≤ T ^ 8 * (152215638 - 215346937 * T ^ 2) := by positivity
    linarith
  simp only [pe_cons, pe_nil] at a b
  push_cast at a b
  set R := √(1 + 6 * T ^ 2 + T ^ 4)
  rw [← q2] at a b
  constructor
  · rw [div_le_div_iff₀ (by norm_num) q, one_mul]
    refine le_of_sq_le_sq ?_ (by norm_num)
    nlinarith
  · rw [div_le_div_iff₀ q (by norm_num), one_mul]
    refine le_of_sq_le_sq ?_ (by positivity)
    nlinarith

/-- The last step: a bound of the bracket, and a nonnegative derivative of the polynomial. -/
lemma push {T X Y P : ℝ} (hT : 0 ≤ T) (P0 : 0 ≤ P) (h1 : X ≤ Y) (h2 : 6366198 * 1000 * (4 * T / (1 + T ^ 2)) * Y ≤ P) :
    1000 * (2 * 10 ^ 7 / π) * (4 * T / (1 + T ^ 2) * X) ≤ P := by
  have hπ := pi_pos
  have k : 0 ≤ 4 * T / (1 + T ^ 2) := by positivity
  rcases le_or_gt Y 0 with y | y
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (mul_nonpos_of_nonneg_of_nonpos k (h1.trans y))) P0
  · calc _ ≤ 1000 * (2 * 10 ^ 7 / π) * (4 * T / (1 + T ^ 2) * Y) := by gcongr
      _ ≤ 1000 * 6366198 * (4 * T / (1 + T ^ 2) * Y) := by gcongr; exact ten_pi.2
      _ ≤ P := by linarith

/-- **`JJ` on the near side**, in thousandths. -/
theorem near_poly {T : ℝ} (hT : T ∈ Icc 0 TT) : 1000 * JJ (π / 4 - 2 * arctan T) ≤ pe pN T := by
  have hπ := pi_pos
  have key : 1000 * (2 * 10 ^ 7 / π) * Ph 1 (π / 4 - 2 * arctan T) ≤ pe pN T := by
    refine mono_bound (M := TT) (F := fun T => Ph 1 (π / 4 - 2 * arctan T))
      (F' := fun T => 4 * T / (1 + T ^ 2) * ((1 - T) / (1 - 2 * T + 3 * T ^ 2) - 1 / √(1 + 6 * T ^ 2 + T ^ 4))) (fun T hT => ?_) ?_ (fun T hT => ?_) hT
    · have m := at_le hT
      obtain ⟨c0, s0, sq, sc⟩ := cs_facts hT
      have T0 := hT.1
      have v := (root_cos T).1
      have one : 1 ≤ √2 * cos (π / 4 - 2 * arctan T) := by rw [v]; nlinarith
      have d := hasDerivAt_ph (σ := 1) (θ := π / 4 - 2 * arctan T) (by
        rw [cross_eq (by linarith) (by linarith), one_mul, abs_of_nonneg ((cross_sign _).1 one)])
      have d := d.comp T (((at_d T).const_mul 2).const_sub (π / 4))
      refine d.congr_deriv ?_
      rw [(wave_end T0).1, cross_val v]
      have e : 0 < 1 + T ^ 2 := by positivity
      have e2 : 0 < 1 - 2 * T + 3 * T ^ 2 := by nlinarith [sq_nonneg (1 - T)]
      have q := sqrt_pos.2 (show 0 < 1 + 6 * T ^ 2 + T ^ 4 by positivity)
      have y : ((1 - T ^ 2) / (1 + T ^ 2) + 2 * T / (1 + T ^ 2) - 1) / (2 - ((1 - T ^ 2) / (1 + T ^ 2) + 2 * T / (1 + T ^ 2))) =
          2 * T * (1 - T) / (1 - 2 * T + 3 * T ^ 2) := by
        rw [show (1 - T ^ 2) / (1 + T ^ 2) + 2 * T / (1 + T ^ 2) - 1 = 2 * T * (1 - T) / (1 + T ^ 2) by field_simp; ring,
          show 2 - ((1 - T ^ 2) / (1 + T ^ 2) + 2 * T / (1 + T ^ 2)) = (1 - 2 * T + 3 * T ^ 2) / (1 + T ^ 2) by field_simp; ring, div_div_div_cancel_right₀ e.ne']
      rw [y]; ring
    · simp only [arctan_zero, mul_zero, sub_zero, ph_quarter, pN, pe_cons]; simp
    · have T0 := hT.1
      have e : 0 < 1 + T ^ 2 := by positivity
      have e2 : 0 < 1 - 2 * T + 3 * T ^ 2 := by nlinarith [sq_nonneg (1 - T)]
      refine push T0 (good ok_dN hT) (sub_le_sub_left (root_bounds hT).1 _) ?_
      have P := good ok_N hT
      simp only [pe_add, pe_mul, pe_sm] at P
      have w1 : pe e1 T = 1 + T ^ 2 := by simp only [e1, pe_cons, pe_nil]; push_cast; ring
      have w2 : pe dN T = 1 - 2 * T + 3 * T ^ 2 := by simp only [dN, pe_cons, pe_nil]; push_cast; ring
      rw [w1, w2] at P
      simp only [pe_cons, pe_nil] at P
      push_cast at P
      rw [div_sub_div _ _ e2.ne' (by norm_num), mul_assoc, div_mul_div_comm, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      linarith
  have m := at_le hT
  have a := jj_near (θ := π / 4 - 2 * arctan T) (by linarith) (by linarith)
  linarith

/-- **`JJ` on the far side**, in thousandths. -/
theorem far_poly {T : ℝ} (hT : T ∈ Icc 0 TT) : 1000 * JJ (π / 4 + 2 * arctan T) ≤ pe pF T := by
  have hπ := pi_pos
  have key : 1000 * (2 * 10 ^ 7 / π) * Ph (-1) (π / 4 + 2 * arctan T) ≤ pe pF T := by
    refine mono_bound (M := TT) (F := fun T => Ph (-1) (π / 4 + 2 * arctan T))
      (F' := fun T => 4 * T / (1 + T ^ 2) * (1 / √(1 + 6 * T ^ 2 + T ^ 4) - (1 + T) / (1 + 2 * T + 3 * T ^ 2))) (fun T hT => ?_) ?_ (fun T hT => ?_) hT
    · have m := at_le hT
      obtain ⟨c0, s0, sq, sc⟩ := cs_facts hT
      have T0 := hT.1
      have v := (root_cos T).2
      have one : √2 * cos (π / 4 + 2 * arctan T) ≤ 1 := by rw [v]; nlinarith
      have d := hasDerivAt_ph (σ := -1) (θ := π / 4 + 2 * arctan T) (by
        rw [cross_eq (by linarith) (by linarith), neg_one_mul, abs_of_nonpos ((cross_sign _).2 one)])
      have d := d.comp T (((at_d T).const_mul 2).const_add (π / 4))
      refine d.congr_deriv ?_
      rw [(wave_end T0).2, cross_val v]
      have e : 0 < 1 + T ^ 2 := by positivity
      have e2 : 0 < 1 + 2 * T + 3 * T ^ 2 := by positivity
      have q := sqrt_pos.2 (show 0 < 1 + 6 * T ^ 2 + T ^ 4 by positivity)
      have y : ((1 - T ^ 2) / (1 + T ^ 2) - 2 * T / (1 + T ^ 2) - 1) / (2 - ((1 - T ^ 2) / (1 + T ^ 2) - 2 * T / (1 + T ^ 2))) =
          -(2 * T * (1 + T)) / (1 + 2 * T + 3 * T ^ 2) := by
        rw [show (1 - T ^ 2) / (1 + T ^ 2) - 2 * T / (1 + T ^ 2) - 1 = -(2 * T * (1 + T)) / (1 + T ^ 2) by field_simp; ring,
          show 2 - ((1 - T ^ 2) / (1 + T ^ 2) - 2 * T / (1 + T ^ 2)) = (1 + 2 * T + 3 * T ^ 2) / (1 + T ^ 2) by field_simp; ring, div_div_div_cancel_right₀ e.ne']
      rw [y]; ring
    · simp only [arctan_zero, mul_zero, add_zero, ph_quarter, pF, pe_cons]; simp
    · have T0 := hT.1
      have e : 0 < 1 + T ^ 2 := by positivity
      have e2 : 0 < 1 + 2 * T + 3 * T ^ 2 := by positivity
      refine push T0 (good ok_dF hT) (sub_le_sub_right (root_bounds hT).2 _) ?_
      have P := good ok_F hT
      simp only [pe_add, pe_mul, pe_sm] at P
      have w1 : pe e1 T = 1 + T ^ 2 := by simp only [e1, pe_cons, pe_nil]; push_cast; ring
      have w2 : pe dF T = 1 + 2 * T + 3 * T ^ 2 := by simp only [dF, pe_cons, pe_nil]; push_cast; ring
      rw [w1, w2] at P
      simp only [pe_cons, pe_nil] at P
      push_cast at P
      rw [div_sub_div _ _ (by norm_num) e2.ne', mul_assoc, div_mul_div_comm, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      linarith
  have m := at_le hT
  have a := jj_far (θ := π / 4 + 2 * arctan T) (by linarith) (by linarith)
  linarith

end SavingsProof
