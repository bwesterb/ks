import OneFullTriple.Turns

/-! The numbers of the text: strict upper bounds of `c_b` for `b = 5, 6, 7, 8`. -/

open Real

namespace OneFullTriple

/-- The upper bound of the cosine that the text uses. -/
theorem cos_le_poly {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := by
  rcases h0.eq_or_lt with rfl | h0
  · simp
  have h := sin_gt_sub_cube (x := t / 2) (by linarith)
  have e : cos t = 1 - 2 * sin (t / 2) ^ 2 := by
    have := cos_sq' (t / 2)
    have h2 := cos_two_mul (t / 2)
    rw [show 2 * (t / 2) = t by ring] at h2
    linarith
  have l0 : 0 ≤ t / 2 - (t / 2) ^ 3 / 6 := by nlinarith [pow_le_one₀ (n := 2) h0.le h1]
  have := pow_le_pow_left₀ l0 h.le 2
  rw [e]
  nlinarith [pow_pos h0 6]

theorem bound_lt_of {b : ℕ} (hb : 2 ≤ b) {t B : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (ht : t * (b + 1) ≤ 3.14) (B1 : 0 < B)
    (h : (1 - t ^ 2 / 2 + t ^ 4 / 24) ^ (b + 1) * (1 - B) < B) (B2 : B < 1) : bound b < B := by
  have b0 : (0 : ℝ) < b + 1 := by positivity
  have p0 := p_pos hb
  have t2 : t ≤ π / (b + 1) := by rw [le_div_iff₀ b0]; linarith [pi_gt_d2]
  have : p b ≤ (1 - t ^ 2 / 2 + t ^ 4 / 24) ^ (b + 1) := by
    refine pow_le_pow_left₀ (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], angle_small hb⟩).le ?_ _
    refine (cos_le_cos_of_nonneg_of_le_pi t0 ?_ t2).trans (cos_le_poly t0 t1)
    linarith [angle_small hb, pi_pos]
  rw [bound, div_lt_iff₀ (by linarith)]
  nlinarith

theorem bound_five : bound 5 < 0.297 := bound_lt_of (t := 3.14 / 6) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem bound_six : bound 6 < 0.326 := bound_lt_of (t := 3.14 / 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem bound_seven : bound 7 < 0.347 := bound_lt_of (t := 3.14 / 8) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem bound_eight : bound 8 < 0.364 := bound_lt_of (t := 3.14 / 9) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Section 2: four turns with sum `2.39` have product of cosines below one half. -/
theorem four_turns : cos (2.39 / 4) ^ 4 < 1 / 2 := by
  have h := cos_le_poly (t := 2.39 / 4) (by norm_num) (by norm_num)
  refine (pow_le_pow_left₀ (cos_pos_of_mem_Ioo ⟨by linarith [pi_gt_d2], by linarith [pi_gt_d2]⟩).le h 4).trans_lt ?_
  norm_num

/-- Section 2: a turn with cosine at least `1/1.01` is below `.15`. -/
theorem small_turn {θ : ℝ} (h1 : θ ≤ π / 2) (h : 1 / 1.01 ≤ cos θ) : θ < 0.15 := by
  by_contra hh
  have h2 := cos_le_cos_of_nonneg_of_le_pi (x := 0.15) (by norm_num) (by linarith [pi_pos]) (not_lt.1 hh)
  have h3 := cos_le_poly (t := 0.15) (by norm_num) (by norm_num)
  norm_num at h h2 h3
  linarith

end OneFullTriple
