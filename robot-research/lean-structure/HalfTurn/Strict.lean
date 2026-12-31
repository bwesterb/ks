import HalfTurn.Bound

/-! # Three turns in a row: after the second change of axis the bound grows strictly slower than the cost -/

open Real Quaternion Filter Topology

set_option linter.unnecessarySeqFocus false

namespace HalfTurn

variable {w x y z T : ℝ}

/-- The sine and cosine of half an angle below 90 degrees. -/
theorem half_bounds {a : ℝ} (h0 : a ≠ 0) (h1 : |a| < π / 2) :
    0 < |sin (a / 2)| ∧ |sin (a / 2)| < cos (a / 2) ∧ sin (|a| / 2) = |sin (a / 2)| ∧ cos (|a| / 2) = cos (a / 2) := by
  have hp := pi_pos
  have h2 : 0 < |a| := abs_pos.2 h0
  have e1 : cos (|a| / 2) = cos (a / 2) := by
    rcases abs_choice a with h | h <;> rw [h]; rw [neg_div, cos_neg]
  have s0 : 0 < sin (|a| / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have e2 : sin (|a| / 2) = |sin (a / 2)| := by
    rcases abs_choice a with h | h
    · rw [h] at s0 ⊢; exact (abs_of_pos s0).symm
    · rw [h, neg_div, sin_neg] at s0 ⊢; exact (abs_of_neg (by linarith)).symm
  refine ⟨e2 ▸ s0, ?_, e2, e1⟩
  rw [← e1, ← e2, ← cos_pi_div_two_sub]
  exact cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)

/-- `ρ` for finitely many strict bounds. -/
theorem exists_speed {K L m s : ℝ} (hK : K < L) (hL : 0 < L) (hm : |m| < s) :
    ∃ ρ' ρ, 0 ≤ ρ' ∧ ρ' < ρ ∧ ρ < 1 ∧ K < ρ * L ∧ -(ρ' * s) < m := by
  have hs : 0 < s := (abs_nonneg m).trans_lt hm
  obtain ⟨ρ', h1, h2⟩ := exists_between (max_lt ((div_lt_one hL).2 hK) ((div_lt_one hs).2 hm))
  obtain ⟨ρ, h3, h4⟩ := exists_between h2
  have h5 := (div_lt_iff₀ hs).1 ((le_max_right _ _).trans_lt h1)
  have h6 := (div_lt_iff₀ hL).1 (((le_max_left _ _).trans_lt h1).trans h3)
  have h7 : 0 ≤ |m| / s := by positivity
  exact ⟨ρ', ρ, h7.trans ((le_max_right _ _).trans h1.le), h3, h4, h6, by linarith [neg_abs_le m]⟩

/-- A third turn, forwards about the first axis, after a turn `a` about the same axis and a turn `b` about the second. -/
theorem slack_A {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : |a| + |b| < π / 2)
    (ew : w = cos (a / 2) * cos (b / 2)) (ex : x = sin (a / 2) * cos (b / 2)) (ey : y = cos (a / 2) * sin (b / 2))
    (ez : z = sin (a / 2) * sin (b / 2)) (hW : Within w x y z (|a| + |b|)) :
    ∃ ρ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ᶠ h in 𝓝[>] (0 : ℝ), At w x y z h (|a| + |b| + ρ * h) := by
  obtain ⟨a1, a2, a3, a4⟩ := half_bounds ha (by linarith [abs_nonneg b])
  obtain ⟨b1, b2, b3, b4⟩ := half_bounds hb (by linarith [abs_nonneg a])
  have h1 : w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = 1 := by
    rw [ew, ex, ey, ez]
    linear_combination cos_sq_add_sin_sq (a / 2) + (cos (a / 2) ^ 2 + sin (a / 2) ^ 2) * cos_sq_add_sin_sq (b / 2)
  have hR : cos ((|a| + |b|) / 2) + sin ((|a| + |b|) / 2) = w - |z| + (|x| + |y|) := by
    rw [add_div, cos_add, sin_add, a3, a4, b3, b4, ew, ex, ey, ez, abs_mul, abs_mul, abs_mul, abs_of_pos (a1.trans a2),
      abs_of_pos (b1.trans b2)]
  have prod : 0 < x * y * z := by
    have : x * y * z = cos (a / 2) * cos (b / 2) * (sin (a / 2) ^ 2 * sin (b / 2) ^ 2) := by rw [ex, ey, ez]; ring
    rw [this]
    have := a1.trans a2
    have := b1.trans b2
    have := pow_pos a1 2
    have := pow_pos b1 2
    rw [sq_abs] at *
    positivity
  have ay : |y| = cos (a / 2) * |sin (b / 2)| := by rw [ey, abs_mul, abs_of_pos (a1.trans a2)]
  have ax : |x| = |sin (a / 2)| * cos (b / 2) := by rw [ex, abs_mul, abs_of_pos (b1.trans b2)]
  have az : |z| = |sin (a / 2)| * |sin (b / 2)| := by rw [ez, abs_mul]
  have zy : |z| < |y| := by rw [ay, az]; exact mul_lt_mul_of_pos_right a2 b1
  have aw : |w| = cos (a / 2) * cos (b / 2) := by rw [ew, abs_mul, abs_of_pos (a1.trans a2), abs_of_pos (b1.trans b2)]
  have w0 : 0 < w := by rw [ew]; exact mul_pos (a1.trans a2) (b1.trans b2)
  have yw : |y| < w := by rw [ay, ew]; exact mul_lt_mul_of_pos_left b2 (a1.trans a2)
  have E2 := entry2 h1
  have n2 : 2 * (x * y + w * z) ≠ 0 := by
    have : 2 * (x * y + w * z) = 4 * (cos (a / 2) * cos (b / 2) * (sin (a / 2) * sin (b / 2))) := by
      rw [ex, ey, ez, ew]; ring
    rw [this]
    have := (a1.trans a2).ne'
    have := (b1.trans b2).ne'
    have := abs_pos.1 a1
    have := abs_pos.1 b1
    positivity
  have c2 : (w ^ 2 + y ^ 2 - x ^ 2 - z ^ 2) ^ 2 < 1 := by nlinarith only [E2, sq_nonneg (2 * (y * z - w * x)), pow_pos (abs_pos.2 n2) 2, sq_abs (2 * (x * y + w * z))]
  have hm : |2 * (y * z - w * x)| < √(1 - (w ^ 2 + y ^ 2 - x ^ 2 - z ^ 2) ^ 2) := by
    refine lt_sqrt_of_sq_lt ?_
    have := pow_pos (abs_pos.2 n2) 2
    rw [sq_abs] at this ⊢
    linarith
  have hx := abs_nonneg x
  have hz := abs_nonneg z
  obtain ⟨ρ', ρ, r0, r1, r2, r3, r4⟩ := exists_speed (K := |x| + w + (|z| - |y|)) (L := w - |z| + (|x| + |y|))
    (by linarith) (by linarith) hm
  refine ⟨ρ, r0.trans r1.le, r2, next hW ?_ ?_ ?_ ?_⟩
  · rintro e₁ e₂ e₃ s1 s2 s3 q1 q2 q3 -
    rw [hR]
    refine lt_of_le_of_lt ?_ r3
    have p : x * y * z = e₁ * e₂ * e₃ * (|x| * |y| * |z|) := by
      conv_lhs => rw [sign_eq s1 q1, sign_eq s2 q2, sign_eq s3 q3]
      ring
    have p0 : 0 ≤ |x| * |y| * |z| := by positivity
    have q1 := sign_eq s1 q1
    have q2 := sign_eq s2 q2
    have q3 := sign_eq s3 q3
    generalize |x| = X at *
    generalize |y| = Y at *
    generalize |z| = Z at *
    rcases s1 with rfl | rfl <;> rcases s2 with rfl | rfl <;> rcases s3 with rfl | rfl <;> linarith
  · right
    have h := pair_cases h1 w0.le (by positivity) hab.le hW.low hW.xy
    have e : |x * y| = |w * z| := by rw [abs_mul, abs_mul, ax, ay, aw, az]; ring
    rcases h with h | ⟨-, h⟩
    · exact absurd e h.ne
    · have := (abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 c2))
      filter_upwards [angle_slope this.1 this.2 r0 r4, self_mem_nhdsWithin] with t h2 h3
      have h3 : 0 < t := h3
      nlinarith only [h, h2, mul_lt_mul_of_pos_right r1 h3]
  · left
    rw [abs_mul, abs_mul, ay, az, aw, ax]
    have k1 := mul_lt_mul'' b2 b2 b1.le b1.le
    have k2 := mul_lt_mul_of_pos_left k1 (mul_pos (a1.trans a2) a1)
    nlinarith only [k2]
  · left
    rw [abs_mul, abs_mul, ay, az, aw, ax]
    have k1 := mul_lt_mul'' a2 a2 a1.le a1.le
    have k2 := mul_lt_mul_of_pos_left k1 (mul_pos (b1.trans b2) b1)
    nlinarith only [k2]

/-- A third turn, forwards about the first axis, after a turn `a` about the third axis and a turn `b` about the second. -/
theorem slack_B {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : |a| + |b| < π / 2)
    (ew : w = cos (a / 2) * cos (b / 2)) (ex : x = -(sin (a / 2) * sin (b / 2))) (ey : y = cos (a / 2) * sin (b / 2))
    (ez : z = sin (a / 2) * cos (b / 2)) (hW : Within w x y z (|a| + |b|)) :
    ∃ ρ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ᶠ h in 𝓝[>] (0 : ℝ), At w x y z h (|a| + |b| + ρ * h) := by
  obtain ⟨a1, a2, a3, a4⟩ := half_bounds ha (by linarith [abs_nonneg b])
  obtain ⟨b1, b2, b3, b4⟩ := half_bounds hb (by linarith [abs_nonneg a])
  have h1 : w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = 1 := by
    rw [ew, ex, ey, ez]
    linear_combination cos_sq_add_sin_sq (a / 2) + (cos (a / 2) ^ 2 + sin (a / 2) ^ 2) * cos_sq_add_sin_sq (b / 2)
  have hR : cos ((|a| + |b|) / 2) + sin ((|a| + |b|) / 2) = w - |x| + (|z| + |y|) := by
    rw [add_div, cos_add, sin_add, a3, a4, b3, b4, ew, ex, ey, ez, abs_neg, abs_mul, abs_mul, abs_mul,
      abs_of_pos (a1.trans a2), abs_of_pos (b1.trans b2)]
  have prod : x * y * z < 0 := by
    have : x * y * z = -(cos (a / 2) * cos (b / 2) * (sin (a / 2) ^ 2 * sin (b / 2) ^ 2)) := by rw [ex, ey, ez]; ring
    rw [this, neg_lt_zero]
    have := a1.trans a2
    have := b1.trans b2
    have := pow_pos a1 2
    have := pow_pos b1 2
    rw [sq_abs] at *
    positivity
  have ay : |y| = cos (a / 2) * |sin (b / 2)| := by rw [ey, abs_mul, abs_of_pos (a1.trans a2)]
  have az : |z| = |sin (a / 2)| * cos (b / 2) := by rw [ez, abs_mul, abs_of_pos (b1.trans b2)]
  have ax : |x| = |sin (a / 2)| * |sin (b / 2)| := by rw [ex, abs_neg, abs_mul]
  have xz : |x| < |z| := by rw [ax, az]; exact mul_lt_mul_of_pos_left b2 a1
  have aw : |w| = cos (a / 2) * cos (b / 2) := by rw [ew, abs_mul, abs_of_pos (a1.trans a2), abs_of_pos (b1.trans b2)]
  have w0 : 0 < w := by rw [ew]; exact mul_pos (a1.trans a2) (b1.trans b2)
  have pa := pow_lt_pow_left₀ a2 a1.le two_ne_zero
  have pb := pow_lt_pow_left₀ b2 b1.le two_ne_zero
  rw [sq_abs] at pa pb
  have sa := abs_pos.1 a1
  have sb := abs_pos.1 b1
  have ca := (a1.trans a2).ne'
  have cb := (b1.trans b2).ne'
  have E2 := entry2 h1
  have E3 := entry3 h1
  have n2 : 2 * (x * y + w * z) ≠ 0 := by
    have : 2 * (x * y + w * z) = 2 * (cos (a / 2) * sin (a / 2) * (cos (b / 2) ^ 2 - sin (b / 2) ^ 2)) := by
      rw [ex, ey, ez, ew]; ring
    rw [this]
    have := (sub_pos.2 pb).ne'
    positivity
  have n3 : 2 * (x * z - w * y) ≠ 0 := by
    have : 2 * (x * z - w * y) = -(2 * (cos (b / 2) * sin (b / 2) * (cos (a / 2) ^ 2 + sin (a / 2) ^ 2))) := by
      rw [ex, ey, ez, ew]; ring
    rw [this, cos_sq_add_sin_sq]
    have : 2 * (cos (b / 2) * sin (b / 2) * 1) ≠ 0 := by positivity
    exact neg_ne_zero.2 this
  have m3 : -(2 * (y * z + w * x)) = 0 := by rw [ex, ey, ez, ew]; ring
  have p2 := pow_pos (abs_pos.2 n2) 2
  have p3 := pow_pos (abs_pos.2 n3) 2
  rw [sq_abs] at p2 p3
  have c2 : (w ^ 2 + y ^ 2 - x ^ 2 - z ^ 2) ^ 2 < 1 := by linarith [sq_nonneg (2 * (y * z - w * x))]
  have c3 : (w ^ 2 + z ^ 2 - x ^ 2 - y ^ 2) ^ 2 < 1 := by linarith [sq_nonneg (-(2 * (y * z + w * x)))]
  have hm : |2 * (y * z - w * x)| < √(1 - (w ^ 2 + y ^ 2 - x ^ 2 - z ^ 2) ^ 2) := by
    refine lt_sqrt_of_sq_lt ?_
    rw [sq_abs]
    linarith
  have hx := abs_nonneg x
  have hy := abs_nonneg y
  have hxw : |x| < w := by rw [ax, ew]; exact mul_lt_mul'' a2 b2 a1.le b1.le
  obtain ⟨ρ', ρ, r0, r1, r2, r3, r4⟩ := exists_speed (K := |x| + w - (|z| - |y|)) (L := w - |x| + (|z| + |y|))
    (by linarith) (by linarith) hm
  refine ⟨ρ, r0.trans r1.le, r2, next hW ?_ ?_ ?_ ?_⟩
  · rintro e₁ e₂ e₃ s1 s2 s3 q1 q2 q3 -
    rw [hR]
    refine lt_of_le_of_lt ?_ r3
    have p : x * y * z = e₁ * e₂ * e₃ * (|x| * |y| * |z|) := by
      conv_lhs => rw [sign_eq s1 q1, sign_eq s2 q2, sign_eq s3 q3]
      ring
    have p0 : 0 ≤ |x| * |y| * |z| := by positivity
    have q1 := sign_eq s1 q1
    have q2 := sign_eq s2 q2
    have q3 := sign_eq s3 q3
    have zw : |z| < w := by rw [az, ew]; exact mul_lt_mul_of_pos_right a2 (b1.trans b2)
    generalize |x| = X at *
    generalize |y| = Y at *
    generalize |z| = Z at *
    rcases s1 with rfl | rfl <;> rcases s2 with rfl | rfl <;> rcases s3 with rfl | rfl <;> linarith
  · left
    rw [abs_mul, abs_mul, ay, az, aw, ax]
    have k1 := mul_lt_mul'' b2 b2 b1.le b1.le
    have k2 := mul_lt_mul_of_pos_left k1 (mul_pos (a1.trans a2) a1)
    nlinarith only [k2]
  · right
    have h := pair_cases (a := y) (b := z) (c := x) (by linarith) w0.le (by positivity) hab.le (by linarith [hW.low]) hW.yz
    have e : |y * z| = |w * x| := by rw [abs_mul, abs_mul, ax, ay, aw, az]; ring
    rcases h with h | ⟨-, h⟩
    · exact absurd e h.ne
    · rw [sub_right_comm (w ^ 2 + y ^ 2), sub_right_comm (w ^ 2 + z ^ 2)] at h
      have g2 := (abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 c2))
      have g3 := (abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 c3))
      have g4 : -((ρ - ρ') * √(1 - (w ^ 2 + z ^ 2 - x ^ 2 - y ^ 2) ^ 2)) < -(2 * (y * z + w * x)) := by
        rw [m3, neg_lt_zero]
        exact mul_pos (by linarith) (sqrt_pos.2 (by linarith))
      filter_upwards [angle_slope g2.1 g2.2 r0 r4, angle_slope g3.1 g3.2 (by linarith) g4] with t h2 h3
      linarith only [h, h2, h3]
  · left
    rw [abs_mul, abs_mul, ay, az, aw, ax]
    have k1 := mul_lt_mul'' a2 a2 a1.le a1.le
    have k2 := mul_lt_mul_of_pos_left k1 (mul_pos (b1.trans b2) b1)
    nlinarith only [k2]

end HalfTurn
