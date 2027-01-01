import StarsAndBases.Main

/-! # Two planes: the inequality (1) of 064s, section 2 -/

namespace Widening

/-- **The key bound, in slopes.**  Plane `i` has the narrow interval `[-u, v]`, plane `j` the narrow interval `[-U, V]`; `p` is the inner product of the two directions.
A slope `t` of the widened interval of `i` and a slope `r` of the widened interval of `j` never satisfy `1 + p t r = 0`. -/
theorem slopes_pos {p u v U V t r : ℝ} (p0 : 0 < p) (p1 : p < 1) (u0 : 0 ≤ u) (v0 : 0 ≤ v) (uv : u * v < 1) (U0 : 0 ≤ U) (V0 : 0 ≤ V)
    (hV : p * v ≤ V) (hU : p * U ≤ u) (t0 : 0 < t)
    (ht : 0 ≤ (1 + u * v) * (1 - t ^ 2) + 2 * (v - u) * t) (hr : 0 ≤ (1 + U * V) * (1 - r ^ 2) + 2 * (V - U) * r) : 1 + p * (t * r) ≠ 0 := by
  intro e
  have pt : 0 < p * t := mul_pos p0 t0
  have er : r = -1 / (p * t) := by rw [eq_div_iff pt.ne']; linarith
  -- the second condition at r = -1/(pt)
  have h2 : 2 * (V - U) * (p * t) ≤ (1 + U * V) * ((p * t) ^ 2 - 1) := by
    have : (1 + U * V) * (1 - r ^ 2) + 2 * (V - U) * r = ((1 + U * V) * ((p * t) ^ 2 - 1) - 2 * (V - U) * (p * t)) / (p * t) ^ 2 := by rw [er]; field_simp; ring
    rw [this] at hr
    have := (div_nonneg_iff.1 hr).resolve_right fun h => absurd h.2 (not_le.2 (by positivity))
    linarith [this.1]
  have q0 : 0 < 1 + u * v := by positivity
  have Q0 : 0 < 1 + U * V := by positivity
  -- monotone in both slopes
  have mono : (p ^ 2 * v - u) * (1 + U * V) ≤ p * (V - U) * (1 + u * v) := by
    have a : 0 ≤ (V - p * v) * (p + u * U) := mul_nonneg (sub_nonneg.2 hV) (by positivity)
    have b : 0 ≤ (u - p * U) * (1 + p * v * V) := mul_nonneg (sub_nonneg.2 hU) (by positivity)
    linear_combination a + b
  have h3 : 2 * t * (p ^ 2 * v - u) ≤ (1 + u * v) * ((p * t) ^ 2 - 1) := by
    have a := mul_le_mul_of_nonneg_left mono (by positivity : 0 ≤ 2 * t)
    have b := mul_le_mul_of_nonneg_left h2 q0.le
    have : (1 + U * V) * (2 * t * (p ^ 2 * v - u)) ≤ (1 + U * V) * ((1 + u * v) * ((p * t) ^ 2 - 1)) := by nlinarith
    exact le_of_mul_le_mul_left this Q0
  -- with the first condition
  have pp : 0 < 1 - p ^ 2 := by nlinarith
  have h4 : 1 + u * v ≤ 2 * t * u := by
    have := mul_le_mul_of_nonneg_left ht (sq_nonneg p)
    have : 0 ≤ (1 - p ^ 2) * (2 * t * u - (1 + u * v)) := by nlinarith
    exact sub_nonneg.1 ((mul_nonneg_iff_of_pos_left pp).1 this)
  have h5 : 0 < 2 * t * u * (1 - u * v) ^ 2 := by
    have : 0 < 1 - u * v := by linarith
    have : 0 < 2 * t * u := by linarith
    positivity
  have h6 := mul_le_mul_of_nonneg_left h4 (by nlinarith : 0 ≤ (1 + u * v) * (2 * t * u))
  have h7 := mul_nonneg (sq_nonneg u) ht
  have h8 := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (sq_nonneg u)) (sub_nonneg.2 h4)
  nlinarith

end Widening
