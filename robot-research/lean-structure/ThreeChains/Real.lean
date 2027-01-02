import Mathlib

/-! # Sections 2 and 3: the chain equation with blockers at both ends, as statements on real numbers

`P`, `Q`, `W` are the products of the two slopes of the plane of the chain and of the next two planes, so `(1+P)Q = -1` and `PW = -(1+P)`; `R = (1+p²)(1+p'²)`. -/

namespace ThreeChains

section
variable {P Q W R p q r : ℝ} {j : ℕ} (hQ : (1 + P) * Q = -1) (hW : P * W = -(1 + P)) (hR : (1 + P) ^ 2 < R)
include hR

theorem pow_lt (n : ℕ) : (1 + P) ^ (2 * (n + 1)) < R ^ (n + 1) := by
  rw [pow_mul]; exact pow_lt_pow_left₀ hR (sq_nonneg _) (Nat.succ_ne_zero n)

theorem pow_le (n : ℕ) : (1 + P) ^ (2 * n) ≤ R ^ n := by
  rw [pow_mul]; exact pow_le_pow_left₀ (sq_nonneg _) hR.le n

theorem rpos (n : ℕ) : 0 < R ^ n := pow_pos (lt_of_le_of_lt (sq_nonneg _) hR) n

include hQ

/-- Ends in the next plane, product of the slopes `Q`, odd number of steps. -/
theorem odd1 (h : Q * R ^ (j + 1) + (1 + P) ^ (2 * j + 1) = 0) : False := by
  have := pow_lt hR j
  have e : R ^ (j + 1) = (1 + P) ^ (2 * (j + 1)) := by linear_combination (-(1 + P)) * h + R ^ (j + 1) * hQ
  linarith

/-- Even number of steps. -/
theorem even1 (h : Q * ((1 + p ^ 2) * R ^ j) + (1 + P) ^ (2 * j) = 0) : (1 + p ^ 2) * R ^ j = (1 + P) * (1 + P) ^ (2 * j) := by
  linear_combination (-(1 + P)) * h + ((1 + p ^ 2) * R ^ j) * hQ

theorem even1_le (hP : 0 < 1 + P) (h : Q * ((1 + p ^ 2) * R ^ j) + (1 + P) ^ (2 * j) = 0) : p ^ 2 ≤ P := by
  have e := even1 hQ hR h
  have := mul_le_mul_of_nonneg_left (pow_le hR j) hP.le
  have : (1 + p ^ 2) * R ^ j ≤ (1 + P) * R ^ j := by linarith
  have := le_of_mul_le_mul_right this (rpos hR j); linarith

theorem odd1_neg (hP : 1 + P < 0) (h : q * R ^ (j + 1) + (1 + P) ^ (2 * j + 1) = 0) : q < Q := by
  have l := pow_lt hR j
  have q0 : 0 < Q := by by_contra k; push Not at k; nlinarith
  have e : q * R ^ (j + 1) = Q * (1 + P) ^ (2 * (j + 1)) := by linear_combination h - (1 + P) ^ (2 * j + 1) * hQ
  have := mul_lt_mul_of_pos_left l q0
  rw [← e] at this
  exact lt_of_mul_lt_mul_right this (rpos hR _).le

omit hQ
include hW

/-- Ends in the plane after the next. -/
theorem odd2 (h : R ^ (j + 1) + P * W * (1 + P) ^ (2 * j + 1) = 0) : False := by
  have := pow_lt hR j
  have e : R ^ (j + 1) = (1 + P) ^ (2 * (j + 1)) := by linear_combination h - (1 + P) ^ (2 * j + 1) * hW
  linarith

theorem even2_le (hP : 0 < P) (h : (1 + p ^ 2) * R ^ j + p ^ 2 * W * (1 + P) ^ (2 * j) = 0) : P ≤ p ^ 2 := by
  have e : P * (1 + p ^ 2) * R ^ j = p ^ 2 * (1 + P) * (1 + P) ^ (2 * j) := by linear_combination P * h - (p ^ 2 * (1 + P) ^ (2 * j)) * hW
  have := mul_le_mul_of_nonneg_left (pow_le hR j) (by positivity : 0 ≤ p ^ 2 * (1 + P))
  rw [← e] at this
  have := le_of_mul_le_mul_right this (rpos hR j); linarith

theorem even2_neg (hP : 1 + P < 0) (h : (1 + p ^ 2) * R ^ j + p ^ 2 * W * (1 + P) ^ (2 * j) = 0) : False := by
  have W0 : W < 0 := by by_contra k; push Not at k; nlinarith
  have W1 : -1 < W := by by_contra k; push Not at k; nlinarith
  have l := mul_le_mul_of_nonneg_left (pow_le hR j) (mul_nonneg (sq_nonneg p) (neg_nonneg.2 W0.le))
  have : (1 + p ^ 2) * R ^ j ≤ p ^ 2 * -W * R ^ j := by linarith
  have := le_of_mul_le_mul_right this (rpos hR j)
  nlinarith [sq_nonneg p]

theorem odd2_gt (hP : 0 < 1 + P) (hP' : P < 0) (h : R ^ (j + 1) + P * r * (1 + P) ^ (2 * j + 1) = 0) (r0 : 0 < r) : W < r := by
  have l := pow_lt hR j
  have e : W * R ^ (j + 1) = r * (1 + P) ^ (2 * (j + 1)) := by linear_combination W * h - (r * (1 + P) ^ (2 * j + 1)) * hW
  have := mul_lt_mul_of_pos_left l r0
  rw [← e] at this
  exact lt_of_mul_lt_mul_right this (rpos hR _).le

end

/-- **Section 4, one step with interiors at both ends**, as an identity: `a`, `b` are the slopes of the chain plane, `q₁`, `q₂` and `r`, `r'` those of the two others; the two interiors are
`(1+m, …)` and `(1+n, …)` with `m = -a q₁ r` and `n = -a q r'`; the two equations are the even and the odd part of the chain equation. -/
theorem no_step {a b q1 q2 q q' r r' W : ℝ} (a0 : 0 < a) (b0 : 0 < b) (ab : a ≠ b) (hQ : (1 + a * b) * (q1 * q2) = -1) (hW : a * b * W = -(1 + a * b)) (r0 : r ≠ 0)
    (hq : (q = q1 ∧ q' = q2) ∨ (q = q2 ∧ q' = q1)) (hr : r' = r ∨ r * r' = W)
    (ev : (1 + a ^ 2) * (1 + b ^ 2) * (1 + (a * q1 * r) * (a * q * r')) + (1 + a * b) * (q1 * q * (1 + a ^ 2) * (1 + a * b) + q2 * q' * (1 + a * b) * (1 + b ^ 2) * ((a * q1 * r) * (a * q * r'))) = 0)
    (od : (1 + a ^ 2) * (1 + b ^ 2) * (a * q1 * r + a * q * r') + (1 + a * b) * (q1 * q' * ((1 + a ^ 2) * (1 + b ^ 2)) * (a * q * r') + q2 * q * (1 + a * b) ^ 2 * (a * q1 * r)) = 0) : False := by
  have R : (1 + a * b) ^ 2 - (1 + a ^ 2) * (1 + b ^ 2) ≠ 0 := fun h => ab (by have : (a - b) ^ 2 = 0 := by linear_combination -h
                                                                              exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this))
  have q10 : q1 ≠ 0 := fun h => by rw [h] at hQ; norm_num at hQ
  have q20 : q2 ≠ 0 := fun h => by rw [h] at hQ; norm_num at hQ
  rcases hq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at ev od
  · refine mul_ne_zero R (mul_ne_zero (mul_ne_zero a0.ne' q10) r0) ?_
    linear_combination (-1) * od + ((1 + a ^ 2) * (1 + b ^ 2) * (a * q1 * r') + (1 + a * b) ^ 2 * (a * q1 * r)) * hQ
  · rcases hr with h | hr
    · rw [h] at od
      refine mul_ne_zero R (mul_ne_zero (mul_ne_zero a0.ne' q20) r0) ?_
      linear_combination (-1) * od + ((1 + a ^ 2) * (1 + b ^ 2) * (a * q1 * r) + (1 + a * b) ^ 2 * (a * q2 * r)) * hQ
    · have e : b * ((a * q1 * r) * (a * q2 * r')) = a := by
        linear_combination (a ^ 2 * b * (q1 * q2)) * hr + (a * q1 * q2) * hW - a * hQ
      refine mul_ne_zero R (add_pos a0 b0).ne' ?_
      linear_combination (-b) * ev + ((1 + a ^ 2) * (1 + b ^ 2) + (1 + a * b) ^ 2 * (1 + b ^ 2) * (q1 * q2)) * e + ((1 + a * b) * ((1 + a ^ 2) * b + (1 + b ^ 2) * a)) * hQ

end ThreeChains
