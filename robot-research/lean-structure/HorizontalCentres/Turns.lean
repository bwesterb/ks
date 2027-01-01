import StarsAndBases.Main
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Products of cosines of turns (091r, section 1) -/

open Real

namespace HorizontalCentres

/-- The largest cosine product of `n` turns with sum `t`: `cos(t/n)ⁿ`. -/
noncomputable def q (n : ℕ) (t : ℝ) : ℝ := cos (t / n) ^ n

theorem q_le_one {n : ℕ} {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ n * (π / 2)) : 0 ≤ q n t ∧ q n t ≤ 1 := by
  have : 0 ≤ cos (t / n) := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp
    · have n0 : (0:ℝ) < n := Nat.cast_pos.2 h
      exact cos_nonneg_of_mem_Icc ⟨by have := div_nonneg h0 n0.le; linarith [pi_pos], by rw [div_le_iff₀ n0]; linarith⟩
  exact ⟨pow_nonneg this n, pow_le_one₀ this (cos_le_one _)⟩

/-- **One more turn** (concavity of the cosine and Bernoulli's inequality). -/
theorem turn {n : ℕ} {s t : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ n * (π / 2)) (t0 : 0 ≤ t) (t1 : t ≤ π / 2) : q n s * cos t ≤ q (n + 1) (s + t) := by
  have pp := pi_pos
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : s = 0 := le_antisymm (by simpa using s1) s0
    subst this; simp [q]
  have n0 : (0:ℝ) < n := Nat.cast_pos.2 hn
  have n1 : (0:ℝ) < n + 1 := by linarith
  have a0 : 0 ≤ cos t := cos_nonneg_of_mem_Icc ⟨by linarith, t1⟩
  have sn : s / n ≤ π / 2 := by rw [div_le_iff₀ n0]; linarith
  have sn0 : 0 ≤ s / n := div_nonneg s0 n0.le
  have b0 : 0 ≤ cos (s / n) := cos_nonneg_of_mem_Icc ⟨by linarith, sn⟩
  have w0 : (0:ℝ) ≤ (n:ℝ) / (n + 1) := by positivity
  have w1 : (0:ℝ) ≤ 1 / ((n:ℝ) + 1) := by positivity
  have conc := strictConcaveOn_cos_Icc.concaveOn.2 (show s / n ∈ Set.Icc (-(π / 2)) (π / 2) from ⟨by linarith, sn⟩) (show t ∈ Set.Icc (-(π / 2)) (π / 2) from ⟨by linarith, t1⟩) w0 w1 (by field_simp)
  simp only [smul_eq_mul] at conc
  have e : (n:ℝ) / (n + 1) * (s / n) + 1 / (n + 1) * t = (s + t) / (n + 1) := by field_simp
  rw [e] at conc
  unfold q
  push_cast
  generalize cos ((s + t) / (n + 1)) = C at *; generalize cos (s / n) = b at *; generalize cos t = a at *
  have A0 : 0 ≤ (n:ℝ) / (n + 1) * b + 1 / (n + 1) * a := by positivity
  refine le_trans ?_ (pow_le_pow_left₀ A0 conc (n + 1))
  rcases b0.eq_or_lt with rfl | b1
  · rw [zero_pow (by omega), zero_mul]; positivity
  have B := one_add_mul_le_pow (a := (a / b - 1) / (n + 1)) (by rw [le_div_iff₀ n1]; have := div_nonneg a0 b1.le; nlinarith) (n + 1)
  push_cast at B
  rw [mul_div_cancel₀ _ n1.ne'] at B
  have e2 : (n:ℝ) / (n + 1) * b + 1 / (n + 1) * a = b * (1 + (a / b - 1) / (n + 1)) := by field_simp; ring
  rw [e2, mul_pow]
  have := mul_le_mul_of_nonneg_left B (pow_nonneg b1.le (n + 1))
  refine le_trans (le_of_eq ?_) this
  field_simp; ring

theorem q_mono {n m : ℕ} (h : n ≤ m) {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ n * (π / 2)) : q n s ≤ q m s := by
  induction m, h using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    have : s ≤ m * (π / 2) := s1.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hm) (by linarith [pi_pos]))
    have k := turn (n := m) s0 this le_rfl (by linarith [pi_pos])
    rw [cos_zero, mul_one, add_zero] at k
    exact ih.trans k

/-- `cos(π/7)⁷ < 1/2`. -/
theorem q_seven : q 7 π < 1 / 2 := by
  have p1 := pi_gt_d4; have p2 := pi_lt_d4
  unfold q
  have x1 : 0.44878 < π / (7 : ℕ) := by push_cast; rw [lt_div_iff₀ (by norm_num)]; linarith
  have x2 : π / (7 : ℕ) < 0.4489 := by push_cast; rw [div_lt_iff₀ (by norm_num)]; linarith
  have c0 : 0 ≤ cos (π / (7 : ℕ)) := cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have b := cos_bound (x := π / (7 : ℕ)) (by rw [abs_of_pos (by linarith)]; linarith)
  generalize π / (7 : ℕ) = x at *
  rw [abs_of_pos (by linarith : 0 < x)] at b
  have x4 : x ^ 4 ≤ 0.4489 ^ 4 := pow_le_pow_left₀ (by linarith) x2.le 4
  have x3 : 0.44878 ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by norm_num) x1.le 2
  have c1 : cos x ≤ 0.9016 := by have := (abs_le.1 b).2; norm_num at x3 x4 ⊢; linarith
  exact (pow_le_pow_left₀ c0 c1 7).trans_lt (by norm_num)

end HorizontalCentres
