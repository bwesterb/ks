import SeventeenPairs.Track

/-! # The numbers of 091t, sections 1 to 4 -/

open Real
open HorizontalCentres

namespace SeventeenPairs

theorem cos_up {x : ℝ} (h0 : 0 ≤ x) (h2 : x ≤ 2) : cos x ≤ 2 * (1 - x ^ 2 / 8 + 5 * x ^ 4 / 1536) ^ 2 - 1 := by
  have b := cos_bound (x := x / 2) (by rw [abs_of_nonneg (by linarith)]; linarith)
  rw [abs_of_nonneg (by linarith : 0 ≤ x / 2)] at b
  have b := (abs_le.1 b).2
  have c : 0 ≤ cos (x / 2) := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], by linarith [pi_gt_three]⟩
  have e : cos x = 2 * cos (x / 2) ^ 2 - 1 := by rw [← cos_two_mul]; congr 1; ring
  rw [e]
  have := pow_le_pow_left₀ c (by linarith : cos (x / 2) ≤ 1 - x ^ 2 / 8 + 5 * x ^ 4 / 1536) 2
  linarith

/-- Bounds for `q m π`. -/
theorem q_up {m : ℕ} {c : ℝ} (hm : 2 ≤ m) (h : (2 * (1 - (3.1415 / m) ^ 2 / 8 + 5 * (3.1415 / m) ^ 4 / 1536) ^ 2 - 1) ^ m ≤ c) : q m π ≤ c := by
  have m0 : (2:ℝ) ≤ m := by exact_mod_cast hm
  have p := pi_gt_d4
  have x0 : (0:ℝ) ≤ 3.1415 / m := by positivity
  have x2 : (3.1415:ℝ) / m ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have y : π / m ≤ π / 2 := div_le_div_of_nonneg_left pi_pos.le (by norm_num) m0
  have le : 3.1415 / m ≤ π / m := div_le_div_of_nonneg_right (by linarith) (by linarith)
  have c0 : 0 ≤ cos (π / m) := cos_nonneg_of_mem_Icc ⟨by have := div_nonneg pi_pos.le (by linarith : (0:ℝ) ≤ m); linarith [pi_pos], y⟩
  exact (pow_le_pow_left₀ c0 ((cos_le_cos_of_nonneg_of_le_pi x0 (by linarith [pi_pos]) le).trans (cos_up x0 x2)) m).trans h

/-- The upper bounds for the height of a root with `m` records, in units of `10⁻⁴` (the table of section 1). -/
def cap (m : ℕ) : ℕ := if m ≤ 2 then 1130 else if m ≤ 3 then 2010 else if m ≤ 4 then 2580 else if m ≤ 5 then 2970 else if m ≤ 6 then 3256 else if m ≤ 7 then 3475 else
  if m ≤ 8 then 3645 else if m ≤ 9 then 3780 else if m ≤ 12 then 4060 else 4400

theorem cap_bound {R : ℝ} (R0 : 0 < R) {m : ℕ} (hm : m ≤ 16) (h : 1 / R ^ 2 ≤ q (m + 1) π) (m1 : 1 ≤ m) : 1 / (1 + R ^ 2) ≤ cap m / 10000 := by
  have key : ∀ {n : ℕ} {c : ℝ}, m ≤ n → 2 ≤ n → 0 ≤ c → c < 1 → (2 * (1 - (3.1415 / ((n + 1 : ℕ) : ℝ)) ^ 2 / 8 + 5 * (3.1415 / ((n + 1 : ℕ) : ℝ)) ^ 4 / 1536) ^ 2 - 1) ^ (n + 1) ≤ c / (1 - c) → 1 / (1 + R ^ 2) ≤ c := by
    intro n c mn n2 c0 c1 hc
    have mm : (1:ℝ) ≤ m := by exact_mod_cast m1
    have a := h.trans ((q_mono (by omega : m + 1 ≤ n + 1) pi_pos.le (by push_cast; nlinarith [pi_pos])).trans (q_up (by omega) hc))
    have R2 : 0 < R ^ 2 := by positivity
    rw [div_le_div_iff₀ R2 (by linarith)] at a
    rw [div_le_iff₀ (by positivity)]; linarith
  unfold cap
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 h9
  · exact key h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key h5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key h6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key h8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key h9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key hm (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **Section 4, the sums**: no three record counts with sum at most 19. -/
theorem cap_sum : ∀ a b c : Fin 17, a.1 + b.1 + c.1 ≤ 19 → cap a + cap b + cap c < 10000 := by decide +kernel

/-- (2) of section 2: an upper bound for `(R R')²` from the height `h` of the third root. -/
theorem prod_sq {R R' R'' v : ℝ} (h0 : 0 < R) (h1 : 0 < R') (h2 : 0 < R'') (sum : 1 / (1 + R ^ 2) + 1 / (1 + R' ^ 2) + 1 / (1 + R'' ^ 2) = 1)
    (c0 : 1 / (1 + R ^ 2) ≤ 0.44) (c1 : 1 / (1 + R' ^ 2) ≤ 0.44) (c2 : 1 / (1 + R'' ^ 2) ≤ v) (hv : v ≤ 0.44) : (R * R') ^ 2 ≤ 1 + v / (0.44 * (0.56 - v)) := by
  have a0 : R ^ 2 = 1 / (1 / (1 + R ^ 2)) - 1 := by field_simp; ring
  have a1 : R' ^ 2 = 1 / (1 / (1 + R' ^ 2)) - 1 := by field_simp; ring
  have p0 : 0 < 1 / (1 + R ^ 2) := by positivity
  have p1 : 0 < 1 / (1 + R' ^ 2) := by positivity
  have p2 : 0 < 1 / (1 + R'' ^ 2) := by positivity
  rw [mul_pow, a0, a1]
  generalize 1 / (1 + R ^ 2) = x at *; generalize 1 / (1 + R' ^ 2) = y at *; generalize 1 / (1 + R'' ^ 2) = w at *
  have e : (1 / x - 1) * (1 / y - 1) = 1 + w / (x * y) := by field_simp; linear_combination -sum
  rw [e]
  have pr : 0.44 * (0.56 - v) ≤ x * y := by nlinarith [mul_nonneg (sub_nonneg.2 c0) (sub_nonneg.2 c1)]
  have d0 : 0 < 0.44 * (0.56 - v) := by norm_num at hv ⊢; linarith
  have := div_le_div₀ (by linarith : 0 ≤ v) c2 d0 pr
  linarith

theorem exp_low {x c : ℝ} (n : ℕ) (hn : n ≠ 0) (x0 : 0 ≤ x) (h : c < (1 + x / n) ^ n) : c < exp x := by
  refine h.trans_le ?_
  have n0 : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have := pow_le_pow_left₀ (by positivity) (add_one_le_exp (x / n)) n
  rw [← exp_nat_mul, mul_div_cancel₀ _ n0, add_comm] at this; exact this

/-- Two consecutive parts of a path. -/
theorem exp_join {a b m n : ℝ} (hm : 0 < m) (hn : 0 < n) : exp (-(a ^ 2 / (2 * m))) * exp (-(b ^ 2 / (2 * n))) ≤ exp (-((a + b) ^ 2 / (2 * (m + n)))) := by
  rw [← exp_add, exp_le_exp]
  have : (a + b) ^ 2 / (2 * (m + n)) ≤ a ^ 2 / (2 * m) + b ^ 2 / (2 * n) := by
    rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (mul_pos hm hn).le (sq_nonneg (a * n - b * m)), sq_nonneg (a * n - b * m), mul_nonneg (add_pos hm hn).le (sq_nonneg (a * n - b * m))]
  linarith

/-- From `1/R ≤ R' exp(-T²/(2M))` to a lower bound for `(R R')²`. -/
theorem exp_sq {R R' T M : ℝ} (h0 : 0 < R) (h : 1 / R ≤ R' * exp (-(T ^ 2 / (2 * M)))) : exp (T ^ 2 / M) ≤ (R * R') ^ 2 := by
  rw [exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ h0 (exp_pos _), one_mul] at h
  have := pow_le_pow_left₀ (exp_pos _).le h 2
  rw [← exp_nat_mul] at this
  refine (le_of_eq ?_).trans (this.trans (le_of_eq (by ring)))
  congr 1; rcases eq_or_ne M 0 with rfl | h
  · simp
  · field_simp; push_cast; ring

end SeventeenPairs
