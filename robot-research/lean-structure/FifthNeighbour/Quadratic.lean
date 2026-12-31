import Mathlib.Tactic

/-! Section 4, the algebra: the failures of `R₁` and of `R₂` exclude each other. -/

namespace FifthNeighbour

/-- **The quadratic case.**  `U² = U + 1`, `W = U/2`, `L = 1 - W`; the two hypotheses are the table of section 4. -/
theorem quadratic {U W L a : ℝ} (hU : U ^ 2 = U + 1) (U0 : 0 < U) (hW : W = U / 2) (hL : L = 1 - W) (a0 : 0 < a) {m n : ℕ}
    (h1 : 1 / (U * a) * L ^ m = 1 ∨ (U ^ 2 + 1 / (U * a)) * L ^ m = 1 ∨ L / (U * a) * L ^ m = 1)
    (h2 : U ^ 2 * a / W * L ^ n = 1 ∨ U ^ 2 * (1 + a / W) * L ^ n = 1 ∨ U ^ 2 * L * a / W * L ^ n = 1) : False := by
  have b1 : 1.61 < U := by nlinarith
  have b2 : U < 1.62 := by nlinarith
  have W0 : 0 < W := by rw [hW]; linarith
  have L0 : 0 < L := by rw [hL, hW]; linarith
  have L1 : L ≤ 1 := by rw [hL]; linarith
  have key : 2 * U ^ 2 * L = 1 := by rw [hL, hW]; nlinarith
  have pw : ∀ k : ℕ, k = 0 ∨ 0 < L ^ k ∧ L ^ k ≤ L := by
    intro k
    rcases k with - | k
    · exact Or.inl rfl
    · exact Or.inr ⟨by positivity, by rw [pow_succ]; have := pow_le_one₀ (n := k) L0.le L1; nlinarith⟩
  have Ua : 0 < U * a := by positivity
  -- in terms of `a`
  have c1 : U * a = 1 ∨ U * a ≤ 2 * L := by
    rcases h1 with h | h | h
    · rw [div_mul_eq_mul_div, div_eq_iff Ua.ne', one_mul, one_mul] at h
      rcases pw m with rfl | ⟨-, k⟩
      · left; simpa using h.symm
      · right; linarith
    · rcases pw m with rfl | ⟨p, k⟩
      · exfalso
        have : 0 < 1 / (U * a) := by positivity
        rw [pow_zero, mul_one] at h; nlinarith
      · right
        have e : U ^ 2 * L ^ m * (U * a) + L ^ m = U * a := by field_simp at h; linear_combination h
        have : U ^ 2 * L ^ m ≤ 1 / 2 := by nlinarith [mul_le_mul_of_nonneg_left k (sq_nonneg U)]
        nlinarith [mul_le_mul_of_nonneg_right this Ua.le]
    · rw [div_mul_eq_mul_div, div_eq_iff Ua.ne', one_mul] at h
      right
      have := pow_le_one₀ (n := m) L0.le L1
      nlinarith
  have c2 : U ^ 2 * a = W ∨ W ≤ a := by
    rcases h2 with h | h | h
    · rw [div_mul_eq_mul_div, div_eq_iff W0.ne', one_mul] at h
      rcases pw n with rfl | ⟨p, k⟩
      · left; simpa using h
      · right
        have : U ^ 2 * L ^ n ≤ 1 / 2 := by nlinarith [mul_le_mul_of_nonneg_left k (sq_nonneg U)]
        nlinarith [mul_le_mul_of_nonneg_right this a0.le]
    · right
      rcases pw n with rfl | ⟨p, k⟩
      · exfalso
        have : 0 < a / W := by positivity
        rw [pow_zero, mul_one] at h; nlinarith [mul_pos (pow_pos U0 2) this]
      · have e : U ^ 2 * L ^ n * (W + a) = W := by field_simp at h; linear_combination h
        have : U ^ 2 * L ^ n ≤ 1 / 2 := by nlinarith [mul_le_mul_of_nonneg_left k (sq_nonneg U)]
        nlinarith [mul_le_mul_of_nonneg_right this (add_pos W0 a0).le]
    · right
      rw [div_mul_eq_mul_div, div_eq_iff W0.ne', one_mul] at h
      have q := pow_le_one₀ (n := n) L0.le L1
      have e : a * L ^ n = 2 * W := by linear_combination 2 * h - a * L ^ n * key
      nlinarith
  rcases c1 with c1 | c1 <;> rcases c2 with c2 | c2
  · rw [hW] at c2; nlinarith
  · rw [hW] at c2; nlinarith
  · rw [hW] at c2
    have : U * (U * a) ≤ U * (2 * L) := mul_le_mul_of_nonneg_left c1 U0.le
    nlinarith
  · rw [hW] at c2
    have : U * (U * a) ≤ U * (2 * L) := mul_le_mul_of_nonneg_left c1 U0.le
    have : U * (U * (U / 2)) ≤ U * (U * a) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left c2 U0.le) U0.le
    nlinarith

end FifthNeighbour
