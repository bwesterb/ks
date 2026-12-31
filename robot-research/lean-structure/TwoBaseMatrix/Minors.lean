import TwoBaseMatrix.Forms

/-! # Leading principal minors of a symmetric four by four matrix -/

open scoped Matrix

namespace TwoBaseMatrix

theorem pos_two {a b c : ℝ} (h1 : 0 < a) (h2 : 0 < a * c - b ^ 2) {x y : ℝ} (h : ¬(x = 0 ∧ y = 0)) : 0 < a * x ^ 2 + 2 * b * x * y + c * y ^ 2 := by
  refine pos_of_mul_pos_right (a := a) ?_ h1.le
  rw [show a * (a * x ^ 2 + 2 * b * x * y + c * y ^ 2) = (a * x + b * y) ^ 2 + (a * c - b ^ 2) * y ^ 2 by ring]
  by_cases hy : y = 0
  · subst hy
    have : x ≠ 0 := fun hx => h ⟨hx, rfl⟩
    have : 0 < (a * x + b * 0) ^ 2 := by rw [mul_zero, add_zero]; positivity
    linarith
  · positivity

theorem pos_three {a b c d e f : ℝ} (h1 : 0 < a) (h2 : 0 < a * d - b ^ 2)
    (h3 : 0 < a * (d * f - e ^ 2) - b * (b * f - e * c) + c * (b * e - d * c)) {x y z : ℝ} (h : ¬(x = 0 ∧ y = 0 ∧ z = 0)) :
    0 < a * x ^ 2 + d * y ^ 2 + f * z ^ 2 + 2 * b * x * y + 2 * c * x * z + 2 * e * y * z := by
  refine pos_of_mul_pos_right (a := a) ?_ h1.le
  rw [show a * (a * x ^ 2 + d * y ^ 2 + f * z ^ 2 + 2 * b * x * y + 2 * c * x * z + 2 * e * y * z) =
    (a * x + b * y + c * z) ^ 2 + ((a * d - b ^ 2) * y ^ 2 + 2 * (a * e - b * c) * y * z + (a * f - c ^ 2) * z ^ 2) by ring]
  by_cases hy : y = 0 ∧ z = 0
  · obtain ⟨rfl, rfl⟩ := hy
    have : x ≠ 0 := fun hx => h ⟨hx, rfl, rfl⟩
    have : 0 < (a * x) ^ 2 := by positivity
    linarith
  · have := pos_two h2 (b := a * e - b * c) (c := a * f - c ^ 2) (by
      rw [show (a * d - b ^ 2) * (a * f - c ^ 2) - (a * e - b * c) ^ 2 = a * (a * (d * f - e ^ 2) - b * (b * f - e * c) + c * (b * e - d * c)) by ring]
      exact mul_pos h1 h3) hy
    have := sq_nonneg (a * x + b * y + c * z)
    linarith

/-- **The test by leading principal minors.** -/
theorem minors_iff {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : A.IsSymm) : A.PosDef ↔ MinorsPos A := by
  constructor
  · intro h
    refine ⟨h.diag_pos, (h.submatrix (e := ![0, 1]) (by decide)).det_pos, (h.submatrix (e := ![0, 1, 2]) (by decide)).det_pos, h.det_pos⟩
  · rintro ⟨h1, h2, h3, h4⟩
    have s : ∀ i j, A i j = A j i := fun i j => hA.apply j i
    rw [posDef_iff hA]
    intro v hv
    rw [Matrix.det_fin_two] at h2
    rw [Matrix.det_fin_three] at h3
    rw [Matrix.det_succ_row_zero] at h4
    simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply] at h2 h3 h4
    simp [Fin.succAbove, Fin.succ, Fin.lt_def, s 1 0, s 2 0, s 3 0, s 2 1, s 3 1, s 3 2] at h2 h3 h4
    have e : form A v = A 0 0 * v 0 ^ 2 + A 1 1 * v 1 ^ 2 + A 2 2 * v 2 ^ 2 + A 3 3 * v 3 ^ 2 + 2 * A 0 1 * v 0 * v 1 + 2 * A 0 2 * v 0 * v 2
        + 2 * A 0 3 * v 0 * v 3 + 2 * A 1 2 * v 1 * v 2 + 2 * A 1 3 * v 1 * v 3 + 2 * A 2 3 * v 2 * v 3 := by
      simp only [form, dotProduct, Matrix.mulVec, Fin.sum_univ_four, s 1 0, s 2 0, s 3 0, s 2 1, s 3 1, s 3 2]; ring
    have hv' : ¬(v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 ∧ v 3 = 0) := fun ⟨a, b, c, d⟩ => hv (by ext i; fin_cases i <;> assumption)
    rw [e]
    generalize A 0 0 = a at *; generalize A 0 1 = b at *; generalize A 0 2 = c at *; generalize A 0 3 = d at *
    generalize A 1 1 = e' at *; generalize A 1 2 = f at *; generalize A 1 3 = g at *; generalize A 2 2 = i at *
    generalize A 2 3 = j at *; generalize A 3 3 = k at *
    generalize v 0 = x at *; generalize v 1 = y at *; generalize v 2 = z at *; generalize v 3 = w at *
    refine pos_of_mul_pos_right (a := a) ?_ h1.le
    have key : a * (a * x ^ 2 + e' * y ^ 2 + i * z ^ 2 + k * w ^ 2 + 2 * b * x * y + 2 * c * x * z + 2 * d * x * w + 2 * f * y * z + 2 * g * y * w
        + 2 * j * z * w) = (a * x + b * y + c * z + d * w) ^ 2 + ((a * e' - b ^ 2) * y ^ 2 + (a * i - c ^ 2) * z ^ 2 + (a * k - d ^ 2) * w ^ 2
        + 2 * (a * f - b * c) * y * z + 2 * (a * g - b * d) * y * w + 2 * (a * j - c * d) * z * w) := by ring
    rw [key]
    by_cases hy : y = 0 ∧ z = 0 ∧ w = 0
    · obtain ⟨rfl, rfl, rfl⟩ := hy
      have : x ≠ 0 := fun hx => hv' ⟨hx, rfl, rfl, rfl⟩
      have : 0 < (a * x) ^ 2 := by positivity
      linarith
    · have := pos_three (a := a * e' - b ^ 2) (b := a * f - b * c) (c := a * g - b * d) (d := a * i - c ^ 2) (e := a * j - c * d) (f := a * k - d ^ 2)
        (by linarith) (by have := mul_lt_mul_of_pos_left h3 h1; linarith) (by have := mul_lt_mul_of_pos_left h4 (mul_pos h1 h1); linarith) hy
      have := sq_nonneg (a * x + b * y + c * z + d * w)
      linarith

end TwoBaseMatrix
