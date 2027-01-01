import ForcedZeroBound.Statement

/-! # The example of 091: the numbers needed (written by `gen.py`)

Each inner product and determinant is a polynomial in `z`, reduced by `z ^ 6 = z ^ 2 + 4` to degree at most five; the ones that must not vanish are bounded away from zero with
`1.34026 < z < 1.34027...`. -/

namespace ForcedZeroBound

variable {z : ℝ}

/-- The inner product of the rows `i`, `j`, and the determinant of three rows. -/
noncomputable def D (z : ℝ) (i j : Fin 19) : ℝ := (row z i).1 * (row z j).1 + (row z i).2.1 * (row z j).2.1 + (row z i).2.2 * (row z j).2.2
noncomputable def det (z : ℝ) (i j k : Fin 19) : ℝ :=
  (row z i).1 * ((row z j).2.1 * (row z k).2.2 - (row z j).2.2 * (row z k).2.1) - (row z i).2.1 * ((row z j).1 * (row z k).2.2 - (row z j).2.2 * (row z k).1) +
    (row z i).2.2 * ((row z j).1 * (row z k).2.1 - (row z j).2.1 * (row z k).1)

theorem row_0 : row z 0 = ((1), 0, 0) := rfl
theorem row_1 : row z 1 = (0, (1)*z^1, (1)) := rfl
theorem row_2 : row z 2 = (0, (1), 0) := rfl
theorem row_3 : row z 3 = ((1)*z^2, 0, (1)) := rfl
theorem row_4 : row z 4 = ((1)*z^1 + (1)*z^5, (2), (-2)*z^1) := rfl
theorem row_5 : row z 5 = ((2), (1)*z^1 + (1)*z^3, (2) + (1)*z^2 + (1)*z^4) := rfl
theorem row_6 : row z 6 = ((2), 0, (1) + (1)*z^4) := rfl
theorem row_7 : row z 7 = ((2) + (2)*z^4, (1)*z^1 + (2)*z^3 + (1)*z^5, (-4)) := rfl
theorem row_8 : row z 8 = (0, 0, (1)) := rfl
theorem row_9 : row z 9 = ((-1)*z^1 + (-1)*z^3, (2), (-2)*z^1) := rfl
theorem row_10 : row z 10 = ((2), (1)*z^1, (-1)*z^2) := rfl
theorem row_11 : row z 11 = ((2), (1)*z^1 + (1)*z^5, (-2)*z^2) := rfl
theorem row_12 : row z 12 = ((-1)*z^1, (2), (1)*z^3) := rfl
theorem row_13 : row z 13 = ((2), (1)*z^1 + (1)*z^3, 0) := rfl
theorem row_14 : row z 14 = ((1)*z^1 + (1)*z^3, (-2), 0) := rfl
theorem row_15 : row z 15 = ((1)*z^1 + (1)*z^3, (-2), (-1)*z^3 + (-1)*z^5) := rfl
theorem row_16 : row z 16 = ((2), (1)*z^1 + (1)*z^3, (-2)*z^2) := rfl
theorem row_17 : row z 17 = ((2), (1)*z^1 + (1)*z^3, (1)*z^2 + (1)*z^4) := rfl
theorem row_18 : row z 18 = ((1)*z^2, (1)*z^1, (1)) := rfl

theorem root_bounds (h0 : 0 < z) (hz : z ^ 6 = z ^ 2 + 4) : 67013/50000 < z ∧ z < 33507/25000 := by
  constructor
  · by_contra n
    have k : z ^ 2 ≤ (67013/50000) ^ 2 := pow_le_pow_left₀ h0.le (not_lt.1 n) 2
    have e : (z ^ 2) ^ 3 = z ^ 2 + 4 := by rw [← hz]; ring
    nlinarith [sq_nonneg (z ^ 2), sq_nonneg (z ^ 2 - (67013/50000) ^ 2), mul_nonneg (sub_nonneg.2 k) (sq_nonneg (z ^ 2)), mul_nonneg (sub_nonneg.2 k) (sq_nonneg z)]
  · by_contra n
    have k : (33507/25000) ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ (by norm_num) (not_lt.1 n) 2
    have e : (z ^ 2) ^ 3 = z ^ 2 + 4 := by rw [← hz]; ring
    nlinarith [sq_nonneg (z ^ 2), mul_nonneg (sub_nonneg.2 k) (sq_nonneg (z ^ 2)), mul_nonneg (sub_nonneg.2 k) (sq_nonneg z)]

theorem powers (h0 : 0 < z) (hz : z ^ 6 = z ^ 2 + 4) : (6701/5000 ≤ z ^ 1 ∧ z ^ 1 ≤ 13403/10000) ∧ (8981/5000 ≤ z ^ 2 ∧ z ^ 2 ≤ 4491/2500) ∧ (963/400 ≤ z ^ 3 ∧ z ^ 3 ≤ 24077/10000) ∧ (16133/5000 ≤ z ^ 4 ∧ z ^ 4 ≤ 32269/10000) ∧ (8649/2000 ≤ z ^ 5 ∧ z ^ 5 ≤ 173/40) := by
  obtain ⟨a, b⟩ := root_bounds h0 hz
  have l : ∀ k : ℕ, (67013/50000 : ℝ) ^ k ≤ z ^ k := fun k => pow_le_pow_left₀ (by norm_num) a.le k
  have u : ∀ k : ℕ, z ^ k ≤ (33507/25000 : ℝ) ^ k := fun k => pow_le_pow_left₀ h0.le b.le k
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · exact le_trans (by norm_num) (l 1)
  · exact (u 1).trans (by norm_num)
  · exact le_trans (by norm_num) (l 2)
  · exact (u 2).trans (by norm_num)
  · exact le_trans (by norm_num) (l 3)
  · exact (u 3).trans (by norm_num)
  · exact le_trans (by norm_num) (l 4)
  · exact (u 4).trans (by norm_num)
  · exact le_trans (by norm_num) (l 5)
  · exact (u 5).trans (by norm_num)

theorem zero_0_2 (hz : z ^ 6 = z ^ 2 + 4) : D z 0 2 = 0 := by
  simp only [D, det, row_0, row_1, row_2, row_3, row_4, row_5, row_6, row_7, row_8, row_9, row_10, row_11, row_12, row_13, row_14, row_15, row_16, row_17, row_18]; linear_combination ((0 : ℝ)) * hz

theorem zero_0_8 (hz : z ^ 6 = z ^ 2 + 4) : D z 0 8 = 0 := by
  simp only [D, det, row_0, row_1, row_2, row_3, row_4, row_5, row_6, row_7, row_8, row_9, row_10, row_11, row_12, row_13, row_14, row_15, row_16, row_17, row_18]; linear_combination ((0 : ℝ)) * hz

theorem zero_2_8 (hz : z ^ 6 = z ^ 2 + 4) : D z 2 8 = 0 := by
  simp only [D, det, row_0, row_1, row_2, row_3, row_4, row_5, row_6, row_7, row_8, row_9, row_10, row_11, row_12, row_13, row_14, row_15, row_16, row_17, row_18]; linear_combination ((0 : ℝ)) * hz

theorem zero_1_9 (hz : z ^ 6 = z ^ 2 + 4) : D z 1 9 = 0 := by
  simp only [D, det, row_0, row_1, row_2, row_3, row_4, row_5, row_6, row_7, row_8, row_9, row_10, row_11, row_12, row_13, row_14, row_15, row_16, row_17, row_18]; linear_combination ((0 : ℝ)) * hz

theorem zero_1_10 (hz : z ^ 6 = z ^ 2 + 4) : D z 1 10 = 0 := by
  simp only [D, det, row_0, row_1, row_2, row_3, row_4, row_5, row_6, row_7, row_8, row_9, row_10, row_11, row_12, row_13, row_14, row_15, row_16, row_17, row_18]; linear_combination ((0 : ℝ)) * hz

theorem zero_9_10 (hz : z ^ 6 = z ^ 2 + 4) : D z 9 10 = 0 := by
  simp only [D, det, row_0, row_1, row_2, row_3, row_4, row_5, row_6, row_7, row_8, row_9, row_10, row_11, row_12, row_13, row_14, row_15, row_16, row_17, row_18]; linear_combination ((0 : ℝ)) * hz

theorem zero_3_11 (hz : z ^ 6 = z ^ 2 + 4) : D z 3 11 = 0 := by
  simp only [D, det, row_0, row_1, row_2, row_3, row_4, row_5, row_6, row_7, row_8, row_9, row_10, row_11, row_12, row_13, row_14, row_15, row_16, row_17, row_18]; linear_combination ((0 : ℝ)) * hz

theorem zero_3_12 (hz : z ^ 6 = z ^ 2 + 4) : D z 3 12 = 0 := by
  simp only [D, det, row_0, row_1, row_2, row_3, row_4, row_5, row_6, row_7, row_8, row_9, row_10, row_11, row_12, row_13, row_14, row_15, row_16, row_17, row_18]; linear_combination ((0 : ℝ)) * hz

theorem zero_11_12 (hz : z ^ 6 = z ^ 2 + 4) : D z 11 12 = 0 := by
  simp only [D, det, row_0, row_1, row_2, row_3, row_4, row_5, row_6, row_7, row_8, row_9, row_10, row_11, row_12, row_13, row_14, row_15, row_16, row_17, row_18]; linear_combination ((0 : ℝ)) * hz

theorem zero_8_13 (hz : z ^ 6 = z ^ 2 + 4) : D z 8 13 = 0 := by
  simp only [D, det, row_0, row_1, row_2, row_3, row_4, row_5, row_6, row_7, row_8, row_9, row_10, row_11, row_12, row_13, row_14, row_15, row_16, row_17, row_18]; linear_combination ((0 : ℝ)) * hz

theorem zero_8_14 (hz : z ^ 6 = z ^ 2 + 4) : D z 8 14 = 0 := by
  simp only [D, det, row_0, row_1, row_2, row_3, row_4, row_5, row_6, row_7, row_8, row_9, row_10, row_11, row_12, row_13, row_14, row_15, row_16, row_17, row_18]; linear_combination ((0 : ℝ)) * hz

theorem zero_13_14 (hz : z ^ 6 = z ^ 2 + 4) : D z 13 14 = 0 := by
  simp only [D, det, row_0, row_1, row_2, row_3, row_4, row_5, row_6, row_7, row_8, row_9, row_10, row_11, row_12, row_13, row_14, row_15, row_16, row_17, row_18]; linear_combination ((0 : ℝ)) * hz

theorem zero_9_13 (hz : z ^ 6 = z ^ 2 + 4) : D z 9 13 = 0 := by
  simp only [D, det, row_0, row_1, row_2, row_3, row_4, row_5, row_6, row_7, row_8, row_9, row_10, row_11, row_12, row_13, row_14, row_15, row_16, row_17, row_18]; linear_combination ((0 : ℝ)) * hz

theorem zero_9_15 (hz : z ^ 6 = z ^ 2 + 4) : D z 9 15 = 0 := by
  simp only [D, det, row_0, row_1, row_2, row_3, row_4, row_5, row_6, row_7, row_8, row_9, row_10, row_11, row_12, row_13, row_14, row_15, row_16, row_17, row_18]; linear_combination ((1)) * hz

theorem zero_13_15 (hz : z ^ 6 = z ^ 2 + 4) : D z 13 15 = 0 := by
  simp only [D, det, row_0, row_1, row_2, row_3, row_4, row_5, row_6, row_7, row_8, row_9, row_10, row_11, row_12, row_13, row_14, row_15, row_16, row_17, row_18]; linear_combination ((0 : ℝ)) * hz

theorem zero_14_16 (hz : z ^ 6 = z ^ 2 + 4) : D z 14 16 = 0 := by
  simp only [D, det, row_0, row_1, row_2, row_3, row_4, row_5, row_6, row_7, row_8, row_9, row_10, row_11, row_12, row_13, row_14, row_15, row_16, row_17, row_18]; linear_combination ((0 : ℝ)) * hz

theorem zero_14_17 (hz : z ^ 6 = z ^ 2 + 4) : D z 14 17 = 0 := by
  simp only [D, det, row_0, row_1, row_2, row_3, row_4, row_5, row_6, row_7, row_8, row_9, row_10, row_11, row_12, row_13, row_14, row_15, row_16, row_17, row_18]; linear_combination ((0 : ℝ)) * hz

theorem zero_16_17 (hz : z ^ 6 = z ^ 2 + 4) : D z 16 17 = 0 := by
  simp only [D, det, row_0, row_1, row_2, row_3, row_4, row_5, row_6, row_7, row_8, row_9, row_10, row_11, row_12, row_13, row_14, row_15, row_16, row_17, row_18]; linear_combination ((-1)) * hz

theorem one_0_3 (h0 : 0 < z) (hz : z ^ 6 = z ^ 2 + 4) : D z 0 3 ≠ 0 := by
  intro h; simp only [D, det, row_0, row_1, row_2, row_3, row_4, row_5, row_6, row_7, row_8, row_9, row_10, row_11, row_12, row_13, row_14, row_15, row_16, row_17, row_18] at h
  have e : (((1)*z^2 : ℝ)) = 0 := by linear_combination h - ((0 : ℝ)) * hz
  obtain ⟨⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩, a5, b5⟩ := powers h0 hz
  linarith

theorem two_0_3 (h0 : 0 < z) (hz : z ^ 6 = z ^ 2 + 4) : D z 18 18 * D z 0 3 - D z 18 3 * D z 0 18 ≠ 0 := by
  intro h; simp only [D, det, row_0, row_1, row_2, row_3, row_4, row_5, row_6, row_7, row_8, row_9, row_10, row_11, row_12, row_13, row_14, row_15, row_16, row_17, row_18] at h
  have e : (((1)*z^4 : ℝ)) = 0 := by linear_combination h - ((0 : ℝ)) * hz
  obtain ⟨⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩, a5, b5⟩ := powers h0 hz
  linarith

theorem one_0_9 (h0 : 0 < z) (hz : z ^ 6 = z ^ 2 + 4) : D z 0 9 ≠ 0 := by
  intro h; simp only [D, det, row_0, row_1, row_2, row_3, row_4, row_5, row_6, row_7, row_8, row_9, row_10, row_11, row_12, row_13, row_14, row_15, row_16, row_17, row_18] at h
  have e : (((-1)*z^1 + (-1)*z^3 : ℝ)) = 0 := by linear_combination h - ((0 : ℝ)) * hz
  obtain ⟨⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩, a5, b5⟩ := powers h0 hz
  linarith

theorem two_0_9 (h0 : 0 < z) (hz : z ^ 6 = z ^ 2 + 4) : D z 18 18 * D z 0 9 - D z 18 9 * D z 0 18 ≠ 0 := by
  intro h; simp only [D, det, row_0, row_1, row_2, row_3, row_4, row_5, row_6, row_7, row_8, row_9, row_10, row_11, row_12, row_13, row_14, row_15, row_16, row_17, row_18] at h
  have e : (((-1)*z^1 + (-2)*z^3 + (-1)*z^5 : ℝ)) = 0 := by linear_combination h - ((0 : ℝ)) * hz
  obtain ⟨⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩, a5, b5⟩ := powers h0 hz
  linarith

theorem one_0_14 (h0 : 0 < z) (hz : z ^ 6 = z ^ 2 + 4) : D z 0 14 ≠ 0 := by
  intro h; simp only [D, det, row_0, row_1, row_2, row_3, row_4, row_5, row_6, row_7, row_8, row_9, row_10, row_11, row_12, row_13, row_14, row_15, row_16, row_17, row_18] at h
  have e : (((1)*z^1 + (1)*z^3 : ℝ)) = 0 := by linear_combination h - ((0 : ℝ)) * hz
  obtain ⟨⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩, a5, b5⟩ := powers h0 hz
  linarith

theorem two_0_14 (h0 : 0 < z) (hz : z ^ 6 = z ^ 2 + 4) : D z 18 18 * D z 0 14 - D z 18 14 * D z 0 18 ≠ 0 := by
  intro h; simp only [D, det, row_0, row_1, row_2, row_3, row_4, row_5, row_6, row_7, row_8, row_9, row_10, row_11, row_12, row_13, row_14, row_15, row_16, row_17, row_18] at h
  have e : (((1)*z^1 + (4)*z^3 + (1)*z^5 : ℝ)) = 0 := by linear_combination h - ((0 : ℝ)) * hz
  obtain ⟨⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩, a5, b5⟩ := powers h0 hz
  linarith

theorem one_3_9 (h0 : 0 < z) (hz : z ^ 6 = z ^ 2 + 4) : D z 3 9 ≠ 0 := by
  intro h; simp only [D, det, row_0, row_1, row_2, row_3, row_4, row_5, row_6, row_7, row_8, row_9, row_10, row_11, row_12, row_13, row_14, row_15, row_16, row_17, row_18] at h
  have e : (((-2)*z^1 + (-1)*z^3 + (-1)*z^5 : ℝ)) = 0 := by linear_combination h - ((0 : ℝ)) * hz
  obtain ⟨⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩, a5, b5⟩ := powers h0 hz
  linarith

theorem two_3_9 (h0 : 0 < z) (hz : z ^ 6 = z ^ 2 + 4) : D z 18 18 * D z 3 9 - D z 18 9 * D z 3 18 ≠ 0 := by
  intro h; simp only [D, det, row_0, row_1, row_2, row_3, row_4, row_5, row_6, row_7, row_8, row_9, row_10, row_11, row_12, row_13, row_14, row_15, row_16, row_17, row_18] at h
  have e : (((-6)*z^1 + (-3)*z^3 + (-3)*z^5 : ℝ)) = 0 := by linear_combination h - ((-1)*z^1) * hz
  obtain ⟨⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩, a5, b5⟩ := powers h0 hz
  linarith

theorem one_3_14 (h0 : 0 < z) (hz : z ^ 6 = z ^ 2 + 4) : D z 3 14 ≠ 0 := by
  intro h; simp only [D, det, row_0, row_1, row_2, row_3, row_4, row_5, row_6, row_7, row_8, row_9, row_10, row_11, row_12, row_13, row_14, row_15, row_16, row_17, row_18] at h
  have e : (((1)*z^3 + (1)*z^5 : ℝ)) = 0 := by linear_combination h - ((0 : ℝ)) * hz
  obtain ⟨⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩, a5, b5⟩ := powers h0 hz
  linarith

theorem two_3_14 (h0 : 0 < z) (hz : z ^ 6 = z ^ 2 + 4) : D z 18 18 * D z 3 14 - D z 18 14 * D z 3 18 ≠ 0 := by
  intro h; simp only [D, det, row_0, row_1, row_2, row_3, row_4, row_5, row_6, row_7, row_8, row_9, row_10, row_11, row_12, row_13, row_14, row_15, row_16, row_17, row_18] at h
  have e : (((6)*z^1 + (1)*z^3 + (3)*z^5 : ℝ)) = 0 := by linear_combination h - ((1)*z^1) * hz
  obtain ⟨⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩, a5, b5⟩ := powers h0 hz
  linarith

theorem one_9_14 (h0 : 0 < z) (hz : z ^ 6 = z ^ 2 + 4) : D z 9 14 ≠ 0 := by
  intro h; simp only [D, det, row_0, row_1, row_2, row_3, row_4, row_5, row_6, row_7, row_8, row_9, row_10, row_11, row_12, row_13, row_14, row_15, row_16, row_17, row_18] at h
  have e : (((-8) + (-2)*z^2 + (-2)*z^4 : ℝ)) = 0 := by linear_combination h - ((-1)) * hz
  obtain ⟨⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩, a5, b5⟩ := powers h0 hz
  linarith

theorem two_9_14 (h0 : 0 < z) (hz : z ^ 6 = z ^ 2 + 4) : D z 18 18 * D z 9 14 - D z 18 14 * D z 9 18 ≠ 0 := by
  intro h; simp only [D, det, row_0, row_1, row_2, row_3, row_4, row_5, row_6, row_7, row_8, row_9, row_10, row_11, row_12, row_13, row_14, row_15, row_16, row_17, row_18] at h
  have e : (((-24) + (-14)*z^2 + (-10)*z^4 : ℝ)) = 0 := by linear_combination h - ((-5) + (-1)*z^2) * hz
  obtain ⟨⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩, a5, b5⟩ := powers h0 hz
  linarith

theorem three_4_0 (h0 : 0 < z) (hz : z ^ 6 = z ^ 2 + 4) : det z 4 5 0 ≠ 0 := by
  intro h; simp only [D, det, row_0, row_1, row_2, row_3, row_4, row_5, row_6, row_7, row_8, row_9, row_10, row_11, row_12, row_13, row_14, row_15, row_16, row_17, row_18] at h
  have e : (((4) + (4)*z^2 + (4)*z^4 : ℝ)) = 0 := by linear_combination h - ((0 : ℝ)) * hz
  obtain ⟨⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩, a5, b5⟩ := powers h0 hz
  linarith

theorem three_4_3 (h0 : 0 < z) (hz : z ^ 6 = z ^ 2 + 4) : det z 4 5 3 ≠ 0 := by
  intro h; simp only [D, det, row_0, row_1, row_2, row_3, row_4, row_5, row_6, row_7, row_8, row_9, row_10, row_11, row_12, row_13, row_14, row_15, row_16, row_17, row_18] at h
  have e : (((16) + (14)*z^2 + (6)*z^4 : ℝ)) = 0 := by linear_combination h - ((5) + (1)*z^2) * hz
  obtain ⟨⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩, a5, b5⟩ := powers h0 hz
  linarith

theorem three_4_9 (h0 : 0 < z) (hz : z ^ 6 = z ^ 2 + 4) : det z 4 5 9 ≠ 0 := by
  intro h; simp only [D, det, row_0, row_1, row_2, row_3, row_4, row_5, row_6, row_7, row_8, row_9, row_10, row_11, row_12, row_13, row_14, row_15, row_16, row_17, row_18] at h
  have e : (((-40)*z^1 + (-36)*z^3 + (-20)*z^5 : ℝ)) = 0 := by linear_combination h - ((-8)*z^1 + (-4)*z^3) * hz
  obtain ⟨⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩, a5, b5⟩ := powers h0 hz
  linarith

theorem three_4_14 (h0 : 0 < z) (hz : z ^ 6 = z ^ 2 + 4) : det z 4 5 14 ≠ 0 := by
  intro h; simp only [D, det, row_0, row_1, row_2, row_3, row_4, row_5, row_6, row_7, row_8, row_9, row_10, row_11, row_12, row_13, row_14, row_15, row_16, row_17, row_18] at h
  have e : (((40)*z^1 + (24)*z^3 + (16)*z^5 : ℝ)) = 0 := by linear_combination h - ((6)*z^1 + (2)*z^3) * hz
  obtain ⟨⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩, a5, b5⟩ := powers h0 hz
  linarith

theorem three_6_0 (h0 : 0 < z) (hz : z ^ 6 = z ^ 2 + 4) : det z 6 7 0 ≠ 0 := by
  intro h; simp only [D, det, row_0, row_1, row_2, row_3, row_4, row_5, row_6, row_7, row_8, row_9, row_10, row_11, row_12, row_13, row_14, row_15, row_16, row_17, row_18] at h
  have e : (((-9)*z^1 + (-8)*z^3 + (-3)*z^5 : ℝ)) = 0 := by linear_combination h - ((-2)*z^1 + (-1)*z^3) * hz
  obtain ⟨⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩, a5, b5⟩ := powers h0 hz
  linarith

theorem three_6_3 (h0 : 0 < z) (hz : z ^ 6 = z ^ 2 + 4) : det z 6 7 3 ≠ 0 := by
  intro h; simp only [D, det, row_0, row_1, row_2, row_3, row_4, row_5, row_6, row_7, row_8, row_9, row_10, row_11, row_12, row_13, row_14, row_15, row_16, row_17, row_18] at h
  have e : (((-10)*z^1 + (-8)*z^3 + (-6)*z^5 : ℝ)) = 0 := by linear_combination h - ((-3)*z^1 + (-2)*z^3 + (-1)*z^5) * hz
  obtain ⟨⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩, a5, b5⟩ := powers h0 hz
  linarith

theorem three_6_9 (h0 : 0 < z) (hz : z ^ 6 = z ^ 2 + 4) : det z 6 7 9 ≠ 0 := by
  intro h; simp only [D, det, row_0, row_1, row_2, row_3, row_4, row_5, row_6, row_7, row_8, row_9, row_10, row_11, row_12, row_13, row_14, row_15, row_16, row_17, row_18] at h
  have e : (((48) + (40)*z^2 + (24)*z^4 : ℝ)) = 0 := by linear_combination h - ((7) + (9)*z^2 + (3)*z^4 + (1)*z^6) * hz
  obtain ⟨⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩, a5, b5⟩ := powers h0 hz
  linarith

theorem three_6_14 (h0 : 0 < z) (hz : z ^ 6 = z ^ 2 + 4) : det z 6 7 14 ≠ 0 := by
  intro h; simp only [D, det, row_0, row_1, row_2, row_3, row_4, row_5, row_6, row_7, row_8, row_9, row_10, row_11, row_12, row_13, row_14, row_15, row_16, row_17, row_18] at h
  have e : (((-64) + (-48)*z^2 + (-32)*z^4 : ℝ)) = 0 := by linear_combination h - ((-11) + (-9)*z^2 + (-3)*z^4 + (-1)*z^6) * hz
  obtain ⟨⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩, a5, b5⟩ := powers h0 hz
  linarith

theorem four (h0 : 0 < z) (hz : z ^ 6 = z ^ 2 + 4) : D z 4 6 * D z 5 7 - D z 4 7 * D z 5 6 ≠ 0 := by
  intro h; simp only [D, det, row_0, row_1, row_2, row_3, row_4, row_5, row_6, row_7, row_8, row_9, row_10, row_11, row_12, row_13, row_14, row_15, row_16, row_17, row_18] at h
  have e : (((-504)*z^1 + (-416)*z^3 + (-232)*z^5 : ℝ)) = 0 := by linear_combination h - ((-108)*z^1 + (-68)*z^3 + (-22)*z^5 + (-14)*z^7 + (-2)*z^9 + (-2)*z^11) * hz
  obtain ⟨⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩, a5, b5⟩ := powers h0 hz
  linarith

theorem apart_0_2 (h0 : 0 < z) (hz : z ^ 6 = z ^ 2 + 4) : det z 0 1 2 ≠ 0 := by
  intro h; simp only [D, det, row_0, row_1, row_2, row_3, row_4, row_5, row_6, row_7, row_8, row_9, row_10, row_11, row_12, row_13, row_14, row_15, row_16, row_17, row_18] at h
  have e : (((-1) : ℝ)) = 0 := by linear_combination h - ((0 : ℝ)) * hz
  obtain ⟨⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩, a5, b5⟩ := powers h0 hz
  linarith

theorem apart_0_4 (h0 : 0 < z) (hz : z ^ 6 = z ^ 2 + 4) : det z 0 1 4 ≠ 0 := by
  intro h; simp only [D, det, row_0, row_1, row_2, row_3, row_4, row_5, row_6, row_7, row_8, row_9, row_10, row_11, row_12, row_13, row_14, row_15, row_16, row_17, row_18] at h
  have e : (((-2) + (-2)*z^2 : ℝ)) = 0 := by linear_combination h - ((0 : ℝ)) * hz
  obtain ⟨⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩, a5, b5⟩ := powers h0 hz
  linarith

theorem apart_0_6 (h0 : 0 < z) (hz : z ^ 6 = z ^ 2 + 4) : det z 0 1 6 ≠ 0 := by
  intro h; simp only [D, det, row_0, row_1, row_2, row_3, row_4, row_5, row_6, row_7, row_8, row_9, row_10, row_11, row_12, row_13, row_14, row_15, row_16, row_17, row_18] at h
  have e : (((1)*z^1 + (1)*z^5 : ℝ)) = 0 := by linear_combination h - ((0 : ℝ)) * hz
  obtain ⟨⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩, a5, b5⟩ := powers h0 hz
  linarith

theorem apart_2_4 (h0 : 0 < z) (hz : z ^ 6 = z ^ 2 + 4) : det z 2 3 4 ≠ 0 := by
  intro h; simp only [D, det, row_0, row_1, row_2, row_3, row_4, row_5, row_6, row_7, row_8, row_9, row_10, row_11, row_12, row_13, row_14, row_15, row_16, row_17, row_18] at h
  have e : (((1)*z^1 + (2)*z^3 + (1)*z^5 : ℝ)) = 0 := by linear_combination h - ((0 : ℝ)) * hz
  obtain ⟨⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩, a5, b5⟩ := powers h0 hz
  linarith

theorem apart_2_6 (h0 : 0 < z) (hz : z ^ 6 = z ^ 2 + 4) : det z 2 3 6 ≠ 0 := by
  intro h; simp only [D, det, row_0, row_1, row_2, row_3, row_4, row_5, row_6, row_7, row_8, row_9, row_10, row_11, row_12, row_13, row_14, row_15, row_16, row_17, row_18] at h
  have e : (((-2) + (-2)*z^2 : ℝ)) = 0 := by linear_combination h - ((-1)) * hz
  obtain ⟨⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩, a5, b5⟩ := powers h0 hz
  linarith

theorem apart_4_6 (h0 : 0 < z) (hz : z ^ 6 = z ^ 2 + 4) : det z 4 5 6 ≠ 0 := by
  intro h; simp only [D, det, row_0, row_1, row_2, row_3, row_4, row_5, row_6, row_7, row_8, row_9, row_10, row_11, row_12, row_13, row_14, row_15, row_16, row_17, row_18] at h
  have e : (((32) + (28)*z^2 + (12)*z^4 : ℝ)) = 0 := by linear_combination h - ((7) + (3)*z^2 + (1)*z^4 + (1)*z^6) * hz
  obtain ⟨⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩, a5, b5⟩ := powers h0 hz
  linarith

end ForcedZeroBound
