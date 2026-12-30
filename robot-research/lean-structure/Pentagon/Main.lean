import Pentagon.Overlap

/-! The theorems of `Statement.lean`. -/

namespace Pentagon

theorem fourInARow : FourInARow := fun r h i => by rw [mul_comm]; exact h.tup.four i

theorem product : Product := fun _ h i => ⟨h.tup.prod i, h.tup.prod'⟩

theorem defectLe : DefectLe := fun _ h i => h.tup.defect_le i

theorem defectEq : DefectEq := fun _ h i h0 h1 => h.tup.defect_eq_iff i h0 h1

theorem tangentH : TangentH := fun _ h i _ h0 _ => h.tup.tangentH i h0

theorem twoTangents : TwoTangents := fun r h i => by
  have a := h.tup.tangentH i (t := 1) zero_le_one
  have b := h.tup.tangentH i (t := 0) le_rfl
  norm_num at a b
  constructor <;> linarith

theorem leastSum : LeastSum := by
  refine ⟨⟨?_, ?_⟩, fun r h => h.tup.sum_ge⟩
  · have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have g : 0 ≤ √5 := Real.sqrt_nonneg _
    have p0 : 0 < (1 + √5) / 2 := by positivity
    have e : ((1 + √5) / 2) ^ 2 = 1 + (1 + √5) / 2 := by linear_combination h5 / 4
    obtain ⟨r, a, b, c⟩ := exists_ring p0 p0
    refine ⟨r, a, b, ?_⟩
    rw [c]
    have k : (3 - √5) / 2 = 1 / (1 + (1 + √5) / 2) := by
      rw [eq_div_iff (by positivity)]; linear_combination -h5 / 4
    rw [k]
    generalize (1 + √5) / 2 = f at *
    have : ∀ i, pt f f i = 1 / (1 + f) := by
      intro i
      have : surf f f i = f := by
        fin_cases i
        · rfl
        · rfl
        · show (1 + f) / f = f
          rw [div_eq_iff p0.ne']; linarith
        · show (1 + f + f) / (f * f) = f
          rw [div_eq_iff (mul_pos p0 p0).ne']; linear_combination (-f - 1) * e
        · show (1 + f) / f = f
          rw [div_eq_iff p0.ne']; linarith
      rw [pt, this]
    simp [this]
  · rintro _ ⟨r, h, -, rfl⟩; exact h.tup.sum_ge

theorem param : Param := by
  ext x
  rw [genuine_iff]
  constructor
  · rintro ⟨h, hD⟩
    exact ⟨_, _, div_pos (h.wt_pos hD 0) hD, div_pos (h.wt_pos hD 1) hD, fun i => congrFun (h.eq_pt hD) i⟩
  · rintro ⟨p, q, hp, hq, h⟩
    obtain rfl : x = pt p q := funext h
    exact ⟨pt_tup hp hq, (pt_tup hp hq).defect_pos (pt_lt hp hq)⟩

theorem tangent : Tangent := fun _ h i _ _ hp hq => h.tup.tan i hp hq

theorem tangent2 : Tangent2 := fun _ h i _ ht => h.tup.tan2 i ht

end Pentagon
