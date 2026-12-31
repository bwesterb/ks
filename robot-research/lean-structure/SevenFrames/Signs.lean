import SevenFrames.Logs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The matrix between two bases (math-model 057e, sections 1 and 3), in readable form

`R` is an orthogonal 3 by 3 matrix (`R * Rᵀ = 1`), the matrix `Aᵀ B` of the text for two bases `A`, `B` of unit vectors.
-/

open Matrix

namespace SevenFrames

/-- Every entry of an orthogonal matrix is, up to one common sign, its complementary minor. -/
theorem entry_eq_minor {R : Matrix (Fin 3) (Fin 3) ℝ} (h : R * Rᵀ = 1) : (R.det = 1 ∨ R.det = -1) ∧
    ∀ a b, R a b = R.det * R.adjugate b a := by
  have hd : R.det * R.det = 1 := by
    have := congrArg Matrix.det h
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
  refine ⟨mul_self_eq_one_iff.1 hd, fun a b => ?_⟩
  have h1 : R.adjugate = R.det • Rᵀ := by
    calc R.adjugate = R.adjugate * (R * Rᵀ) := by rw [h, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
  rw [h1, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul, ← mul_assoc, hd, one_mul]

/-- **Section 1, signs for two disjoint bases in contact** (the contact is moved to the entry `0, 0`; the other entries are not 0): the
products that do not depend on the signs of the rows and columns are negative, as in the matrix `0 + +, + + -, + - +`. -/
theorem contact_signs {R : Matrix (Fin 3) (Fin 3) ℝ} (h : R * Rᵀ = 1) (h0 : R 0 0 = 0)
    (hne : ∀ a b, ¬(a = 0 ∧ b = 0) → R a b ≠ 0) :
    R 0 1 * R 0 2 * (R 1 1 * R 1 2) < 0 ∧ R 0 1 * R 0 2 * (R 2 1 * R 2 2) < 0 ∧
      R 1 0 * R 2 0 * (R 1 1 * R 2 1) < 0 ∧ R 1 0 * R 2 0 * (R 1 2 * R 2 2) < 0 := by
  have h' : Rᵀ * R = 1 := mul_eq_one_comm.1 h
  have r1 := congrFun (congrFun h 0) 1
  have r2 := congrFun (congrFun h 0) 2
  have c1 := congrFun (congrFun h' 0) 1
  have c2 := congrFun (congrFun h' 0) 2
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.one_apply, h0] at r1 r2 c1 c2
  norm_num at r1 r2 c1 c2
  have p : ∀ x y : ℝ, x ≠ 0 → x + y = 0 → x * y < 0 := fun x y hx e => by
    have : y = -x := by linarith
    rw [this]; have := mul_self_pos.2 hx; linarith
  have n := fun a b hab => hne a b hab
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := p _ _ (mul_ne_zero (n 0 1 (by decide)) (n 1 1 (by decide))) r1; linarith
  · have := p _ _ (mul_ne_zero (n 0 1 (by decide)) (n 2 1 (by decide))) r2; linarith
  · have := p _ _ (mul_ne_zero (n 1 0 (by decide)) (n 1 1 (by decide))) c1; linarith
  · have := p _ _ (mul_ne_zero (n 1 0 (by decide)) (n 1 2 (by decide))) c2; linarith

/-- **Section 1, two bases with a common ray** (at the entry `0, 0`): the entry is 1 or -1, the rest of its row and column is 0, and the
product of the four other entries is not positive (negative if they are not 0). -/
theorem shared_signs {R : Matrix (Fin 3) (Fin 3) ℝ} (h : R * Rᵀ = 1) (h1 : R 0 1 = 0) (h2 : R 0 2 = 0) :
    (R 0 0 = 1 ∨ R 0 0 = -1) ∧ R 1 0 = 0 ∧ R 2 0 = 0 ∧ R 1 1 * R 1 2 * (R 2 1 * R 2 2) = -(R 1 1 * R 2 1) ^ 2 ∧
      |R 1 1| = |R 2 2| ∧ |R 1 2| = |R 2 1| := by
  have r0 := congrFun (congrFun h 0) 0
  have r1 := congrFun (congrFun h 0) 1
  have r2 := congrFun (congrFun h 0) 2
  have r3 := congrFun (congrFun h 1) 2
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.one_apply, h1, h2] at r0 r1 r2 r3
  norm_num at r0 r1 r2 r3
  have hs := mul_self_eq_one_iff.1 r0
  have n0 : R 0 0 ≠ 0 := by rcases hs with h | h <;> rw [h] <;> norm_num
  have e1 : R 1 0 = 0 := by rcases r1 with h | h; exacts [absurd h n0, h]
  have e2 : R 2 0 = 0 := by rcases r2 with h | h; exacts [absurd h n0, h]
  rw [e1, zero_mul, zero_add] at r3
  obtain ⟨hd, hm⟩ := entry_eq_minor h
  have m1 := hm 1 1
  have m2 := hm 1 2
  rw [Matrix.adjugate_fin_three] at m1 m2
  simp [h1, h2, e1, e2] at m1 m2
  refine ⟨hs, e1, e2, by linear_combination (R 1 1 * R 2 1) * r3, ?_, ?_⟩
  · rw [m1]; rcases hd with h | h <;> rcases hs with h' | h' <;> rw [h, h'] <;> simp
  · rw [m2]; rcases hd with h | h <;> rcases hs with h' | h' <;> rw [h, h'] <;> simp

/-- **Section 3**: with the zero at the entry `0, 0`, the cost `-log |R p q|` of an entry outside its row and column is the sum of the two
costs `x` (the other row, column 0) and `y` (row 0, the other column). -/
theorem contact_costs {R : Matrix (Fin 3) (Fin 3) ℝ} (h : R * Rᵀ = 1) (h0 : R 0 0 = 0)
    (hne : ∀ a b, ¬(a = 0 ∧ b = 0) → R a b ≠ 0) :
    cost (R 1 1) = cost (R 2 0) + cost (R 0 2) ∧ cost (R 1 2) = cost (R 2 0) + cost (R 0 1) ∧
      cost (R 2 1) = cost (R 1 0) + cost (R 0 2) ∧ cost (R 2 2) = cost (R 1 0) + cost (R 0 1) := by
  obtain ⟨hd, hm⟩ := entry_eq_minor h
  have m1 := hm 1 1
  have m2 := hm 1 2
  have m3 := hm 2 1
  have m4 := hm 2 2
  rw [Matrix.adjugate_fin_three] at m1 m2 m3 m4
  simp [h0] at m1 m2 m3 m4
  have n10 := hne 1 0 (by decide)
  have n20 := hne 2 0 (by decide)
  have n01 := hne 0 1 (by decide)
  have n02 := hne 0 2 (by decide)
  have key : ∀ x y z : ℝ, y ≠ 0 → z ≠ 0 → (x = y * z ∨ x = -(y * z)) → cost x = cost y + cost z := by
    rintro x y z hy hz (rfl | rfl)
    · exact cost_mul hy hz
    · rw [cost_neg]; exact cost_mul hy hz
  refine ⟨key _ _ _ n20 n02 ?_, key _ _ _ n20 n01 ?_, key _ _ _ n10 n02 ?_, key _ _ _ n10 n01 ?_⟩
  · rw [m1]; rcases hd with h | h <;> rw [h] <;> [right; left] <;> ring
  · rw [m2]; rcases hd with h | h <;> rw [h] <;> [left; right] <;> ring
  · rw [m3]; rcases hd with h | h <;> rw [h] <;> [left; right] <;> ring
  · rw [m4]; rcases hd with h | h <;> rw [h] <;> [right; left] <;> ring

/-- The sign patterns of the text: a sign (`true`: plus) for each entry; the entry `0, 0` is not used. -/
def signPattern (s : Fin 3 → Fin 3 → Bool) : Bool :=
  s 0 0 && (s 0 1 ^^ s 0 2 ^^ s 1 1 ^^ s 1 2) && (s 0 1 ^^ s 0 2 ^^ s 2 1 ^^ s 2 2) &&
    (s 1 0 ^^ s 2 0 ^^ s 1 1 ^^ s 2 1) && (s 1 0 ^^ s 2 0 ^^ s 1 2 ^^ s 2 2)

/-- **There are 32 sign patterns** for a contact at a given entry. -/
theorem count_contact : ((List.range 256).filter fun n => signPattern fun a b => n.testBit (3 * a + b - 1) || (a = 0 && b = 0)).length = 32 := by
  decide +kernel

/-- **There are 16 sign patterns** for a common ray at a given entry: five signs, the product of the last four is negative. -/
theorem count_shared : ((List.range 32).filter fun n => n.testBit 1 ^^ n.testBit 2 ^^ n.testBit 3 ^^ n.testBit 4).length = 16 := by
  decide +kernel

/-- **The test for a scalar equation**: if a sum of three terms equals `t` and some of the four numbers is not 0, then among the
three terms and `-t` both signs occur. -/
theorem both_signs {a b c t : ℝ} (h : a + b + c = t) (hn : ¬(a = 0 ∧ b = 0 ∧ c = 0 ∧ t = 0)) :
    (0 < a ∨ 0 < b ∨ 0 < c ∨ 0 < -t) ∧ (a < 0 ∨ b < 0 ∨ c < 0 ∨ -t < 0) := by
  constructor
  · by_contra hc
    simp only [not_or, not_lt] at hc
    exact hn ⟨by linarith, by linarith, by linarith, by linarith⟩
  · by_contra hc
    simp only [not_or, not_lt] at hc
    exact hn ⟨by linarith, by linarith, by linarith, by linarith⟩

end SevenFrames
