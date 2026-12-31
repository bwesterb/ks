import Turns.Main
import TurnsHarmonic.Statement

/-!
# The matrix part of the lens lemma

`R` orthogonal, 3 by 3, with the trace `1 + 2c`, `det R = 1`.  `quad_ge`: `xᵀ R x ≥ c |x|²`.  `quart_le`: the sum of the fourth powers
is at most `3 - 4 c² (1 - c²)` for `c ≥ 0`: inequality (2).  `diagonalise`: if `g(R) < 35/16`, after a permutation and signs of the
columns the diagonal entries are more than `1/√2`.
-/

open Matrix

namespace LensEstimate
open Turns (Orth)
open TurnsHarmonic (quart)

abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

/-- `g(R) = 35 (3 - ∑ R⁴)/8 = D - J(R)`, `D = 21/4`. -/
noncomputable def gg (R : Mat) : ℝ := 35 * (3 - quart R) / 8

lemma quart_nine (R : Mat) : quart R = R 0 0 ^ 4 + R 0 1 ^ 4 + R 0 2 ^ 4 + (R 1 0 ^ 4 + R 1 1 ^ 4 + R 1 2 ^ 4) +
    (R 2 0 ^ 4 + R 2 1 ^ 4 + R 2 2 ^ 4) := by unfold quart; simp only [Fin.sum_univ_three]

lemma rows {R : Mat} (h : Orth R) (i j : Fin 3) : R i 0 * R j 0 + R i 1 * R j 1 + R i 2 * R j 2 = if i = j then 1 else 0 := by
  have := congrFun (congrFun (mem_orthogonalGroup_iff _ _ |>.1 h) i) j
  simpa [mul_apply, Fin.sum_univ_three, one_apply] using this

lemma cols {R : Mat} (h : Orth R) (i j : Fin 3) : R 0 i * R 0 j + R 1 i * R 1 j + R 2 i * R 2 j = if i = j then 1 else 0 := by
  have := congrFun (congrFun (mem_orthogonalGroup_iff' _ _ |>.1 h) i) j
  simpa [mul_apply, Fin.sum_univ_three, one_apply] using this

/-- With `det R = 1` the cofactors are the entries. -/
lemma cof {R : Mat} (h : Orth R) (hd : R.det = 1) : adjugate R = Rᵀ := by
  have h1 : Rᵀ * R = 1 := mem_orthogonalGroup_iff' _ _ |>.1 h
  calc adjugate R = Rᵀ * R * adjugate R := by rw [h1, one_mul]
    _ = Rᵀ := by rw [mul_assoc, mul_adjugate, hd, one_smul, mul_one]

/-- `(1 + tr R)(2 xᵀRx - (tr R - 1) |x|²) = (x · w)²`, `w` the vector of the skew part. -/
theorem quad_id {R : Mat} (h : Orth R) (hd : R.det = 1) (x y z : ℝ) :
    (1 + (R 0 0 + R 1 1 + R 2 2)) * (2 * (x * (R 0 0 * x + R 0 1 * y + R 0 2 * z) + y * (R 1 0 * x + R 1 1 * y + R 1 2 * z) +
      z * (R 2 0 * x + R 2 1 * y + R 2 2 * z)) - (R 0 0 + R 1 1 + R 2 2 - 1) * (x ^ 2 + y ^ 2 + z ^ 2)) =
    (x * (R 2 1 - R 1 2) + y * (R 0 2 - R 2 0) + z * (R 1 0 - R 0 1)) ^ 2 := by
  have k := cof h hd
  rw [adjugate_fin_three] at k
  have c00 := congrFun (congrFun k 0) 0
  have c01 := congrFun (congrFun k 0) 1
  have c02 := congrFun (congrFun k 0) 2
  have c10 := congrFun (congrFun k 1) 0
  have c11 := congrFun (congrFun k 1) 1
  have c12 := congrFun (congrFun k 1) 2
  have c20 := congrFun (congrFun k 2) 0
  have c21 := congrFun (congrFun k 2) 1
  have c22 := congrFun (congrFun k 2) 2
  have r00 := rows h 0 0
  have r11 := rows h 1 1
  have r22 := rows h 2 2
  have r01 := rows h 0 1
  have r02 := rows h 0 2
  have r12 := rows h 1 2
  have s00 := cols h 0 0
  have s11 := cols h 1 1
  have s22 := cols h 2 2
  have s01 := cols h 0 1
  have s02 := cols h 0 2
  have s12 := cols h 1 2
  simp at c00 c01 c02 c10 c11 c12 c20 c21 c22 r00 r11 r22 r01 r02 r12 s00 s11 s22 s01 s02 s12
  generalize R 0 0 = a at *
  generalize R 0 1 = b at *
  generalize R 0 2 = c at *
  generalize R 1 0 = d at *
  generalize R 1 1 = e at *
  generalize R 1 2 = f at *
  generalize R 2 0 = g at *
  generalize R 2 1 = i at *
  generalize R 2 2 = j at *
  -- the coefficients of `x²`, `y²`, `z²`, `xy`, `xz`, `yz`
  have q0 : (i - f) ^ 2 = (1 + (a + e + j)) * (1 + a - e - j) := by
    linear_combination (-1 / 2 : ℝ) * (r00 + s00) + (1 / 2 : ℝ) * (r11 + r22 + s11 + s22) + 2 * c00
  have q1 : (c - g) ^ 2 = (1 + (a + e + j)) * (1 + e - a - j) := by
    linear_combination (-1 / 2 : ℝ) * (r11 + s11) + (1 / 2 : ℝ) * (r00 + r22 + s00 + s22) + 2 * c11
  have q2 : (d - b) ^ 2 = (1 + (a + e + j)) * (1 + j - a - e) := by
    linear_combination (-1 / 2 : ℝ) * (r22 + s22) + (1 / 2 : ℝ) * (r00 + r11 + s00 + s11) + 2 * c22
  have q01 : (i - f) * (c - g) = (1 + (a + e + j)) * (b + d) := by
    linear_combination c01 + c10 - s01 - r01
  have q02 : (i - f) * (d - b) = (1 + (a + e + j)) * (c + g) := by
    linear_combination c02 + c20 - s02 - r02
  have q12 : (c - g) * (d - b) = (1 + (a + e + j)) * (f + i) := by
    linear_combination c12 + c21 - s12 - r12
  linear_combination -(x ^ 2) * q0 - y ^ 2 * q1 - z ^ 2 * q2 - 2 * x * y * q01 - 2 * x * z * q02 - 2 * y * z * q12

/-- **`xᵀ R x ≥ c |x|²`**, `tr R = 1 + 2c`. -/
theorem quad_ge {R : Mat} (h : Orth R) (hd : R.det = 1) (ht : -1 < R 0 0 + R 1 1 + R 2 2) (x y z : ℝ) :
    (R 0 0 + R 1 1 + R 2 2 - 1) / 2 * (x ^ 2 + y ^ 2 + z ^ 2) ≤
      x * (R 0 0 * x + R 0 1 * y + R 0 2 * z) + y * (R 1 0 * x + R 1 1 * y + R 1 2 * z) + z * (R 2 0 * x + R 2 1 * y + R 2 2 * z) := by
  have k := quad_id h hd x y z
  have := nonneg_of_mul_nonneg_right (k ▸ sq_nonneg _) (by linarith : 0 < 1 + (R 0 0 + R 1 1 + R 2 2))
  linarith

lemma entry_sq_le {R : Mat} (h : Orth R) (i j : Fin 3) : R i j ^ 2 ≤ 1 := by
  have := rows h i i
  simp only [ite_true] at this
  have h0 := sq_nonneg (R i 0); have h1 := sq_nonneg (R i 1); have h2 := sq_nonneg (R i 2)
  fin_cases j
  · show R i 0 ^ 2 ≤ 1; nlinarith
  · show R i 1 ^ 2 ≤ 1; nlinarith
  · show R i 2 ^ 2 ≤ 1; nlinarith

lemma entry_le {R : Mat} (h : Orth R) (i j : Fin 3) : R i j ≤ 1 := (abs_le.1 (sq_le_one_iff_abs_le_one _ |>.1 (entry_sq_le h i j))).2

/-- A trace above 1 belongs to a rotation. -/
theorem det_of_trace {R : Mat} (h : Orth R) (ht : 1 < R 0 0 + R 1 1 + R 2 2) : R.det = 1 := by
  have h2 : R.det * R.det = 1 := by
    have := congrArg Matrix.det (mem_orthogonalGroup_iff _ _ |>.1 h)
    rwa [det_mul, det_transpose, det_one] at this
  rcases mul_self_eq_one_iff.1 h2 with h1 | h1
  · exact h1
  · exfalso
    have hn : Orth (-R) := by
      rw [Orth, mem_orthogonalGroup_iff] at h ⊢
      simpa using h
    have dn : (-R).det = 1 := by rw [det_neg, h1]; norm_num
    have k := quad_id hn dn
    have k0 := k 1 0 0
    have k1 := k 0 1 0
    have k2 := k 0 0 1
    simp only [Matrix.neg_apply] at k0 k1 k2
    have a := (entry_sq_le h 0 0); have b := (entry_sq_le h 1 1); have c := (entry_sq_le h 2 2)
    have s : (1 - (R 0 0 + R 1 1 + R 2 2)) * (3 + (R 0 0 + R 1 1 + R 2 2)) =
      (-R 2 1 - -R 1 2) ^ 2 + (-R 0 2 - -R 2 0) ^ 2 + (-R 1 0 - -R 0 1) ^ 2 := by linear_combination k0 + k1 + k2
    have : (1 - (R 0 0 + R 1 1 + R 2 2)) * (3 + (R 0 0 + R 1 1 + R 2 2)) < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
    nlinarith [sq_nonneg (-R 2 1 - -R 1 2), sq_nonneg (-R 0 2 - -R 2 0), sq_nonneg (-R 1 0 - -R 0 1)]

/-- The convexity step: `m⁴ - s² m²` between `c` and 1 lies below the chord, `s² = 1 - c²`. -/
lemma chord {c m : ℝ} (c0 : 0 ≤ c) (h1 : c ≤ m) (h2 : m ≤ 1) :
    (1 - c) * (m ^ 4 - (1 - c ^ 2) * m ^ 2) ≤ (1 - m) * (c ^ 4 - (1 - c ^ 2) * c ^ 2) + (m - c) * c ^ 2 := by
  have : 0 ≤ (1 - c) * ((m - c) * (1 - m) * (m ^ 2 + m * (1 + c) + c + 2 * c ^ 2)) := by
    have := sub_nonneg.2 h1; have := sub_nonneg.2 h2; have := c0.trans h1; have : 0 ≤ 1 - c := by linarith
    positivity
  linarith

/-- **Inequality (2)**, for every rotation with `c ≥ 0`: `∑ R⁴ ≤ 3 - 4 c² s²`. -/
theorem quart_le {R : Mat} (h : Orth R) (hd : R.det = 1) {c : ℝ} (hc : R 0 0 + R 1 1 + R 2 2 = 1 + 2 * c) (c0 : 0 ≤ c) :
    quart R ≤ 3 - 4 * c ^ 2 * (1 - c ^ 2) := by
  have q := quad_ge h hd (by linarith)
  rw [hc] at q
  have m0 := q 1 0 0
  have m1 := q 0 1 0
  have m2 := q 0 0 1
  norm_num at m0 m1 m2
  have a := entry_sq_le h 0 0; have b := entry_sq_le h 1 1; have e := entry_sq_le h 2 2
  have a1 : R 0 0 ≤ 1 := by nlinarith
  have b1 : R 1 1 ≤ 1 := by nlinarith
  have e1 : R 2 2 ≤ 1 := by nlinarith
  have c1 : c ≤ 1 := by linarith
  have r0 := rows h 0 0; have r1 := rows h 1 1; have r2 := rows h 2 2
  simp only [ite_true] at r0 r1 r2
  -- the entries off the diagonal
  have off : ∀ x m y w : ℝ, x * x + m * m + y * y = 1 → w = c → w ≤ m → x ^ 4 + y ^ 4 ≤ (1 - c ^ 2) * (1 - m ^ 2) := by
    rintro x m y w h rfl hm
    have x2 : x ^ 2 ≤ 1 - w ^ 2 := by nlinarith [sq_nonneg y]
    have y2 : y ^ 2 ≤ 1 - w ^ 2 := by nlinarith [sq_nonneg x]
    nlinarith [mul_le_mul_of_nonneg_right x2 (sq_nonneg x), mul_le_mul_of_nonneg_right y2 (sq_nonneg y)]
  have o0 := off (R 0 1) (R 0 0) (R 0 2) c (by linarith) rfl m0
  have o1 := off (R 1 0) (R 1 1) (R 1 2) c (by linarith) rfl m1
  have o2 := off (R 2 0) (R 2 2) (R 2 1) c (by linarith) rfl m2
  rw [quart_nine]
  rcases c1.eq_or_lt with c1 | c1
  · have : ∀ m : ℝ, c ≤ m → m ≤ 1 → m = 1 := fun m h1 h2 => le_antisymm h2 (c1 ▸ h1)
    rw [this _ m0 a1] at o0 ⊢; rw [this _ m1 b1] at o1 ⊢; rw [this _ m2 e1] at o2 ⊢
    rw [c1] at *; linarith
  · have k0 := chord c0 m0 a1
    have k1 := chord c0 m1 b1
    have k2 := chord c0 m2 e1
    have key : (1 - c) * ((R 0 0 ^ 4 - (1 - c ^ 2) * R 0 0 ^ 2) + (R 1 1 ^ 4 - (1 - c ^ 2) * R 1 1 ^ 2) +
        (R 2 2 ^ 4 - (1 - c ^ 2) * R 2 2 ^ 2)) ≤ (1 - c) * (2 * (c ^ 4 - (1 - c ^ 2) * c ^ 2) + c ^ 2) := by
      refine le_trans (by linarith [k0, k1, k2]) (le_of_eq (?_ : (1 - R 0 0) * (c ^ 4 - (1 - c ^ 2) * c ^ 2) + (R 0 0 - c) * c ^ 2 +
        ((1 - R 1 1) * (c ^ 4 - (1 - c ^ 2) * c ^ 2) + (R 1 1 - c) * c ^ 2) +
        ((1 - R 2 2) * (c ^ 4 - (1 - c ^ 2) * c ^ 2) + (R 2 2 - c) * c ^ 2) = _))
      linear_combination (c ^ 2 - (c ^ 4 - (1 - c ^ 2) * c ^ 2)) * hc
    have := le_of_mul_le_mul_left key (by linarith : 0 < 1 - c)
    linarith

/-- (2) in terms of `g`. -/
theorem gg_ge {R : Mat} (h : Orth R) (hd : R.det = 1) {c : ℝ} (hc : R 0 0 + R 1 1 + R 2 2 = 1 + 2 * c) (c0 : 0 ≤ c) :
    35 / 2 * (c ^ 2 * (1 - c ^ 2)) ≤ gg R := by
  have := quart_le h hd hc c0
  unfold gg; linarith

/-- **The large entries.**  If `g(R) < 35/16`, every row has an entry with a square above `1/2`, in different columns. -/
theorem diagonalise {R : Mat} (h : Orth R) (hg : gg R < 35 / 16) : ∃ π : Equiv.Perm (Fin 3), ∀ i, 1 / 2 < R i (π i) ^ 2 := by
  have row : ∀ i, R i 0 ^ 2 + R i 1 ^ 2 + R i 2 ^ 2 = 1 := fun i => by
    have := rows h i i; simp only [ite_true] at this; linarith
  have n0 : ∀ i j, 0 ≤ R i j ^ 2 * (1 - R i j ^ 2) := fun i j => mul_nonneg (sq_nonneg _) (sub_nonneg.2 (entry_sq_le h i j))
  have tot : ∑ i, ∑ j, R i j ^ 2 * (1 - R i j ^ 2) < 1 / 2 := by
    have : ∑ i, ∑ j, R i j ^ 2 * (1 - R i j ^ 2) = 3 - quart R := by
      rw [quart_nine]; simp only [Fin.sum_univ_three]
      linear_combination row 0 + row 1 + row 2
    rw [this]; unfold gg at hg; linarith
  have ex : ∀ i, ∃ j, 1 / 2 < R i j ^ 2 := by
    intro i
    by_contra hn
    push Not at hn
    have : (1:ℝ) / 2 ≤ ∑ j, R i j ^ 2 * (1 - R i j ^ 2) := by
      have k : ∀ j, R i j ^ 2 / 2 ≤ R i j ^ 2 * (1 - R i j ^ 2) := fun j => by
        have := hn j; nlinarith [sq_nonneg (R i j)]
      have := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => k j
      rw [← Finset.sum_div, Fin.sum_univ_three (fun j => R i j ^ 2), row i] at this
      exact this
    have := Finset.single_le_sum (f := fun i => ∑ j, R i j ^ 2 * (1 - R i j ^ 2)) (fun i _ => Finset.sum_nonneg fun j _ => n0 i j)
      (Finset.mem_univ i)
    linarith
  choose f hf using ex
  have inj : Function.Injective f := by
    intro i j e
    by_contra ne
    have hi := hf i; have hj := hf j
    rw [← e] at hj
    have c := cols h (f i) (f i)
    simp only [ite_true] at c
    have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => R k (f i) ^ 2) (Finset.subset_univ {i, j}) fun _ _ _ => sq_nonneg _
    rw [Finset.sum_pair ne, Fin.sum_univ_three] at this
    linarith
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 inj), hf⟩

end LensEstimate
