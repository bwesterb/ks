import TurnsHarmonic.Statement
import Turns.Main

/-!
# The joint bound for the turns and the fourth harmonic at one orthogonal matrix

`J R = (35 ∑ (R i j)⁴ - 63)/8`.  For an orthogonal matrix, `V + J/25 ≤ 1/4`, where `V` is the sum of
the positive parts of `1/3 - L`.  A proof by hand in place of the subdivision of the text:
at an entry with `L < 1/3`, of absolute value `a` and with imbalances `d, e`, `2 t² = d² + e²`,
`∑ (R i j)⁴ ≤ 5/4 - a²/8 + 33/20 t²`.
-/

open Matrix

namespace TurnsHarmonic

open Turns

variable {R : Matrix (Fin 3) (Fin 3) ℝ}

theorem quart_perm (e f : Equiv.Perm (Fin 3)) : quart (R.submatrix e f) = quart R := by
  unfold quart
  simp only [submatrix_apply]
  rw [Equiv.sum_comp e fun i => ∑ j, R i (f j) ^ 4]
  exact Finset.sum_congr rfl fun i _ => Equiv.sum_comp f fun j => R i j ^ 4

theorem quart_le (hR : Orth R) : quart R ≤ 3 := by
  have : ∀ i, ∑ j, R i j ^ 4 ≤ 1 := by
    intro i
    have h := row_sq hR i 0
    simp only [zero_add] at h
    rw [Fin.sum_univ_three]
    nlinarith [mul_nonneg (sq_nonneg (R i 0)) (sq_nonneg (R i 1)), mul_nonneg (sq_nonneg (R i 0)) (sq_nonneg (R i 2)),
      mul_nonneg (sq_nonneg (R i 1)) (sq_nonneg (R i 2))]
  unfold quart
  rw [Fin.sum_univ_three]
  linarith [this 0, this 1, this 2]

/-- The scalar bound behind `quart_active`. -/
theorem G_le {a u : ℝ} (_ha : 0 ≤ a) (hu : 0 ≤ u) (h : 2 * a ^ 2 + 209 / 200 * u ≤ 1 / 3) :
    (a ^ 2) ^ 2 + (1 - a ^ 2) ^ 2 * (1 + u) + (1 + (a ^ 2) ^ 2) * (1 + u) ^ 2 / 4 + 3 / 2 * a ^ 2 * (1 - u) ^ 2
      + a * (1 + a ^ 2) * u ≤ 5 / 4 - a ^ 2 / 8 + 33 / 20 * u := by
  obtain ⟨A, hA⟩ : ∃ A, A = a ^ 2 := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hA1 : A ≤ 1 / 6 := by rw [hA]; linarith
  have hu1 : u ≤ 8 / 25 := by nlinarith
  have hau : 0 ≤ A * u := mul_nonneg hA0 hu
  -- `a ≤ 1/20 + 5 a²`
  have h1 : a ≤ 1 / 20 + 5 * A := by rw [hA]; nlinarith [sq_nonneg (a - 1 / 10)]
  have h2 : a * (1 + A) * u ≤ (1 / 20 + 5 * A) * (1 + A) * u := by gcongr
  rw [← hA] at h ⊢
  refine (add_le_add_right h2 _).trans ?_
  have k1 : A * A ≤ A / 6 := by nlinarith
  have k2 : A * u * u ≤ A * u * (8 / 25) := by gcongr
  have k3 : u * u ≤ u * (8 / 25) := by gcongr
  have k4 : A * A * u ≤ A / 6 * u := by gcongr
  have k5 : A * A * (u * u) ≤ A / 6 * (u * (8 / 25)) := by gcongr
  nlinarith

/-- The identity for the sum of the fourth powers, at the entry `0 0`. -/
theorem quart_formula (hR : Orth R) (hn : R 0 0 ^ 2 < 1) :
    quart R ≤ (R 0 0 ^ 2) ^ 2 + (1 - R 0 0 ^ 2) ^ 2 * (1 + tt R 0 0 ^ 2)
      + (1 + (R 0 0 ^ 2) ^ 2) * (1 + tt R 0 0 ^ 2) ^ 2 / 4 + 3 / 2 * R 0 0 ^ 2 * (1 - tt R 0 0 ^ 2) ^ 2
      + |R 0 0| * (1 + R 0 0 ^ 2) * tt R 0 0 ^ 2 := by
  obtain ⟨σ, hσ, hA⟩ := cofactors hR
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have r0 := row_sq hR 0 0
  have k0 := col_sq hR 0 0
  have T := tt_sq (R := R) 0 0
  rw [rowImb, colImb, div_pow, div_pow, sq_abs, sq_abs] at T
  rw [adjugate_fin_three] at hA
  have o11 := congrFun (congrFun hA 1) 1
  have o12 := congrFun (congrFun hA 1) 2
  have o21 := congrFun (congrFun hA 2) 1
  have o22 := congrFun (congrFun hA 2) 2
  have q1 := col_sq hR 1 0
  have hR' := (mem_orthogonalGroup_iff _ _).1 hR
  have p1 := congrFun (congrFun hR' 0) 1
  have p2 := congrFun (congrFun hR' 0) 2
  simp [Matrix.smul_apply, mul_apply, Fin.sum_univ_three] at r0 k0 T o11 o12 o21 o22 p1 p2
  have hQ : quart R = R 0 0 ^ 4 + R 0 1 ^ 4 + R 0 2 ^ 4 + (R 1 0 ^ 4 + R 1 1 ^ 4 + R 1 2 ^ 4)
      + (R 2 0 ^ 4 + R 2 1 ^ 4 + R 2 2 ^ 4) := by
    unfold quart; simp only [Fin.sum_univ_three]
  rw [hQ]
  clear hQ hA hR' q1 hR
  generalize tt R 0 0 = t at *
  generalize R 0 0 = a at *
  generalize R 0 1 = v1 at *
  generalize R 0 2 = v2 at *
  generalize R 1 0 = w1 at *
  generalize R 2 0 = w2 at *
  generalize R 1 1 = m11 at *
  generalize R 1 2 = m12 at *
  generalize R 2 1 = m21 at *
  generalize R 2 2 = m22 at *
  have hn0 : 0 < 1 - a ^ 2 := by linarith
  -- the opposite entries
  have e11 : (1 - a ^ 2) * m11 = -(a * v1 * w1) - σ * (v2 * w2) := by
    linear_combination (-m11) * hσ2 - σ * o11 - a * o22
  have e22 : (1 - a ^ 2) * m22 = -(a * v2 * w2) - σ * (v1 * w1) := by
    linear_combination (-m22) * hσ2 - σ * o22 - a * o11
  have e12 : (1 - a ^ 2) * m12 = -(a * v2 * w1) + σ * (v1 * w2) := by
    linear_combination (-m12) * hσ2 - σ * o21 + a * o12
  have e21 : (1 - a ^ 2) * m21 = -(a * v1 * w2) + σ * (v2 * w1) := by
    linear_combination (-m21) * hσ2 - σ * o12 + a * o21
  clear o11 o12 o21 o22 p1 p2
  obtain ⟨n, hnd⟩ : ∃ n, n = 1 - a ^ 2 := ⟨_, rfl⟩
  rw [← hnd] at hn0 e11 e12 e21 e22 T ⊢
  obtain ⟨D, hD⟩ : ∃ D, D = (v1 ^ 2 - v2 ^ 2) / n := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = (w1 ^ 2 - w2 ^ 2) / n := ⟨_, rfl⟩
  have hD' : v1 ^ 2 - v2 ^ 2 = D * n := by rw [hD]; field_simp
  have hF' : w1 ^ 2 - w2 ^ 2 = F * n := by rw [hF]; field_simp
  have T' : 2 * t ^ 2 = D ^ 2 + F ^ 2 := by rw [T, hD, hF, div_pow, div_pow]
  have a1 : v1 ^ 2 = n * (1 + D) / 2 := by linarith
  have a2 : v2 ^ 2 = n * (1 - D) / 2 := by linarith
  have b1 : w1 ^ 2 = n * (1 + F) / 2 := by linarith
  have b2 : w2 ^ 2 = n * (1 - F) / 2 := by linarith
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = 4 * (v1 * v2 * w1 * w2) / n ^ 2 := ⟨_, rfl⟩
  have hZ' : 4 * (v1 * v2 * w1 * w2) = Z * n ^ 2 := by rw [hZ]; field_simp
  have pD : 0 ≤ 1 - D ^ 2 := by
    have : 0 ≤ v1 ^ 2 * v2 ^ 2 := by positivity
    rw [a1, a2] at this
    have h2 : 0 ≤ (n ^ 2 / 4) * (1 - D ^ 2) := by linarith
    exact nonneg_of_mul_nonneg_right h2 (by positivity)
  have pF : 0 ≤ 1 - F ^ 2 := by
    have : 0 ≤ w1 ^ 2 * w2 ^ 2 := by positivity
    rw [b1, b2] at this
    have h2 : 0 ≤ (n ^ 2 / 4) * (1 - F ^ 2) := by linarith
    exact nonneg_of_mul_nonneg_right h2 (by positivity)
  have Z2 : Z ^ 2 = (1 - D ^ 2) * (1 - F ^ 2) := by
    have h1 : (Z * n ^ 2) ^ 2 = 16 * (v1 ^ 2 * v2 ^ 2 * (w1 ^ 2 * w2 ^ 2)) := by rw [← hZ']; ring
    rw [a1, a2, b1, b2] at h1
    have h2 : n ^ 4 * (Z ^ 2 - (1 - D ^ 2) * (1 - F ^ 2)) = 0 := by linear_combination h1
    have := (mul_eq_zero.1 h2).resolve_left (by positivity)
    linarith
  have key : n ^ 4 * (m11 ^ 4 + m12 ^ 4 + m21 ^ 4 + m22 ^ 4) =
      n ^ 4 * ((1 + a ^ 4) * (1 + D ^ 2) * (1 + F ^ 2) / 4 + 3 / 2 * a ^ 2 * ((1 - D ^ 2) * (1 - F ^ 2))
        + a * (1 + a ^ 2) * σ * Z * D * F) := by
    have h1 : n ^ 4 * (m11 ^ 4 + m12 ^ 4 + m21 ^ 4 + m22 ^ 4) =
        (n * m11) ^ 4 + (n * m12) ^ 4 + (n * m21) ^ 4 + (n * m22) ^ 4 := by ring
    have s4 : σ ^ 4 = 1 := by rw [show σ ^ 4 = (σ ^ 2) ^ 2 by ring, hσ2]; norm_num
    have s3 : σ ^ 3 = σ := by rw [show σ ^ 3 = σ ^ 2 * σ by ring, hσ2]; ring
    have h2 : (n * m11) ^ 4 + (n * m12) ^ 4 + (n * m21) ^ 4 + (n * m22) ^ 4 =
        (a ^ 4 + σ ^ 4) * ((v1 ^ 2) ^ 2 + (v2 ^ 2) ^ 2) * ((w1 ^ 2) ^ 2 + (w2 ^ 2) ^ 2)
          + 24 * a ^ 2 * σ ^ 2 * (v1 ^ 2 * v2 ^ 2 * (w1 ^ 2 * w2 ^ 2))
          + a * (a ^ 2 * σ + σ ^ 3) * (4 * (v1 * v2 * w1 * w2)) * (v1 ^ 2 - v2 ^ 2) * (w1 ^ 2 - w2 ^ 2) := by
      rw [e11, e12, e21, e22]; ring
    rw [h1, h2, s4, s3, hσ2, hZ', a1, a2, b1, b2]; ring
  have key' := mul_left_cancel₀ (by positivity : n ^ 4 ≠ 0) key
  have aZ : |σ * Z| ≤ 1 := by
    rw [abs_le_one_iff_mul_self_le_one]
    have : σ * Z * (σ * Z) = σ ^ 2 * Z ^ 2 := by ring
    rw [this, hσ2, Z2, one_mul]
    exact mul_le_one₀ (by linarith [sq_nonneg D]) pF (by linarith [sq_nonneg F])
  have DF : |D * F| ≤ t ^ 2 := by
    rw [abs_mul]
    have := sq_nonneg (|D| - |F|)
    rw [sub_sq, sq_abs, sq_abs] at this
    linarith
  have last : a * (1 + a ^ 2) * σ * Z * D * F ≤ |a| * (1 + a ^ 2) * t ^ 2 := by
    calc a * (1 + a ^ 2) * σ * Z * D * F ≤ |a * (1 + a ^ 2) * σ * Z * D * F| := le_abs_self _
      _ = |a| * (1 + a ^ 2) * (|σ * Z| * |D * F|) := by
        rw [show a * (1 + a ^ 2) * σ * Z * D * F = a * (1 + a ^ 2) * ((σ * Z) * (D * F)) by ring, abs_mul, abs_mul,
          abs_mul (σ * Z), abs_of_pos (by positivity : 0 < 1 + a ^ 2)]
      _ ≤ |a| * (1 + a ^ 2) * (1 * t ^ 2) := by gcongr
      _ = _ := by ring
  have t1 : (1 + D ^ 2) * (1 + F ^ 2) ≤ (1 + t ^ 2) ^ 2 := by
    have := sq_nonneg (D ^ 2 - F ^ 2)
    have e : t ^ 2 = (D ^ 2 + F ^ 2) / 2 := by linarith
    rw [e]; linarith
  have t2 : (1 - D ^ 2) * (1 - F ^ 2) ≤ (1 - t ^ 2) ^ 2 := by
    have := sq_nonneg (D ^ 2 - F ^ 2)
    have e : t ^ 2 = (D ^ 2 + F ^ 2) / 2 := by linarith
    rw [e]; linarith
  have t3 := mul_le_mul_of_nonneg_left t1 (by positivity : 0 ≤ (1 + a ^ 4) / 4)
  have t4 := mul_le_mul_of_nonneg_left t2 (by positivity : 0 ≤ 3 / 2 * a ^ 2)
  have u1 : v1 ^ 4 + v2 ^ 4 = n ^ 2 * (1 + D ^ 2) / 2 := by
    rw [show v1 ^ 4 + v2 ^ 4 = (v1 ^ 2) ^ 2 + (v2 ^ 2) ^ 2 by ring, a1, a2]; ring
  have u2 : w1 ^ 4 + w2 ^ 4 = n ^ 2 * (1 + F ^ 2) / 2 := by
    rw [show w1 ^ 4 + w2 ^ 4 = (w1 ^ 2) ^ 2 + (w2 ^ 2) ^ 2 by ring, b1, b2]; ring
  have u3 : n ^ 2 * (1 + D ^ 2) / 2 + n ^ 2 * (1 + F ^ 2) / 2 = n ^ 2 * (1 + t ^ 2) := by
    linear_combination (-(n ^ 2) / 2) * T'
  calc _ = a ^ 4 + ((v1 ^ 4 + v2 ^ 4) + (w1 ^ 4 + w2 ^ 4)) + (m11 ^ 4 + m12 ^ 4 + m21 ^ 4 + m22 ^ 4) := by ring
    _ ≤ _ := by rw [key', u1, u2, u3]; linarith

/-- **The fourth powers at an entry with `L < 1/3`.** -/
theorem quart_active (hR : Orth R) {i j : Fin 3} (h : L (209 / 400) R i j < 1 / 3) :
    quart R ≤ 5 / 4 - R i j ^ 2 / 8 + 33 / 20 * tt R i j ^ 2 := by
  have key : ∀ S : Matrix (Fin 3) (Fin 3) ℝ, Orth S → L (209 / 400) S 0 0 < 1 / 3 →
      quart S ≤ 5 / 4 - S 0 0 ^ 2 / 8 + 33 / 20 * tt S 0 0 ^ 2 := by
    intro S hS h
    have h1 := quart_formula hS (lt_one (by norm_num) h)
    rw [L_eq] at h
    have h2 := G_le (abs_nonneg (S 0 0)) (sq_nonneg (tt S 0 0)) (by linarith)
    rw [sq_abs] at h2
    linarith
  obtain ⟨e, e0, -⟩ := perm_pair i (i + 1) (by fin_cases i <;> decide)
  obtain ⟨f, f0, -⟩ := perm_pair j (j + 1) (by fin_cases j <;> decide)
  have hL := L_perm (c := 209 / 400) (R := R) e f 0 0
  have hL' := L_perm (c := 0) (R := R) e f 0 0
  have hL'' := L_perm (c := 1) (R := R) e f 0 0
  have a0 : (R.submatrix e f) 0 0 = R i j := by simp [e0, f0]
  rw [L_eq, L_eq] at hL' hL''
  rw [e0, f0] at hL hL' hL''
  have := key _ (orth_perm hR e f) (by rw [hL]; exact h)
  rw [quart_perm, a0] at this
  rw [a0] at hL''
  have e3 : tt (R.submatrix e f) 0 0 ^ 2 = tt R i j ^ 2 := by linarith
  rwa [e3] at this

/-! ### Two and three active entries -/

theorem pair_strong {a b t u : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) (hu : 0 ≤ u)
    (h1 : t ≤ 1 / 2 → 1 ≤ 2 * b + a + (1 + a) * t) (h2 : u ≤ 1 / 2 → 1 ≤ 2 * a + b + (1 + b) * u) :
    3205 / 10000 ≤ 2 * (a ^ 2 + b ^ 2) + 9 / 10 * (t ^ 2 + u ^ 2) := by
  have key : ∀ a b t u : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ t → 0 ≤ u → 1 / 2 < t →
      (u ≤ 1 / 2 → 1 ≤ 2 * a + b + (1 + b) * u) →
      3205 / 10000 ≤ 2 * (a ^ 2 + b ^ 2) + 9 / 10 * (t ^ 2 + u ^ 2) := by
    intro a b t u ha hb ht hu h3 h4
    by_contra hL
    push Not at hL
    have e3 : a ^ 2 + b ^ 2 + 9 / 20 * u ^ 2 < 48 / 1000 := by nlinarith
    have hb1 : b ≤ 22 / 100 := by nlinarith [sq_nonneg a, sq_nonneg u]
    have hu1 : u ≤ 1 / 2 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have := h4 hu1
    have h5 : 1 ≤ 2 * a + b + 122 / 100 * u := by nlinarith
    nlinarith [sq_nonneg (a - 1 / 4), sq_nonneg (b - 1 / 8), sq_nonneg (u - 34 / 100)]
  by_cases ht2 : t ≤ 1 / 2
  swap
  · exact key a b t u ha hb ht hu (not_le.1 ht2) h2
  by_cases hu2 : u ≤ 1 / 2
  swap
  · have := key b a u t hb ha hu ht (not_le.1 hu2) h1; linarith
  by_contra hL
  push Not at hL
  have k1 := h1 ht2
  have k2 := h2 hu2
  set x := √((a ^ 2 + b ^ 2) / 2) with hx
  set y := √((t ^ 2 + u ^ 2) / 2) with hy
  have x2 : x ^ 2 = (a ^ 2 + b ^ 2) / 2 := Real.sq_sqrt (by positivity)
  have y2 : y ^ 2 = (t ^ 2 + u ^ 2) / 2 := Real.sq_sqrt (by positivity)
  have x0 : 0 ≤ x := Real.sqrt_nonneg _
  have y0 : 0 ≤ y := Real.sqrt_nonneg _
  have s1 : a + b ≤ 2 * x := le_of_sq_le_sq (by nlinarith [sq_nonneg (a - b)]) (by linarith)
  have s2 : t + u ≤ 2 * y := le_of_sq_le_sq (by nlinarith [sq_nonneg (t - u)]) (by linarith)
  have s3 : a * t + b * u ≤ 2 * (x * y) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have : (2 * (x * y)) ^ 2 = 4 * (x ^ 2 * y ^ 2) := by ring
    rw [this, x2, y2]; nlinarith [sq_nonneg (a * u - b * t)]
  have m1 : 1 ≤ 3 * x + y + x * y := by linarith
  have m2 : 4 * x ^ 2 + 9 / 5 * y ^ 2 < 3205 / 10000 := by rw [x2, y2]; linarith
  have x1 : x < 1 / 3 := by
    by_contra hh
    have := pow_le_pow_left₀ (by norm_num) (not_lt.1 hh) 2
    nlinarith [sq_nonneg y]
  have m5 : (1 - 3 * x) ^ 2 ≤ (y * (1 + x)) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have m7 := mul_lt_mul_of_pos_right m2 (by positivity : 0 < (1 + x) ^ 2)
  have m9 : 0 ≤ (4 * x ^ 2 - 3205 / 10000) * (1 + x) ^ 2 + 9 / 5 * (1 - 3 * x) ^ 2 := by
    have n1 := sq_nonneg (x ^ 2 - 3 / 50)
    have n2 := mul_nonneg x0 (sq_nonneg (x - 49 / 200))
    have n3 := sq_nonneg (x - 491 / 2000)
    ring_nf at n1 n2 n3 ⊢
    linarith
  have m10 : (y * (1 + x)) ^ 2 = y ^ 2 * (1 + x) ^ 2 := by ring
  rw [m10] at m5
  linarith

theorem w_sq_strong {σ a b r : ℝ} (hσ : σ = 1 ∨ σ = -1) (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r)
    (ha1 : a ≤ 41 / 100) (hb1 : b ≤ 41 / 100) (hr1 : r ≤ 41 / 100) (hs : a + b + r ≤ 1) :
    6 / 25 * (1 - (a + b + r) ^ 2) ≤
      (1 - a ^ 2 - b ^ 2 + r ^ 2) ^ 2 - 4 * (a * b - σ * r) ^ 2 := by
  obtain ⟨s, hsd⟩ : ∃ s, s = a + b + r := ⟨_, rfl⟩
  rw [← hsd] at hs ⊢
  have hab := mul_nonneg ha hb
  have har := mul_nonneg ha hr
  have hbr := mul_nonneg hb hr
  have habr := mul_nonneg hab hr
  have hs0 : 0 ≤ s := by linarith
  rcases hσ with rfl | rfl
  · have e : (1 - a ^ 2 - b ^ 2 + r ^ 2) ^ 2 - 4 * (a * b - 1 * r) ^ 2 =
        (1 + s) * ((1 - s + 2 * a) * (1 - s + 2 * b) * (1 - s + 2 * r)) := by rw [hsd]; ring
    rw [e]
    have k : 6 / 25 * (1 - s) ≤ (1 - s + 2 * a) * (1 - s + 2 * b) * (1 - s + 2 * r) := by
      by_cases h : s ≤ 17 / 20
      · have q0 : 0 ≤ 1 - s := by linarith
        have : (1 - s) ^ 2 * (1 + s) ≤ (1 - s + 2 * a) * (1 - s + 2 * b) * (1 - s + 2 * r) := by
          have : (1 - s + 2 * a) * (1 - s + 2 * b) * (1 - s + 2 * r) = (1 - s) ^ 2 * (1 + s) +
              4 * (1 - s) * (a * b + a * r + b * r) + 8 * (a * b * r) := by rw [hsd]; ring
          rw [this]; nlinarith [mul_nonneg q0 (by positivity : 0 ≤ a * b + a * r + b * r)]
        nlinarith [mul_nonneg q0 (by nlinarith : 0 ≤ (1 - s) * (1 + s) - 6 / 25)]
      · push Not at h
        have f : ∀ p q z : ℝ, 0 ≤ p → 0 ≤ q → 0 ≤ z →
            (p + q + z) / 25 + 1 / 125 ≤ (p + 1 / 5) * (q + 1 / 5) * (z + 1 / 5) := by
          intro p q z hp hq hz
          nlinarith [mul_nonneg hp hq, mul_nonneg hp hz, mul_nonneg hq hz,
            mul_nonneg (mul_nonneg hp hq) hz]
        have := f (1 - s + 2 * a - 1 / 5) (1 - s + 2 * b - 1 / 5) (1 - s + 2 * r - 1 / 5)
          (by linarith) (by linarith) (by linarith)
        simp only [sub_add_cancel] at this
        linarith
    nlinarith [mul_le_mul_of_nonneg_left k (by linarith : 0 ≤ 1 + s)]
  · have e : (1 - a ^ 2 - b ^ 2 + r ^ 2) ^ 2 - 4 * (a * b - -1 * r) ^ 2 =
        (1 - s) * ((1 + s - 2 * a) * (1 + s - 2 * b) * (1 + s - 2 * r)) := by rw [hsd]; ring
    rw [e]
    have k : 6 / 25 * (1 + s) ≤ (1 + s - 2 * a) * (1 + s - 2 * b) * (1 + s - 2 * r) := by
      by_cases h : s ≤ 3 / 5
      · have g1 : (1 - a) * (1 - b) * (1 - r) ≤ (1 + s - 2 * a) * (1 + s - 2 * b) * (1 + s - 2 * r) := by
          have : 0 ≤ 1 - a := by linarith
          have : 0 ≤ 1 - b := by linarith
          have : 0 ≤ 1 - r := by linarith
          have : 0 ≤ 1 + s - 2 * a := by linarith
          have : 0 ≤ 1 + s - 2 * b := by linarith
          exact mul_le_mul (mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith))
            (by linarith) (by linarith) (by positivity)
        have g2 : 1 - s ≤ (1 - a) * (1 - b) * (1 - r) := by
          have : (1 - a) * (1 - b) * (1 - r) = 1 - s + a * b * (1 - r) + a * r + b * r := by
            rw [hsd]; ring
          rw [this]; nlinarith [mul_nonneg hab (by linarith : 0 ≤ 1 - r)]
        linarith
      · push Not at h
        have g : (s + 18 / 100 : ℝ) * (s + 18 / 100) * (s + 18 / 100) ≤
            (1 + s - 2 * a) * (1 + s - 2 * b) * (1 + s - 2 * r) := by
          have : 0 ≤ 1 + s - 2 * a := by linarith
          have : 0 ≤ 1 + s - 2 * b := by linarith
          gcongr <;> linarith
        have g3 : (78 / 100 : ℝ) * (78 / 100) * (s + 18 / 100) ≤ (s + 18 / 100) * (s + 18 / 100) * (s + 18 / 100) := by
          gcongr <;> linarith
        linarith
    nlinarith [mul_le_mul_of_nonneg_left k (by linarith : 0 ≤ 1 - s)]

/-- Three diagonal entries with `L < 1/3`. -/
theorem diag_strong (hR : Orth R) (h0 : L (209 / 400) R 0 0 < 1 / 3) (h1 : L (209 / 400) R 1 1 < 1 / 3)
    (h2 : L (209 / 400) R 2 2 < 1 / 3) :
    655 / 1000 ≤ 2 * (R 0 0 ^ 2 + R 1 1 ^ 2 + R 2 2 ^ 2) + 94 / 100 * (tt R 0 0 ^ 2 + tt R 1 1 ^ 2 + tt R 2 2 ^ 2) := by
  have hc0 : (0 : ℝ) ≤ 209 / 400 := by norm_num
  have r0 := row_sq hR 0 0
  have r1 := row_sq hR 1 0
  have r2 := row_sq hR 2 0
  have k0 := col_sq hR 0 0
  have k1 := col_sq hR 0 1
  have k2 := col_sq hR 0 2
  simp at r0 r1 r2 k0 k1 k2
  obtain ⟨σ, hσ, hA⟩ := cofactors hR
  rw [adjugate_fin_three] at hA
  have h22 := congrFun (congrFun hA 2) 2
  simp [Matrix.smul_apply] at h22
  obtain ⟨w, hw⟩ : ∃ w, w = R 0 1 ^ 2 - R 1 0 ^ 2 := ⟨_, rfl⟩
  have a0 := sq_small hc0 h0
  have a1 := sq_small hc0 h1
  have a2 := sq_small hc0 h2
  have hW : |R 0 0| + |R 1 1| + |R 2 2| ≤ 1 →
      6 / 25 * (1 - (|R 0 0| + |R 1 1| + |R 2 2|) ^ 2) ≤ w ^ 2 := by
    intro hs
    have e1 : w ^ 2 = (1 - R 0 0 ^ 2 - R 1 1 ^ 2 + R 2 2 ^ 2) ^ 2 -
        4 * (R 0 0 * R 1 1 - σ * R 2 2) ^ 2 := by
      have e2 : R 0 1 * R 1 0 = R 0 0 * R 1 1 - σ * R 2 2 := by linarith
      have e3 : 1 - R 0 0 ^ 2 - R 1 1 ^ 2 + R 2 2 ^ 2 = R 0 1 ^ 2 + R 1 0 ^ 2 := by linarith
      rw [← e2, e3, hw]; ring
    have e4 : ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧
        (R 0 0 * R 1 1 - σ * R 2 2) ^ 2 = (|R 0 0| * |R 1 1| - τ * |R 2 2|) ^ 2 := by
      rcases hσ with rfl | rfl <;> rcases abs_choice (R 0 0) with e | e <;>
        rcases abs_choice (R 1 1) with e' | e' <;> rcases abs_choice (R 2 2) with e'' | e'' <;>
        rw [e, e', e''] <;>
        first
        | exact ⟨1, Or.inl rfl, by ring1⟩
        | exact ⟨-1, Or.inr rfl, by ring1⟩
    obtain ⟨τ, hτ, e5⟩ := e4
    rw [e1, e5, ← sq_abs (R 0 0), ← sq_abs (R 1 1), ← sq_abs (R 2 2)]
    exact w_sq_strong hτ (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) a0 a1 a2 hs
  have g0 : 2 * w ^ 2 ≤ rowImb R 0 0 ^ 2 + colImb R 0 0 ^ 2 := by
    refine imb_ge (sq_nonneg _) (lt_one hc0 h0) ?_
    simp only [zero_add]
    rw [← abs_two, ← abs_mul]; congr 1; rw [hw]; linarith
  have g1 : 2 * w ^ 2 ≤ rowImb R 1 1 ^ 2 + colImb R 1 1 ^ 2 := by
    refine imb_ge (sq_nonneg _) (lt_one hc0 h1) ?_
    rw [show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl]
    rw [← abs_two, ← abs_mul]; congr 1; rw [hw]; linarith
  have g2 : 2 * w ^ 2 ≤ rowImb R 2 2 ^ 2 + colImb R 2 2 ^ 2 := by
    refine imb_ge (sq_nonneg _) (lt_one hc0 h2) ?_
    rw [show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]
    rw [← abs_two, ← abs_mul]; congr 1; rw [hw]; linarith
  rw [← tt_sq] at g0 g1 g2
  rw [← sq_abs (R 0 0), ← sq_abs (R 1 1), ← sq_abs (R 2 2)]
  clear hA h22
  have cs : (|R 0 0| + |R 1 1| + |R 2 2|) ^ 2 ≤ 3 * (|R 0 0| ^ 2 + |R 1 1| ^ 2 + |R 2 2| ^ 2) := by
    nlinarith [sq_nonneg (|R 0 0| - |R 1 1|), sq_nonneg (|R 0 0| - |R 2 2|),
      sq_nonneg (|R 1 1| - |R 2 2|)]
  by_cases hs : |R 0 0| + |R 1 1| + |R 2 2| ≤ 1
  · have := hW hs
    have s1 : (|R 0 0| + |R 1 1| + |R 2 2|) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) hs
    linarith
  · have : 1 ≤ (|R 0 0| + |R 1 1| + |R 2 2|) ^ 2 := by nlinarith
    linarith [sq_nonneg (tt R 0 0), sq_nonneg (tt R 1 1), sq_nonneg (tt R 2 2)]

/-! ### The joint bound -/

/-- **(1) of 040b**: `V + J/25 ≤ 1/4` for every orthogonal matrix. -/
theorem joint (hR : Orth R) : ∑ i, ∑ j, max 0 (1 / 3 - L (209 / 400) R i j) + JJ R / 25 ≤ 1 / 4 := by
  have hc : (25 / 48 : ℝ) ≤ 209 / 400 := by norm_num
  have q3 := quart_le hR
  have row : ∀ i, (∑ j, max 0 (1 / 3 - L (209 / 400) R i j) = 0) ∨
      ∃ j, L (209 / 400) R i j < 1 / 3 ∧
        ∑ j, max 0 (1 / 3 - L (209 / 400) R i j) = 1 / 3 - L (209 / 400) R i j := by
    intro i
    by_cases hx : ∃ j, L (209 / 400) R i j < 1 / 3
    · obtain ⟨j, hj⟩ := hx
      refine Or.inr ⟨j, hj, ?_⟩
      rw [Finset.sum_eq_single j, max_eq_right (by linarith)]
      · intro l _ hl
        apply max_eq_left
        by_contra hh
        exact line_row hc hR hl.symm hj (by linarith : L (209 / 400) R i l < 1 / 3)
      · simp
    · push Not at hx
      exact Or.inl (Finset.sum_eq_zero fun j _ => max_eq_left (by linarith [hx j]))
  have col : ∀ {i k j l}, i ≠ k → L (209 / 400) R i j < 1 / 3 → L (209 / 400) R k l < 1 / 3 → j ≠ l := by
    rintro i k j l hik h1 h2 rfl
    exact line_col hc hR hik h1 h2
  have one : ∀ {i j}, L (209 / 400) R i j < 1 / 3 → 1 / 3 - L (209 / 400) R i j + JJ R / 25 ≤ 1 / 4 := by
    intro i j h
    have := quart_active hR h
    rw [L_eq, sq_abs, JJ]
    linarith [sq_nonneg (R i j), sq_nonneg (tt R i j)]
  have two : ∀ {i k j l}, i ≠ k → L (209 / 400) R i j < 1 / 3 → L (209 / 400) R k l < 1 / 3 →
      1 / 3 - L (209 / 400) R i j + (1 / 3 - L (209 / 400) R k l) + JJ R / 25 ≤ 1 / 4 := by
    intro i k j l hik h1 h2
    have a1 := quart_active hR h1
    have a2 := quart_active hR h2
    have := pair_strong (abs_nonneg (R i j)) (abs_nonneg (R k l)) (tt_nonneg i j) (tt_nonneg k l)
      (look hR hik (col hik h1 h2) (lt_one (by norm_num) h1))
      (look hR hik.symm (col hik h1 h2).symm (lt_one (by norm_num) h2))
    rw [sq_abs, sq_abs] at this
    rw [L_eq, L_eq, sq_abs, sq_abs, JJ]
    linarith [sq_nonneg (R i j), sq_nonneg (tt R i j), sq_nonneg (R k l), sq_nonneg (tt R k l)]
  rw [Fin.sum_univ_three]
  rcases row 0 with e0 | ⟨j0, l0, e0⟩ <;> rcases row 1 with e1 | ⟨j1, l1, e1⟩ <;>
    rcases row 2 with e2 | ⟨j2, l2, e2⟩ <;> rw [e0, e1, e2]
  · rw [JJ]; linarith
  · linarith [one l2]
  · linarith [one l1]
  · linarith [two (by decide) l1 l2]
  · linarith [one l0]
  · linarith [two (by decide) l0 l2]
  · linarith [two (by decide) l0 l1]
  · have inj : Function.Injective ![j0, j1, j2] := by
      have a := col (by decide) l0 l1
      have b := col (by decide) l0 l2
      have d := col (by decide) l1 l2
      intro p q hpq
      fin_cases p <;> fin_cases q <;> simp_all
    obtain ⟨f, hf⟩ : ∃ f : Equiv.Perm (Fin 3), ∀ i, f i = ![j0, j1, j2] i :=
      ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 inj), fun i => rfl⟩
    have f0 : f 0 = j0 := hf 0
    have f1 : f 1 = j1 := hf 1
    have f2 : f 2 = j2 := hf 2
    have hS := orth_perm hR (Equiv.refl _) f
    have p0 := L_perm (c := 209 / 400) (R := R) (Equiv.refl _) f 0 0
    have p1 := L_perm (c := 209 / 400) (R := R) (Equiv.refl _) f 1 1
    have p2 := L_perm (c := 209 / 400) (R := R) (Equiv.refl _) f 2 2
    simp only [Equiv.refl_apply, f0, f1, f2] at p0 p1 p2
    have q := quart_perm (R := R) (Equiv.refl _) f
    rw [← p0] at l0 ⊢
    rw [← p1] at l1 ⊢
    rw [← p2] at l2 ⊢
    rw [JJ, ← q]
    have h := diag_strong hS l0 l1 l2
    have a0 := quart_active hS l0
    have a1 := quart_active hS l1
    have a2 := quart_active hS l2
    rw [L_eq, L_eq, L_eq, sq_abs, sq_abs, sq_abs]
    generalize R.submatrix (Equiv.refl _) f = S at *
    linarith [sq_nonneg (S 0 0), sq_nonneg (S 1 1), sq_nonneg (S 2 2), sq_nonneg (tt S 0 0), sq_nonneg (tt S 1 1),
      sq_nonneg (tt S 2 2)]

end TurnsHarmonic
