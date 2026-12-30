import Turns.Statement

/-! # Inequalities in a few real numbers, for the matrix inequality -/

namespace Turns

theorem admissible_ge {c : ℝ} (h : Admissible c) : 25 / 48 ≤ c := by
  have := h (1 / 4) (by norm_num) (by norm_num); norm_num at this; linarith

theorem admissible_c : Admissible (209 / 400) := by
  intro t ht h12
  have h1 : (0:ℝ) ≤ 89 + 36 * (t - 1 / 4) + 12 * (t - 1 / 4) ^ 2 := by nlinarith
  have h2 := mul_nonneg h1 (sq_nonneg (t - 1 / 4))
  nlinarith [sq_nonneg ((t - 1 / 4) - 131 / 400 / (8993 / 100) * 1), h2, sq_nonneg (t - 1 / 4)]

/-- Two entries in one line cannot both be active: `p ≥ q` the squares. -/
theorem line_ne {c p q r : ℝ} (hc : 25 / 48 ≤ c) (hq : 0 ≤ q) (_hr : 0 ≤ r) (hpq : q ≤ p)
    (h1 : p + q + r = 1) : 1 / 3 ≤ 2 * p + c * (|q - r| / (1 - p)) ^ 2 := by
  by_cases hp : 1 / 6 ≤ p
  · nlinarith [mul_nonneg (by linarith : 0 ≤ c) (sq_nonneg (|q - r| / (1 - p)))]
  push Not at hp
  have hn : 0 < 1 - p := by linarith
  have h2 : (1 - 3 * p) / (1 - p) ≤ |q - r| / (1 - p) := by
    gcongr; rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)
  have h3 : 1 - 12 / 5 * p ≤ (1 - 3 * p) / (1 - p) := by
    rw [le_div_iff₀ hn]; nlinarith
  have h4 : (1 - 12 / 5 * p) ^ 2 ≤ (|q - r| / (1 - p)) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (h3.trans h2) 2
  nlinarith [mul_le_mul hc h4 (sq_nonneg _) (by linarith)]

/-- Looking across: `m` is the entry opposite to `a`, `v` and `w` the rest of the row and the column of `a`. -/
theorem across {a v1 v2 w1 w2 m σ : ℝ} (hσ : σ ^ 2 = 1) (hn : a ^ 2 < 1)
    (hv : a ^ 2 + v1 ^ 2 + v2 ^ 2 = 1) (hw : a ^ 2 + w1 ^ 2 + w2 ^ 2 = 1)
    (hm : (1 - a ^ 2) * m = -(a * v1 * w1) - σ * (v2 * w2)) :
    ∃ X Y : ℝ, 0 ≤ X ∧ 0 ≤ Y ∧ X ≤ 2 * |m| + |a| * Y ∧
      X ^ 2 = (1 - (v1 ^ 2 - v2 ^ 2) / (1 - a ^ 2)) * (1 - (w1 ^ 2 - w2 ^ 2) / (1 - a ^ 2)) ∧
      Y ^ 2 = (1 + (v1 ^ 2 - v2 ^ 2) / (1 - a ^ 2)) * (1 + (w1 ^ 2 - w2 ^ 2) / (1 - a ^ 2)) := by
  have hn' : 0 < 1 - a ^ 2 := by linarith
  refine ⟨2 * |v2 * w2| / (1 - a ^ 2), 2 * |v1 * w1| / (1 - a ^ 2), by positivity, by positivity, ?_, ?_, ?_⟩
  · have hs : |σ| = 1 := by
      have : |σ| ^ 2 = 1 := by rw [sq_abs, hσ]
      nlinarith [abs_nonneg σ]
    have h1 : |v2 * w2| ≤ (1 - a ^ 2) * |m| + |a| * |v1 * w1| := by
      calc |v2 * w2| = |σ * (v2 * w2)| := by rw [abs_mul σ, hs, one_mul]
        _ = |-((1 - a ^ 2) * m) + -(a * (v1 * w1))| := by congr 1; linarith
        _ ≤ _ := by
            refine (abs_add_le _ _).trans ?_
            rw [abs_neg, abs_neg, abs_mul, abs_mul a, abs_of_pos hn']
    rw [div_le_iff₀ hn']
    have : |a| * (2 * |v1 * w1| / (1 - a ^ 2)) * (1 - a ^ 2) = 2 * (|a| * |v1 * w1|) := by
      field_simp
    nlinarith
  · rw [div_pow, mul_pow, sq_abs]; field_simp
    have e1 : 1 - a ^ 2 - (v1 ^ 2 - v2 ^ 2) = 2 * v2 ^ 2 := by linarith
    have e2 : 1 - a ^ 2 - (w1 ^ 2 - w2 ^ 2) = 2 * w2 ^ 2 := by linarith
    rw [e1, e2]; ring
  · rw [div_pow, mul_pow, sq_abs]; field_simp
    have e1 : 1 - a ^ 2 + (v1 ^ 2 - v2 ^ 2) = 2 * v1 ^ 2 := by linarith
    have e2 : 1 - a ^ 2 + (w1 ^ 2 - w2 ^ 2) = 2 * w1 ^ 2 := by linarith
    rw [e1, e2]; ring

/-- Inequality (2) of the text. -/
theorem two {a b δ ε t X Y : ℝ} (ha : 0 ≤ a) (hX : 0 ≤ X) (_hY : 0 ≤ Y) (h : X ≤ 2 * b + a * Y)
    (hX2 : X ^ 2 = (1 - δ) * (1 - ε)) (hY2 : Y ^ 2 = (1 + δ) * (1 + ε))
    (ht : 0 ≤ t) (ht2 : 2 * t ^ 2 = δ ^ 2 + ε ^ 2) (h2 : t ≤ 1 / 2) :
    1 ≤ 2 * b + a + (1 + a) * t := by
  have hs : δ + ε ≤ 2 * t := by
    refine le_of_sq_le_sq ?_ (by linarith)
    nlinarith [sq_nonneg (δ - ε)]
  have hs' : -(2 * t) ≤ δ + ε := by
    have : -(δ + ε) ≤ 2 * t := by
      refine le_of_sq_le_sq ?_ (by linarith)
      nlinarith [sq_nonneg (δ - ε)]
    linarith
  have h1 : 1 - t ≤ X := by
    refine le_of_sq_le_sq ?_ hX
    nlinarith [mul_nonneg (sub_nonneg.2 hs) (by linarith : 0 ≤ 2 - (δ + ε) - 2 * t)]
  have h3 : Y ≤ 1 + t := by
    refine le_of_sq_le_sq ?_ (by linarith)
    nlinarith [sq_nonneg (δ - ε)]
  nlinarith [mul_le_mul_of_nonneg_left h3 ha]

/-- An entry 0 has no active entry opposite to it. -/
theorem no_zero {c a δ ε t X Y : ℝ} (hc : 25 / 48 ≤ c) (ha : 0 ≤ a) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (h : X ≤ 2 * 0 + a * Y)
    (hX2 : X ^ 2 = (1 - δ) * (1 - ε)) (hY2 : Y ^ 2 = (1 + δ) * (1 + ε))
    (ht : 0 ≤ t) (ht2 : 2 * t ^ 2 = δ ^ 2 + ε ^ 2) : 1 / 3 ≤ 2 * a ^ 2 + 2 * c * t ^ 2 := by
  by_contra hL
  push Not at hL
  have h0 : 25 / 48 * t ^ 2 ≤ c * t ^ 2 := by gcongr
  by_cases h2 : t ≤ 1 / 2
  · have h1 := two ha hX hY h hX2 hY2 ht ht2 h2
    have ha1 : a ≤ 41 / 100 := by nlinarith [sq_nonneg t]
    have h3 : 1 ≤ a + 141 / 100 * t := by nlinarith
    nlinarith [sq_nonneg (141 / 100 * a - 25 / 48 * t)]
  · push Not at h2
    have h3 : X ^ 2 ≤ (a * Y) ^ 2 := pow_le_pow_left₀ hX (by linarith) 2
    have h4 : (δ + ε) ^ 2 ≤ 4 * t ^ 2 := by nlinarith [sq_nonneg (δ - ε)]
    have h5 : Y ^ 2 ≤ 4 := by nlinarith [sq_nonneg (δ - ε), sq_nonneg (δ + ε - 2)]
    have h6 : 1 / 2 - t ^ 2 ≤ X ^ 2 := by nlinarith [sq_nonneg (δ + ε - 1)]
    nlinarith [mul_le_mul_of_nonneg_left h5 (sq_nonneg a)]

/-- Two active entries `a`, `b` opposite to each other. -/
theorem pair {c a b t u : ℝ} (h : Admissible c) (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) (hu : 0 ≤ u)
    (h1 : t ≤ 1 / 2 → 1 ≤ 2 * b + a + (1 + a) * t) (h2 : u ≤ 1 / 2 → 1 ≤ 2 * a + b + (1 + b) * u) :
    1 / 3 ≤ (2 * a ^ 2 + 2 * c * t ^ 2) + (2 * b ^ 2 + 2 * c * u ^ 2) := by
  have hc := admissible_ge h
  -- one parameter above 1/2
  have key : ∀ a b t u : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ t → 0 ≤ u → 1 / 2 < t →
      (u ≤ 1 / 2 → 1 ≤ 2 * a + b + (1 + b) * u) →
      1 / 3 ≤ (2 * a ^ 2 + 2 * c * t ^ 2) + (2 * b ^ 2 + 2 * c * u ^ 2) := by
    intro a b t u ha hb ht hu h3 h4
    by_contra hL
    push Not at hL
    have e1 : 25 / 48 * t ^ 2 ≤ c * t ^ 2 := by gcongr
    have e2 : 25 / 48 * u ^ 2 ≤ c * u ^ 2 := by gcongr
    have e3 : a ^ 2 + b ^ 2 + 25 / 48 * u ^ 2 < 1 / 24 := by nlinarith
    have hb1 : b ≤ 21 / 100 := by nlinarith [sq_nonneg a, sq_nonneg u]
    have hu1 : u ≤ 1 / 2 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have := h4 hu1
    have h5 : 1 ≤ 2 * a + b + 121 / 100 * u := by nlinarith
    nlinarith [sq_nonneg (a - 1 / 4), sq_nonneg (b - 1 / 8), sq_nonneg (u - 29 / 100)]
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
  have m2 : x ^ 2 + c * y ^ 2 < 1 / 12 := by rw [x2, y2]; linarith
  have m3 : 12 * x ^ 2 ≤ 1 := by
    have := mul_nonneg (by linarith : 0 ≤ c) (sq_nonneg y); linarith
  have x1 : x < 1 / 3 := by
    by_contra hh
    have := pow_le_pow_left₀ (by norm_num) (not_lt.1 hh) 2
    linarith
  have m4 := h x x0 m3
  have m5 : (1 - 3 * x) ^ 2 ≤ (y * (1 + x)) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have m6 := mul_le_mul_of_nonneg_left m5 (by linarith : 0 ≤ c)
  have m7 := mul_lt_mul_of_pos_right m2 (by positivity : 0 < (1 + x) ^ 2)
  have m8 : c * (y * (1 + x)) ^ 2 = c * y ^ 2 * (1 + x) ^ 2 := by ring
  rw [m8] at m6
  linarith

/-- Three nonnegative diagonal entries, determinant `σ`: the lower bound for `w²`. -/
theorem w_sq {σ a b r : ℝ} (hσ : σ = 1 ∨ σ = -1) (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r)
    (ha1 : a ≤ 41 / 100) (hb1 : b ≤ 41 / 100) (hr1 : r ≤ 41 / 100) (hs : a + b + r ≤ 1) :
    2 / 9 * (1 - (a + b + r) ^ 2) ≤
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
    have k : 2 / 9 * (1 - s) ≤ (1 - s + 2 * a) * (1 - s + 2 * b) * (1 - s + 2 * r) := by
      by_cases h : s ≤ 17 / 20
      · have q0 : 0 ≤ 1 - s := by linarith
        have : (1 - s) ^ 2 * (1 + s) ≤ (1 - s + 2 * a) * (1 - s + 2 * b) * (1 - s + 2 * r) := by
          have : (1 - s + 2 * a) * (1 - s + 2 * b) * (1 - s + 2 * r) = (1 - s) ^ 2 * (1 + s) +
              4 * (1 - s) * (a * b + a * r + b * r) + 8 * (a * b * r) := by rw [hsd]; ring
          rw [this]; nlinarith [mul_nonneg q0 (by positivity : 0 ≤ a * b + a * r + b * r)]
        nlinarith [mul_nonneg q0 (by nlinarith : 0 ≤ (1 - s) * (1 + s) - 2 / 9)]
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
    have k : 2 / 9 * (1 + s) ≤ (1 + s - 2 * a) * (1 + s - 2 * b) * (1 + s - 2 * r) := by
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
        have : (78 / 100 : ℝ) * (78 / 100) * (78 / 100) ≤
            (1 + s - 2 * a) * (1 + s - 2 * b) * (1 + s - 2 * r) := by
          have : 0 ≤ 1 + s - 2 * a := by linarith
          have : 0 ≤ 1 + s - 2 * b := by linarith
          gcongr <;> linarith
        linarith
    nlinarith [mul_le_mul_of_nonneg_left k (by linarith : 0 ≤ 1 - s)]

end Turns
