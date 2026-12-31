import FourBlockers.LowTable

/-!
# 057m, section 2: what the checks of `LowTable.lean` mean
-/

namespace FourBlockers

/-! ### What the checks mean -/

/-- `√(1+q²)` between two grid points. -/
theorem root_convex {a b q c A B θ : ℝ} (hq : q = (1 - θ) * a + θ * b) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (hc : c ^ 2 = 1 + q ^ 2)
    (A0 : 0 ≤ A) (B0 : 0 ≤ B) (hA : 1 + a ^ 2 ≤ A ^ 2) (hB : 1 + b ^ 2 ≤ B ^ 2) : c ≤ (1 - θ) * A + θ * B := by
  have hAB : 1 + a * b ≤ A * B := by
    refine le_of_sq_le_sq ?_ (mul_nonneg A0 B0)
    have : (1 + a ^ 2) * (1 + b ^ 2) ≤ A ^ 2 * B ^ 2 := mul_le_mul hA hB (by positivity) (by positivity)
    nlinarith [sq_nonneg (a - b)]
  have h2 : 0 ≤ 1 - θ := by linarith
  refine le_of_sq_le_sq ?_ (add_nonneg (mul_nonneg h2 A0) (mul_nonneg h0 B0))
  have e1 := mul_le_mul_of_nonneg_left hA (sq_nonneg (1 - θ))
  have e2 := mul_le_mul_of_nonneg_left hB (sq_nonneg θ)
  have e3 := mul_le_mul_of_nonneg_left hAB (mul_nonneg h2 h0)
  rw [hc, hq]; nlinarith

theorem up_of {Y Z T T' : ℤ} (h : OkUp Y Z T T') {t y : ℝ} (T0 : 0 ≤ T) (h1 : (T : ℝ) ≤ 10000 * t) (h2 : 10000 * t ≤ T') (hy : 100000000 * y ≤ Y) :
    10000000 * (y / √(1 + t ^ 2 + y ^ 2)) ≤ Z := by
  have T0' : (0 : ℝ) ≤ T := by exact_mod_cast T0
  have R0 : 0 < 1 + t ^ 2 + y ^ 2 := by positivity
  have r0 := Real.sqrt_pos.2 R0
  have rs := Real.sq_sqrt R0.le
  set r := √(1 + t ^ 2 + y ^ 2)
  have b1 : (T : ℝ) ^ 2 ≤ 100000000 * t ^ 2 := by nlinarith
  have b2 : 100000000 * t ^ 2 ≤ (T' : ℝ) ^ 2 := by nlinarith
  rw [← mul_div_assoc, div_le_iff₀ r0]
  rcases h with ⟨Y0, Z0, h⟩ | ⟨Y0, Z0, h⟩
  · have Y0' : (0 : ℝ) ≤ Y := by exact_mod_cast Y0
    have Z0' : (0 : ℝ) ≤ Z := by exact_mod_cast Z0
    have h' : ((Y : ℝ) * 100000000000) ^ 2 ≤ (Z : ℝ) ^ 2 * ((100000000 + (T : ℝ) ^ 2) * 10000000000000000 + (Y : ℝ) ^ 2 * 100000000) := by exact_mod_cast h
    rcases le_total y 0 with y0 | y0
    · have := mul_nonneg Z0' r0.le; linarith
    refine le_of_sq_le_sq ?_ (mul_nonneg Z0' r0.le)
    rw [mul_pow, mul_pow, rs]
    -- compare with `Y`
    have k1 : 10000000000000000 * y ^ 2 ≤ (Y : ℝ) ^ 2 := by nlinarith
    rcases Y0'.eq_or_lt with hY | hY
    · have : y ^ 2 ≤ 0 := by rw [← hY] at k1; linarith
      have : y ^ 2 = 0 := le_antisymm this (sq_nonneg _)
      rw [this, mul_zero]; positivity
    have k2 : ((Y : ℝ) * 100000000000) ^ 2 ≤ (Z : ℝ) ^ 2 * (100000000 * (1 + t ^ 2) * 10000000000000000 + (Y : ℝ) ^ 2 * 100000000) :=
      h'.trans (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _))
    have Y2 : 0 < (Y : ℝ) ^ 2 := by positivity
    have k3 : (Y : ℝ) ^ 2 * (10000000 ^ 2 * y ^ 2) ≤ (Y : ℝ) ^ 2 * ((Z : ℝ) ^ 2 * (1 + t ^ 2 + y ^ 2)) := by
      have m1 := mul_le_mul_of_nonneg_right k2 (sq_nonneg y)
      have m2 := mul_le_mul_of_nonneg_left k1 (show 0 ≤ (Z : ℝ) ^ 2 * (1 + t ^ 2) by positivity)
      linarith
    exact le_of_mul_le_mul_left k3 Y2
  · have Y0' : (Y : ℝ) < 0 := by exact_mod_cast Y0
    have Z0' : (Z : ℝ) ≤ 0 := by exact_mod_cast Z0
    have h' : (Z : ℝ) ^ 2 * ((100000000 + (T' : ℝ) ^ 2) * 10000000000000000 + (Y : ℝ) ^ 2 * 100000000) ≤ ((Y : ℝ) * 100000000000) ^ 2 := by exact_mod_cast h
    have y0 : y < 0 := by linarith
    have k1 : (Y : ℝ) ^ 2 ≤ 10000000000000000 * y ^ 2 := by nlinarith
    suffices -Z * r ≤ 10000000 * -y by linarith
    refine le_of_sq_le_sq ?_ (by linarith)
    rw [mul_pow, mul_pow, rs, neg_sq, neg_sq]
    have k2 : (Z : ℝ) ^ 2 * (100000000 * (1 + t ^ 2) * 10000000000000000 + (Y : ℝ) ^ 2 * 100000000) ≤ ((Y : ℝ) * 100000000000) ^ 2 :=
      le_trans (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)) h'
    have Y2 : 0 < (Y : ℝ) ^ 2 := by nlinarith
    have k3 : (Y : ℝ) ^ 2 * ((Z : ℝ) ^ 2 * (1 + t ^ 2 + y ^ 2)) ≤ (Y : ℝ) ^ 2 * (10000000 ^ 2 * y ^ 2) := by
      have m1 := mul_le_mul_of_nonneg_right k2 (sq_nonneg y)
      have m2 := mul_le_mul_of_nonneg_left k1 (show 0 ≤ (Z : ℝ) ^ 2 * (1 + t ^ 2) by positivity)
      linarith
    exact le_of_mul_le_mul_left k3 Y2

theorem disk_of {Y T : ℤ} (h : OkDisk Y T) (T0 : 0 ≤ T) {t y : ℝ} (h1 : (T : ℝ) ≤ 10000 * t) (hd : t ^ 2 + y ^ 2 ≤ 2) : 100000000 * y ≤ Y := by
  obtain ⟨Y0, h⟩ := h
  have Y0' : (0 : ℝ) ≤ Y := by exact_mod_cast Y0
  have T0' : (0 : ℝ) ≤ T := by exact_mod_cast T0
  have h' : (200000000 - (T : ℝ) ^ 2) * 100000000 ≤ (Y : ℝ) ^ 2 := by exact_mod_cast h
  refine le_of_sq_le_sq ?_ Y0'
  have b1 : (T : ℝ) ^ 2 ≤ 100000000 * t ^ 2 := by nlinarith
  nlinarith

set_option maxHeartbeats 1000000 in
/-- **The slice of a winning region**: `q`: the tangent of the mate angle. -/
theorem slice {i j : ℕ} (hi : i < 96) (h : OkZ i j) {q t y c : ℝ} (q0 : (i : ℝ) ≤ 96 * q) (q1 : 96 * q ≤ i + 1) (t0 : (tt j : ℝ) ≤ 10000 * t)
    (t1 : 10000 * t ≤ (tt (j + 1) : ℝ)) (c0 : 0 ≤ c) (hc : c ^ 2 = 1 + q ^ 2) (w1 : |t + q * y| ≤ c) (w2 : |y - q * t| ≤ c) :
    (zlo i j : ℝ) ≤ 10000000 * (y / √(1 + t ^ 2 + y ^ 2)) + 10000000 ∧ 10000000 * (y / √(1 + t ^ 2 + y ^ 2)) + 10000000 ≤ (zhi i j : ℝ) := by
  obtain ⟨hL, hH, uL, uH, -, -⟩ := h
  have T0 : 0 ≤ tt j := by unfold tt; positivity
  obtain ⟨-, w1⟩ := abs_le.1 w1
  obtain ⟨w3, w4⟩ := abs_le.1 w2
  have i0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  have qn : 0 ≤ q := by linarith
  have tn : 0 ≤ t := by have : (0 : ℝ) ≤ tt j := by exact_mod_cast T0
                        linarith
  have hd : t ^ 2 + y ^ 2 ≤ 2 := by
    have e1 : (t + q * y) ^ 2 ≤ c ^ 2 := sq_le_sq' (abs_le.1 ‹|t + q * y| ≤ c›).1 w1
    have e2 : (y - q * t) ^ 2 ≤ c ^ 2 := sq_le_sq' w3 w4
    have e3 : (1 + q ^ 2) * (t ^ 2 + y ^ 2) ≤ (1 + q ^ 2) * 2 := by rw [hc] at e1 e2; linarith
    exact le_of_mul_le_mul_left e3 (by positivity)
  -- the grid values of the root
  have grid : ∀ k < 97, 0 ≤ (cc k : ℝ) / 100000000 ∧ 1 + ((k : ℝ) / 96) ^ 2 < ((cc k : ℝ) / 100000000) ^ 2 := by
    intro k hk
    obtain ⟨h1, h2⟩ := okC k hk
    have h1' : (0 : ℝ) ≤ cc k := by exact_mod_cast h1
    have h2' : 10000000000000000 * (9216 + (k : ℝ) ^ 2) < (cc k : ℝ) ^ 2 * 9216 := by exact_mod_cast h2
    exact ⟨by positivity, by rw [div_pow, div_pow]; linarith⟩
  obtain ⟨A0, hA⟩ := grid i (by omega)
  obtain ⟨B0, hB⟩ := grid (i + 1) (by omega)
  set A : ℝ := (cc i : ℝ) / 100000000 with hAdef
  set B : ℝ := (cc (i + 1) : ℝ) / 100000000 with hBdef
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = 96 * q - i := ⟨_, rfl⟩
  have θ0 : 0 ≤ θ := by linarith
  have θ1 : θ ≤ 1 := by linarith
  have qθ : q = (1 - θ) * ((i : ℝ) / 96) + θ * (((i + 1 : ℕ) : ℝ) / 96) := by push_cast; rw [hθ]; ring
  have cv := root_convex qθ θ0 θ1 hc A0 B0 hA.le hB.le
  have θ2 : 0 ≤ 1 - θ := by linarith
  have cB : c ≤ B := by
    refine le_of_sq_le_sq (le_trans ?_ hB.le) B0
    rw [hc]
    have : q ≤ ((i + 1 : ℕ) : ℝ) / 96 := by push_cast; linarith
    have := pow_le_pow_left₀ qn this 2
    linarith
  have lo : (ylo i j : ℝ) ≤ 100000000 * y := by
    rcases hL with h | ⟨h1, h2⟩
    · have := disk_of h T0 t0 (y := -y) (by rwa [neg_sq]); push_cast at this; linarith
    · have h1' : (ylo i j : ℝ) * 960000 ≤ i * tt j * 100000000 - cc i * 960000 := by exact_mod_cast h1
      have h2' : (ylo i j : ℝ) * 960000 ≤ (i + 1) * tt j * 100000000 - cc (i + 1) * 960000 := by exact_mod_cast h2
      have k1 := mul_le_mul_of_nonneg_left h1' θ2
      have k2 := mul_le_mul_of_nonneg_left h2' θ0
      have k3 : q * (tt j : ℝ) ≤ q * (10000 * t) := mul_le_mul_of_nonneg_left t0 qn
      have k4 : ((1 - θ) * i + θ * (i + 1)) = 96 * q := by rw [hθ]; ring
      have k5 : (ylo i j : ℝ) * 960000 ≤ ((1 - θ) * i + θ * (i + 1)) * tt j * 100000000 - 96000000000000 * ((1 - θ) * A + θ * B) := by
        rw [hAdef, hBdef]; linarith only [k1, k2]
      rw [k4] at k5
      linarith only [k5, k3, cv, w3]
  have hi' : 100000000 * y ≤ (yhi i j : ℝ) := by
    rcases hH with h | h | ⟨h1, h2⟩
    · exact disk_of h T0 t0 hd
    · have h' : ((i : ℝ) + 1) * tt (j + 1) * 100000000 + cc (i + 1) * 960000 ≤ yhi i j * 960000 := by exact_mod_cast h
      have k1 : (96 * q) * (10000 * t) ≤ (i + 1) * tt (j + 1) := mul_le_mul q1 t1 (by positivity) (by linarith)
      have k2 : (cc (i + 1) : ℝ) = 100000000 * B := by rw [hBdef]; ring
      rw [k2] at h'
      linarith only [h', k1, w4, cB]
    · have h1' : (cc i : ℝ) * 960000 - tt j * 9600000000 ≤ i * yhi i j * 10000 := by exact_mod_cast h1
      have h2' : (cc (i + 1) : ℝ) * 960000 - tt j * 9600000000 ≤ (i + 1) * yhi i j * 10000 := by exact_mod_cast h2
      by_contra hn
      push Not at hn
      have k1 := mul_le_mul_of_nonneg_left h1' θ2
      have k2 := mul_le_mul_of_nonneg_left h2' θ0
      have k4 : ((1 - θ) * i + θ * (i + 1)) = 96 * q := by rw [hθ]; ring
      have k5 : 96000000000000 * ((1 - θ) * A + θ * B) - tt j * 9600000000 ≤ ((1 - θ) * i + θ * (i + 1)) * yhi i j * 10000 := by
        rw [hAdef, hBdef]; linarith only [k1, k2]
      rw [k4] at k5
      -- so equality everywhere; the strict inequality needs `q > 0`
      rcases qn.eq_or_lt with hq | hq
      · have hi0 : (i : ℝ) = 0 := le_antisymm (by linarith) i0
        have c1 : c = 1 := by
          have : c ^ 2 = 1 := by rw [hc, ← hq]; norm_num
          exact (pow_eq_one_iff_of_nonneg c0 (by norm_num)).1 this
        rw [← hq, c1] at w1
        rw [hi0] at h1' hA
        have : A ≤ 1 := by rw [hAdef]; linarith only [h1', w1, t0]
        have := pow_le_one₀ (n := 2) A0 this
        linarith only [this, hA]
      · have k6 : q * (yhi i j : ℝ) < q * (100000000 * y) := mul_lt_mul_of_pos_left hn hq
        linarith only [k6, k5, cv, w1, t0]
  constructor
  · have := up_of uL T0 t0 t1 (y := -y) (by push_cast; linarith)
    rw [neg_sq, neg_div] at this
    push_cast at this; linarith
  · have := up_of uH T0 t0 t1 hi'
    push_cast at this; linarith

end FourBlockers
