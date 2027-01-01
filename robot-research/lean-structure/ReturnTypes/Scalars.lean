import ReturnTypes.Sectors

/-! # Type 8 (064zl): the numbers of the three stars B, E, D -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PairTypes

namespace ReturnTypes

theorem frac {P Q R S K N : ℝ} (hQ : 0 < Q) (hS : 0 < S) (h : P * R * K < N * (Q * S)) : P / Q * (R / S) * K < N := by
  rw [div_mul_div_comm, div_mul_eq_mul_div, div_lt_iff₀ (mul_pos hQ hS)]; exact h

theorem frac' {A R S K N : ℝ} (hS : 0 < S) (h : A * R * K < N * S) : A * (R / S) * K < N := by
  rw [mul_div_assoc', div_mul_eq_mul_div, div_lt_iff₀ hS]; exact h

theorem max_mul {a b c K N : ℝ} (h1 : a * c * K < N) (h2 : b * c * K < N) : max a b * c * K < N := by rcases max_choice a b with h | h <;> rw [h] <;> assumption

theorem mul_max {a b c K N : ℝ} (h1 : a * b * K < N) (h2 : a * c * K < N) : a * max b c * K < N := by rcases max_choice b c with h | h <;> rw [h] <;> assumption

variable {b u a t m z : ℝ}

/-- **The test in numbers**: `L = 1+u²`, `W = L+mt`, `X = W+Lz²`, `y = t+Lm-mut`, `Y = t+L(m+u)`; `A` bounds the negative slopes at `B`, `C` the positive ones. -/
theorem Ret.sectors (h : Ret b u a t m z) (u0 : 0 < u) (t0 : 0 < t) (m0 : 0 < m) (z0 : 0 < z) (L W X y Y A C : ℝ) (hL : L = 1 + u ^ 2) (hW : W = L + m * t) (hX : X = W + L * z ^ 2) (hy : y = t + L * m - m * u * t) (hY : Y = t + L * (m + u))
    (ut : u * t < L) (S0 : 0 < W - t * z) (S4 : 0 < L ^ 2 * z ^ 2 - L * (u - t + m) * z + L ^ 2 + L * (m * u) - W) (S5 : z < u + m) (S6 : 0 < m * L ^ 2 * u * z ^ 2 - L * (t + L * m - 2 * (m * u * t)) * z + u * t * W + m * L * Y)
    (g0 : 0 ≤ W + z * L * (u - t)) (A1 : t / L ≤ A) (A2 : a * (m * t) / W ≤ A) (C1 : m / (L + m * u) ≤ C) (C2 : -a * (m * t) / W ≤ C)
    (AC : A * C * W < m * t) (Aq : A * (W + z * L * (u - t)) * W < X * t * (L + m * u)) (Ar : A * (L * z * y - u * t * W) * W < m * t * X * Y)
    (pC : C * (W + m * L * z) * W < m * L * X) (pC' : C * W < m * (W - t * z)) : False := by
  have h' := h
  obtain ⟨hb, a0, ht, hm, -⟩ := h'
  have L0 : 0 < L := by rw [hL]; positivity
  have mt := mul_pos m0 t0
  have W0 : 0 < W := by rw [hW]; positivity
  have X0 : 0 < X := by rw [hX]; positivity
  have Y0 : 0 < Y := by rw [hY]; positivity
  have J0 : 0 < L + m * u := by positivity
  have y0 : 0 < y := by rw [hy]; have := mul_lt_mul_of_pos_left ut m0; linarith
  have b2 : b ^ 2 = L / (m * t) := by rw [eq_div_iff mt.ne', hL]; exact hm
  have b20 : 0 < b ^ 2 := by positivity
  have hH : (1 + b ^ 2) * (m * t) = W := by rw [hW, hL]; linear_combination hm
  have hH' : 1 + b ^ 2 = W / (m * t) := by rw [eq_div_iff mt.ne']; exact hH
  have H0 : 0 < 1 + b ^ 2 := by positivity
  have bm : b ^ 2 * m = L / t := by rw [b2]; field_simp
  have hU : 1 + b ^ 2 * m ^ 2 = (t + L * m) / t := by rw [show b ^ 2 * m ^ 2 = b ^ 2 * m * m by ring, bm]; field_simp
  have hJ : b ^ 2 * t + u = (L + m * u) / m := by rw [b2]; field_simp
  have e1 : 1 / (b ^ 2 * t + u) = m / (L + m * u) := by rw [hJ, one_div_div]
  have e2 : (1 + b ^ 2 + b ^ 2 * z * (u - t)) / ((1 + b ^ 2) * (b ^ 2 * t + u)) = m * (W + z * L * (u - t)) / (W * (L + m * u)) := by rw [hJ, hH', b2]; field_simp
  have e3 : 1 / (b ^ 2 * m) = t / L := by rw [bm, one_div_div]
  have e4 : z / (1 + b ^ 2) = z * (m * t) / W := by rw [hH', div_div_eq_mul_div]
  have V : 1 + b ^ 2 * m ^ 2 + b ^ 2 * m * u = Y / t := by rw [hU, bm, hY]; field_simp; ring
  have e5 : u / (1 + b ^ 2 * m ^ 2 + b ^ 2 * m * u) = u * t / Y := by rw [V, div_div_eq_mul_div]
  have e6 : (b ^ 2 * z * (1 + b ^ 2 * m ^ 2 - m * u) - u * (1 + b ^ 2)) / ((1 + b ^ 2) * (1 + b ^ 2 * m ^ 2 + b ^ 2 * m * u)) = (L * z * y - u * t * W) / (W * Y) := by rw [V, hU, hH', b2, hy]; field_simp
  have e7 : ∀ s : ℝ, s / (1 + b ^ 2) = s * (m * t) / W := fun s => by rw [hH', div_div_eq_mul_div]
  have e8 : 1 + b ^ 2 * z ^ 2 / (1 + b ^ 2) = X / W := by rw [hH', b2, hX]; field_simp
  have p2 : t / L + z * (m * t) / W = t * (W + m * L * z) / (L * W) := by field_simp
  obtain ⟨q2, h2⟩ : ∃ q, q = m * (W + z * L * (u - t)) / (W * (L + m * u)) := ⟨_, rfl⟩
  obtain ⟨q3, h3⟩ : ∃ q, q = (L * z * y - u * t * W) / (W * Y) := ⟨_, rfl⟩
  obtain ⟨p3, h5⟩ : ∃ q, q = t * X / (W * (W - t * z)) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = max (t * (W + m * L * z) / (L * W)) p3 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = max 0 (max q2 q3) := ⟨_, rfl⟩
  have A0 : 0 ≤ A := (by positivity : 0 ≤ t / L).trans A1
  have C0 : 0 ≤ C := (by positivity : 0 ≤ m / (L + m * u)).trans C1
  have B1 : t / L + z * (m * t) / W ≤ B := by rw [p2, hB]; exact le_max_left _ _
  have i1 : 0 ≤ t / L := by positivity
  have i2 : 0 ≤ z * (m * t) / W := by positivity
  have B0 : 0 ≤ B := by linarith
  have mtX := mul_pos mt X0
  have W2 : 0 < W ^ 2 := by positivity
  have i3 : u * t / Y ≤ t / L := by
    rw [div_le_div_iff₀ Y0 L0, hY]; have := mul_pos t0 t0; have := mul_pos t0 (mul_pos L0 m0); linarith
  have q20 : 0 ≤ q2 := by rw [h2]; exact div_nonneg (mul_nonneg m0.le g0) (by positivity)
  have q30 : -B ≤ q3 := by
    have : -(u * t / Y) ≤ q3 := by
      rw [h3, ← neg_div, div_le_div_iff₀ Y0 (by positivity)]
      have := mul_pos (mul_pos (mul_pos L0 z0) y0) Y0; linarith
    linarith
  -- all products with `W²`
  have AD : A * D * W ^ 2 < m * t * X := by
    rw [hD]; refine mul_max (by rw [mul_zero, zero_mul]; exact mtX) (mul_max ?_ ?_)
    · rw [h2]; refine frac' (by positivity) ?_; have := mul_lt_mul_of_pos_left Aq (mul_pos m0 W0); linarith
    · rw [h3]; refine frac' (by positivity) ?_; have := mul_lt_mul_of_pos_left Ar W0; linarith
  have BC : B * C * W ^ 2 < m * t * X := by
    rw [hB]; refine max_mul ?_ ?_
    · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; have := mul_lt_mul_of_pos_left pC (mul_pos t0 W0); linarith
    · rw [h5, div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; have := mul_lt_mul_of_pos_left pC' (mul_pos (mul_pos t0 X0) W0); linarith
  have BD : B * D * W ^ 2 < m * t * X := by
    rw [hD]; refine mul_max (by rw [mul_zero, zero_mul]; exact mtX) ?_
    rw [hB]; refine max_mul (mul_max ?_ ?_) (mul_max ?_ ?_)
    · rw [h2]; refine frac (by positivity) (by positivity) ?_
      have := mul_pos (mul_pos (mul_pos mt W2) W0) S4
      have e : m * t * X * (L * W * (W * (L + m * u))) - t * (W + m * L * z) * (m * (W + z * L * (u - t))) * W ^ 2 = m * t * W ^ 2 * W * (L ^ 2 * z ^ 2 - L * (u - t + m) * z + L ^ 2 + L * (m * u) - W) := by rw [hX]; linear_combination (-(m * t * W ^ 2 * L ^ 2 * z ^ 2)) * hW
      linarith
    · rw [h3]; refine frac (by positivity) (by positivity) ?_
      have := mul_pos (mul_pos (mul_pos t0 W2) W0) S6
      have e : m * t * X * (L * W * (W * Y)) - t * (W + m * L * z) * (L * z * y - u * t * W) * W ^ 2 = t * W ^ 2 * W * (m * L ^ 2 * u * z ^ 2 - L * (t + L * m - 2 * (m * u * t)) * z + u * t * W + m * L * Y) := by
        rw [hX, hY, hy]; linear_combination (-(t * W ^ 2 * m * L ^ 2 * u * z ^ 2)) * hW
      linarith
    · rw [h5, h2]; refine frac (by positivity) (by positivity) ?_
      have := mul_pos (mul_pos (mul_pos (mul_pos (mul_pos mt X0) W2) W0) u0) (sub_pos.2 S5)
      have e : m * t * X * (W * (W - t * z) * (W * (L + m * u))) - t * X * (m * (W + z * L * (u - t))) * W ^ 2 = m * t * X * W ^ 2 * W * u * (u + m - z) := by
        rw [hL] at hW ⊢; linear_combination (m * t * X * W ^ 2 * u * z) * hW
      linarith
    · rw [h5, h3]; refine frac (by positivity) (by positivity) ?_
      have := mul_pos (mul_pos (mul_pos (mul_pos (mul_pos t0 X0) W2) W0) (by positivity : 0 < t + L * m)) (sub_pos.2 S5)
      have e : m * t * X * (W * (W - t * z) * (W * Y)) - t * X * (L * z * y - u * t * W) * W ^ 2 = t * X * W ^ 2 * W * (t + L * m) * (u + m - z) + t * X * W ^ 2 * (W * (m * L * u + u * t - u * (t + L * m))) := by
        rw [hY, hy]; linear_combination (t * X * W ^ 2 * z * (t + L * m)) * hW
      have e' : W * (m * L * u + u * t - u * (t + L * m)) = 0 := by ring
      rw [e', mul_zero, add_zero] at e; linarith
  have P : ∀ r : ℝ, r * W ^ 2 < m * t * X → r * (1 + b ^ 2) < X / W := fun r hr => by
    rw [hH', mul_div_assoc', div_lt_div_iff₀ mt W0]; linarith
  refine h.bed u0 t0 m0 z0 (1 + b ^ 2) (b ^ 2 * t + u) (1 + b ^ 2 * m ^ 2) rfl rfl rfl ?_ A B C D A0 C0 (by rw [hD]; exact le_max_left _ _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hH', div_mul_eq_mul_div, lt_div_iff₀ mt]; have := mul_pos m0 S0; linarith
  · rw [e4]; linarith
  · rw [e1]; exact C1
  · rw [e2, ← h2]; linarith
  · rw [e2, ← h2, hD]; exact (le_max_left _ _).trans (le_max_right _ _)
  · rw [e3]; exact A1
  · rw [e3, e4]; exact B1
  · rw [e5]; exact i3.trans A1
  · rw [e6, ← h3]; exact q30
  · rw [e6, ← h3, hD]; exact (le_max_right _ _).trans (le_max_right _ _)
  · rw [e7]; exact A2
  · rw [e7]; exact C2
  · have : p3 ≤ B := by rw [hB]; exact le_max_right _ _
    have i := mul_le_mul_of_nonneg_right this (mul_pos W0 S0).le
    rw [h5, div_mul_cancel₀ _ (by positivity)] at i
    have j1 : 1 + b ^ 2 + b ^ 2 * z ^ 2 = X / (m * t) := by rw [hH', b2, hX]; field_simp
    have j2 : B * (1 + b ^ 2) * ((1 + b ^ 2) * m - z) = B * (W * (W - t * z)) / (m * t) / t := by rw [hH']; field_simp
    rw [j1, j2, le_div_iff₀ t0, div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (by linarith) mt.le
  · rw [hH', mul_div_assoc', div_lt_one mt]; exact AC
  · rw [e8]; exact P _ AD
  · rw [e8]; exact P _ BC
  · rw [e8]; exact P _ BD

end ReturnTypes
