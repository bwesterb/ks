import PairTypes.FiveEnd

/-! # Type 7: the scalar inequalities (064za, section 4).  `q = i/j`, `w = 1/i`, `h = 1/j = q w`, `W = 1 + p q`. -/

namespace SameInteriors

/-- From (4): `q < 13/20`. -/
theorem q_lt {p k q w : ℝ} (p0 : 0 < p) (p3 : 3 * p ≤ 1) (k0 : 0 < k) (q0 : 0 < q) (w0 : 0 < w) (q1 : q ≤ 1) (four : k ^ 2 * q ^ 3 * w ^ 2 + q ^ 3 + p * q ^ 2 ≤ p + p ^ 2 * q) : q < 13 / 20 := by
  by_contra n; push Not at n
  have a0 : 0 < k ^ 2 * q ^ 3 * w ^ 2 := by positivity
  have q2 : q ^ 2 ≤ 1 := pow_le_one₀ q0.le q1
  have a1 := mul_le_mul_of_nonneg_right p3 (by linarith : 0 ≤ 1 - q ^ 2)
  have a2 := mul_le_mul_of_nonneg_right (mul_le_mul p3 p3 (by linarith) zero_le_one) q0.le
  have a3 := mul_le_mul_of_nonneg_left n q0.le
  have a4 := mul_le_mul_of_nonneg_left a3 q0.le
  linarith

/-- `h < s`. -/
theorem h_lt {p k q w r s : ℝ} (p0 : 0 < p) (p3 : 3 * p ≤ 1) (pk : p ^ 2 + k ^ 2 = 1) (k0 : 0 < k) (q0 : 0 < q) (w0 : 0 < w) (r0 : 0 < r) (s0 : 0 < s) (rs : r * s = p) (q2 : q < 13 / 20)
    (three : k ^ 2 * (q ^ 2 * w * (r * w + 1)) ≤ (s * q - r) * (1 + p * q)) : q * w < s := by
  by_contra n; push Not at n
  have k2 := pow_pos k0 2
  have W0 : 0 < 1 + p * q := by positivity
  have a1 : p ≤ q * r * w := by rw [← rs]; have := mul_le_mul_of_nonneg_left n r0.le; linarith
  have a2 : s * (p + q) ≤ q ^ 2 * w * (r * w + 1) := by
    have e : q ^ 2 * w * (r * w + 1) = q * w * (q * r * w + q) := by ring
    rw [e]; exact mul_le_mul n (by linarith) (by positivity) (by positivity)
  have a3 := mul_le_mul_of_nonneg_left a2 k2.le
  have a4 := mul_pos r0 W0
  have a5 : s * (k ^ 2 * (p + q)) < s * (q * (1 + p * q)) := by linarith
  have a6 := lt_of_mul_lt_mul_left a5 s0.le
  have ek : k ^ 2 = 1 - p ^ 2 := by linarith
  rw [ek] at a6
  have b1 := mul_le_mul p3 p3 (by linarith) zero_le_one
  have b2 := mul_le_mul p3 q2.le q0.le zero_le_one
  have b3 := mul_le_mul q2.le q2.le q0.le (by norm_num)
  have := mul_pos p0 (by linarith : 0 < 1 - p ^ 2 - p * q - q ^ 2)
  linarith

/-- **(6), first half**: `r ≤ w`. -/
theorem r_le {p k q w r s : ℝ} (p0 : 0 < p) (p3 : 3 * p ≤ 1) (pk : p ^ 2 + k ^ 2 = 1) (k0 : 0 < k) (q0 : 0 < q) (w0 : 0 < w) (r0 : 0 < r) (s0 : 0 < s) (rs : r * s = p) (q2 : q < 13 / 20) (hs : q * w < s) (sq : r < s * q)
    (three : k ^ 2 * (q ^ 2 * w * (r * w + 1)) ≤ (s * q - r) * (1 + p * q))
    (five : (k ^ 2 * (1 + (q * w) ^ 2) + (w * (1 + p * q)) ^ 2) * (s - q * w) ≤ w * (1 + p * q) * (q + p) * (1 + s * (q * w))) : r ≤ w := by
  by_contra n; push Not at n
  obtain ⟨z, hz⟩ : ∃ z, z = w / s := ⟨_, rfl⟩
  have ew : w = z * s := by rw [hz]; field_simp
  have z0 : 0 < z := by rw [hz]; positivity
  have k2 := pow_pos k0 2
  have W0 : 0 < 1 + p * q := by positivity
  have pq0 := mul_pos p0 q0
  have b2 := mul_le_mul p3 q2.le q0.le zero_le_one
  have ek : k ^ 2 = 1 - p ^ 2 := by linarith
  have b1 := mul_le_mul p3 p3 (by linarith) zero_le_one
  have z2 : z < 1 / 2 := by
    have a1 : w * (k ^ 2 * q ^ 2 + (1 + p * q)) < s * (q * (1 + p * q)) := by
      have i1 := mul_lt_mul_of_pos_right n W0
      have i2 : 0 < k ^ 2 * (q ^ 2 * w * (r * w)) := by positivity
      linarith
    have a2 : 2 * (q * (1 + p * q)) ≤ k ^ 2 * q ^ 2 + (1 + p * q) := by
      rw [ek]
      have i1 := mul_le_mul_of_nonneg_left (by linarith : 2 * q - 1 ≤ 3 / 10) pq0.le
      have i2 := mul_le_mul b2 b2 (by linarith) (by norm_num)
      have i3 := mul_le_mul (by linarith : 7 / 20 ≤ 1 - q) (by linarith : 7 / 20 ≤ 1 - q) (by norm_num) (by linarith)
      linarith
    have a3 := mul_le_mul_of_nonneg_left a2 s0.le
    have a4 : 0 < k ^ 2 * q ^ 2 + (1 + p * q) := by positivity
    rw [hz, div_lt_iff₀ s0]
    refine lt_of_mul_lt_mul_right (?_ : _ * (k ^ 2 * q ^ 2 + (1 + p * q)) < _ * (k ^ 2 * q ^ 2 + (1 + p * q))) a4.le
    linarith
  have qz1 : q * z < 1 := by have := mul_lt_mul'' q2 z2 q0.le z0.le; linarith
  -- (5) without `s`
  have f1 : (k ^ 2 * q + z ^ 2 * p * (1 + p * q) ^ 2) * (1 - q * z) ≤ z * q * (1 + p * q) ^ 2 * (q + p) := by
    have i1 : 1 + s * (q * w) ≤ 1 + p * q := by have := mul_lt_mul_of_pos_left n (mul_pos s0 q0); rw [← rs]; linarith
    have i2 := mul_le_mul_of_nonneg_left i1 (by positivity : 0 ≤ w * (1 + p * q) * (q + p))
    have i3 : p ≤ s ^ 2 * q := by rw [← rs]; have := mul_lt_mul_of_pos_left sq s0; linarith
    have i4 : 0 ≤ k ^ 2 * (q * w) ^ 2 * (s - q * w) := mul_nonneg (by positivity) (by linarith)
    have i5 : (k ^ 2 + (w * (1 + p * q)) ^ 2) * (s - q * w) ≤ w * (1 + p * q) ^ 2 * (q + p) := by linarith
    have i6 : s * ((k ^ 2 + z ^ 2 * s ^ 2 * (1 + p * q) ^ 2) * (1 - q * z)) ≤ s * (z * (1 + p * q) ^ 2 * (q + p)) := by rw [ew] at i5; linarith
    have i7 := mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left i6 s0) q0.le
    have i8 : 0 ≤ z ^ 2 * (1 + p * q) ^ 2 * (1 - q * z) := mul_nonneg (by positivity) (by linarith)
    have i9 := mul_le_mul_of_nonneg_left i3 i8
    linarith
  have W2 : (1 + p * q) ^ 2 ≤ 5329 / 3600 := by have := mul_le_mul (by linarith : 1 + p * q ≤ 73 / 60) (by linarith : 1 + p * q ≤ 73 / 60) W0.le (by norm_num); linarith
  have f2 : (3200 / 5329 * q + z ^ 2 * p) * (1 - q * z) ≤ z * q * (q + p) := by
    refine le_of_mul_le_mul_left (?_ : (1 + p * q) ^ 2 * _ ≤ (1 + p * q) ^ 2 * _) (by positivity)
    have i1 := mul_le_mul_of_nonneg_right (by linarith : 3200 / 5329 * (1 + p * q) ^ 2 ≤ k ^ 2) (mul_pos q0 (by linarith : 0 < 1 - q * z)).le
    linarith
  -- linear in `p`
  have g0 : 0 < q * (3200 / 5329 - q * z * (8529 / 5329)) := mul_pos q0 (by have := mul_lt_mul'' q2 z2 q0.le z0.le; linarith)
  have gz : 0 < (3200 / 5329 * (13 / 20) + z ^ 2 / 3) * (1 - 13 / 20 * z) - z * (13 / 20) * (13 / 20 + 1 / 3) := by
    have i1 := mul_pos (by linarith : 0 < 1 / 2 - z) (by have := pow_pos z0 2; linarith : 0 < 3200 / 5329 * (169 / 400) + 767 / 1200 - (z + 1 / 2) / 3 + 13 / 60 * (z ^ 2 + z / 2 + 1 / 4))
    linarith
  have g1 : 0 < (3200 / 5329 * q + z ^ 2 / 3) * (1 - q * z) - z * q * (q + 1 / 3) := by
    have i0 : 0 < 13 / 20 - q := by linarith
    have i1 : 0 < (3200 / 5329 * (13 / 20) * (q * z) + z ^ 2 / 3 + 13 / 20 * (q * z)) * (13 / 20 - q) := mul_pos (by positivity) i0
    have i2 := mul_pos q0 gz
    linarith
  have g2 := mul_nonneg (by linarith : 0 ≤ 1 - 3 * p) g0.le
  have g3 := mul_pos (by linarith : 0 < 3 * p) g1
  linarith

/-- Cauchy, in the form used. -/
theorem cauchy {X Y R θ : ℝ} (X0 : 0 < X) (h : R ^ 2 ≤ X * Y) : 2 * R * θ ≤ X * θ ^ 2 + Y := by
  refine le_of_mul_le_mul_left (?_ : X * _ ≤ X * _) X0
  have := sq_nonneg (X * θ - R); linarith

/-- The last inequality in one variable, `m = √λ`. -/
theorem lastone (m : ℝ) (m0 : 0 < m) : 0 < 19 * m ^ 6 - 20 * m ^ 4 + 10 * m ^ 3 - 13 * m ^ 2 + 7 := by
  have a1 : 0 ≤ (m - 5 / 6) ^ 2 * (10 * m + 25 / 6) := by positivity
  have a2 : 0 ≤ (19 * m ^ 2 + 50 / 7) * (m ^ 2 - 5 / 7) ^ 2 := by positivity
  have a3 : 0 ≤ m ^ 2 := by positivity
  have a4 := sq_nonneg (m ^ 2 - 5 / 7)
  linarith

/-- **(6), second half**: `p w s < 1`. -/
theorem pws_lt {p k q w r s : ℝ} (p0 : 0 < p) (pk : p ^ 2 + k ^ 2 = 1) (k0 : 0 < k) (q0 : 0 < q) (w0 : 0 < w) (r0 : 0 < r) (s0 : 0 < s) (rs : r * s = p) (hs : q * w < s) (one : 4 * (p ^ 2 * (1 + r ^ 2) * (1 + s ^ 2)) ≤ k ^ 4)
    (three : k ^ 2 * (q ^ 2 * w * (r * w + 1)) ≤ (s * q - r) * (1 + p * q)) (four : k ^ 2 * q ^ 3 * w ^ 2 + q ^ 3 + p * q ^ 2 ≤ p + p ^ 2 * q)
    (five : (k ^ 2 * (1 + (q * w) ^ 2) + (w * (1 + p * q)) ^ 2) * (s - q * w) ≤ w * (1 + p * q) * (q + p) * (1 + s * (q * w))) : p * w * s < 1 := by
  by_contra n; push Not at n
  have k2 := pow_pos k0 2
  have W0 : 0 < 1 + p * q := by positivity
  have ek : k ^ 2 = 1 - p ^ 2 := by linarith
  -- (1)
  have c1 : 4 * p ^ 2 * s ^ 2 < 1 - 6 * p ^ 2 := by
    have e : k ^ 4 = (1 - p ^ 2) ^ 2 := by rw [← ek]; ring
    rw [e] at one
    have i1 : 0 < p ^ 2 * r ^ 2 := by positivity
    have i2 : p ^ 2 * (1 + r ^ 2) * (1 + s ^ 2) = p ^ 2 + p ^ 2 * r ^ 2 + p ^ 2 * s ^ 2 + p ^ 4 := by rw [← rs]; ring
    have i3 : 0 < p ^ 4 := by positivity
    linarith
  have c0 : 0 < 1 - 6 * p ^ 2 := lt_trans (by positivity) c1
  obtain ⟨N, hN⟩ : ∃ N, N = 1 / (1 - 6 * p ^ 2) := ⟨_, rfl⟩
  have N1 : N * (1 - 6 * p ^ 2) = 1 := by rw [hN]; field_simp
  have N0 : 0 < N := by rw [hN]; positivity
  have c2 : 4 * p ^ 2 * s ^ 2 * N < 1 := by have := mul_lt_mul_of_pos_right c1 N0; linarith
  obtain ⟨l, hl⟩ : ∃ l, l = p / q := ⟨_, rfl⟩
  have l0 : 0 < l := by rw [hl]; positivity
  have ep : p = l * q := by rw [hl]; field_simp
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = q * w / s := ⟨_, rfl⟩
  have μ0 : 0 < μ := by rw [hμ]; positivity
  have μs : μ * s = q * w := by rw [hμ]; field_simp
  have μ1 : μ < 1 := by rw [hμ, div_lt_one s0]; exact hs
  obtain ⟨d, hd⟩ : ∃ d, d = r / (s * q) := ⟨_, rfl⟩
  have d0 : 0 < d := by rw [hd]; positivity
  have ds : d * s ^ 2 = l := by rw [hd, hl, ← rs]; field_simp
  have rw' : r * w = l * μ := by rw [hμ, hl, ← rs]; field_simp
  -- (5)
  have b5 : (1 + p * q) * (1 - μ) ≤ (q + p) ^ 2 := by
    have sh : 0 < s - q * w := by linarith
    have wW : 0 < w * (1 + p * q) := by positivity
    have i1 : 0 < k ^ 2 * (1 + (q * w) ^ 2) * (s - q * w) := by positivity
    have i2 : w * (1 + p * q) * (s - q * w) ≤ (q + p) * (1 + s * (q * w)) := by
      refine le_of_mul_le_mul_left (?_ : (w * (1 + p * q)) * _ ≤ (w * (1 + p * q)) * _) wW; linarith
    have i3 := mul_le_mul_of_nonneg_left n (by positivity : 0 ≤ q + p)
    refine le_of_mul_le_mul_left (?_ : (w * s) * _ ≤ (w * s) * _) (by positivity)
    have e : w * s * ((1 + p * q) * (1 - μ)) = w * (1 + p * q) * (s - μ * s) := by ring
    rw [e, μs]; linarith
  -- (3)
  have b3 : k ^ 2 * (μ * (l * μ + 1)) ≤ (1 - d) * (1 + p * q) := by
    refine le_of_mul_le_mul_left (?_ : (s * q) * _ ≤ (s * q) * _) (by positivity)
    have e1 : s * q * (k ^ 2 * (μ * (l * μ + 1))) = k ^ 2 * (q * (μ * s) * (r * w + 1)) := by rw [rw']; ring
    have e2 : s * q * ((1 - d) * (1 + p * q)) = (s * q - r) * (1 + p * q) := by rw [hd]; field_simp
    rw [e1, e2, μs]; linarith
  have b6 : k ^ 2 - 2 * (q + p) ^ 2 ≤ k ^ 2 * μ ^ 2 := by
    have i1 := mul_nonneg k2.le (sq_nonneg (1 - μ))
    have i2 := mul_le_mul_of_nonneg_right (by have := mul_pos p0 q0; have := pow_pos p0 2; linarith : k ^ 2 ≤ 1 + p * q) (by linarith : 0 ≤ 1 - μ)
    linarith
  have q2 : 0 < q ^ 2 := by positivity
  have b7 : 4 * l ^ 3 * q ^ 2 * N < d := by
    refine lt_of_mul_lt_mul_right (?_ : _ * s ^ 2 < _ * s ^ 2) (by positivity)
    rw [ds]; have := mul_lt_mul_of_pos_left c2 l0; rw [ep] at this; linarith
  have b8 : 4 * l ^ 3 * q ^ 2 * N + l * (k ^ 2 - 2 * (q + p) ^ 2) - l * (1 + l) * q ^ 2 < (q + p) ^ 2 := by
    have i1 := mul_le_mul_of_nonneg_left b6 l0.le
    have i2 : 0 < d * (p * q) := by positivity
    have i3 : 1 + p * q - k ^ 2 = l * (1 + l) * q ^ 2 := by rw [ek, ep]; ring
    have i4 := mul_lt_mul_of_pos_left μ1 (by positivity : 0 < l * (1 + l) * q ^ 2)
    rw [← i3] at i4 ⊢
    linarith
  obtain ⟨L, hL⟩ : ∃ L, L = l / q ^ 2 := ⟨_, rfl⟩
  have Lq : L * q ^ 2 = l := by rw [hL]; field_simp
  -- (7)
  have seven : 4 * l ^ 3 * N + L < 1 + 5 * l + 6 * l ^ 2 + 3 * l ^ 3 := by
    refine lt_of_mul_lt_mul_right (?_ : _ * q ^ 2 < _ * q ^ 2) q2.le
    rw [ek, ep] at b8
    have e : (4 * l ^ 3 * N + L) * q ^ 2 = 4 * l ^ 3 * q ^ 2 * N + L * q ^ 2 := by ring
    rw [e, Lq]; linarith
  have b4 : k ^ 2 * w ^ 2 + 1 + l ≤ L + l ^ 2 := by
    refine le_of_mul_le_mul_right (?_ : _ * q ^ 3 ≤ _ * q ^ 3) (by positivity)
    have e : (L + l ^ 2) * q ^ 3 = (L * q ^ 2) * q + l ^ 2 * q ^ 3 := by ring
    rw [e, Lq]; rw [ep] at four; linarith
  have b9 : 4 * N < w ^ 2 := by
    have i1 : 1 ≤ (p * w * s) ^ 2 := one_le_pow₀ n
    have i2 := mul_le_mul_of_nonneg_left i1 N0.le
    have i3 := mul_lt_mul_of_pos_left c2 (pow_pos w0 2)
    linarith
  have b10 : 5 / 3 + l - l ^ 2 + 10 / 3 * N < L := by
    have i1 := mul_lt_mul_of_pos_left b9 k2
    have i2 : k ^ 2 * (4 * N) = 2 / 3 + 10 / 3 * N := by rw [ek]; linear_combination (2 / 3 : ℝ) * N1
    linarith
  obtain ⟨m, m0, ml⟩ : ∃ m, 0 < m ∧ m ^ 2 = l := ⟨√l, Real.sqrt_pos.2 l0, Real.sq_sqrt l0.le⟩
  -- Cauchy with `θ = 6p²/(1-6p²)`
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = 6 * p ^ 2 * N := ⟨_, rfl⟩
  have θ0 : 0 < θ := by rw [hθ]; positivity
  have Nθ : N = 1 + θ := by rw [hθ]; linear_combination N1
  have Lθ : L * θ = 6 * l ^ 3 * N := by rw [hθ, hL, ep]; field_simp
  have cc := cauchy (X := 20 / 9 + 4 * m ^ 6) (Y := 2 * m ^ 6) (R := (5 * m ^ 3 + 5 * m ^ 6) / 3) (θ := θ) (by positivity) (by
    have : 0 ≤ m ^ 6 * (47 * (m ^ 3 - 25 / 47) ^ 2 + 80 / 47) := by positivity
    linarith)
  have lo := lastone m m0
  have l3 : l ^ 3 = m ^ 6 := by rw [← ml]; ring
  have l2 : l ^ 2 = m ^ 4 := by rw [← ml]; ring
  rw [l3] at seven Lθ
  rw [l2] at seven b10
  rw [← ml] at seven b10
  rw [Nθ] at seven b10 Lθ
  -- everything times `θ`
  have fin : 0 < θ * (1 + 5 * m ^ 2 + 6 * m ^ 4 + 3 * m ^ 6 - (4 * m ^ 6 * (1 + θ) + L)) := mul_pos θ0 (by linarith)
  have fin2 := mul_pos θ0 (sub_pos.2 b10)
  have fin3 := mul_pos θ0 lo
  linarith

end SameInteriors
