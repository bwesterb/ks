import LastRange.Algebra

/-! # The last range: what follows when the test `B, A, E` fails -/

namespace LastRange

/-- The range `Rest` of M587 in the variables `X = (1-V) m`, `y = 1 - (1+K) l m`; `cd` and `ce` are multiplied out. -/
structure Rng (B K V l X y : ℝ) : Prop where
  K3 : 3 < K
  V0 : 0 < V
  V1 : V < 1
  B0 : 0 < B
  l0 : 0 < l
  hB : B = K * l
  y0 : 0 < y
  y1 : y < 1
  X0 : 0 < X
  r1 : (1 + K) * l * X = (1 - V) * (1 - y)
  BK : 4 ≤ B * K
  bd : l * (1 + B + K * V ^ 2) ≤ (1 + B) * V
  ab : V * (1 + B) * y ≤ l * (1 + X)
  cd : (1 + K) * (1 - y) * V * (1 + B + K * V ^ 2) ≤ (1 + K * y) * (1 + K * V) * ((1 + K) * l + (1 - V))
  ce : (1 - V) * ((1 + K * y) ^ 2 + K * (1 - y) ^ 2 + K * (1 - V) * (1 - y) * X) ≤ (1 - y) * (1 + K * V) * (1 + K * y)

variable {B K V l X y : ℝ}

theorem Rng.lV (h : Rng B K V l X y) : l < V := by
  obtain ⟨K3, V0, V1, B0, l0, hB, y0, y1, X0, r1, BK, bd, ab, cd, ce⟩ := h
  refine lt_of_mul_lt_mul_right (?_ : _ * (1 + B) < _ * (1 + B)) (by linarith)
  have : 0 < l * (K * V ^ 2) := mul_pos l0 (mul_pos (by linarith) (pow_pos V0 2)); linarith

/-- (2) of 064zzk: `u > 4/3` and `K < 2 u²`. -/
theorem Rng.u_big (h : Rng B K V l X y) : 4 / 3 < K * V ∧ K < 2 * (K * V) ^ 2 := by
  have lV := h.lV
  obtain ⟨K3, V0, V1, B0, l0, hB, y0, y1, X0, r1, BK, bd, ab, cd, ce⟩ := h
  have K0 : 0 < K := by linarith
  have L0 : 0 < 1 - V := by linarith
  have z0 : 0 < 1 - y := by linarith
  obtain ⟨u, hu⟩ : ∃ u, u = K * V := ⟨_, rfl⟩
  have u0 : 0 < u := by rw [hu]; positivity
  rw [← hu]
  rcases le_or_gt (18 / 5) K with c | c
  · obtain ⟨s, s0, hs⟩ : ∃ s : ℝ, 0 < s ∧ s ^ 2 = K := ⟨√K, Real.sqrt_pos.2 K0, Real.sq_sqrt K0.le⟩
    have s9 : 17 / 9 < s := by
      by_contra d; push Not at d; have := pow_le_pow_left₀ s0.le d 2; linarith
    have q0 : 0 < 1 + K * y := by positivity
    have k : 2 * s * (1 - V) ≤ 1 + u := by
      refine le_of_mul_le_mul_right (?_ : _ * ((1 - y) * (1 + K * y)) ≤ _ * ((1 - y) * (1 + K * y))) (mul_pos z0 q0)
      have a := mul_nonneg L0.le (sq_nonneg ((1 + K * y) - s * (1 - y)))
      have b : 0 < (1 - V) * (K * (1 - V) * (1 - y) * X) := by positivity
      have e : ((1 + K * y) - s * (1 - y)) ^ 2 = (1 + K * y) ^ 2 + K * (1 - y) ^ 2 - 2 * s * ((1 - y) * (1 + K * y)) := by rw [← hs]; ring
      rw [e] at a; rw [← hu] at ce; linarith
    have k2 : s * (2 * s - 1) ≤ u * (s + 2) := by
      refine le_of_mul_le_mul_right (?_ : _ * s ≤ _ * s) s0
      have a := mul_le_mul_of_nonneg_right k (by positivity : 0 ≤ s ^ 2)
      have e : V * s ^ 2 = u := by rw [hs, hu]; ring
      have : 2 * s * (1 - V) * s ^ 2 = 2 * s * (s ^ 2 - V * s ^ 2) := by ring
      rw [this, e] at a; linarith
    have k3 : 5 / 7 * s < u := by
      refine lt_of_mul_lt_mul_right (?_ : _ * (s + 2) < _ * (s + 2)) (by linarith)
      have := mul_pos s0 (by linarith : 0 < 9 * s - 17); linarith
    refine ⟨by linarith, ?_⟩
    have := mul_self_lt_mul_self (by positivity) k3
    have := mul_pos s0 s0
    rw [← hs]; linarith
  · have B1 : 10 / 9 < B := by
      by_contra d; push Not at d; have := mul_le_mul d c.le K0.le (by norm_num); nlinarith
    have bd' : B * (1 + B + u * V) ≤ (1 + B) * u := by
      have := mul_le_mul_of_nonneg_left bd K0.le
      rw [hu, hB]; rw [hB] at this; linarith
    have V5 : 5 / 18 * u ≤ V := by rw [hu]; have := mul_lt_mul_of_pos_right c V0; linarith
    have u27 : 27 / 20 < u := by
      by_contra d; push Not at d
      have a : 5 / 18 * u ^ 2 ≤ u * V := by have := mul_le_mul_of_nonneg_left V5 u0.le; linarith
      have b := mul_le_mul_of_nonneg_left a B0.le
      have c1 : B * (5 / 18 * u ^ 2) ≥ 10 / 9 * (5 / 18 * u ^ 2) := mul_le_mul_of_nonneg_right B1.le (by positivity)
      have c2 : (1 + B) * (u - B) ≤ 19 / 9 * (u - 10 / 9) := by nlinarith
      nlinarith
    refine ⟨by linarith, ?_⟩
    have := mul_self_lt_mul_self (by norm_num) u27; linarith

/-- The third bound of (2): `H + u < u N`. -/
theorem Rng.QN (h : Rng B K V l X y) : 1 + B + K * V < K * V * (1 + B + K * V ^ 2) := by
  obtain ⟨u4, Ku⟩ := h.u_big
  obtain ⟨K3, V0, V1, B0, l0, hB, y0, y1, X0, r1, BK, bd, ab, cd, ce⟩ := h
  have K0 : 0 < K := by linarith
  obtain ⟨u, hu⟩ : ∃ u, u = K * V := ⟨_, rfl⟩
  rw [← hu] at u4 Ku ⊢
  have u0 : 0 < u := by linarith
  have a : 1 / 2 * u < u * (K * V ^ 2) := by
    have e : u * (K * V ^ 2) * K = u ^ 3 := by rw [hu]; ring
    refine lt_of_mul_lt_mul_right (?_ : _ * K < _ * K) K0.le
    rw [e]; have := mul_lt_mul_of_pos_left Ku u0; linarith
  have b : 2 < B * u ^ 2 := by have := mul_lt_mul_of_pos_left Ku B0; linarith
  have c : 1 < 1 / 2 * u + B * (u - 1) := by
    refine lt_of_mul_lt_mul_right (?_ : _ * u ^ 2 < _ * u ^ 2) (by positivity)
    have d := mul_lt_mul_of_pos_right b (by linarith : 0 < u - 1)
    have e : 0 < (u - 4 / 3) * u ^ 2 := mul_pos (by linarith) (by positivity)
    nlinarith
  linarith

/-- The quotients. -/
theorem Rng.quot (h : Rng B K V l X y) : ∃ r ξ : ℝ, 0 < r ∧ 0 < ξ ∧ 1 + K * y = r * (1 - y) ∧ X = ξ * (1 - y) ∧ 1 + K = (r + K) * (1 - y) ∧ (1 + K) * y = (r - 1) * (1 - y) ∧ (1 + K) * l * ξ = 1 - V := by
  obtain ⟨K3, V0, V1, B0, l0, hB, y0, y1, X0, r1, BK, bd, ab, cd, ce⟩ := h
  have z0 : 0 < 1 - y := by linarith
  have K0 : 0 < K := by linarith
  have e1 : 1 + K * y = (1 + K * y) / (1 - y) * (1 - y) := (div_mul_cancel₀ _ z0.ne').symm
  have e2 : X = X / (1 - y) * (1 - y) := (div_mul_cancel₀ _ z0.ne').symm
  refine ⟨(1 + K * y) / (1 - y), X / (1 - y), by positivity, by positivity, e1, e2, by linarith, by linarith, mul_right_cancel₀ z0.ne' ?_⟩
  rw [mul_assoc, ← e2]; exact r1

/-- With `Λ ≤ V (1 + u/6)`: `u > 8/3`, and the normalised form of A, B. -/
theorem Rng.small (h : Rng B K V l X y) (M : (1 + K) * l ≤ V * (1 + K * V / 6)) : ∃ r ξ u H j q₀ : ℝ, 0 < r ∧ 0 < ξ ∧ u = K * V ∧ H = 1 + B ∧ B = j * H ∧ q₀ * u = j ∧ l = q₀ * V * H ∧ 1 + K * y = r * (1 - y) ∧ X = ξ * (1 - y) ∧ 1 + K = (r + K) * (1 - y) ∧ (1 + K) * y = (r - 1) * (1 - y) ∧ (1 + K) * l * ξ = 1 - V ∧
    8 / 3 < u ∧ 0 < j ∧ j < 1 ∧ H * (1 - j) = 1 ∧ r * V * (1 - q₀) ≤ 1 + j * V ∧ j * (u + 1) ≤ u * (1 + u / 6) * (1 - j) ∧ 1 - V ≤ (1 + u / 6) * (V * ξ) := by
  obtain ⟨r, ξ, r0, ξ0, e1, e2, e3, e4, e5⟩ := h.quot
  obtain ⟨K3, V0, V1, B0, l0, hB, y0, y1, X0, r1, BK, bd, ab, cd, ce⟩ := h
  have z0 : 0 < 1 - y := by linarith
  have K0 : 0 < K := by linarith
  obtain ⟨u, hu⟩ : ∃ u, u = K * V := ⟨_, rfl⟩
  have u0 : 0 < u := by rw [hu]; positivity
  obtain ⟨H, hH⟩ : ∃ H, H = 1 + B := ⟨_, rfl⟩
  have H0 : 0 < H := by rw [hH]; linarith
  obtain ⟨j, hj⟩ : ∃ j, j * H = B := ⟨_, div_mul_cancel₀ _ H0.ne'⟩
  obtain ⟨q₀, hq⟩ : ∃ q, q * u = j := ⟨_, div_mul_cancel₀ _ u0.ne'⟩
  have j0 : 0 < j := pos_of_mul_pos_left (by rw [hj]; exact B0) H0.le
  have hj1 : H * (1 - j) = 1 := by rw [mul_sub, mul_comm H j, hj, hH]; ring
  have j1 : 0 < 1 - j := pos_of_mul_pos_right (by rw [hj1]; exact one_pos) H0.le
  have hl : l = q₀ * V * H := by
    refine mul_right_cancel₀ K0.ne' ?_
    have : q₀ * V * H * K = q₀ * (K * V) * H := by ring
    rw [this, ← hu, hq, hj, hB]; ring
  have M' : q₀ * V + j ≤ V * (1 + u / 6) * (1 - j) := by
    refine le_of_mul_le_mul_right (?_ : _ * H ≤ _ * H) H0
    have a : (q₀ * V + j) * H = (1 + K) * l := by rw [add_mul, hj, ← hl, hB]; ring
    have b : V * (1 + u / 6) * (1 - j) * H = V * (1 + u / 6) * (H * (1 - j)) := by ring
    rw [a, b, hj1, hu]; linarith
  refine ⟨r, ξ, u, H, j, q₀, r0, ξ0, hu, hH, hj.symm, hq, hl, e1, e2, e3, e4, e5, ?_, j0, by linarith, hj1, ?_, ?_, ?_⟩
  · have a := mul_le_mul_of_nonneg_left M K0.le
    have b : K * ((1 + K) * l) = B + B * K := by rw [hB]; ring
    have c : K * (V * (1 + K * V / 6)) = u * (1 + u / 6) := by rw [hu]; ring
    rw [b, c] at a
    by_contra d; push Not at d
    have : u * (1 + u / 6) ≤ 8 / 3 * (1 + 8 / 3 / 6) := mul_le_mul d (by linarith) (by positivity) (by norm_num)
    linarith
  · have a : V * H * (r - 1) ≤ l * (r + K) + (1 - V) := by
      refine le_of_mul_le_mul_right (?_ : _ * (1 - y) ≤ _ * (1 - y)) z0
      have := mul_le_mul_of_nonneg_left ab (by linarith : 0 ≤ 1 + K)
      have x1 : V * H * (r - 1) * (1 - y) = (1 + K) * (V * (1 + B) * y) := by rw [hH, mul_assoc, ← e4]; ring
      have x2 : (l * (r + K) + (1 - V)) * (1 - y) = (1 + K) * (l * (1 + X)) := by
        have : (l * (r + K) + (1 - V)) * (1 - y) = l * ((r + K) * (1 - y)) + (1 - V) * (1 - y) := by ring
        rw [this, ← e3, ← r1]; ring
      rw [x1, x2]; exact this
    refine le_of_mul_le_mul_right (?_ : _ * H ≤ _ * H) H0
    have x1 : r * V * (1 - q₀) * H = V * H * r - r * (q₀ * V * H) := by ring
    have x2 : (1 + j * V) * H = H + V * (j * H) := by ring
    have x3 : l * (r + K) = r * l + B := by rw [hB]; ring
    rw [x1, x2, ← hl, hj]; rw [x3] at a
    have x4 : V * H = V + V * B := by rw [hH]; ring
    linarith
  · refine le_of_mul_le_mul_right (?_ : _ * V ≤ _ * V) V0
    have a := mul_le_mul_of_nonneg_right M' u0.le
    have b : (q₀ * V + j) * u = j * V + j * u := by rw [add_mul, ← hq]; ring
    have c := mul_le_mul_of_nonneg_left V1.le (mul_pos j0 u0).le
    linarith
  · have := mul_le_mul_of_nonneg_right M ξ0.le
    rw [e5, ← hu] at this; linarith

/-- The second row of the test `B, A, E`, both halves. -/
def Five' (B K V l X y : ℝ) : Prop := (1 + B) * V * (1 + K) * ((1 + K * y) ^ 2 + K * (1 - y) ^ 2 + K * (1 - V) * (1 - y) * X) ≤
  (1 + K) * l * ((1 + K * y) ^ 2 + K * (1 - y) ^ 2 + K * (1 - V) * (1 - y) * X) + (1 + K * V) * (1 + K * y) * ((1 - V) * (1 - y) + (1 + B) * ((1 + K * y) - (1 - y)))

def Six' (B K V l X y : ℝ) : Prop := (1 + B) * V * (1 + K) * ((1 + K * y) ^ 2 + K * (1 - y) ^ 2 + K * (1 - V) * (1 - y) * X) ≤
  (1 + K * V) * (1 + K * y) * ((1 + K) * l + (1 - V) * (1 - y) + (1 + B) * ((1 + K * y) - (1 - y)))

theorem Rng.not_small (h : Rng B K V l X y) (c : (1 + B) * X ≤ y ∨ Five' B K V l X y ∨ Six' B K V l X y) : V * (1 + K * V / 6) < (1 + K) * l := by
  by_contra M; push Not at M
  obtain ⟨r, ξ, u, H, j, q₀, r0, ξ0, hu, hH, hj, hq, hl, e1, e2, e3, e4, e5, u8, j0, j1, hj1, hR, hju, hρ⟩ := h.small M
  obtain ⟨K3, V0, V1, B0, l0, hB, y0, y1, X0, r1, BK, bd, ab, cd, ce⟩ := h
  have z0 : 0 < 1 - y := by linarith
  have K0 : 0 < K := by linarith
  have u0 : 0 < u := by linarith
  have H0 : 0 < H := by rw [hH]; linarith
  have L0 : 0 < 1 - V := by linarith
  have q0 : 0 < q₀ := pos_of_mul_pos_left (by rw [hq]; exact j0) u0.le
  obtain ⟨S, hS⟩ : ∃ S, S = r ^ 2 + K + K * (1 - V) * ξ := ⟨_, rfl⟩
  have SS : (1 + K * y) ^ 2 + K * (1 - y) ^ 2 + K * (1 - V) * (1 - y) * X = S * (1 - y) ^ 2 := by rw [e1, e2, hS]; ring
  have Λe : (1 + K) * l = H * (q₀ * V + j) := by rw [mul_add, mul_comm H j, ← hj, hB, hl]; ring
  have HJ : H * V * (1 + K) = H * (V + u) := by rw [hu]; ring
  have z2 := pow_pos z0 2
  have fin : ∀ p c₀ : ℝ, p ≤ 1 - V + q₀ * V + j → u + V - q₀ * V - j ≤ c₀ → c₀ * (K + K * (1 - V) * ξ) ≤ p * r ^ 2 → False := fun p c₀ hp hc k => by
    have a := core u8 V0 V1 j0 j1 hq (mul_pos r0 V0) hR hρ hju
    have b := mul_le_mul_of_nonneg_right k (pow_pos V0 2).le
    have c : 0 < (K + K * (1 - V) * ξ) * V ^ 2 := by positivity
    have d := mul_le_mul_of_nonneg_right hc c.le
    have e := mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ (r * V) ^ 2)
    have f : (K + K * (1 - V) * ξ) * V ^ 2 = u * (V + (1 - V) * (V * ξ)) := by rw [hu]; ring
    rw [f] at d
    have g : c₀ * (K + K * (1 - V) * ξ) * V ^ 2 = c₀ * (u * (V + (1 - V) * (V * ξ))) := by rw [← f]; ring
    rw [g] at b; linarith
  rcases c with c | c | c
  · -- the first row
    refine first_row u8 V0 V1 j0 j1 hq hR hju ?_ ?_
    · have a : H * ((1 + K) * ξ) ≤ r - 1 := by
        refine le_of_mul_le_mul_right (?_ : _ * (1 - y) ≤ _ * (1 - y)) z0
        have := mul_le_mul_of_nonneg_left c (by linarith : 0 ≤ 1 + K)
        rw [e2, ← hH] at this; linarith
      have b := mul_le_mul_of_nonneg_left a l0.le
      have b1 : l * (H * ((1 + K) * ξ)) = (1 - V) * H := by rw [← e5]; ring
      rw [b1, hl] at b
      refine le_of_mul_le_mul_right (?_ : _ * H ≤ _ * H) H0
      linarith
    · have N : 1 + B + K * V ^ 2 = H * (1 + (1 - j) * u * V) := by
        have : H * (1 + (1 - j) * u * V) = H + H * (1 - j) * (u * V) := by ring
        rw [this, hj1, hH, hu]; ring
      have W : (1 + K) * l + (1 - V) = H * (1 - V * (1 - j - q₀)) := by
        have : (1 : ℝ) - V = (1 - V) * (H * (1 - j)) := by rw [hj1, mul_one]
        rw [Λe, this]; ring
      rw [N, W, e1, ← hu] at cd
      refine le_of_mul_le_mul_right (?_ : _ * (H * (1 - y)) ≤ _ * (H * (1 - y))) (mul_pos H0 z0)
      have := mul_le_mul_of_nonneg_left cd V0.le
      have x : (u + V) * V = V * ((1 + K) * V) := by rw [hu]; ring
      rw [x]; linarith
  · unfold Five' at c
    rw [SS, e1, ← hH, ← hu, HJ, Λe] at c
    have c' : (V + u - q₀ * V - j) * S ≤ (1 + u) * r ^ 2 := by
      refine le_of_mul_le_mul_right (?_ : _ * (H * (1 - y) ^ 2) ≤ _ * (H * (1 - y) ^ 2)) (mul_pos H0 z2)
      have : 0 < (1 + u) * r * (B + V) * (1 - y) ^ 2 := by positivity
      have e : (1 + u) * (r * (1 - y)) * ((1 - V) * (1 - y) + H * (r * (1 - y) - (1 - y))) = (1 + u) * r ^ 2 * (H * (1 - y) ^ 2) - (1 + u) * r * (B + V) * (1 - y) ^ 2 := by rw [hH]; ring
      rw [e] at c; linarith
    refine fin (1 - V + q₀ * V + j) (V + u - q₀ * V - j) le_rfl (by linarith) ?_
    rw [hS] at c'; linarith
  · unfold Six' at c
    rw [SS, e1, ← hH, ← hu, HJ] at c
    have Λz : (1 + K) * l = H * (q₀ * V * r + j) * (1 - y) := by
      have : H * (q₀ * V * r + j) = l * (r + K) := by rw [mul_add, mul_comm H j, ← hj, hB, hl]; ring
      rw [this, e3]; ring
    have c' : (V + u) * S ≤ (1 + u) * (1 + q₀ * V) * r ^ 2 := by
      refine le_of_mul_le_mul_right (?_ : _ * (H * (1 - y) ^ 2) ≤ _ * (H * (1 - y) ^ 2)) (mul_pos H0 z2)
      have : 0 < (1 + u) * r * V * (1 - y) ^ 2 := by positivity
      have e : (1 + u) * (r * (1 - y)) * (H * (q₀ * V * r + j) * (1 - y) + (1 - V) * (1 - y) + H * (r * (1 - y) - (1 - y))) = (1 + u) * (1 + q₀ * V) * r ^ 2 * (H * (1 - y) ^ 2) - (1 + u) * r * V * (1 - y) ^ 2 := by
        have : j * H = H - 1 := by rw [← hj, hH]; ring
        linear_combination (1 + u) * r * (1 - y) ^ 2 * this
      rw [Λz, e] at c; linarith
    have jV := mul_pos j0 L0
    have quV : q₀ * u * V = j * V := by rw [hq]
    have := mul_pos q0 V0
    refine fin ((1 + u) * (1 + q₀ * V) - V - u) (V + u) (by linarith) (by linarith) ?_
    rw [hS] at c'; linarith

/-- `a < Λ` of 064zzk. -/
theorem Rng.Xy (h : Rng B K V l X y) (c : (1 + B) * X ≤ y ∨ Five' B K V l X y ∨ Six' B K V l X y) : X < (1 + K) * y := by
  by_contra d; push Not at d
  have lV := h.lV
  have u4 := h.u_big.1
  obtain ⟨r, ξ, r0, ξ0, e1, e2, e3, e4, e5⟩ := h.quot
  obtain ⟨K3, V0, V1, B0, l0, hB, y0, y1, X0, r1, BK, bd, ab, cd, ce⟩ := h
  have z0 : 0 < 1 - y := by linarith
  have K0 : 0 < K := by linarith
  have L0 : 0 < 1 - V := by linarith
  have z2 := pow_pos z0 2
  obtain ⟨u, hu⟩ : ∃ u, u = K * V := ⟨_, rfl⟩
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = (1 + K) * l := ⟨_, rfl⟩
  have Λ0 : 0 < Λ := by rw [hΛ]; positivity
  have d' : r - 1 ≤ ξ := le_of_mul_le_mul_right (by rw [← e4, ← e2]; exact d) z0
  obtain ⟨S, hS⟩ : ∃ S, S = r ^ 2 + K + K * (1 - V) * ξ := ⟨_, rfl⟩
  have SS : (1 + K * y) ^ 2 + K * (1 - y) ^ 2 + K * (1 - V) * (1 - y) * X = S * (1 - y) ^ 2 := by rw [e1, e2, hS]; ring
  rw [SS, e1, ← hu] at ce
  have ce' : (1 - V) * S ≤ (1 + u) * r := le_of_mul_le_mul_right (by linarith : _ * (1 - y) ^ 2 ≤ _ * (1 - y) ^ 2) z2
  have Λr : Λ * (r - 1) ≤ 1 - V := by rw [← e5, ← hΛ]; exact mul_le_mul_of_nonneg_left d' Λ0.le
  rcases c with c | c | c
  · have : 0 < B * X := mul_pos B0 X0
    have : 0 < K * y := mul_pos K0 y0
    linarith
  · unfold Five' at c
    rw [SS, e1, ← hu, ← hΛ] at c
    have c' : ((1 + B) * (1 + u) - Λ - (1 - V) ^ 2) * S ≤ (1 + u) * (1 + B) * r ^ 2 := by
      have a := mul_le_mul_of_nonneg_left ce' (by linarith : 0 ≤ B + V)
      have b : ((1 + B) * V * (1 + K) - Λ) * S ≤ (1 + u) * r * ((1 - V) + (1 + B) * (r - 1)) :=
        le_of_mul_le_mul_right (by linarith : _ * (1 - y) ^ 2 ≤ _ * (1 - y) ^ 2) z2
      have e : V * (1 + K) = V + u := by rw [hu]; ring
      have e' : (1 + B) * V * (1 + K) = (1 + B) * (V + u) := by rw [← e]; ring
      rw [e'] at b; linarith
    obtain ⟨A, hA⟩ : ∃ A, A = (1 + B) * (1 + u) - Λ - (1 - V) ^ 2 := ⟨_, rfl⟩
    obtain ⟨G, hG⟩ : ∃ G, G = Λ + (1 - V) ^ 2 := ⟨_, rfl⟩
    have G0 : 0 < G := by rw [hG]; positivity
    rw [← hA] at c'
    have AG : (1 + u) * (1 + B) = A + G := by rw [hA, hG]; ring
    have ΛS : Λ * S = Λ * r ^ 2 + K * G := by rw [hS, hG]; rw [← hΛ] at e5; linear_combination K * (1 - V) * e5
    have c2 : A * K ≤ Λ * r ^ 2 := by
      have a := mul_le_mul_of_nonneg_left c' Λ0.le
      have b : Λ * (A * S) = A * (Λ * S) := by ring
      rw [b, ΛS, AG] at a
      exact le_of_mul_le_mul_right (by linarith : _ * G ≤ _ * G) G0
    have KΛ : K * Λ = B + B * K := by rw [hΛ, hB]; ring
    have Λs : Λ + (1 - V) < 1 + B := by rw [hΛ]; linarith
    have c3 : (Λ * r) ^ 2 < (1 + B) ^ 2 := by
      have : Λ * r < 1 + B := by linarith
      exact pow_lt_pow_left₀ this (by positivity) two_ne_zero
    have c4 := mul_le_mul_of_nonneg_left c2 Λ0.le
    have c5 : (B + 4) * A ≤ A * (K * Λ) := by
      have : 0 ≤ A := by
        rw [hA]; have : 0 < B * u := mul_pos B0 (by linarith)
        have : (1 - V) ^ 2 ≤ 1 - V := by have := mul_pos V0 L0; linarith
        linarith
      rw [KΛ]; have := mul_le_mul_of_nonneg_left BK this; linarith
    have c6 : 1 + B ≤ A := by
      have : (1 - V) ^ 2 ≤ 1 - V := by have := mul_pos V0 L0; linarith
      have := mul_lt_mul_of_pos_left u4 (by linarith : 0 < 1 + B)
      rw [hA, hu]; linarith
    have c7 := mul_le_mul_of_nonneg_left c6 (by linarith : 0 ≤ B + 4)
    linarith
  · unfold Six' at c
    rw [SS, e1, ← hu] at c
    have Λz : (1 + K) * l = l * (r + K) * (1 - y) := by rw [e3]; ring
    rw [Λz] at c
    have b : (1 + B) * V * (1 + K) * S ≤ (1 + u) * r * (l * (r + K) + (1 - V) + (1 + B) * (r - 1)) :=
      le_of_mul_le_mul_right (by linarith : _ * (1 - y) ^ 2 ≤ _ * (1 - y) ^ 2) z2
    have e' : (1 + B) * V * (1 + K) = (1 + B) * (1 + u) - (1 + B) * (1 - V) := by rw [hu]; ring
    have a := mul_le_mul_of_nonneg_left ce' (by linarith : 0 ≤ 1 + B)
    have c1 : (1 + B) * S ≤ r * (l * (r + K) + (1 - V) + (1 + B) * r) := by
      refine le_of_mul_le_mul_left (?_ : (1 + u) * _ ≤ (1 + u) * _) (by linarith)
      rw [e'] at b; linarith
    have c2 : (1 + B) * (K + K * (1 - V) * (r - 1)) ≤ r * (l * r + B + (1 - V)) := by
      have x := mul_le_mul_of_nonneg_left d' (by positivity : 0 ≤ (1 + B) * (K * (1 - V)))
      have x2 : l * (r + K) = l * r + B := by rw [hB]; ring
      rw [hS, x2] at c1; linarith
    -- `l (r - 1) ≤ (1 - V)/4`, `B (r - 1) ≤ 1 - V`
    have f1 : B * (r - 1) + l * (r - 1) ≤ 1 - V := by have : Λ = B + l := by rw [hΛ, hB]; ring
                                                      rw [this] at Λr; linarith
    rcases le_total r 1 with g | g
    · have g1 : r * (l * r + B + (1 - V)) ≤ 1 * (l * 1 + B + (1 - V)) := mul_le_mul g (by have := mul_le_mul_of_nonneg_left g l0.le; linarith) (by positivity) zero_le_one
      have g2 : K * (1 - V) * (1 - r) ≤ K * (1 - V) * 1 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have g3 := mul_le_mul_of_nonneg_left g2 (by linarith : 0 ≤ 1 + B)
      have g4 : 4 / 3 * (1 + B) < (1 + B) * (K * V) := by have := mul_lt_mul_of_pos_left u4 (by linarith : 0 < 1 + B); linarith
      linarith
    · have g0 : 0 ≤ r - 1 := by linarith
      have h1 : 0 ≤ l * (r - 1) := mul_nonneg l0.le g0
      have h2 : 0 ≤ B * (r - 1) := mul_nonneg B0.le g0
      have h3 : l * (r - 1) ≤ (1 - V) / 4 := by
        have : 3 * l ≤ B := by rw [hB]; exact mul_le_mul_of_nonneg_right K3.le l0.le
        have := mul_le_mul_of_nonneg_right this g0; linarith
      have h4 := mul_le_mul_of_nonneg_right h3 g0
      have h5 : 0 ≤ (1 - V) * (r - 1) := mul_nonneg L0.le g0
      have h6 := mul_le_mul_of_nonneg_right K3.le (by linarith : 0 ≤ 1 + B)
      have h7 := mul_le_mul_of_nonneg_right K3.le (mul_nonneg (by linarith : 0 ≤ 1 + B) h5)
      have h8 := mul_nonneg B0.le h5
      linarith

/-- The remaining comparison of the test `A, E, C` is `M V < λ`. -/
theorem Rng.third (h : Rng B K V l X y) (M : V * (1 + K * V / 6) < (1 + K) * l) (i : X < (1 + K) * y) :
    (B * (1 + K) * X + K * y + K * (B * X ^ 2 + K * y ^ 2)) * (K * y * V - B * X) < B * K * (1 + (B * X ^ 2 + K * y ^ 2)) * ((1 + K) * y - X) * (y + X * V) := by
  obtain ⟨K3, V0, V1, B0, l0, hB, y0, y1, X0, r1, BK, bd, ab, cd, ce⟩ := h
  have z0 : 0 < 1 - y := by linarith
  have K0 : 0 < K := by linarith
  have L0 : 0 < 1 - V := by linarith
  obtain ⟨z, hz⟩ : ∃ z, z = 1 - y := ⟨_, rfl⟩
  rw [← hz] at z0 r1
  obtain ⟨J, hJ⟩ : ∃ J, J = 1 + K := ⟨_, rfl⟩
  rw [← hJ] at M i r1 ⊢
  have J0 : 0 < J := by rw [hJ]; linarith
  obtain ⟨T, hT⟩ : ∃ T, T = 1 + (B * X ^ 2 + K * y ^ 2) := ⟨_, rfl⟩
  have T1 : 1 < T := by rw [hT]; have : 0 < B * X ^ 2 + K * y ^ 2 := by positivity
                        linarith
  have hy : y = 1 - z := by rw [hz]; ring
  have D0 : 0 < J * y - X := by linarith
  have BX : B * J * X = K * (1 - V) * z := by rw [hB]; linear_combination K * r1
  have hP : B * J * X + K * y + K * (B * X ^ 2 + K * y ^ 2) = K * (T - V * z) := by rw [BX, hT, hy]; ring
  rw [hP, ← hT]
  obtain ⟨den, hd⟩ : ∃ den, den = T * (J * y ^ 2 + X * z) - V * z * X := ⟨_, rfl⟩
  obtain ⟨num, hn⟩ : ∃ num, num = (T - V * z) * y - l * T * (J * y - X) * X := ⟨_, rfl⟩
  have Vz : V * z < 1 := by have := mul_lt_mul_of_pos_right V1 z0; linarith
  have d0 : 0 < den := by
    have a : 0 < (T - V) * (X * z) := mul_pos (by linarith) (by positivity)
    have : 0 < T * (J * y ^ 2) := by positivity
    rw [hd]; linarith
  have e1 : J * num - den = V * z * (T - 1) * (J * y - X) := by
    have : J * num - den = J * ((T - V * z) * y) - T * (J * y - X) * (J * l * X) - den := by rw [hn]; ring
    rw [this, r1, hd, hy]; ring
  have T6 : 6 * (y * z) ≤ T := by
    have a : J * T = (1 + K * y) ^ 2 + K * z ^ 2 + B * J * X * X := by rw [hT, hJ, hz]; ring
    have b : 0 < B * J * X * X := by positivity
    have c : 6 * (J * (y * z)) ≤ (1 + K * y) ^ 2 + K * z ^ 2 := by
      have e : J * (y * z) = (1 + K * y) * z - z ^ 2 := by rw [hJ, hz]; ring
      rw [e]; have := sq_nonneg (1 + K * y - 3 * z); have := mul_lt_mul_of_pos_right K3 (pow_pos z0 2); linarith
    refine le_of_mul_le_mul_left (?_ : J * _ ≤ J * _) J0; linarith
  have e2 : 6 * (z * (T - 1) * (J * y - X)) ≤ K * den := by
    have a1 : 6 * (z * (K * y ^ 2) * (J * y - X)) ≤ K * (T * (J * y ^ 2)) := by
      have x := mul_le_mul_of_nonneg_right T6 (by positivity : 0 ≤ K * (J * y ^ 2))
      have : 0 < 6 * (z * (K * y ^ 2) * X) := by positivity
      linarith
    have a2 : 6 * (z * (B * X ^ 2) * (J * y - X)) ≤ K * ((T - V) * (X * z)) := by
      have x : 6 * (B * X * (J * y - X)) ≤ K * (T - V) := by
        have y1' : B * X * (J * y - X) ≤ K * ((1 - V) * (y * z)) := by
          have : B * X * (J * y) = K * ((1 - V) * (y * z)) := by linear_combination y * BX
          have : 0 < B * X * X := by positivity
          linarith
        have y2 := mul_le_mul_of_nonneg_left T6 (mul_pos K0 L0).le
        have y3 : 0 ≤ K * (V * (T - 1)) := by have : 0 ≤ T - 1 := by linarith
                                              positivity
        linarith
      have := mul_le_mul_of_nonneg_right x (by positivity : 0 ≤ X * z); linarith
    have e : T - 1 = B * X ^ 2 + K * y ^ 2 := by rw [hT]; ring
    have a3 : 0 ≤ K * (V * (X * z) * 1) := by positivity
    rw [e, hd]; linarith
  have key : V * num < l * den := by
    refine lt_of_mul_lt_mul_left (?_ : J * _ < J * _) J0.le
    have a := mul_lt_mul_of_pos_right M d0
    have b := mul_le_mul_of_nonneg_left e2 (by positivity : 0 ≤ V * V)
    have c : J * (V * num) = V * den + V * (V * z * (T - 1) * (J * y - X)) := by rw [← e1]; ring
    rw [c]; linarith
  have f : B * K * T * (J * y - X) * (y + X * V) - K * (T - V * z) * (K * y * V - B * X) = K * K * (l * den - V * num) := by
    rw [hd, hn, hB]; ring_nf; rw [hy]; ring
  have : 0 < K * K * (l * den - V * num) := by have := sub_pos.2 key; positivity
  linarith

end LastRange
