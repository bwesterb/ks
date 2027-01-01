import ThirdWitness.Large

/-! # Type 4 with `V > 1` and `x > 0` (064zk, sections 9 and 10): `n = -m`, `x = (V-1) m`, `y = 1 - (1+c²) l m` -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PointsBack SecondInterior

namespace ThirdWitness

/-- **C, D without positive entries.** -/
theorem Sf.large_cd0 {B K V l m : ℝ} (h : Sf B K V l (-m)) (V1 : 1 < V) (m0 : 0 < m) (s0 : 0 < 1 - B * m) (W0 : (1 + K) * l ≤ V - 1) : False := by
  obtain ⟨K0, l0, hB, BK, -, -, -⟩ := h.pos
  have B0 : 0 < B := by rw [hB]; positivity
  have V0 : 0 < V := by linarith
  have U0 : 0 < V - 1 := by linarith
  obtain ⟨p, hp⟩ : ∃ p, p * m = 1 - B * m := ⟨_, div_mul_cancel₀ _ m0.ne'⟩
  have p0 : 0 < p := pos_of_mul_pos_left (by rw [hp]; exact s0) m0.le
  have N0 : 0 < 1 + B + K * V ^ 2 := by positivity
  have h0 : 0 < (1 + K * V) * (V - 1) := by positivity
  have UV := mul_pos U0 V0
  have Jl : 0 < (1 + K) * l := by positivity
  have t1 : p * m ^ 2 = (1 - B * m) * m := by rw [← hp]; ring
  have t2 := mul_pos s0 m0
  have t3 := pow_pos m0 2
  have t4 : 0 < ((V - 1) * V + l + (1 + K * V) * (V - 1)) * m ^ 2 := by positivity
  have t5 : 0 < ((V - 1) * V + l + (1 + K * V) * (V - 1) + p) * K := by positivity
  have e : (1 + K) * l = l + B := by rw [hB]; ring
  have t6 : (1 + K * V) * ((1 + K) * l + (1 - V)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  obtain ⟨b, c, hb, hc, h⟩ := h
  subst hb hc
  refine h.cd V0 (neg_ne_zero.2 m0.ne') 0 (V - 1) 0 ((V - 1) * V + l + (1 + c ^ 2 * V) * (V - 1) + p) le_rfl le_rfl U0.le (by linarith) (by rw [zero_mul]; linarith) (by linarith) (by linarith) ?_ ?_ ?_ (by rw [zero_mul]; exact t6)
    (by rw [mul_zero]; exact Jl) (by rw [mul_zero]; positivity) (by rw [mul_zero, zero_mul]; positivity) (by rw [mul_zero, zero_mul]; positivity)
  · rw [neg_sq]; linarith
  · rw [zero_mul]; linarith
  · linarith

/-- **C, D** for `l < V(1+c²V)`. -/
theorem Sf.large_cd {B K V l m s W N h' : ℝ} (h : Sf B K V l (-m)) (V1 : 1 < V) (m0 : 0 < m) (hs : s = 1 - B * m) (hW : W = (1 + K) * l - (V - 1)) (hN : N = 1 + B + K * V ^ 2) (hh : h' = 1 + K * V) (s0 : 0 < s) (W0 : 0 < W)
    (c1 : l < V * h') (c2 : s * h' * W < m * (1 + K) * V * l * N) : False := by
  obtain ⟨K0, l0, hB, BK, -, -, -⟩ := h.pos
  have B0 : 0 < B := by rw [hB]; positivity
  have V0 : 0 < V := by linarith
  have U0 : 0 < V - 1 := by linarith
  have J0 : 0 < 1 + K := by linarith
  have N0 : 0 < N := by rw [hN]; positivity
  have h0 : 0 < h' := by rw [hh]; positivity
  have JV := mul_pos J0 V0
  have UV := mul_pos U0 V0
  obtain ⟨p, hp⟩ : ∃ p, p * m = s := ⟨_, div_mul_cancel₀ _ m0.ne'⟩
  have p0 : 0 < p := pos_of_mul_pos_left (by rw [hp]; exact s0) m0.le
  obtain ⟨q, hq⟩ : ∃ q, q * V = W := ⟨_, div_mul_cancel₀ _ V0.ne'⟩
  have q0 : 0 < q := pos_of_mul_pos_left (by rw [hq]; exact W0) V0.le
  obtain ⟨r, hr⟩ : ∃ r, r * (1 + K) = h' * q := ⟨_, div_mul_cancel₀ _ J0.ne'⟩
  have r0 : 0 < r := pos_of_mul_pos_left (by rw [hr]; positivity) J0.le
  have rV : r * ((1 + K) * V) = h' * W := by rw [← hq]; linear_combination V * hr
  have A : ((V - 1) * V + l) * (h' * W) < l * N * ((1 + K) * V) := by
    have e : l * N * ((1 + K) * V) - ((V - 1) * V + l) * (h' * W) = (V * h' - l) * ((1 + K) * l + (V - 1) ^ 2) := by rw [hN, hh, hW, hB]; ring
    have := mul_pos (by linarith : 0 < V * h' - l) (by positivity : 0 < (1 + K) * l + (V - 1) ^ 2); linarith
  have c22 : max ((V - 1) * V + l) p * r < l * N := by
    refine lt_of_mul_lt_mul_right (?_ : _ * ((1 + K) * V) < _ * ((1 + K) * V)) JV.le
    have e : max ((V - 1) * V + l) p * r * ((1 + K) * V) = max ((V - 1) * V + l) p * (h' * W) := by rw [← rV]; ring
    rw [e]
    rcases max_choice ((V - 1) * V + l) p with e | e <;> rw [e]
    · exact A
    · refine lt_of_mul_lt_mul_right (?_ : _ * m < _ * m) m0.le
      have : p * (h' * W) * m = s * h' * W := by rw [← hp]; ring
      rw [this]; linarith
  have n1 : (V - 1) * V + l ≤ max ((V - 1) * V + l) p := le_max_left _ _
  have n2 : p ≤ max ((V - 1) * V + l) p := le_max_right _ _
  generalize max ((V - 1) * V + l) p = n₂ at *
  have UVl : 0 < (V - 1) * V + l := by linarith
  have c21 : n₂ * q * h' < (1 + K) * l * N := by
    have : n₂ * q * h' = n₂ * r * (1 + K) := by linear_combination (-n₂) * hr
    rw [this]; have := mul_lt_mul_of_pos_right c22 J0; linarith
  have uh : (V - 1) * h' ≤ (1 + K) * ((V - 1) * V + l) := by
    rw [hh]; have := mul_pos U0 U0; have := mul_pos J0 l0; linarith
  have c12 : (V - 1) * r * h' < (1 + K) * l * N := by
    have a := mul_le_mul_of_nonneg_right uh r0.le
    have b := mul_le_mul_of_nonneg_right n1 r0.le
    have d := mul_lt_mul_of_pos_left c22 J0
    have e := mul_le_mul_of_nonneg_left b J0.le
    linarith
  have c11 : (V - 1) * q < (1 + K) * l := by
    refine lt_of_mul_lt_mul_right (?_ : _ * V < _ * V) V0.le
    have : (V - 1) * q * V = (V - 1) * W := by rw [← hq]; ring
    rw [this, hW]; have := mul_pos U0 U0; have := mul_pos J0 l0; linarith
  have B2 : B + (1 - V) ≤ r := by
    refine le_of_mul_le_mul_right (?_ : _ * ((1 + K) * V) ≤ _ * ((1 + K) * V)) JV
    have e : h' * W - (B + (1 - V)) * ((1 + K) * V) = (1 + K) * l + (V - 1) ^ 2 := by rw [hh, hW, hB]; ring
    rw [rV]; have : 0 < (1 + K) * l + (V - 1) ^ 2 := by positivity
    linarith
  have t1 : p * m ^ 2 = s * m := by rw [← hp]; ring
  have t2 := mul_pos s0 m0
  have t3 := pow_pos m0 2
  have t4 := mul_le_mul_of_nonneg_right n2 t3.le
  have t5 := mul_pos r0 t3
  have t6 := mul_le_mul_of_nonneg_right n1 J0.le
  have hsm : 1 + B * -m = s := by rw [hs]; ring
  have hWm : (1 + K) * l + (1 - V) = W := by rw [hW]; ring
  rw [hN] at c22 c21 c12
  rw [hh] at c21 c12 uh rV
  obtain ⟨b, c, hb, hc, h⟩ := h
  subst hb hc
  exact h.cd V0 (neg_ne_zero.2 m0.ne') q (V - 1) r n₂ q0.le r0.le U0.le (by linarith) (by rw [hWm, hq]) (by linarith) B2 (by rw [neg_sq, hsm]; linarith) (by rw [neg_sq, hsm]; linarith) (by linarith) (by rw [hWm, rV]) c11 c22 c12 c21

/-- **B, D** for `1 < V`, `0 < x < 1`. -/
theorem Sf.large_bd {B K V l m s W N h' y : ℝ} (h : Sf B K V l (-m)) (V1 : 1 < V) (m0 : 0 < m) (hy : y = 1 - (1 + K) * l * m) (hs : s = 1 - B * m) (hW : W = (1 + K) * l - (V - 1)) (hN : N = 1 + B + K * V ^ 2) (hh : h' = 1 + K * V) (s0 : 0 < s) (W0 : 0 < W) (x1 : (V - 1) * m < 1)
    (c1 : (1 + B) * V < l * N) (c2 : 0 < (N * W - (1 + B) * V * h') * s + N * V * y) : False := by
  obtain ⟨K0, l0, hB, BK, -, -, -⟩ := h.pos
  have B0 : 0 < B := by rw [hB]; positivity
  have V0 : 0 < V := by linarith
  have h0 : 0 < h' := by rw [hh]; positivity
  have H0 : 0 < 1 + B := by linarith
  have N1 : 1 + B < N := by rw [hN]; have := mul_pos K0 (pow_pos V0 2); linarith
  have N0 : 0 < N := by linarith
  obtain ⟨x, hx⟩ : ∃ x, x = (V - 1) * m := ⟨_, rfl⟩
  have x0 : 0 < x := by rw [hx]; exact mul_pos (by linarith) m0
  rw [← hx] at x1
  have X0 : 0 < 1 - x := by linarith
  have Wm := mul_pos W0 m0
  have yx : 1 - x - y = W * m := by rw [hx, hy, hW]; ring
  have i1 : l * (1 - x) + (1 + B) * y = W * s + V * y := by rw [hx, hy, hW, hs, hB]; ring
  have i2 : l * N * (1 - x) - (1 + B) * (V * (1 + B * x) - (1 + B) * y) = (N * W - (1 + B) * V * h') * s + N * V * y := by rw [hx, hy, hW, hs, hN, hh, hB]; ring
  have i3 : 0 < l * (1 - x) + (1 + B) * y := by
    refine pos_of_mul_pos_right (?_ : 0 < N * _) N0.le
    rw [i1]; have := mul_pos (mul_pos (mul_pos H0 V0) h0) s0; linarith
  obtain ⟨p, hp⟩ : ∃ p, p * (1 - x) = -y := ⟨_, div_mul_cancel₀ _ X0.ne'⟩
  obtain ⟨q, hq⟩ : ∃ q, q * (1 - x) = V * (1 + B * x) - (1 + B) * y := ⟨_, div_mul_cancel₀ _ X0.ne'⟩
  have p1 : max 0 p * (1 + B) < l := by
    rcases max_choice 0 p with e | e <;> rw [e]
    · rw [zero_mul]; exact l0
    · refine lt_of_mul_lt_mul_right (?_ : _ * (1 - x) < _ * (1 - x)) X0.le
      have : p * (1 + B) * (1 - x) = -((1 + B) * y) := by linear_combination (1 + B) * hp
      rw [this]; linarith
  have q1 : (1 + B) * max V q < l * N := by
    rcases max_choice V q with e | e <;> rw [e]
    · exact c1
    · refine lt_of_mul_lt_mul_right (?_ : _ * (1 - x) < _ * (1 - x)) X0.le
      have : (1 + B) * q * (1 - x) = (1 + B) * (V * (1 + B * x) - (1 + B) * y) := by linear_combination (1 + B) * hq
      rw [this]; linarith
  have a1 : 0 ≤ max 0 p := le_max_left _ _
  have a2 : p ≤ max 0 p := le_max_right _ _
  have a3 : V ≤ max V q := le_max_left _ _
  have a4 : q ≤ max V q := le_max_right _ _
  generalize max 0 p = l₁ at *
  generalize max V q = l₂ at *
  have XX := mul_pos X0 X0
  have s1 := mul_le_mul_of_nonneg_right a2 XX.le; have s2 := mul_le_mul_of_nonneg_right a4 XX.le
  have s3 : p * ((1 - x) * (1 - x)) = -y * (1 - x) := by rw [← hp]; ring
  have s4 : q * ((1 - x) * (1 - x)) = (V * (1 + B * x) - (1 + B) * y) * (1 - x) := by rw [← hq]; ring
  have s5 : y * (1 - x) ≤ (1 - x) * (1 - x) := mul_le_mul_of_nonneg_right (by linarith) X0.le
  have s6 : 0 < V * (1 + B * x) * (1 - x) := by have := mul_pos B0 x0; positivity
  have s7 := mul_le_mul_of_nonneg_left s5 H0.le
  have c11 := mul_lt_mul_of_pos_left p1 K0
  have c22 := mul_lt_mul_of_pos_left q1 K0
  have bN : B * N = K * (l * N) := by rw [hB]; ring
  have c21 : (1 + B) * l₁ * (1 + B) < l * N := by have := mul_lt_mul_of_pos_left p1 H0; have := mul_lt_mul_of_pos_left N1 l0; linarith
  have c21' := mul_lt_mul_of_pos_left c21 K0
  have hx' : (1 - V) * -m = x := by rw [hx]; ring
  have hy' : 1 + (1 + K) * l * -m = y := by rw [hy]; ring
  obtain ⟨b, c, hb, hc, h⟩ := h
  have h1 := h.2
  subst hb hc
  rw [hx', hy'] at h1
  exact h1.bd x1.ne l₁ 1 l₂ (1 + b ^ 2) a1 (by linarith) le_rfl a3 (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by rw [hB]; rw [← hB]; linarith) (by rw [← hN, bN]; linarith) (by rw [← hN, bN]; linarith) (by rw [← hN, bN]; linarith)

set_option maxHeartbeats 1000000 in
/-- **Section 9, `l < V(1+c²V)`.** -/
theorem Sf.large_three {B K V l m s W N h' y : ℝ} (h : Sf B K V l (-m)) (V1 : 1 < V) (m0 : 0 < m) (hy : y = 1 - (1 + K) * l * m) (hs : s = 1 - B * m) (hW : W = (1 + K) * l - (V - 1)) (hN : N = 1 + B + K * V ^ 2) (hh : h' = 1 + K * V) (s0 : 0 < s) (W0 : 0 < W) (x1 : (V - 1) * m < 1)
    (c1 : l < V * h') : False := by
  obtain ⟨K0, l0, hB, BK, -, -, -⟩ := h.pos
  have B0 : 0 < B := by rw [hB]; positivity
  have V0 : 0 < V := by linarith
  have h0 : 0 < h' := by rw [hh]; positivity
  have J0 : 0 < 1 + K := by linarith
  have H0 : 0 < 1 + B := by linarith
  have KV2 := mul_pos K0 (pow_pos V0 2)
  have N1 : 1 + B < N := by rw [hN]; linarith
  have N0 : 0 < N := by linarith
  have fail : m * (1 + K) * V * l * N ≤ s * h' * W := by by_contra c; push Not at c; exact h.large_cd V1 m0 hs hW hN hh s0 W0 c1 c
  have E : 0 < (N * W - (1 + B) * V * h') * s + N * V * y := by
    refine pos_of_mul_pos_right (?_ : 0 < (1 + K) * _) J0.le
    have e : (1 + K) * ((N * W - (1 + B) * V * h') * s + N * V * y) = s * (K * ((1 + K) * l + 1) * ((1 + K) * l + (V - 1) ^ 2)) + (s * h' * W - m * (1 + K) * V * l * N) := by rw [hy, hs, hW, hN, hh, hB]; ring
    rw [e]; have : 0 < s * (K * ((1 + K) * l + 1) * ((1 + K) * l + (V - 1) ^ 2)) := by positivity
    linarith
  rcases lt_or_ge ((1 + B) * V) (l * N) with c | c
  · exact h.large_bd V1 m0 hy hs hW hN hh s0 W0 x1 c E
  obtain ⟨x, hx⟩ : ∃ x, x = (V - 1) * m := ⟨_, rfl⟩
  have x0 : 0 < x := by rw [hx]; exact mul_pos (by linarith) m0
  have i2 : l * N * (1 - x) - (1 + B) * (V * (1 + B * x) - (1 + B) * y) = (N * W - (1 + B) * V * h') * s + N * V * y := by rw [hx, hy, hW, hs, hN, hh, hB]; ring
  have X0 : 0 < 1 - x := by linarith
  have Vx : V * x < y := by
    have a := mul_le_mul_of_nonneg_right c X0.le
    have b : 0 < (1 + B) * ((1 + B) * (y - V * x)) := by linarith
    have := pos_of_mul_pos_right (pos_of_mul_pos_right b H0.le) H0.le; linarith
  have y0 : 0 < y := by have := mul_pos V0 x0; linarith
  have q4 : 4 * B * l ≤ 1 + B := by
    -- `l (H + K V²) ≤ H V`
    have a : l * (1 + B) + B * V ^ 2 ≤ (1 + B) * V := by
      have : l * N = l * (1 + B) + B * V ^ 2 := by rw [hN, hB]; ring
      linarith
    have b : 0 ≤ (2 * B * V - (1 + B)) ^ 2 := sq_nonneg _
    have d := mul_le_mul_of_nonneg_left a (by linarith : 0 ≤ 4 * B)
    have e : 0 ≤ (1 + B) * ((1 + B) - 4 * B * l) := by linarith
    have := nonneg_of_mul_nonneg_right e H0; linarith
  have B2 : 4 * B ^ 2 ≤ K * (1 + B) := by have := mul_le_mul_of_nonneg_left q4 K0.le; have e : K * (4 * B * l) = 4 * B ^ 2 := by rw [hB]; ring
                                          linarith
  have K3 : 3 < K := by
    by_contra d; push Not at d
    have a := mul_le_mul_of_nonneg_left d B0.le
    have b : 4 / 3 ≤ B := by linarith
    have e := mul_le_mul_of_nonneg_right d H0.le
    have f := mul_le_mul_of_nonneg_left b B0.le
    linarith
  have lB : 3 * l < B := by rw [hB]; have := mul_lt_mul_of_pos_right K3 l0; linarith
  rcases lt_or_ge (l * (1 - x)) (V * (1 + B) * y) with g | g
  · -- A, B
    obtain ⟨q, hq⟩ : ∃ q, q * V = 1 := ⟨_, div_mul_cancel₀ _ V0.ne'⟩
    obtain ⟨p, hp⟩ : ∃ p, p * y = 1 - x := ⟨_, div_mul_cancel₀ _ y0.ne'⟩
    have q0 : 0 < q := pos_of_mul_pos_left (by rw [hq]; exact one_pos) V0.le
    have lV : l < V * (1 + B) := by have := mul_lt_mul_of_pos_right V1 H0; linarith
    have c21 : max 1 p * q * l < 1 + B := by
      refine lt_of_mul_lt_mul_right (?_ : _ * (V * y) < _ * (V * y)) (mul_pos V0 y0).le
      have : max 1 p * q * l * (V * y) = (q * V) * (l * (max 1 p * y)) := by ring
      rw [this, hq]
      rcases max_choice 1 p with e | e <;> rw [e]
      · have := mul_lt_mul_of_pos_right lV y0; linarith
      · rw [hp]; linarith
    have m1 : 1 ≤ max 1 p := le_max_left _ _
    have m2 : p ≤ max 1 p := le_max_right _ _
    generalize max 1 p = n₂ at c21 m1 m2
    have r2 := mul_lt_mul_of_pos_left c21 K0
    have y2 := pow_pos y0 2
    have s1 := mul_le_mul_of_nonneg_right m2 y2.le
    have s2 : p * y ^ 2 = (1 - x) * y := by rw [← hp]; ring
    have s4 : q * V ^ 2 = V := by linear_combination V * hq
    have s5 := mul_pos x0 y0; have s6 := mul_pos X0 y0
    have s7 : x * y ≤ q * y ^ 2 := by
      have : x ≤ q * y := by refine le_of_mul_le_mul_left (?_ : V * _ ≤ V * _) V0; have : V * (q * y) = y := by linear_combination y * hq
                             linarith
      have := mul_le_mul_of_nonneg_right this y0.le; linarith
    have bH : B * (1 + B) = K * (l * (1 + B)) := by rw [hB]; ring
    have hx' : (1 - V) * -m = x := by rw [hx]; ring
    have hy' : 1 + (1 + K) * l * -m = y := by rw [hy]; ring
    obtain ⟨b₁, c₁, hb, hc, h⟩ := h
    have h1 := h.2
    subst hb hc
    rw [hx', hy'] at h1
    have bl : ∀ r : ℝ, r * b₁ ^ 2 = c₁ ^ 2 * (r * l) := fun r => by rw [hB]; ring
    exact h1.ab V0.ne' y0.ne' q 0 0 n₂ q0.le le_rfl le_rfl m1 (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by rw [zero_mul, zero_mul]; exact K0) (by rw [mul_zero, zero_mul]; positivity) (by rw [mul_zero, zero_mul]; positivity) (by rw [bl]; linarith)
  · -- the two bounds for `s` contradict each other
    have a : s * (1 + B - l) ≤ l * m * (1 + 2 * B) := by
      have e : l * (1 - x) - V * (1 + B) * y = l * m * (1 + B + V * B) - s * (V * (1 + B) - l) := by rw [hx, hy, hs, hB]; ring
      have b : V * (s * (1 + B - l)) ≤ V * (l * m * (1 + 2 * B)) := by
        have := mul_pos (mul_pos s0 l0) (by linarith : 0 < V - 1)
        have := mul_pos (mul_pos (mul_pos l0 m0) H0) (by linarith : 0 < V - 1)
        linarith
      exact le_of_mul_le_mul_left b V0
    have Hl : 0 < 1 + B - l := by linarith
    have b : (1 + 2 * B) * ((1 + K) * l) < (1 + B + K) * (1 + B - l) := by
      have e : K * ((1 + B + K) * (1 + B - l) - (1 + 2 * B) * ((1 + K) * l)) = (1 + B + K) * (K * (1 + B) - B) - (1 + 2 * B) * (1 + K) * B := by rw [hB]; ring
      have f : (1 + B + K) * (K * (1 + B) - B) - (1 + 2 * B) * (1 + K) * B = K ^ 2 * (1 + B) + K - 2 * B - B ^ 2 * (K + 3) := by ring
      have g1 := mul_le_mul_of_nonneg_right B2 (by linarith : 0 ≤ K + 3)
      have g2 := mul_lt_mul_of_pos_right K3 (mul_pos K0 H0)
      have g3 := mul_lt_mul_of_pos_right K3 B0
      have g4 := mul_lt_mul_of_pos_right K3 (mul_pos K0 B0)
      have g5 := mul_lt_mul_of_pos_right K3 K0
      have : 0 < K * ((1 + B + K) * (1 + B - l) - (1 + 2 * B) * ((1 + K) * l)) := by rw [e, f]; linarith
      have := pos_of_mul_pos_right this K0.le; linarith
    have WJ : W ≤ (1 + K) * l := by rw [hW]; linarith
    have hJV : h' < (1 + K) * V := by rw [hh]; linarith
    have N2 : 1 + B + K < N := by rw [hN]; have := mul_lt_mul_of_pos_left (by have := mul_pos (by linarith : 0 < V - 1) V0; linarith : (1:ℝ) < V ^ 2) K0; linarith
    have lm := mul_pos l0 m0
    have t1 := mul_le_mul_of_nonneg_left fail Hl.le
    have t2 := mul_le_mul_of_nonneg_right a (mul_pos h0 W0).le
    have t3 := mul_le_mul_of_nonneg_left WJ (by positivity : 0 ≤ l * m * (1 + 2 * B) * h')
    have t4 := mul_lt_mul_of_pos_left b (mul_pos lm h0)
    have t5 := mul_lt_mul_of_pos_left N2 (mul_pos (mul_pos lm h0) Hl)
    have t6 := mul_lt_mul_of_pos_left hJV (mul_pos (mul_pos lm Hl) N0)
    linarith

end ThirdWitness
