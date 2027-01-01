import BothInteriors.Coplanar

/-! # Type 10 cannot occur (064zt) -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PairTypes ReturnTypes SamePairTwice

namespace BothInteriors

variable {b u a t m z : ℝ}

/-- The exchange of `A, B` and `D, E` with a reflection. -/
theorem Ten.turn {T p : ℝ} (h : Ten b u a (-T) m z) (p0 : 0 < p) (hp : p ^ 2 * (1 + b ^ 2) = 1) : Ten b (p * (b ^ 2 * T - u)) (p * (1 + b ^ 2) / a) (-(p * (u + T))) (p * z) (p * (1 + b ^ 2) * m) := by
  have a0 := h.2.1
  have k := (h.swap p0 hp).mirror
  have e0 : 1 / p = p * (1 + b ^ 2) := by field_simp; linarith
  have e1 : - -(1 / (p * a)) = p * (1 + b ^ 2) / a := by rw [neg_neg, ← e0]; field_simp
  have e2 : - -(m / p) = p * (1 + b ^ 2) * m := by rw [neg_neg, ← e0]; field_simp
  rw [e1, e2, neg_neg] at k
  have e3 : -(p * (b ^ 2 * -T + u)) = p * (b ^ 2 * T - u) := by ring
  have e4 : p * (u - -T) = p * (u + T) := by ring
  rw [e3, e4] at k; exact k

/-- The stars A, D under (3) of 064zt. -/
theorem Ten.ad_three {n T d : ℝ} (h : Ten b u a (-T) (-n) (-d)) (u0 : 0 < u) (au : u < a) (T0 : 0 < T) (n0 : 0 < n) (d0 : 0 < d) (nT : b ^ 2 * (n * T) < 1) (nu : n < u * (1 + b ^ 2 * n ^ 2)) (nd : n * d < 1 + b ^ 2 * n ^ 2) : False := by
  have b2 : 0 < b ^ 2 := by have := h.1; positivity
  have a0 := u0.trans au
  have iu : 0 < 1 / u := by positivity
  have ia : 0 < 1 / a := by positivity
  have ai : 1 / a ≤ 1 / u := one_div_le_one_div_of_le u0 au.le
  have V0 : 0 < 1 + b ^ 2 * n ^ 2 := by positivity
  have hv : 1 + b ^ 2 * (-n) ^ 2 = 1 + b ^ 2 * n ^ 2 := by ring
  have e : (1 - b ^ 2 * -n * -T) / u = (1 - b ^ 2 * (n * T)) / u := by ring
  have Q0 : 0 < (1 - b ^ 2 * (n * T)) / u := div_pos (by linarith) u0
  have Q1 : (1 - b ^ 2 * (n * T)) / u ≤ 1 / u := div_le_div_of_nonneg_right (by have : 0 < b ^ 2 * (n * T) := by positivity
                                                                                linarith) u0.le
  have l1 := le_max_left (1 / u) d
  have l2 := le_max_right (1 / u) d
  have c : n * max (1 / u) d < 1 + b ^ 2 * n ^ 2 := lt_max' (by rw [mul_one_div, div_lt_iff₀ u0]; linarith) nd
  refine h.ad u0.ne' (max (1 / u) d) 0 (max (1 / u) d) n (by linarith) (by linarith) le_rfl le_rfl (by linarith) (by linarith) l1 ?_ ?_ (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by rw [zero_mul]; exact one_pos) (by rw [hv]; exact c) (by rw [hv, zero_mul]; exact V0) (by rw [hv]; exact c)
  · rw [e]; linarith
  · rw [e]; linarith

/-- Opposite signs. -/
theorem Ten.ad_opposite {T d : ℝ} (h : Ten b u a (-T) m (-d)) (u0 : 0 < u) (a0 : 0 < a) (T0 : 0 < T) (m0 : 0 < m) (d0 : 0 < d) : False := by
  have b2 : 0 < b ^ 2 := by have := h.1; positivity
  have iu : 0 < 1 / u := by positivity
  have ia : 0 < 1 / a := by positivity
  have e : (1 - b ^ 2 * m * -T) / u = (1 + b ^ 2 * (m * T)) / u := by ring
  have Q0 : 0 < (1 + b ^ 2 * (m * T)) / u := by positivity
  have V0 : 0 < 1 + b ^ 2 * m ^ 2 := by positivity
  refine h.ad u0.ne' (1 / u + d + 1 / a) 0 (m + (1 + b ^ 2 * (m * T)) / u + d + 1 / a) 0 (by positivity) (by positivity) le_rfl (by linarith) (by linarith) (by linarith) (by linarith) ?_ ?_ (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by rw [zero_mul]; exact one_pos) (by rw [zero_mul]; exact V0) (by rw [zero_mul]; exact V0) (by rw [zero_mul]; exact V0)
  · rw [e]; linarith
  · rw [e]; linarith

/-- Both interior choices negative. -/
theorem Ten.ad_negative {T : ℝ} (h : Ten b u a (-T) m z) (u0 : 0 < u) (au : u < a) (T0 : 0 < T) (v0 : 0 < b ^ 2 * T - u) (m0 : 0 < m) (z0 : 0 < z) : False := by
  have hm := h.2.2.2.2.1
  have b2 : 0 < b ^ 2 := by have := h.1; positivity
  have a0 := u0.trans au
  have iu : 0 < 1 / u := by positivity
  have ia : 0 < 1 / a := by positivity
  have ai : 1 / a ≤ 1 / u := one_div_le_one_div_of_le u0 au.le
  have e : (1 - b ^ 2 * m * -T) / u = (1 + b ^ 2 * (m * T)) / u := by ring
  have Q1 : 1 / u ≤ (1 + b ^ 2 * (m * T)) / u := div_le_div_of_nonneg_right (by have : 0 < b ^ 2 * (m * T) := by positivity
                                                                                linarith) u0.le
  have Q2 : m ≤ (1 + b ^ 2 * (m * T)) / u := by rw [le_div_iff₀ u0]; have := mul_pos m0 v0; linarith
  have V0 : 0 < 1 + b ^ 2 * m ^ 2 := by positivity
  have Y0 : 0 < u ^ 2 + b ^ 2 * T ^ 2 := by positivity
  have D0 : 0 < b ^ 2 * (T + m * (u ^ 2 + b ^ 2 * T ^ 2)) := by positivity
  have hz : z * (b ^ 2 * (T + m * (u ^ 2 + b ^ 2 * T ^ 2))) = u * (b ^ 2 * T - u) - 1 - b ^ 2 * (m * (u + T)) := by linear_combination hm
  have zu : z < u := by
    refine lt_of_mul_lt_mul_right (?_ : _ * (b ^ 2 * (T + m * (u ^ 2 + b ^ 2 * T ^ 2))) < _ * (b ^ 2 * (T + m * (u ^ 2 + b ^ 2 * T ^ 2)))) D0.le
    rw [hz]; have : 0 < b ^ 2 * (m * (u + T)) + u * (b ^ 2 * (m * (u ^ 2 + b ^ 2 * T ^ 2))) + u ^ 2 := by positivity
    linarith
  have zQ : z * ((1 + b ^ 2 * (m * T)) / u) < 1 + b ^ 2 * m ^ 2 := by
    rw [mul_div_assoc', div_lt_iff₀ u0]
    refine lt_of_mul_lt_mul_right (?_ : _ * (b ^ 2 * (T + m * (u ^ 2 + b ^ 2 * T ^ 2))) < _ * (b ^ 2 * (T + m * (u ^ 2 + b ^ 2 * T ^ 2)))) D0.le
    have e1 : z * (1 + b ^ 2 * (m * T)) * (b ^ 2 * (T + m * (u ^ 2 + b ^ 2 * T ^ 2))) = (1 + b ^ 2 * (m * T)) * (u * (b ^ 2 * T - u) - 1 - b ^ 2 * (m * (u + T))) := by linear_combination (1 + b ^ 2 * (m * T)) * hz
    rw [e1]
    have : 0 < 1 + u ^ 2 + b ^ 2 * m * (u ^ 2 * (u + T) + (u + T) + T) + b ^ 2 * b ^ 2 * m ^ 2 * (T * (u + T)) + b ^ 2 * b ^ 2 * m ^ 2 * (T * u) + b ^ 2 * b ^ 2 * m ^ 3 * (u * (u ^ 2 + b ^ 2 * T ^ 2)) := by positivity
    linarith
  have z1 : z * (1 / u) < 1 := by rw [mul_one_div, div_lt_one u0]; exact zu
  have z2 := mul_le_mul_of_nonneg_left Q1 z0.le
  refine h.ad u0.ne' (1 / u) z ((1 + b ^ 2 * (m * T)) / u) z iu.le (iu.le.trans Q1) z0.le (by linarith) Q2 (by linarith) le_rfl ?_ ?_ (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) ai (by linarith) (ai.trans Q1) z1 zQ zQ (z2.trans_lt zQ)
  · rw [e]; linarith
  · rw [e]

/-- The first of the bounds (2) of 064zt (section 3). -/
theorem Ten.early {n T d : ℝ} (h : Ten b u a (-T) (-n) (-d)) (u0 : 0 < u) (T0 : 0 < T) (v0 : 0 < b ^ 2 * T - u) (n0 : 0 < n) (d0 : 0 < d) (nu : n * (1 + b ^ 2) ≤ u) : False := by
  have b2 : 0 < b ^ 2 := by have := h.1; positivity
  have ht' : T * (1 + a ^ 2) = a - u := by linear_combination (-1 : ℝ) * h.2.2.2.1
  have au : u < a := by have := mul_pos T0 (by positivity : 0 < 1 + a ^ 2); linarith
  have Tg := four ht'
  have := mul_pos T0 T0
  by_cases nd : n * d < 1 + b ^ 2 * n ^ 2
  · refine h.ad_three u0 au T0 n0 d0 ?_ ?_ nd
    · have := mul_le_mul_of_nonneg_right nu T0.le; have := mul_pos n0 T0; linarith
    · have := mul_pos n0 b2; have : 0 < u * (b ^ 2 * n ^ 2) := by positivity
      linarith
  · exact h.ade u0 T0 v0 n0 d0 nu (not_lt.1 nd)

set_option maxHeartbeats 1000000 in
/-- The mixed bound (064zt, section 4, with 064zt2). -/
theorem Ten.mixed {n T d : ℝ} (h : Ten b u a (-T) (-n) (-d)) (u0 : 0 < u) (T0 : 0 < T) (v0 : 0 < b ^ 2 * T - u) (n0 : 0 < n) (d0 : 0 < d) (nu : u < n * (1 + b ^ 2)) (dv : b ^ 2 * T - u < d * (1 + b ^ 2)) (nd : n * d * (1 + b ^ 2) ≤ 1) : False := by
  obtain ⟨p, p0, hp⟩ := square_root b
  have hb := h.1
  have b2 : 0 < b ^ 2 := by positivity
  have H0 : 0 < 1 + b ^ 2 := by positivity
  have ht' : T * (1 + a ^ 2) = a - u := by linear_combination (-1 : ℝ) * h.2.2.2.1
  have au : u < a := by have := mul_pos T0 (by positivity : 0 < 1 + a ^ 2); linarith
  have a0 := u0.trans au
  have g0 : 0 < u + T := by linarith
  have Tg := four ht'
  have hm0 := h.2.2.2.2.1
  obtain ⟨v, hv⟩ : ∃ v, v = b ^ 2 * T - u := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = u ^ 2 + b ^ 2 * T ^ 2 := ⟨_, rfl⟩
  have Y0 : 0 < Y := by rw [hY]; positivity
  rw [← hv] at v0 dv
  have hm : 1 - u * v + b ^ 2 * (n * d * Y) = b ^ 2 * (n * (u + T) + d * T) := by rw [hv, hY]; linear_combination hm0
  have ud : u * d < 1 := by have := mul_lt_mul_of_pos_right nu d0; linarith
  have vn : v * n < 1 := by have := mul_lt_mul_of_pos_right dv n0; linarith
  have f0 : b ^ 2 * ((n * Y - T) * (d * Y - (u + T))) = u * v * (1 + Y) := by rw [hY, hv]; rw [hY, hv] at hm; linear_combination (u ^ 2 + b ^ 2 * T ^ 2) * hm
  have f1 : b ^ 2 * ((n * Y - T) * (1 - u * d)) = v * (b ^ 2 * (n * T) - (1 + u ^ 2)) := by rw [hY, hv]; rw [hY, hv] at hm; linear_combination (-u) * hm
  have f2 : b ^ 2 * ((d * Y - (u + T)) * (1 - v * n)) = u * (b ^ 2 * (d * (u + T)) - (1 + b ^ 2 + v ^ 2)) := by rw [hY, hv]; rw [hY, hv] at hm; linear_combination (-(b ^ 2 * T - u)) * hm
  have rhs : 0 < u * v * (1 + Y) := by positivity
  have nY : n * Y < T := by
    by_contra c
    rcases (not_lt.1 c).eq_or_lt with c | c
    · rw [← c, sub_self, zero_mul, mul_zero] at f0; linarith
    have q1 : 0 < n * Y - T := by linarith
    have q2 : 0 < d * Y - (u + T) := by rw [← f0] at rhs; exact pos_of_mul_pos_right (pos_of_mul_pos_right rhs b2.le) q1.le
    have i1 : 0 < b ^ 2 * (n * T) - (1 + u ^ 2) := by
      refine pos_of_mul_pos_right (?_ : 0 < v * _) v0.le; rw [← f1]; exact mul_pos b2 (mul_pos q1 (by linarith))
    have i2 : 0 < b ^ 2 * (d * (u + T)) - (1 + b ^ 2 + v ^ 2) := by
      refine pos_of_mul_pos_right (?_ : 0 < u * _) u0.le; rw [← f2]; exact mul_pos b2 (mul_pos q2 (by linarith))
    have i3 : 1 * (1 + b ^ 2) < (b ^ 2 * (n * T)) * (b ^ 2 * (d * (u + T))) := mul_lt_mul'' (by have := sq_nonneg u; linarith) (by have := sq_nonneg v; linarith) zero_le_one H0.le
    have i4 := mul_le_mul_of_nonneg_left nd (by positivity : 0 ≤ b ^ 2 * b ^ 2 * (T * (u + T)))
    have i5 := mul_lt_mul_of_pos_right i3 H0
    have i6 := mul_le_mul_of_nonneg_left Tg (by positivity : 0 ≤ b ^ 2 * b ^ 2)
    have : 0 < b ^ 2 * b ^ 2 := by positivity
    linarith
  have dY : d * Y < u + T := by
    have q1 : 0 < T - n * Y := by linarith
    have e : b ^ 2 * ((T - n * Y) * (u + T - d * Y)) = u * v * (1 + Y) := by rw [← f0]; ring
    rw [← e] at rhs; have := pos_of_mul_pos_right (pos_of_mul_pos_right rhs b2.le) q1.le; linarith
  have Δ1 : 1 - u * v - b ^ 2 * (n * (u + T)) = b ^ 2 * (d * (T - n * Y)) := by linear_combination hm
  have gΔ : b ^ 2 * (n * (u + T)) < 1 - u * v := by have := mul_pos b2 (mul_pos d0 (sub_pos.2 nY)); linarith
  have uv0 := mul_pos u0 v0
  have nT : b ^ 2 * (n * T) < 1 := by have := mul_pos b2 (mul_pos n0 u0); linarith
  have r0 : 0 < b ^ 2 * (n * d) := by positivity
  by_cases s1 : n < u * (1 + b ^ 2 * n ^ 2)
  · refine h.ad_three u0 au T0 n0 d0 nT s1 ?_
    have : 0 < b ^ 2 * n ^ 2 := by positivity
    linarith
  obtain ⟨V, hV⟩ : ∃ V, V = 1 + b ^ 2 * n ^ 2 := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = 1 + T * v := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = u + T + n * (1 - u * v) := ⟨_, rfl⟩
  obtain ⟨V', hV'⟩ : ∃ V', V' = 1 + b ^ 2 + b ^ 2 * d ^ 2 := ⟨_, rfl⟩
  obtain ⟨W', hW'⟩ : ∃ W', W' = 1 + (u + T) * u := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = T * (1 + b ^ 2) + d * (1 - u * v) := ⟨_, rfl⟩
  have V0 : 0 < V := by rw [hV]; positivity
  have V'0 : 0 < V' := by rw [hV']; positivity
  have W1 : 1 < W := by rw [hW]; have := mul_pos T0 v0; linarith
  have W'1 : 1 < W' := by rw [hW']; have := mul_pos g0 u0; linarith
  have X0 : 0 < V * W := mul_pos V0 (by linarith)
  have X'0 : 0 < V' * W' := mul_pos V'0 (by linarith)
  have Δ0 : 0 < 1 - u * v := (by positivity : 0 < b ^ 2 * (n * (u + T))).trans gΔ
  have N0 : 0 < N := by rw [hN]; positivity
  have S0 : 0 < S := by rw [hS]; positivity
  have r1 : b ^ 2 * (n * d) < 1 := by have := mul_pos n0 d0; linarith
  have N2 : N < 2 * (u + T) * (V * W) := by
    have e : N = (u + T) * V + b ^ 2 * (n * d) * (T - n * Y) := by rw [hN, hV]; linear_combination n * Δ1
    have i1 := mul_lt_mul_of_pos_right r1 (sub_pos.2 nY)
    have i2 : 0 < (u + T) * (b ^ 2 * n ^ 2) := by positivity
    have i3 := mul_lt_mul_of_pos_left W1 (mul_pos g0 V0)
    have := mul_pos n0 Y0
    rw [hV] at *; linarith
  have S2 : S < 2 * T * (V' * W') := by
    have e : S = T * V' + b ^ 2 * (n * d) * (u + T - d * Y) := by rw [hS, hV']; linear_combination d * hm
    have i1 := mul_lt_mul_of_pos_left (by have := mul_pos d0 Y0; linarith : u + T - d * Y < u + T) r0
    have i2 : b ^ 2 * (n * d) * (u + T) ≤ T * (1 + b ^ 2) := by
      have k1 := mul_le_mul_of_nonneg_left nd b2.le
      have k2 : u + T < T * (1 + b ^ 2) := by rw [hv] at v0; linarith
      have k3 := mul_le_mul_of_nonneg_left k2.le r0.le
      have k4 := mul_le_mul_of_nonneg_right k1 T0.le
      have := mul_pos T0 H0; linarith
    have i3 := mul_lt_mul_of_pos_left W'1 (mul_pos T0 V'0)
    have : 0 < T * (b ^ 2 * d ^ 2) := by positivity
    rw [hV'] at *; linarith
  have NS : N * S < (V * W) * (V' * W') := by
    have i1 := mul_lt_mul'' N2 S2 N0.le S0.le
    have i2 := mul_le_mul_of_nonneg_right Tg (mul_pos X0 X'0).le
    linarith
  -- the two sides
  have side1 : d * N < V * W → N < a * (V * W) → False := fun c1 c2 => by
    rw [hV, hW, hN, hv] at c1 c2
    exact h.adc u0 T0 (by rw [← hv]; exact v0) n0 d0 a0 (by rw [← hY]; exact dY) (by rw [← hv]; exact gΔ) (by rw [← hv]; linarith) c1 c2
  have k := h.turn p0 hp
  have k' : Ten b (p * v) (p * (1 + b ^ 2) / a) (-(p * (u + T))) (-(p * d)) (-(p * (1 + b ^ 2) * n)) := by
    have e1 : p * -d = -(p * d) := by ring
    have e2 : p * (1 + b ^ 2) * -n = -(p * (1 + b ^ 2) * n) := by ring
    rw [e1, e2, ← hv] at k; exact k
  have j1 : b ^ 2 * (p * (u + T)) - p * v = p * (1 + b ^ 2) * u := by rw [hv]; ring
  have j2 : p * v + p * (u + T) = p * (1 + b ^ 2) * T := by rw [hv]; ring
  have j3 : p * v * (p * (1 + b ^ 2) * u) = u * v := by linear_combination (u * v) * hp
  have j4 : (p * v) ^ 2 + b ^ 2 * (p * (u + T)) ^ 2 = Y := by rw [hY, hv]; linear_combination (u ^ 2 + b ^ 2 * T ^ 2) * hp
  have j5 : 1 + b ^ 2 * (p * d) ^ 2 = p ^ 2 * V' := by rw [hV']; linear_combination (-1 : ℝ) * hp
  have j6 : 1 + p * (u + T) * (p * (1 + b ^ 2) * u) = W' := by rw [hW']; linear_combination ((u + T) * u) * hp
  have j7 : p * (1 + b ^ 2) * T + p * d * (1 - u * v) = p * S := by rw [hS]; ring
  have pH : 0 < p * (1 + b ^ 2) := mul_pos p0 H0
  have p2 : 0 < p ^ 2 := by positivity
  have side2 : n * (1 + b ^ 2) * S < V' * W' → a * S < V' * W' → False := fun c1 c2 => by
    refine k'.adc (mul_pos p0 v0) (mul_pos p0 g0) (by rw [j1]; exact mul_pos pH u0) (mul_pos p0 d0) (mul_pos pH n0) (div_pos pH a0) ?_ ?_ ?_ ?_ ?_
    · rw [j4, j2, mul_assoc]; exact mul_lt_mul_of_pos_left nY pH
    · rw [j1, j2, j3]
      have e : b ^ 2 * (p * d * (p * (1 + b ^ 2) * T)) = b ^ 2 * (d * T) := by linear_combination (b ^ 2 * (d * T)) * hp
      rw [e]; have := mul_pos b2 (mul_pos n0 (sub_pos.2 dY)); linarith
    · rw [j1]; have e : p * d * (p * (1 + b ^ 2) * u) = u * d := by linear_combination (u * d) * hp
      rw [e]; exact ud.le
    · rw [j1, j2, j3, j5, j6, j7]; have := mul_lt_mul_of_pos_left c1 p2; linarith
    · rw [j1, j2, j3, j5, j6, j7, div_mul_eq_mul_div, lt_div_iff₀ a0]
      have e : p * (1 + b ^ 2) * (p ^ 2 * V' * W') = p * (V' * W') := by linear_combination (p * (V' * W')) * hp
      rw [e]; have := mul_lt_mul_of_pos_left c2 p0; linarith
  have cross1 : a * (V * W) ≤ N → V' * W' ≤ n * (1 + b ^ 2) * S → False := fun c1 c2 => by
    refine no_crossed b2 u0 T0 ht' (by rw [← hv]; exact v0) n0 d0 nd ?_ (by rw [← hY]; exact nY) (by rw [← hY]; exact dY) ?_ ?_
    · rw [← hv, ← hY]; exact hm
    · rw [← hv, ← hV, ← hW, ← hN]; exact c1
    · rw [← hv, ← hV', ← hW', ← hS]; linarith
  have cross2 : V * W ≤ d * N → V' * W' ≤ a * S → False := fun c1 c2 => by
    have ht2 := k'.2.2.2.1
    have hm2 := k'.2.2.2.2.1
    refine no_crossed (T := p * (u + T)) (a := p * (1 + b ^ 2) / a) b2 (mul_pos p0 v0) (mul_pos p0 g0) (by linear_combination (-1 : ℝ) * ht2) (by rw [j1]; exact mul_pos pH u0) (mul_pos p0 d0) (mul_pos pH n0) ?_ ?_ ?_ ?_ ?_ ?_
    · have e : p * d * (p * (1 + b ^ 2) * n) * (1 + b ^ 2) = n * d * (1 + b ^ 2) := by linear_combination (n * d * (1 + b ^ 2)) * hp
      rw [e]; exact nd
    · linear_combination hm2
    · rw [j4, mul_assoc]; exact mul_lt_mul_of_pos_left dY p0
    · rw [j4, j2, mul_assoc]; exact mul_lt_mul_of_pos_left nY pH
    · rw [j1, j2, j3, j5, j6, j7, div_mul_eq_mul_div, div_le_iff₀ a0]
      have e : p * (1 + b ^ 2) * (p ^ 2 * V' * W') = p * (V' * W') := by linear_combination (p * (V' * W')) * hp
      rw [e]; have := mul_le_mul_of_nonneg_left c2 p0.le; linarith
    · rw [j1, j2, j3]
      have e1 : (1 + b ^ 2 + b ^ 2 * (p * (1 + b ^ 2) * n) ^ 2) * (1 + p * (1 + b ^ 2) * T * (p * v)) = (1 + b ^ 2) * (V * W) := by
        have e3 : (p * (1 + b ^ 2) * n) ^ 2 = (1 + b ^ 2) * n ^ 2 := by linear_combination ((1 + b ^ 2) * n ^ 2) * hp
        have e4 : p * (1 + b ^ 2) * T * (p * v) = T * v := by linear_combination (T * v) * hp
        rw [e3, e4, hV, hW]; ring
      have e2 : p * d * ((1 + b ^ 2) * (p * (u + T) * (1 + b ^ 2) + p * (1 + b ^ 2) * n * (1 - u * v))) = (1 + b ^ 2) * (d * N) := by rw [hN]; linear_combination ((1 + b ^ 2) * (d * (u + T + n * (1 - u * v)))) * hp
      rw [e1, e2]; exact mul_le_mul_of_nonneg_left c1 H0.le
  have NS0 := mul_pos N0 S0
  by_cases c1 : d * N < V * W
  · by_cases c2 : N < a * (V * W)
    · exact side1 c1 c2
    have c2 := not_lt.1 c2
    by_cases c3 : n * (1 + b ^ 2) * S < V' * W'
    · by_cases c4 : a * S < V' * W'
      · exact side2 c3 c4
      have i1 := mul_le_mul_of_nonneg_left (not_lt.1 c4) X0.le
      have i2 := mul_le_mul_of_nonneg_right c2 S0.le
      linarith
    · exact cross1 c2 (not_lt.1 c3)
  · have c1 := not_lt.1 c1
    by_cases c4 : a * S < V' * W'
    · by_cases c3 : n * (1 + b ^ 2) * S < V' * W'
      · exact side2 c3 c4
      have i1 := mul_le_mul c1 (not_lt.1 c3) X'0.le (mul_pos d0 N0).le
      have i2 := mul_le_mul_of_nonneg_right nd NS0.le
      linarith
    · exact cross2 c1 (not_lt.1 c4)

/-- **The three positive products** (064zt): `t < 0 < u`, `u + b² t < 0`. -/
theorem Ten.acute (h : Ten b u a t m z) (u0 : 0 < u) (t0 : t < 0) (w0 : b ^ 2 * t + u < 0) : False := by
  obtain ⟨T, rfl⟩ : ∃ T, t = -T := ⟨-t, by ring⟩
  obtain ⟨n, rfl⟩ : ∃ n, m = -n := ⟨-m, by ring⟩
  obtain ⟨d, rfl⟩ : ∃ d, z = -d := ⟨-z, by ring⟩
  obtain ⟨p, p0, hp⟩ := square_root b
  have T0 : 0 < T := by linarith
  have v0 : 0 < b ^ 2 * T - u := by linarith
  have b2 : 0 < b ^ 2 := by have := h.1; positivity
  have H0 : 0 < 1 + b ^ 2 := by positivity
  have pH := mul_pos p0 H0
  have ht' : T * (1 + a ^ 2) = a - u := by linear_combination (-1 : ℝ) * h.2.2.2.1
  have au : u < a := by have := mul_pos T0 (by positivity : 0 < 1 + a ^ 2); linarith
  have a0 := u0.trans au
  have g0 : 0 < u + T := by linarith
  have Tg := four ht'
  have e1 : p * -d = -(p * d) := by ring
  have e2 : p * (1 + b ^ 2) * -n = -(p * (1 + b ^ 2) * n) := by ring
  have k := h.turn p0 hp
  rcases lt_or_gt_of_ne (neg_ne_zero.1 h.2.2.1.2.1) with n0 | n0
  · rcases lt_or_gt_of_ne (neg_ne_zero.1 h.2.2.1.2.2) with d0 | d0
    · exact h.ad_negative u0 au T0 v0 (by linarith) (by linarith)
    · exact h.ad_opposite u0 a0 T0 (by linarith) d0
  rcases lt_or_gt_of_ne (neg_ne_zero.1 h.2.2.1.2.2) with d0 | d0
  · rw [e2] at k
    exact k.ad_opposite (mul_pos p0 v0) (div_pos pH a0) (mul_pos p0 g0) (mul_pos p0 (by linarith)) (mul_pos pH n0)
  by_cases s1 : n * (1 + b ^ 2) ≤ u
  · exact h.early u0 T0 v0 n0 d0 s1
  by_cases s2 : d * (1 + b ^ 2) ≤ b ^ 2 * T - u
  · rw [e1, e2] at k
    refine k.early (mul_pos p0 v0) (mul_pos p0 g0) ?_ (mul_pos p0 d0) (mul_pos pH n0) ?_
    · have := mul_pos pH u0; linarith
    · rw [mul_assoc]; exact mul_le_mul_of_nonneg_left s2 p0.le
  have s1 := not_le.1 s1
  have s2 := not_le.1 s2
  by_cases s3 : n * d * (1 + b ^ 2) ≤ 1
  · exact h.mixed u0 T0 v0 n0 d0 s1 s2 s3
  have s3 := not_le.1 s3
  have id : 0 < 1 / d := by positivity
  have im : 0 < 1 / n := by positivity
  have iz : -1 / -d = 1 / d := by rw [neg_div_neg_eq]
  have imn : 1 / -n = -(1 / n) := by rw [div_neg]
  refine h.ab (max u (1 / d)) 0 0 (max (b ^ 2 * T - u) (1 / n)) (u0.le.trans (le_max_left _ _)) le_rfl le_rfl (im.le.trans (le_max_right _ _)) (by linarith) (le_max_left _ _) (by have := le_max_left (b ^ 2 * T - u) (1 / n); linarith) (by linarith) (by rw [imn]; have := le_max_right (b ^ 2 * T - u) (1 / n); linarith) (by rw [imn]; linarith) (by rw [iz]; linarith) (by rw [iz]; exact le_max_right _ _) (by rw [zero_mul]; exact one_pos) (by rw [mul_zero]; exact H0) (by rw [zero_mul]; exact H0) ?_
  refine lt_max' ?_ ?_
  · rw [mul_comm]; refine lt_max' ?_ ?_
    · have := mul_pos T0 T0; have := mul_lt_mul_of_pos_left (by linarith : 4 * (T * u) < 1) b2; have := mul_pos u0 u0; linarith
    · rw [mul_one_div, div_lt_iff₀ n0]; linarith
  · rw [mul_comm]; refine lt_max' ?_ ?_
    · rw [one_div_mul_eq_div, div_lt_iff₀ d0]; linarith
    · rw [div_mul_div_comm, one_mul, div_lt_iff₀ (mul_pos d0 n0)]; linarith

/-- All positions. -/
theorem Ten.false (h : Ten b u a t m z) (u0 : u ≠ 0) (J0 : b ^ 2 * t + u ≠ 0) : False := by
  have pos : ∀ {u a t m z : ℝ}, Ten b u a t m z → b ^ 2 * t + u ≠ 0 → 0 < u → False := fun {u a t m z} h J0 u0 => by
    rcases lt_or_gt_of_ne h.2.2.1.1 with t0 | t0
    · rcases lt_or_gt_of_ne J0 with J | J
      · exact h.acute u0 t0 J
      · exact h.one_obtuse u0 t0 J
    · rcases lt_or_gt_of_ne h.ut with q | q
      · obtain ⟨p, p0, hp⟩ := square_root b
        have b2 : 0 < b ^ 2 := by have := h.1; positivity
        refine (h.swap p0 hp).one_obtuse (by positivity) (mul_neg_of_pos_of_neg p0 (by linarith)) ?_
        have : 0 < p * (b ^ 2 * u + u) := by positivity
        linarith
      · exact h.obtuse t0 q
  rcases lt_or_gt_of_ne u0 with q | q
  · exact pos h.mirror (by intro e; apply J0; linarith) (by linarith)
  · exact pos h J0 q

/-- **Type 10 of 064q does not occur** (064zt): the witnesses at two blockers meet when the third uses both interiors. -/
theorem type_ten {V : Type} {x : V → E} {F : Finset (Finset V)} {t₀ : Finset V} {z : Fin 5 → V} {ax : Fin 3 → V} (k : Five x F t₀ single z ax)
    (rA : R x (z 0) (z 1) (z 3)) (rB : R x (z 1) (z 0) (z 4)) (rC : R x (z 2) (z 3) (z 4)) : False := by
  obtain ⟨y, b, p, q, d, e, f, a, same, k', hb, hd, a0, eq, y0, y1, y2, y3, y4, fA, fB, fC⟩ := front k rA
  have rB' := (same _ _ _).2 rB
  have rC' := (same _ _ _).2 rC
  unfold R at rB' rC'
  rw [y0, y1, y4, ip3, ip3, ip3, ip3] at rB'
  rw [y2, y3, y4, ip3, ip3, ip3, ip3] at rC'
  have eb : e = b := by refine mul_left_cancel₀ hb.ne' ?_; linarith
  rw [eb] at rC' y4
  have f0 : f ≠ 0 := by
    rintro rfl; exact k'.sys.rays.not_parallel (z 1) (z 4) (k'.inj _ _ (by decide)) 1 (by rw [y1, y4, one_smul])
  have q0 : q ≠ 0 := by
    -- coplanar blockers (064zb)
    rintro rfl
    obtain ⟨s, rfl⟩ : ∃ s, p = -s := ⟨-p, by ring⟩
    obtain ⟨e', rfl⟩ : ∃ e', f = -e' := ⟨-f, by ring⟩
    have bs : b * s = 1 + a ^ 2 := by linarith
    have s0 : 0 < s := pos_of_mul_pos_right (by rw [bs]; positivity : 0 < b * s) hb.le
    have hd' : d * (e' * (1 + s ^ 2)) = s * (s + b) := by linarith
    have e0 : 0 < e' := by
      have : 0 < d * (e' * (1 + s ^ 2)) := by rw [hd']; positivity
      exact pos_of_mul_pos_left (pos_of_mul_pos_right this hd.le) (by positivity)
    obtain ⟨κ, κ0, fC⟩ := fC
    have fC' : y (ax 2) = (κ * b) • !₂[s, 1, -a] := by rw [fC, smv, smv, ← bs]; exact v3 (by ring) (by ring) (by ring)
    rcases lt_or_gt_of_ne a0 with a1 | a1
    · exact flat_ce k' hb s0 e0 (neg_pos.2 a1) (by rw [neg_sq]; exact bs) hd' y0 y1 y2 y3 y4 (mul_ne_zero κ0 hb.ne') fC'
    · exact flat_cd k' hb s0 e0 hd a1 bs hd' y0 y1 y2 y3 y4 (mul_ne_zero κ0 hb.ne') fC'
  by_cases p0 : p = 0
  · -- `A, C, D` are coplanar, so the word `R(C,A,E)` holds as well: type 0
    have qd : q - d ≠ 0 := fun c => k'.sys.rays.not_parallel (z 3) (z 2) (k'.inj _ _ (by decide)) 1 (by rw [y3, y2, p0, sub_eq_zero.1 c, one_smul])
    have qf : q = f := by
      rw [p0] at rC'; have : (q - d) * (q - f) = 0 := by linear_combination rC'
      rcases mul_eq_zero.1 this with r | r; exacts [(qd r).elim, sub_eq_zero.1 r]
    have k2 := k.perm (pat' := single) (σ := ![0, 1, 2, 4, 3]) (τ := ![0, 1, 2]) (by decide) (by decide) (by decide) (by decide)
    refine type_zero k2 ?_ rB ?_
    · change R x (z 0) (z 1) (z 2)
      rw [← same]; unfold R; rw [y0, y1, y2, ip3, ip3, ip3, ip3, p0]; ring
    · change R x (z 2) (z 0) (z 4)
      rw [← same]; unfold R; rw [y0, y2, y4, ip3, ip3, ip3, ip3, p0, qf]; ring
  by_cases pb : p = b
  · -- `B, C, E` are coplanar: type 0 with A and B exchanged
    have qf : q - f ≠ 0 := fun c => k'.sys.rays.not_parallel (z 4) (z 2) (k'.inj _ _ (by decide)) 1 (by rw [y4, y2, pb, sub_eq_zero.1 c, one_smul])
    have qd : (1 + b ^ 2) * d = q := by
      rw [pb] at rC'; have : (q - f) * ((1 + b ^ 2) * d - q) = 0 := by linear_combination (-1 : ℝ) * rC'
      rcases mul_eq_zero.1 this with r | r; exacts [(qf r).elim, sub_eq_zero.1 r]
    have k2 := k.perm (pat' := single) (σ := ![1, 0, 2, 3, 4]) (τ := ![1, 0, 2]) (by decide) (by decide) (by decide) (by decide)
    refine type_zero k2 ?_ rA ?_
    · change R x (z 1) (z 0) (z 2)
      rw [← same]; unfold R; rw [y0, y1, y2, ip3, ip3, ip3, ip3, pb]; ring
    · change R x (z 2) (z 1) (z 3)
      rw [← same]; unfold R; rw [y1, y2, y3, ip3, ip3, ip3, ip3, pb]; linear_combination (-q) * qd
  obtain ⟨w, k2, w5, w3⟩ := FirstTypes.rescale k' (fun n => if n = 2 then 1 / q else 1) (fun n => by split_ifs; exacts [one_div_ne_zero q0, one_ne_zero])
  have h : Ten b (p / q) a (-1 / (b * q)) (-(d / b)) (-(f / b)) := by
    refine ⟨hb, a0, ⟨div_ne_zero (by norm_num) (mul_ne_zero hb.ne' q0), neg_ne_zero.2 (div_ne_zero hd.ne' hb.ne'), neg_ne_zero.2 (div_ne_zero f0 hb.ne')⟩, by field_simp; linarith, by field_simp; linarith, V, w, F, t₀, z, ax, k2, ?_, ?_, ?_, ?_, ?_, by rw [w3]; exact fA, by rw [w3]; exact fB, by rw [w3]; exact fC⟩
    · rw [w5]; simp [y0]
    · rw [w5]; simp [y1]
    · rw [w5]; simp only [ite_true, y2, smv]; exact v3 (by field_simp) (by field_simp) (by field_simp)
    · rw [w5, y3]; simp only [show ¬(3 : Fin 5) = 2 by decide, ite_false, one_smul]; exact v3 rfl rfl (by field_simp)
    · rw [w5, y4]; simp only [show ¬(4 : Fin 5) = 2 by decide, ite_false, one_smul]; exact v3 rfl rfl (by field_simp)
  refine h.false (div_ne_zero p0 q0) fun n => ?_
  have e : b ^ 2 * (-1 / (b * q)) + p / q = (p - b) / q := by field_simp; ring
  rw [e, div_eq_zero_iff] at n
  rcases n with r | r; exacts [pb (sub_eq_zero.1 r), q0 r]

end BothInteriors
