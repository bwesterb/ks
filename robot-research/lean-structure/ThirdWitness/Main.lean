import ThirdWitness.Middle

/-! # Type 4: what is left is the last range of 064zk (section 7): `0 < V < 1`, `0 < y`, `x < 0`, small `l` -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PointsBack SecondInterior

namespace ThirdWitness

/-- **B, D** for `0 < V < 1`, `0 < y`, `n = -m < 0`: it leaves `l N ≤ H V`. -/
theorem Sf.mid_bd {B K V l m : ℝ} (h : Sf B K V l (-m)) (V0 : 0 < V) (V1 : V < 1) (m0 : 0 < m) (y0 : 0 < 1 - (1 + K) * l * m) : l * (1 + B + K * V ^ 2) ≤ (1 + B) * V := by
  by_contra c; push Not at c
  obtain ⟨K0, l0, hB, BK, -, -, -⟩ := h.pos
  have B0 : 0 < B := by rw [hB]; positivity
  have KV2 := mul_pos K0 (pow_pos V0 2)
  obtain ⟨N, hN⟩ : ∃ N, N = 1 + B + K * V ^ 2 := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = (1 - V) * m := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = 1 - (1 + K) * l * m := ⟨_, rfl⟩
  have X0 : 0 < X := by rw [hX]; exact mul_pos (by linarith) m0
  have lm := mul_pos l0 m0
  have y1 : y < 1 := by rw [hy]; have := mul_pos K0 lm; linarith
  rw [← hy] at y0; rw [← hN] at c
  have BX : B * X < 1 := by
    have : B * m < 1 := by rw [hB]; have : 0 < 1 - (1 + K) * l * m := by rw [← hy]; exact y0
                           linarith
    rw [hX]; have := mul_pos (mul_pos B0 V0) m0; linarith
  have hx' : -X = (1 - V) * -m := by rw [hX]; ring
  have hy' : y = 1 + (1 + K) * l * -m := by rw [hy]; ring
  have bN : B * N = K * (l * N) := by rw [hB]; ring
  have BN : 0 < B * N := mul_pos B0 (by rw [hN]; positivity)
  have r := mul_lt_mul_of_pos_left c K0
  have N1 : 1 < N := by rw [hN]; linarith
  have r' : 1 * V * (1 + B) < l * N := by linarith
  have s1 := mul_pos y0 (by linarith : 0 < 1 + X)
  have s2 := mul_pos X0 X0
  have s3 := mul_nonneg (by linarith : 0 ≤ 1 - y) (by linarith : 0 ≤ 1 + X)
  have s4 := mul_pos (mul_pos V0 (by linarith : 0 < 1 - B * X)) (by linarith : 0 < 1 + X)
  have s5 := mul_nonneg B0.le s3
  have s6 := mul_pos (mul_pos V0 (mul_pos B0 X0)) (by linarith : 0 < 1 + X)
  have s7 := mul_pos (mul_pos V0 X0) (by linarith : 0 < 1 + X)
  have s8 := mul_pos B0 s1
  have s9 := mul_pos B0 (mul_pos X0 (by linarith : 0 < 1 + X))
  obtain ⟨b, c', hb, hc, h⟩ := h
  have h' := h.2
  subst hb hc
  rw [← hx', ← hy'] at h'
  exact h'.bd (by linarith) 0 1 V (1 + b ^ 2) le_rfl V0.le le_rfl le_rfl (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by rw [mul_zero, zero_mul]; positivity) (by rw [← hN, bN]; linarith) (by rw [← hN, bN]; linarith) (by rw [mul_zero, zero_mul, ← hN]; exact BN)

/-- **A, B** leaves `V H y ≤ l (1 - x)`. -/
theorem Sf.mid_ab {B K V l m : ℝ} (h : Sf B K V l (-m)) (V0 : 0 < V) (V1 : V < 1) (m0 : 0 < m) (y0 : 0 < 1 - (1 + K) * l * m) (lV : l < V * (1 + B)) : V * (1 + B) * (1 - (1 + K) * l * m) ≤ l * (1 + (1 - V) * m) := by
  by_contra g; push Not at g
  obtain ⟨K0, l0, hB, BK, -, -, -⟩ := h.pos
  have B0 : 0 < B := by rw [hB]; positivity
  obtain ⟨X, hX⟩ : ∃ X, X = (1 - V) * m := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = 1 - (1 + K) * l * m := ⟨_, rfl⟩
  have X0 : 0 < X := by rw [hX]; exact mul_pos (by linarith) m0
  have BX : B * X < 1 := by
    have : B * m < 1 := by rw [hB]; have := mul_pos l0 m0; linarith
    rw [hX]; have := mul_pos (mul_pos B0 V0) m0; linarith
  rw [← hy] at y0; rw [← hX, ← hy] at g
  have hx' : -X = (1 - V) * -m := by rw [hX]; ring
  have hy' : y = 1 + (1 + K) * l * -m := by rw [hy]; ring
  obtain ⟨q, hq⟩ : ∃ q, q * V = 1 := ⟨_, div_mul_cancel₀ _ V0.ne'⟩
  obtain ⟨p, hp⟩ : ∃ p, p * y = X := ⟨_, div_mul_cancel₀ _ y0.ne'⟩
  obtain ⟨p', hp'⟩ : ∃ p', p' * y = 1 + X := ⟨_, div_mul_cancel₀ _ y0.ne'⟩
  have q0 : 0 < q := pos_of_mul_pos_left (by rw [hq]; exact one_pos) V0.le
  have p0 : 0 < p := pos_of_mul_pos_left (by rw [hp]; exact X0) y0.le
  have lX : l * X < V * y := by
    refine lt_of_mul_lt_mul_right (?_ : _ * (1 + B) < _ * (1 + B)) (by linarith : 0 ≤ 1 + B)
    have := mul_lt_mul_of_pos_left BX l0; linarith
  have c11 : p * q * l < 1 := by
    refine lt_of_mul_lt_mul_right (?_ : _ * (V * y) < _ * (V * y)) (mul_pos V0 y0).le
    have : p * q * l * (V * y) = (q * V) * (l * (p * y)) := by ring
    rw [this, hq, hp]; linarith
  have c21 : max 1 p' * q * l < 1 + B := by
    refine lt_of_mul_lt_mul_right (?_ : _ * (V * y) < _ * (V * y)) (mul_pos V0 y0).le
    have : max 1 p' * q * l * (V * y) = (q * V) * (l * (max 1 p' * y)) := by ring
    rw [this, hq]
    rcases max_choice 1 p' with e | e <;> rw [e]
    · have := mul_lt_mul_of_pos_right lV y0; linarith
    · rw [hp']; linarith
  have m1 : 1 ≤ max 1 p' := le_max_left _ _
  have m2 : p' ≤ max 1 p' := le_max_right _ _
  generalize max 1 p' = n₂ at c21 m1 m2
  have r1 := mul_lt_mul_of_pos_left c11 K0; have r2 := mul_lt_mul_of_pos_left c21 K0
  have y2 := pow_pos y0 2
  have s1 := mul_le_mul_of_nonneg_right m2 y2.le
  have s2 : p' * y ^ 2 = (1 + X) * y := by rw [← hp']; ring
  have s3 : p * y ^ 2 = X * y := by rw [← hp]; ring
  have s4 : q * V ^ 2 = V := by linear_combination V * hq
  have s5 := mul_pos X0 y0; have s6 := mul_pos q0 y2; have s7 := mul_pos p0 (pow_pos V0 2)
  obtain ⟨b, c, hb, hc, h⟩ := h
  have h' := h.2
  subst hb hc
  rw [← hx', ← hy'] at h'
  exact h'.ab V0.ne' y0.ne' q p 0 n₂ q0.le le_rfl p0.le m1 (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by rw [hB]; linarith) (by rw [mul_zero, zero_mul]; positivity) (by rw [mul_zero, zero_mul]; positivity) (by rw [hB] at r2 ⊢; linarith)

/-- **C, D** leaves the lower bound for `s`. -/
theorem Sf.mid_cd {B K V l m s W N h' : ℝ} (h : Sf B K V l (-m)) (V0 : 0 < V) (V1 : V < 1) (m0 : 0 < m) (hs : s = 1 - B * m) (hW : W = (1 + K) * l + (1 - V)) (hN : N = 1 + B + K * V ^ 2) (hh : h' = 1 + K * V) (s0 : 0 < s)
    (c1 : l < V * h') : m * (1 + K) * V * l * N ≤ s * h' * W := by
  by_contra c2; push Not at c2
  obtain ⟨K0, l0, hB, BK, -, -, -⟩ := h.pos
  have B0 : 0 < B := by rw [hB]; positivity
  have L0 : 0 < 1 - V := by linarith
  have J0 : 0 < 1 + K := by linarith
  have N0 : 0 < N := by rw [hN]; positivity
  have h0 : 0 < h' := by rw [hh]; positivity
  have W0 : 0 < W := by rw [hW]; positivity
  have JV := mul_pos J0 V0
  obtain ⟨p, hp⟩ : ∃ p, p * m = s := ⟨_, div_mul_cancel₀ _ m0.ne'⟩
  have p0 : 0 < p := pos_of_mul_pos_left (by rw [hp]; exact s0) m0.le
  obtain ⟨q, hq⟩ : ∃ q, q * V = W := ⟨_, div_mul_cancel₀ _ V0.ne'⟩
  have q0 : 0 < q := pos_of_mul_pos_left (by rw [hq]; exact W0) V0.le
  obtain ⟨r, hr⟩ : ∃ r, r * (1 + K) = h' * q := ⟨_, div_mul_cancel₀ _ J0.ne'⟩
  have r0 : 0 < r := pos_of_mul_pos_left (by rw [hr]; positivity) J0.le
  have rV : r * ((1 + K) * V) = h' * W := by rw [← hq]; linear_combination V * hr
  have A : (l - (1 - V) * V) * (h' * W) < l * N * ((1 + K) * V) := by
    have e : l * N * ((1 + K) * V) - (l - (1 - V) * V) * (h' * W) = (V * h' - l) * ((1 + K) * l + (1 - V) ^ 2) := by rw [hN, hh, hW, hB]; ring
    have := mul_pos (by linarith : 0 < V * h' - l) (by positivity : 0 < (1 + K) * l + (1 - V) ^ 2); linarith
  have c22 : max (l - (1 - V) * V) p * r < l * N := by
    refine lt_of_mul_lt_mul_right (?_ : _ * ((1 + K) * V) < _ * ((1 + K) * V)) JV.le
    have e : max (l - (1 - V) * V) p * r * ((1 + K) * V) = max (l - (1 - V) * V) p * (h' * W) := by rw [← rV]; ring
    rw [e]
    rcases max_choice (l - (1 - V) * V) p with e | e <;> rw [e]
    · exact A
    · refine lt_of_mul_lt_mul_right (?_ : _ * m < _ * m) m0.le
      have : p * (h' * W) * m = s * h' * W := by rw [← hp]; ring
      rw [this]; linarith
  have n1 : l - (1 - V) * V ≤ max (l - (1 - V) * V) p := le_max_left _ _
  have n2 : p ≤ max (l - (1 - V) * V) p := le_max_right _ _
  generalize max (l - (1 - V) * V) p = n₂ at *
  have c21 : n₂ * q * h' < (1 + K) * l * N := by
    have : n₂ * q * h' = n₂ * r * (1 + K) := by linear_combination (-n₂) * hr
    rw [this]; have := mul_lt_mul_of_pos_right c22 J0; linarith
  have B2 : B + (1 - V) ≤ r := by
    refine le_of_mul_le_mul_right (?_ : _ * ((1 + K) * V) ≤ _ * ((1 + K) * V)) JV
    have e : h' * W - (B + (1 - V)) * ((1 + K) * V) = (1 + K) * l + (1 - V) ^ 2 := by rw [hh, hW, hB]; ring
    rw [rV]; have : 0 < (1 + K) * l + (1 - V) ^ 2 := by positivity
    linarith
  have t1 : p * m ^ 2 = s * m := by rw [← hp]; ring
  have t2 := mul_pos s0 m0
  have t3 := pow_pos m0 2
  have t4 := mul_le_mul_of_nonneg_right n2 t3.le
  have t5 := mul_pos r0 t3
  have t7 : 0 < n₂ * (1 + K) := mul_pos (by linarith) J0
  have t8 := mul_pos h0 L0
  have t9 : 0 < (1 + K) * l * N := by positivity
  have hsm : 1 + B * -m = s := by rw [hs]; ring
  rw [hW] at hq rV; rw [hN] at c22 c21 t9; rw [hh] at c21 rV t8
  obtain ⟨b, c, hb, hc, h⟩ := h
  subst hb hc
  exact h.cd V0 (neg_ne_zero.2 m0.ne') q 0 r n₂ q0.le r0.le le_rfl (by linarith) hq.ge (by linarith) B2 (by rw [neg_sq, hsm]; linarith) (by rw [neg_sq, hsm]; linarith) (by linarith) (by linarith)
    (by rw [zero_mul]; exact mul_pos J0 l0) c22 (by rw [zero_mul, zero_mul]; exact t9) c21

set_option maxHeartbeats 1600000 in
/-- **C, E** leaves an upper bound for `T = E·E`. -/
theorem Sf.mid_ce2 {B K V l m s T : ℝ} (h : Sf B K V l (-m)) (V0 : 0 < V) (V1 : V < 1) (m0 : 0 < m) (y0 : 0 < 1 - (1 + K) * l * m) (hs : s = 1 - B * m) (hT : T = 1 + B * ((1 - V) * m) ^ 2 + K * (1 - (1 + K) * l * m) ^ 2) (s0 : 0 < s) :
    (1 - V) * T ≤ m * (1 + K * V) * s * (1 + K) * l := by
  by_contra cc; push Not at cc
  obtain ⟨K0, l0, hB, BK, -, -, -⟩ := h.pos
  have B0 : 0 < B := by rw [hB]; positivity
  have L0 : 0 < 1 - V := by linarith
  have J0 : 0 < 1 + K := by linarith
  have h0 : 0 < 1 + K * V := by positivity
  have W0 : 0 < (1 + K) * l + (1 - V) := by positivity
  have G0 : 0 < (1 + K) * l + (1 - V) ^ 2 := by positivity
  have T0 : 0 < T := by rw [hT]; positivity
  obtain ⟨q, hq⟩ : ∃ q, q = (1 + K) * (1 + (1 + K) * l * -m) + (1 - V) ^ 2 * -m := ⟨_, rfl⟩
  have e1 : (1 + K) * s - q = m * ((1 + K) * l + (1 - V) ^ 2) := by rw [hq, hs, hB]; ring
  have e2 : q + m * (1 + K * V) * (1 - V) = (1 + K) * (1 - (1 + K) * l * m) + m * (1 - V) * (V * (1 + K)) := by rw [hq]; ring
  have e3 : q - (1 - V) * ((1 + K) * s) + m * (1 + K * V) * ((1 + K) * l + (1 - V)) = (1 + K) * V * s + m * (V * ((1 + K) * (B + (1 - V)))) := by rw [hq, hs, hB]; ring
  have g1 : 0 < s * ((1 + K) * s - q) := by rw [e1]; positivity
  have g2 : 0 < s * (q + m * (1 + K * V) * (1 - V)) := by rw [e2]; positivity
  have g3 : 0 < s * (q - (1 - V) * ((1 + K) * s) + m * (1 + K * V) * ((1 + K) * l + (1 - V))) := by rw [e3]; positivity
  have g4 : 0 < (1 + K) * s ^ 2 := by positivity
  have g5 : 0 < s * (m * (1 + K * V)) := by positivity
  obtain ⟨p, hp⟩ : ∃ p, p * (1 - V) = 1 := ⟨_, div_mul_cancel₀ _ L0.ne'⟩
  have p0 : 0 < p := pos_of_mul_pos_left (by rw [hp]; exact one_pos) L0.le
  have p1 : 0 < p * ((1 + K) * l) := by positivity
  have g6 : 0 < p * ((1 + K) * l) * ((1 + K) * s ^ 2) := by positivity
  have g7 : 0 < (1 - V) * ((1 + K) * s ^ 2) := by positivity
  have c21 : s * (m * (1 + K * V)) * p * ((1 + K) * l) < T := by
    refine lt_of_mul_lt_mul_right (?_ : _ * (1 - V) < _ * (1 - V)) L0.le
    have : s * (m * (1 + K * V)) * p * ((1 + K) * l) * (1 - V) = m * (1 + K * V) * s * (1 + K) * l * (p * (1 - V)) := by ring
    rw [this, hp]; linarith
  have c22 : s * (m * (1 + K * V)) * ((1 + K) * s ^ 2 * p) * l < s ^ 2 * T := by
    have := mul_lt_mul_of_pos_left c21 (pow_pos s0 2); linarith
  have hT' : T = 1 + B * ((1 - V) * -m) ^ 2 + K * (1 + (1 + K) * l * -m) ^ 2 := by rw [hT]; ring
  have hs' : s = 1 + B * -m := by rw [hs]; ring
  have n20 : 0 ≤ s * (m * (1 + K * V)) * ((1 + K) * l + (1 - V)) := by positivity
  have f2 : 0 ≤ (1 + K) * s ^ 2 * V := by positivity
  have pV : (1 + K) * s ^ 2 * p * (1 - V) = (1 + K) * s ^ 2 := by rw [mul_assoc, hp, mul_one]
  have pW : (1 + K) * s ^ 2 * p * ((1 + K) * l + (1 - V)) = p * ((1 + K) * l) * ((1 + K) * s ^ 2) + (1 + K) * s ^ 2 := by rw [mul_add, pV]; ring
  have a2 : p * ((1 + K) * l + (1 - V)) = p * ((1 + K) * l) + 1 := by rw [mul_add, hp]
  have a3 : 0 < (1 + K) * s ^ 2 * p := by positivity
  rw [hT'] at c21 c22 T0
  obtain ⟨b, c, hb, hc, h⟩ := h
  subst hb hc
  exact h.ce V1 (neg_ne_zero.2 m0.ne') s q hs' s0.ne' hq p 0 ((1 + c ^ 2) * s ^ 2 * p) (s * (m * (1 + c ^ 2 * V))) p0.le a3.le hp.ge le_rfl (by linarith) (by rw [a2]; linarith) (by linarith) (by rw [pV]; linarith) (by linarith) (by rw [pW]; linarith)
    (by linarith) (by linarith) pV.ge (by linarith) g5.le (by rw [zero_mul, zero_mul]; exact one_pos) c22 (by rw [zero_mul, zero_mul]; exact T0) c21

/-- **The range that is left** (064zk, sections 7 and 8, or 064zzk): the tests A, B and B, D and C, D and C, E fail. -/
def Rest (B K V l m : ℝ) : Prop := 0 < V ∧ V < 1 ∧ 0 < m ∧ 0 < 1 - (1 + K) * l * m ∧ 3 < K ∧ 4 ≤ B * K ∧ l * (1 + B + K * V ^ 2) ≤ (1 + B) * V ∧
  V * (1 + B) * (1 - (1 + K) * l * m) ≤ l * (1 + (1 - V) * m) ∧ m * (1 + K) * V * l * (1 + B + K * V ^ 2) ≤ (1 - B * m) * (1 + K * V) * ((1 + K) * l + (1 - V)) ∧
  (1 - V) * (1 + B * ((1 - V) * m) ^ 2 + K * (1 - (1 + K) * l * m) ^ 2) ≤ m * (1 + K * V) * (1 - B * m) * (1 + K) * l

/-- **064zk except for its section 7.**  In a type 4 (`V ≠ 1`) the coordinates satisfy `Rest`. -/
theorem Sf.rest {B K V l n : ℝ} (h : Sf B K V l n) (V1 : V ≠ 1) (n0 : n ≠ 0) : ∃ m, n = -m ∧ Rest B K V l m := by
  obtain ⟨K0, l0, hB, BK, V0, s1, -⟩ := h.pos
  have B0 : 0 < B := by rw [hB]; positivity
  have J0 : 0 < 1 + K := by linarith
  rcases lt_or_gt_of_ne V0 with v | v
  · obtain ⟨u, rfl⟩ : ∃ u, V = -u := ⟨-V, by ring⟩
    exact (h.neg (by linarith) n0).elim
  rcases lt_or_gt_of_ne V1 with v1 | v1
  swap
  · exact (h.large v1 n0).elim
  rcases lt_or_gt_of_ne n0 with n1 | n1
  swap
  · exact (h.mid_ce v v1 n0 (Or.inl n1)).elim
  obtain ⟨m, rfl⟩ : ∃ m, n = -m := ⟨-n, by ring⟩
  have m0 : 0 < m := by linarith
  have y0 : 0 < 1 - (1 + K) * l * m := by
    by_contra c; push Not at c; exact h.mid_low v v1 n0 (by linarith)
  have s0 : 0 < 1 - B * m := by rw [hB]; have := mul_pos l0 m0; linarith
  have KV2 := mul_pos K0 (pow_pos v 2)
  have a := h.mid_bd v v1 m0 y0
  have lV : l < V * (1 + B) := by
    have : 0 < l * (B + K * V ^ 2) := by positivity
    linarith
  have q4 : 4 * B * l ≤ 1 + B := by
    have e1 : l * (1 + B + K * V ^ 2) = l * (1 + B) + B * V ^ 2 := by rw [hB]; ring
    have b : 0 ≤ (2 * B * V - (1 + B)) ^ 2 := sq_nonneg _
    have d := mul_le_mul_of_nonneg_left a (by linarith : 0 ≤ 4 * B)
    rw [e1] at d
    have e : 0 ≤ (1 + B) * ((1 + B) - 4 * B * l) := by linarith
    have := nonneg_of_mul_nonneg_right e (by linarith : 0 < 1 + B); linarith
  have K3 : 3 < K := by
    have B2 : 4 * B ^ 2 ≤ K * (1 + B) := by have := mul_le_mul_of_nonneg_left q4 K0.le; have e : K * (4 * B * l) = 4 * B ^ 2 := by rw [hB]; ring
                                            linarith
    by_contra d; push Not at d
    have a := mul_le_mul_of_nonneg_left d B0.le
    have b : 4 / 3 ≤ B := by linarith
    have e := mul_le_mul_of_nonneg_right d (by linarith : 0 ≤ 1 + B)
    have f := mul_le_mul_of_nonneg_left b B0.le
    linarith
  have c1 : l < V * (1 + K * V) := by
    refine lt_of_mul_lt_mul_right (?_ : _ * (1 + B + K * V ^ 2) < _ * (1 + B + K * V ^ 2)) (by positivity)
    have : 0 < V * (K * V) * (1 + B) := by positivity
    have : 0 < V * (1 + K * V) * (K * V ^ 2) := by positivity
    linarith
  exact ⟨m, rfl, v, v1, m0, y0, K3, BK, a, h.mid_ab v v1 m0 y0 lV, h.mid_cd v v1 m0 rfl rfl rfl rfl s0 c1, h.mid_ce2 v v1 m0 y0 rfl rfl s0⟩

/-- **Type 4**, if the last range gives no example (`last`: 064zk, section 7, with 064zzk or the 1,683 boxes). -/
theorem type_four {V : Type} {x : V → E} {F : Finset (Finset V)} {t₀ : Finset V} {z : Fin 5 → V} {ax : Fin 3 → V} (k : Five x F t₀ single z ax)
    (rA : R x (z 0) (z 1) (z 2)) (rB : R x (z 1) (z 0) (z 3)) (rC : R x (z 2) (z 3) (z 4)) (last : ∀ B K V l m : ℝ, Sf B K V l (-m) → Rest B K V l m → False) : False := by
  obtain ⟨y, l, b, c, s, hb, hc, y0, y1, y2, one, -⟩ := normal k.sys.rays (k.non 0 1 (by decide)) (k.non 0 2 (by decide)) (k.inj 0 1 (by decide)) (k.inj 0 2 (by decide)) rA
  have y3 := second_coordinate hb y0 y1 (one _ (k.non 0 3 (by decide))) (s.R.2 rB)
  have rC' := s.R.2 rC
  have e0 := one _ (k.non 0 4 (by decide))
  obtain ⟨d, hd⟩ : ∃ d, d = y (z 3) 2 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = y (z 4) 1 := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f, f = y (z 4) 2 := ⟨_, rfl⟩
  have y4 : y (z 4) = !₂[1, e, f] := by rw [eta (y (z 4)), e0, he, hf]
  rw [← hd] at y3
  by_cases dc : d = c
  · -- `V = 1`: then `A, D` also make a right angle at `C`, type 0
    have rD : R x (z 2) (z 0) (z 3) := by
      rw [← s.R]; unfold R; rw [y0, y2, y3, ip3, ip3, ip3, ip3, dc]; ring
    exact type_zero k rA rB rD
  unfold R at rC'
  rw [y2, y3, y4, ip3, ip3, ip3, ip3] at rC'
  have dc' : 1 - d / c ≠ 0 := by intro h; apply dc; field_simp at h; linarith
  obtain ⟨l', hl⟩ : ∃ l', l' = b ^ 2 / c ^ 2 := ⟨_, rfl⟩
  have l0 : 0 < l' := by rw [hl]; positivity
  have J0 : 0 < 1 + c ^ 2 := by positivity
  obtain ⟨n, hn⟩ : ∃ n, n = e / b / (1 - d / c) := ⟨_, rfl⟩
  have h1 : (1 - d / c) * n = e / b := by rw [hn]; field_simp
  have h2 : 1 + (1 + c ^ 2) * l' * n = f / c := by
    have cd : c - d ≠ 0 := fun h => dc (by linarith)
    have e1 : n * (b * (c - d)) = e * c := by rw [hn]; field_simp
    have e2 : l' * c ^ 2 = b ^ 2 := by rw [hl]; field_simp
    rw [eq_div_iff hc.ne']
    refine mul_right_cancel₀ (mul_ne_zero cd hc.ne') ?_
    linear_combination (1 + c ^ 2) * n * (c - d) * e2 + (1 + c ^ 2) * b * e1 + c * rC'
  have n0 : n ≠ 0 := by
    rintro rfl
    have e1 : e = 0 := by rw [mul_zero] at h1; exact (div_eq_zero_iff.1 h1.symm).resolve_right hb.ne'
    have e2 : f = c := by rw [mul_zero, add_zero] at h2; exact ((div_eq_one_iff_eq hc.ne').1 h2.symm)
    exact (k.same s).sys.rays.not_parallel (z 2) (z 4) (k.inj _ _ (by decide)) 1 (by rw [y2, y4, e1, e2, one_smul])
  have hS : Sf (b ^ 2) (c ^ 2) (d / c) l' n := by
    refine ⟨b, c, rfl, rfl, by rw [hl]; field_simp, hb, hc, V, y, F, t₀, z, ax, k.same s, y0, y1, y2, ?_, ?_⟩
    · rw [y3]; exact PairTypes.v3 rfl rfl (by field_simp)
    · rw [y4, h1, h2]; exact PairTypes.v3 rfl (by field_simp) (by field_simp)
  obtain ⟨m, rfl, r⟩ := hS.rest (fun h => dc' (by rw [h]; ring)) n0
  exact last _ _ _ _ _ hS r

end ThirdWitness
