import ThirdWitness.Tests

/-! # Type 4 with negative `V` (064zk, section 3): `u = -V`, `x = (1+u) n`, `y = 1 + (1+c²) l n` -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PointsBack SecondInterior

namespace ThirdWitness

/-- With the squares as variables. -/
def Sf (B K V l n : ℝ) : Prop := ∃ b c : ℝ, B = b ^ 2 ∧ K = c ^ 2 ∧ Fou b c V l n

theorem Sf.pos {B K V l n : ℝ} (h : Sf B K V l n) : 0 < K ∧ 0 < l ∧ B = K * l ∧ 4 ≤ B * K ∧ V ≠ 0 ∧ 1 + B * n ≠ 0 ∧ 1 + K * V ≠ 0 := by
  obtain ⟨b, c, hB, hK, h⟩ := h
  have hb := h.2.1; have hc := h.2.2.1
  have c2 := pow_pos hc 2
  obtain ⟨t, V0, a1, a2, -⟩ := h.2.bc
  have hl := h.1
  have l0 : 0 < l := pos_of_mul_pos_right (by rw [← hl]; exact pow_pos hb 2) c2.le
  subst hB hK
  refine ⟨c2, l0, hl, ?_, V0, fun e => a1 ?_, a2⟩
  · have := mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 2) t; linarith
  · rw [hl] at e; linear_combination (1 + c ^ 2) * e

/-- Cauchy for `C` and `E`, and the identity behind the first line of (2). -/
theorem key1 {B K u l n : ℝ} (hB : B = K * l) : (1 + B * ((1 + u) * n) ^ 2 + K * (1 + (1 + K) * l * n) ^ 2) * ((1 + u) * ((1 + K) * l + (1 + u))) - u * ((1 + B * n) * ((1 + K) * (1 + (1 + K) * l * n) + (1 + u) ^ 2 * n)) * ((1 + K) * l)
    = ((1 + K) * l + (1 + u) ^ 2) * ((1 + K) * (1 + B * n) ^ 2 + l * n * (-(u * (1 + K)) + (B * (1 + K) + K * (1 + u) ^ 2) * n)) := by rw [hB]; ring

/-- **Test C, E for negative `V`**: two comparisons are left. -/
theorem Sf.ce_neg {B K u l n s Q T : ℝ} (h : Sf B K (-u) l n) (u0 : 0 < u) (n0 : n ≠ 0) (hs : s = 1 + B * n) (hQ : Q = (1 + K) * (1 + (1 + K) * l * n) + (1 + u) ^ 2 * n) (hT : T = 1 + B * ((1 + u) * n) ^ 2 + K * (1 + (1 + K) * l * n) ^ 2)
    (i1 : (1 + K) * s ^ 2 ≤ s * Q) (i2 : (1 + u) * (s * (n * (1 - K * u))) ≤ s * Q) (k1 : 0 < (1 + K) * s ^ 2 + l * n * (-(u * (1 + K)) + (B * (1 + K) + K * (1 + u) ^ 2) * n))
    (k2 : -(n * (1 - K * u) * Q * l) < (1 + u) * T) (k3 : -(s * (n * (1 - K * u)) * ((1 + K) * l)) < (1 + u) * T) : False := by
  obtain ⟨K0, l0, hB, -, -, s0, -⟩ := h.pos
  have J0 : 0 < 1 + K := by linarith
  have L0 : 0 < 1 + u := by linarith
  have P0 : 0 < (1 + K) * l + (1 + u) := by positivity
  have s2 : 0 < s ^ 2 := by rw [hs]; positivity
  have sQ : 0 < s * Q := by have := mul_pos J0 s2; linarith
  have G0 : 0 < (1 + K) * l + (1 + u) ^ 2 := by positivity
  have K1 : u * (s * Q) * ((1 + K) * l) < T * ((1 + u) * ((1 + K) * l + (1 + u))) := by
    have e := key1 (u := u) (n := n) hB
    rw [← hT, ← hs, ← hQ] at e
    have := mul_pos G0 k1; linarith
  obtain ⟨L, hL⟩ : ∃ L, L = 1 + u := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = (1 + K) * l + (1 + u) := ⟨_, rfl⟩
  have b1' : s * Q - L * ((1 + K) * s ^ 2) + u * ((1 + K) * s ^ 2) = s * Q - (1 + K) * s ^ 2 := by rw [hL]; ring
  have LP : L ≤ P := by rw [hL, hP]; have : 0 < (1 + K) * l := by positivity
                        linarith
  rw [← hL] at i2 k2 k3 L0; rw [← hP, ← hL] at K1; rw [← hP] at P0
  obtain ⟨m, hm⟩ : ∃ m, m = s * (n * (1 - K * u)) := ⟨_, rfl⟩
  have k2' : -(m * (s * Q) * l) < s ^ 2 * (L * T) := by
    have e : m * (s * Q) * l = s ^ 2 * (n * (1 - K * u) * Q * l) := by rw [hm]; ring
    rw [e]; have := mul_lt_mul_of_pos_left k2 s2; linarith
  rw [← hm] at i2 k3
  have Jl : 0 < (1 + K) * l := by positivity
  have ht : ∀ n₂, n₂ = (1 + K) * s ^ 2 * (u / P) ∨ n₂ = -m → n₂ * (1 / L) * ((1 + K) * l) < T ∧ n₂ * (s * Q / L) * l < s ^ 2 * T := by
    rintro n₂ (rfl | rfl)
    · constructor
      · rw [show (1 + K) * s ^ 2 * (u / P) * (1 / L) * ((1 + K) * l) = (1 + K) * s ^ 2 * u * ((1 + K) * l) / (L * P) by field_simp, div_lt_iff₀ (mul_pos L0 P0)]
        have := mul_le_mul_of_nonneg_right i1 (mul_pos u0 Jl).le; linarith
      · rw [show (1 + K) * s ^ 2 * (u / P) * (s * Q / L) * l = s ^ 2 * (u * (s * Q) * ((1 + K) * l)) / (L * P) by field_simp, div_lt_iff₀ (mul_pos L0 P0)]
        have := mul_lt_mul_of_pos_left K1 s2; linarith
    · constructor
      · rw [show -m * (1 / L) * ((1 + K) * l) = -(m * ((1 + K) * l)) / L by field_simp, div_lt_iff₀ L0]; linarith
      · rw [show -m * (s * Q / L) * l = -(m * (s * Q) * l) / L by field_simp, div_lt_iff₀ L0]; linarith
  have h2 := ht (max ((1 + K) * s ^ 2 * (u / P)) (-m)) (max_choice _ _)
  have n20 : (1 + K) * s ^ 2 * (u / P) ≤ max ((1 + K) * s ^ 2 * (u / P)) (-m) := le_max_left _ _
  have n21 : -m ≤ max ((1 + K) * s ^ 2 * (u / P)) (-m) := le_max_right _ _
  generalize max ((1 + K) * s ^ 2 * (u / P)) (-m) = N₂ at h2 n20 n21
  have N0 : 0 ≤ N₂ := le_trans (by positivity) n20
  have NP : (1 + K) * s ^ 2 * u ≤ N₂ * P := by
    have := mul_le_mul_of_nonneg_right n20 P0.le
    have e : (1 + K) * s ^ 2 * (u / P) * P = (1 + K) * s ^ 2 * u := by field_simp
    linarith
  have NL := mul_nonneg N0 L0.le
  have dQ : s * Q / L * L = s * Q := div_mul_cancel₀ _ L0.ne'
  have dP : s * Q ≤ s * Q / L * P := by rw [← dQ]; have := mul_le_mul_of_nonneg_left LP (by positivity : 0 ≤ s * Q / L); rw [dQ]; linarith
  have dm : m ≤ s * Q / L := by rw [le_div_iff₀ L0]; linarith
  have uP : u / P * P = u := div_mul_cancel₀ _ P0.ne'
  have oL : 1 / L * L = 1 := div_mul_cancel₀ _ L0.ne'
  have oP : 0 < 1 / L * P := by positivity
  have c11 : u / P * (1 / L) * ((1 + K) * l) < 1 := by
    rw [show u / P * (1 / L) * ((1 + K) * l) = u * ((1 + K) * l) / (P * L) by field_simp, div_lt_one (mul_pos P0 L0), hP, hL]
    have : 0 < (1 + K) * l + (1 + u) * (1 + u) := by positivity
    linarith
  have c12 : u / P * (s * Q / L) * ((1 + K) * l) < T := by
    rw [show u / P * (s * Q / L) * ((1 + K) * l) = u * (s * Q) * ((1 + K) * l) / (L * P) by field_simp, div_lt_iff₀ (mul_pos L0 P0)]; exact K1
  have hL' : L = 1 - -u := by rw [hL]; ring
  have hP' : P = (1 + K) * l + L := by rw [hP, hL]
  have B1 : -N₂ * P ≤ s * (Q - L * ((1 + K) * s)) := by linarith
  have B2 : s * (Q - L * ((1 + K) * s)) ≤ s * Q / L * P := by have : 0 < L * ((1 + K) * s ^ 2) := (by positivity); linarith
  have hm' : m = s * (n * (1 + K * -u)) := by rw [hm]; ring
  have Q' : Q = (1 + K) * (1 + (1 + K) * l * n) + L ^ 2 * n := by rw [hQ, hL]
  rw [hm'] at dm n21
  rw [← hL] at hT
  have h22 := h2.2; have h21 := h2.1
  rw [hT] at h22 h21 c12
  rw [hP'] at B1 B2 NP uP oP c11 c12
  have a5 : 0 ≤ u / ((1 + K) * l + L) := by rw [← hP']; positivity
  clear hP' hP hm hm' hT hQ
  clear hL
  subst hL'
  obtain ⟨b, c, hb, hc, h⟩ := h
  subst hb hc
  refine h.ce (by linarith) n0 s Q hs (by rintro rfl; norm_num at s2) Q' (1 / (1 - -u)) (u / ((1 + c ^ 2) * l + (1 - -u))) (s * Q / (1 - -u)) N₂ (by positivity) (by positivity) oL.ge a5 (by rw [neg_mul, uP]) (by linarith) (by linarith) dQ.ge B1 B2 (by linarith) dm (by rw [dQ]; exact i1) (by linarith) N0 c11 h22 c12 h21

/-- **Section 3, `x < 0 < y`**: test A, B. -/
theorem Sf.neg_one {B K u l n : ℝ} (h : Sf B K (-u) l n) (u0 : 0 < u) (n0 : n < 0) (y0 : 0 < 1 + (1 + K) * l * n) : False := by
  obtain ⟨K0, l0, hB, -, -, s0, -⟩ := h.pos
  have X0 : 0 < -((1 + u) * n) := by have := mul_pos (by linarith : 0 < 1 + u) (neg_pos.2 n0); linarith
  obtain ⟨p, hp⟩ : ∃ p, p * (1 + (1 + K) * l * n) = 1 - (1 + u) * n := ⟨_, div_mul_cancel₀ _ y0.ne'⟩
  obtain ⟨q, hq⟩ : ∃ q, q * u = 1 := ⟨_, div_mul_cancel₀ _ u0.ne'⟩
  have p0 : 0 < p := pos_of_mul_pos_left (by rw [hp]; linarith) y0.le
  have q0 : 0 < q := pos_of_mul_pos_left (by rw [hq]; exact one_pos) u0.le
  have B0 : 0 < B := by rw [hB]; positivity
  obtain ⟨b, c, hb, hc, h⟩ := h
  subst hb hc
  have h' := h.2
  rw [show (1 - -u) * n = (1 + u) * n by ring] at h'
  obtain ⟨y, hy⟩ : ∃ y, y = 1 + (1 + c ^ 2) * l * n := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = (1 + u) * n := ⟨_, rfl⟩
  rw [← hy] at h' y0 hp; rw [← hx] at h' X0 hp
  have e1 : p * y ^ 2 = (1 - x) * y := by rw [← hp]; ring
  have e2 : q * u ^ 2 = u := by linear_combination u * hq
  have xy := mul_pos X0 y0
  have g1 := mul_pos p0 (pow_pos u0 2); have g2 := mul_pos q0 (pow_pos y0 2); have g3 := pow_pos u0 2; have g4 := pow_pos y0 2
  exact h'.ab (neg_ne_zero.2 u0.ne') y0.ne' 0 (1 + p + q) 0 (1 + p + q) le_rfl le_rfl (by positivity) (by linarith) (by rw [neg_sq]; linarith) (by rw [neg_sq]; linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by rw [mul_zero, zero_mul]; positivity) (by rw [mul_zero, zero_mul]; positivity) (by rw [mul_zero, zero_mul]; positivity) (by rw [mul_zero, zero_mul]; positivity)

/-- **Section 3, `x < 0`, `y ≤ 0 < σ`**: test B, D. -/
theorem Sf.neg_two {B K u l n : ℝ} (h : Sf B K (-u) l n) (u0 : 0 < u) (n0 : n < 0) (y0 : 1 + (1 + K) * l * n ≤ 0) (s0 : 0 < 1 + B * n) : False := by
  obtain ⟨K0, l0, hB, -, -, -, -⟩ := h.pos
  have B0 : 0 < B := by rw [hB]; positivity
  have X0 : 0 < -((1 + u) * n) := by have := mul_pos (by linarith : 0 < 1 + u) (neg_pos.2 n0); linarith
  obtain ⟨z, hz⟩ : ∃ z, z = -(1 + (1 + K) * l * n) := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = 1 - (1 + u) * n := ⟨_, rfl⟩
  have X1 : 1 < X := by linarith
  have Xp : 0 < X := by linarith
  have z0 : 0 ≤ z := by linarith
  obtain ⟨N, hN⟩ : ∃ N, N = 1 + B + K * u ^ 2 := ⟨_, rfl⟩
  have i1 : B * X = K * ((1 + B + u) * z + ((1 + K) * l + (1 + u)) * (1 + B * n)) := by rw [hX, hz, hB]; ring
  have i2 : B * X * N - K * ((1 + B + u) * ((1 + B) * z - u * (1 + B * (1 - X)))) = K * ((1 + B * n) * (((1 + K) * l + (1 + u)) * N + u * (1 + B + u) * (1 - K * u))) := by rw [hX, hz, hN, hB]; ring
  have N1 : 1 + B < N := by rw [hN]; have := mul_pos K0 (pow_pos u0 2); linarith
  have N0 : 0 < N := by linarith
  have f1 : 0 < ((1 + K) * l + (1 + u)) * (1 + B * n) := by positivity
  have f2 : K * ((1 + B + u) * z) < B * X := by rw [i1]; have := mul_pos K0 f1; linarith
  have f3 : K * ((1 + B + u) * ((1 + B) * z - u * (1 + B * (1 - X)))) < B * X * N := by
    have : 0 < ((1 + K) * l + (1 + u)) * N + u * (1 + B + u) * (1 - K * u) := by
      have e : ((1 + K) * l + (1 + u)) * N + u * (1 + B + u) * (1 - K * u) = l * N + (1 + B + u) * (1 + B + u) := by rw [hN, hB]; ring
      rw [e]; positivity
    have := mul_pos K0 (mul_pos s0 this); linarith
  obtain ⟨m, hm⟩ : ∃ m, m * X = (1 + B) * z - u * (1 + B * (1 - X)) := ⟨_, div_mul_cancel₀ _ Xp.ne'⟩
  obtain ⟨l₁, hl⟩ : ∃ l₁, l₁ * X = z := ⟨_, div_mul_cancel₀ _ Xp.ne'⟩
  have l10 : 0 ≤ l₁ := nonneg_of_mul_nonneg_left (by rw [hl]; exact z0) Xp
  have c22 : (1 + B + u) * max 0 m * K < B * N := by
    rcases max_choice 0 m with e | e <;> rw [e]
    · rw [mul_zero, zero_mul]; positivity
    · refine lt_of_mul_lt_mul_right (?_ : _ * X < _ * X) Xp.le
      have : (1 + B + u) * m * K * X = K * ((1 + B + u) * (m * X)) := by ring
      rw [this, hm]; linarith
  have M0 : 0 ≤ max 0 m := le_max_left _ _
  have M1 : m ≤ max 0 m := le_max_right _ _
  generalize max 0 m = l₂ at c22 M0 M1
  have t1 := mul_le_mul_of_nonneg_right M1 (mul_pos Xp Xp).le
  have t2 : m * (X * X) = ((1 + B) * z - u * (1 + B * (1 - X))) * X := by rw [← hm]; ring
  have t3 : l₁ * (X * X) = z * X := by rw [← hl]; ring
  have t4 := mul_nonneg z0 Xp.le
  have t5 : -(u * X) * X ≤ ((1 + B) * z - u * (1 + B * (1 - X))) * X := by
    refine mul_le_mul_of_nonneg_right ?_ Xp.le
    have := mul_pos (mul_pos u0 B0) (by linarith : 0 < X - 1); have := mul_pos u0 (by linarith : 0 < X - 1); have := mul_nonneg (by linarith : 0 ≤ 1 + B) z0; linarith
  have c21 : (1 + B + u) * l₁ * (K * (1 + B)) < B * N := by
    refine lt_of_mul_lt_mul_right (?_ : _ * X < _ * X) Xp.le
    have : (1 + B + u) * l₁ * (K * (1 + B)) * X = K * ((1 + B + u) * (l₁ * X)) * (1 + B) := by ring
    rw [this, hl]
    have := mul_lt_mul_of_pos_right f2 (by linarith : 0 < 1 + B); have := mul_lt_mul_of_pos_left N1 (mul_pos B0 Xp); linarith
  have c11 : 1 * l₁ * (K * (1 + B)) < B := by
    refine lt_of_mul_lt_mul_right (?_ : _ * X < _ * X) Xp.le
    have : 1 * l₁ * (K * (1 + B)) * X = K * ((1 + B) * (l₁ * X)) := by ring
    rw [this, hl]; have := mul_nonneg (mul_pos K0 u0).le z0; linarith
  have c12 : 1 * l₂ * (K * (1 + B)) < B * N := by have := mul_nonneg (mul_pos K0 u0).le M0; linarith
  have xe : (1 + u) * n = 1 - X := by rw [hX]; ring
  have ye : 1 + (1 + K) * l * n = -z := by rw [hz]; ring
  obtain ⟨b, c, hb, hc, h⟩ := h
  subst hb hc
  have h' := h.2
  rw [show (1 - -u) * n = (1 + u) * n by ring, xe, ye] at h'
  have t6 := mul_pos (mul_pos (by positivity : 0 < 1 + b ^ 2) Xp) Xp
  exact h'.bd (by linarith) l₁ 1 l₂ (1 + b ^ 2 + u) l10 M0 le_rfl (by linarith) (by linarith) (by linarith) (by have := mul_pos Xp Xp; linarith) (by linarith) (by linarith) (by linarith)
    c11 (by rw [neg_sq, ← hN]; exact c22) (by rw [neg_sq, ← hN]; exact c12) (by rw [neg_sq, ← hN]; exact c21)

/-- **Section 3, `x, σ < 0`**: test C, E, and A, B if it fails. -/
theorem Sf.neg_three {B K u l n : ℝ} (h : Sf B K (-u) l n) (u0 : 0 < u) (n0 : n < 0) (s0 : 1 + B * n < 0) : False := by
  obtain ⟨K0, l0, hB, -, -, -, -⟩ := h.pos
  have B0 : 0 < B := by rw [hB]; positivity
  have J0 : 0 < 1 + K := by linarith
  have L0 : 0 < 1 + u := by linarith
  have l1 : l * n < 0 := mul_neg_of_pos_of_neg l0 n0
  have y0 : 1 + (1 + K) * l * n < 0 := by have e : 1 + (1 + K) * l * n = 1 + B * n + l * n := by rw [hB]; ring
                                          linarith
  obtain ⟨s, hs⟩ : ∃ s, s = 1 + B * n := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (1 + K) * (1 + (1 + K) * l * n) + (1 + u) ^ 2 * n := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = 1 + B * ((1 + u) * n) ^ 2 + K * (1 + (1 + K) * l * n) ^ 2 := ⟨_, rfl⟩
  have T0 : 0 < T := by rw [hT]; positivity
  have sn : s < 0 := by rw [hs]; exact s0
  have e1 : (1 + K) * s - Q = -n * ((1 + K) * l + (1 + u) ^ 2) := by rw [hs, hQ, hB]; ring
  have i1 : 0 < (1 + K) * s - Q := by rw [e1]; have := neg_pos.2 n0; positivity
  have Qn : Q < 0 := by have := mul_neg_of_pos_of_neg J0 sn; linarith
  have i2 : Q - (1 + u) * (n * (1 - K * u)) = (1 + K) * (1 + (1 + K) * l * n) + (1 + K) * u * (1 + u) * n := by rw [hQ]; ring
  have i3 : Q - (1 + u) * (n * (1 - K * u)) < 0 := by
    rw [i2]; have := mul_neg_of_pos_of_neg J0 y0; have := mul_neg_of_pos_of_neg (by positivity : 0 < (1 + K) * u * (1 + u)) n0; linarith
  have g1 := mul_pos (neg_pos.2 sn) i1
  have g2 := mul_pos (neg_pos.2 sn) (neg_pos.2 i3)
  by_cases k2 : -(n * (1 - K * u) * Q * l) < (1 + u) * T
  · refine h.ce_neg u0 n0.ne hs hQ hT (by linarith) (by linarith) ?_ k2 ?_
    · have a1 : 0 < (1 + K) * s ^ 2 := by have := sn.ne; positivity
      have a2 : 0 < B * (1 + K) + K * (1 + u) ^ 2 := by positivity
      have a3 : -(u * (1 + K)) + (B * (1 + K) + K * (1 + u) ^ 2) * n < 0 := by have := mul_neg_of_pos_of_neg a2 n0; have := mul_pos u0 J0; linarith
      have := mul_pos_of_neg_of_neg l1 a3; linarith
    · rcases le_or_gt (n * (1 - K * u)) 0 with c | c
      · have := mul_nonneg (mul_nonneg (neg_pos.2 sn).le (neg_nonneg.2 c)) (mul_pos J0 l0).le; have := mul_pos L0 T0; linarith
      · have := mul_pos (mul_pos c l0) i1; linarith
  · push Not at k2
    obtain ⟨X, hX⟩ : ∃ X, X = -n := ⟨_, rfl⟩
    obtain ⟨z, hz⟩ : ∃ z, z = -(1 + (1 + K) * l * n) := ⟨_, rfl⟩
    have X0 : 0 < X := by linarith
    have z0 : 0 < z := by linarith
    have zX : 1 + z = (1 + K) * l * X := by rw [hz, hX]; ring
    obtain ⟨W, hW⟩ : ∃ W, W = -s := ⟨_, rfl⟩
    have W0 : 0 < W := by linarith
    have JW : (1 + K) * W = K * z - 1 := by rw [hW, hs, hz, hB]; ring
    have st : (1 + u) * W ≥ z * (1 + z) + (1 + u) ^ 2 * l * X ^ 2 := by
      have e : (1 + u) * T + n * (1 - K * u) * Q * l = (1 + K) * (z * (1 + z) + (1 + u) ^ 2 * l * X ^ 2 - (1 + u) * W) := by rw [hT, hQ, hW, hs, hz, hX, hB]; ring
      have : (1 + K) * (z * (1 + z) + (1 + u) ^ 2 * l * X ^ 2 - (1 + u) * W) ≤ 0 := by linarith
      have := nonpos_of_mul_nonpos_right this J0; linarith
    have z2 := pow_pos z0 2
    have j1 : 1 + z < u * (K * z - 1) := by
      have a := mul_le_mul_of_nonneg_left st J0.le
      have b : 0 ≤ (1 + K) * ((1 + u) ^ 2 * l * X ^ 2) := by positivity
      have c : (1 + K) * ((1 + u) * W) = (1 + u) * (K * z - 1) := by rw [← JW]; ring
      have d := mul_pos J0 z2
      linarith
    have j2 : l * ((1 + u) * X) < u * z := by
      refine lt_of_mul_lt_mul_left (?_ : (1 + K) * _ < (1 + K) * _) J0.le
      have : (1 + K) * (l * ((1 + u) * X)) = (1 + u) * (1 + z) := by rw [zX]; ring
      linarith
    have j3 : l * ((1 + u) * X + 1) < z * (1 + B) := by
      have a : (1 + u) * (l * X ^ 2) ≤ W := by
        refine le_of_mul_le_mul_left (?_ : (1 + u) * _ ≤ (1 + u) * _) L0; have := mul_pos z0 (by linarith : 0 < 1 + z); linarith
      have b := mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ (1 + K) ^ 2 * l)
      have c : (1 + K) ^ 2 * l * ((1 + u) * (l * X ^ 2)) = (1 + u) * (1 + z) ^ 2 := by rw [zX]; ring
      have d : (1 + K) ^ 2 * l * W = (1 + K) * l * (K * z - 1) := by rw [← JW]; ring
      refine lt_of_mul_lt_mul_left (?_ : (1 + K) * _ < (1 + K) * _) J0.le
      have e : (1 + K) * (l * ((1 + u) * X + 1)) = (1 + u) * (1 + z) + (1 + K) * l := by rw [zX]; ring
      have f : 0 < (1 + u) * (z * (1 + z)) := by positivity
      have g := mul_pos J0 z0
      rw [e, hB]; linarith
    have j4 : l * ((1 + u) * X + 1) < u * z * (1 + B) := by
      have : l * 1 ≤ l * (u * (K * z)) := mul_le_mul_of_nonneg_left (by linarith) l0.le
      rw [hB]; linarith
    obtain ⟨l₁, hl⟩ : ∃ l₁, l₁ * z = (1 + u) * X := ⟨_, div_mul_cancel₀ _ z0.ne'⟩
    obtain ⟨l₂, hl2⟩ : ∃ l₂, l₂ * z = (1 + u) * X + 1 := ⟨_, div_mul_cancel₀ _ z0.ne'⟩
    obtain ⟨q, hq⟩ : ∃ q, q * u = 1 := ⟨_, div_mul_cancel₀ _ u0.ne'⟩
    have LX := mul_pos L0 X0
    have l10 : 0 < l₁ := pos_of_mul_pos_left (by rw [hl]; exact LX) z0.le
    have l20 : 0 < l₂ := pos_of_mul_pos_left (by rw [hl2]; linarith) z0.le
    have q0 : 0 < q := pos_of_mul_pos_left (by rw [hq]; exact one_pos) u0.le
    have c11 : q * l₁ * l < 1 := by
      refine lt_of_mul_lt_mul_right (?_ : _ * (u * z) < _ * (u * z)) (mul_pos u0 z0).le
      have : q * l₁ * l * (u * z) = (q * u) * (l * (l₁ * z)) := by ring
      rw [this, hq, hl]; linarith
    have c12 : q * l₂ * l < 1 + B := by
      refine lt_of_mul_lt_mul_right (?_ : _ * (u * z) < _ * (u * z)) (mul_pos u0 z0).le
      have : q * l₂ * l * (u * z) = (q * u) * (l * (l₂ * z)) := by ring
      rw [this, hq, hl2]; linarith
    have c22 : 1 * l₂ * l < 1 + B := by
      refine lt_of_mul_lt_mul_right (?_ : _ * z < _ * z) z0.le
      have : 1 * l₂ * l * z = l * (l₂ * z) := by ring
      rw [this, hl2]; linarith
    have c21 : 1 * l₁ * l < 1 + B := by
      refine lt_of_mul_lt_mul_right (?_ : _ * z < _ * z) z0.le
      have : 1 * l₁ * l * z = l * (l₁ * z) := by ring
      rw [this, hl]; linarith
    have r1 := mul_lt_mul_of_pos_left c11 K0; have r2 := mul_lt_mul_of_pos_left c12 K0; have r3 := mul_lt_mul_of_pos_left c22 K0; have r4 := mul_lt_mul_of_pos_left c21 K0
    have xe : (1 + u) * n = -((1 + u) * X) := by rw [hX]; ring
    have ye : 1 + (1 + K) * l * n = -z := by rw [hz]; ring
    obtain ⟨b, c, hb, hc, h⟩ := h
    have h' := h.2
    subst hb hc
    rw [show (1 - -u) * n = (1 + u) * n by ring, xe, ye] at h'
    have s1 : l₁ * z ^ 2 = (1 + u) * X * z := by rw [← hl]; ring
    have s2 : l₂ * z ^ 2 = ((1 + u) * X + 1) * z := by rw [← hl2]; ring
    have s3 : q * u ^ 2 = u := by linear_combination u * hq
    have s4 := mul_pos LX z0; have s5 := mul_pos l10 (pow_pos u0 2); have s6 := mul_pos q0 z2
    exact h'.ab (neg_ne_zero.2 u0.ne') (neg_ne_zero.2 z0.ne') l₁ q l₂ 1 l10.le l20.le q0.le le_rfl (by rw [neg_sq]; linarith) (by rw [neg_sq]; linarith) (by rw [neg_sq]; linarith) (by rw [neg_sq]; linarith) (by rw [neg_sq]; linarith) (by rw [neg_sq]; linarith)
      (by rw [hB]; linarith) (by rw [hB] at r3 ⊢; linarith) (by rw [hB] at r2 ⊢; linarith) (by rw [hB] at r4 ⊢; linarith)

/-- **Section 3, `0 < x < 1`**: test B, D. -/
theorem Sf.neg_four {B K u l n : ℝ} (h : Sf B K (-u) l n) (u0 : 0 < u) (n0 : 0 < n) (x1 : (1 + u) * n < 1) : False := by
  obtain ⟨K0, l0, hB, -, -, -, -⟩ := h.pos
  have B0 : 0 < B := by rw [hB]; positivity
  have y0 : 0 < 1 + (1 + K) * l * n := by positivity
  have x0 : 0 < (1 + u) * n := by positivity
  obtain ⟨b, c, hb, hc, h⟩ := h
  have h' := h.2
  subst hb hc
  rw [show (1 - -u) * n = (1 + u) * n by ring] at h'
  generalize 1 + (1 + c ^ 2) * l * n = y at h' y0
  generalize (1 + u) * n = x at h' x1 x0
  have X0 : 0 < 1 - x := by linarith
  have m0 : 0 < (1 + b ^ 2) * y + u * (1 + b ^ 2 * x) := by positivity
  obtain ⟨p, hp⟩ : ∃ p, p * (1 - x) = y := ⟨_, div_mul_cancel₀ _ X0.ne'⟩
  obtain ⟨m, hm⟩ : ∃ m, m * (1 - x) = (1 + b ^ 2) * y + u * (1 + b ^ 2 * x) := ⟨_, div_mul_cancel₀ _ X0.ne'⟩
  have p0 : 0 < p := pos_of_mul_pos_left (by rw [hp]; exact y0) X0.le
  have m0' : 0 < m := pos_of_mul_pos_left (by rw [hm]; exact m0) X0.le
  have s1 : p * (x - 1) ^ 2 = y * (1 - x) := by rw [← hp]; ring
  have s2 : m * (x - 1) ^ 2 = ((1 + b ^ 2) * y + u * (1 + b ^ 2 * x)) * (1 - x) := by rw [← hm]; ring
  have s3 := mul_pos y0 X0; have s4 := mul_pos m0 X0
  have s5 : 0 < (x - 1) ^ 2 := by rw [show (x - 1) ^ 2 = (1 - x) ^ 2 by ring]; positivity
  have s6 : 0 < (1 + b ^ 2 + u) * (x - 1) ^ 2 := by positivity
  exact h'.bd x1.ne 0 (1 + p) 0 (1 + b ^ 2 + u + m) le_rfl le_rfl (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by rw [mul_zero, zero_mul]; positivity) (by rw [mul_zero, zero_mul]; positivity) (by rw [mul_zero, zero_mul]; positivity) (by rw [mul_zero, zero_mul]; positivity)

/-- **Section 3, `1 ≤ x`, `C·D < 0`**: test A, B leaves `H y ≤ l x`. -/
theorem Sf.neg_six {B K u l n : ℝ} (h : Sf B K (-u) l n) (u0 : 0 < u) (x1 : 1 ≤ (1 + u) * n) (h0 : 1 - K * u < 0) : (1 + B) * (1 + (1 + K) * l * n) ≤ l * ((1 + u) * n) := by
  by_contra hr; push Not at hr
  obtain ⟨K0, l0, hB, BK, -, -, -⟩ := h.pos
  have B0 : 0 < B := by rw [hB]; positivity
  have L0 : 0 < 1 + u := by linarith
  have n0 : 0 < n := pos_of_mul_pos_right (by linarith) L0.le
  have y0 : 0 < 1 + (1 + K) * l * n := by positivity
  have j2 : l * ((1 + u) * n) < u * (1 + (1 + K) * l * n) := by have := mul_pos (mul_pos l0 n0) (by linarith : 0 < K * u - 1); linarith
  obtain ⟨b, c, hb, hc, h⟩ := h
  have h' := h.2
  subst hb hc
  rw [show (1 - -u) * n = (1 + u) * n by ring] at h'
  generalize 1 + (1 + c ^ 2) * l * n = y at h' y0 hr j2
  generalize (1 + u) * n = x at h' x1 hr j2
  obtain ⟨l₁, hl⟩ : ∃ l₁, l₁ * y = x := ⟨_, div_mul_cancel₀ _ y0.ne'⟩
  obtain ⟨l₂, hl2⟩ : ∃ l₂, l₂ * y = x - 1 := ⟨_, div_mul_cancel₀ _ y0.ne'⟩
  obtain ⟨q, hq⟩ : ∃ q, q * u = 1 := ⟨_, div_mul_cancel₀ _ u0.ne'⟩
  have l10 : 0 < l₁ := pos_of_mul_pos_left (by rw [hl]; linarith) y0.le
  have l20 : 0 ≤ l₂ := nonneg_of_mul_nonneg_left (by rw [hl2]; linarith) y0
  have q0 : 0 < q := pos_of_mul_pos_left (by rw [hq]; exact one_pos) u0.le
  have l21 : l₂ ≤ l₁ := by refine le_of_mul_le_mul_right ?_ y0; linarith
  have c11 : q * l₁ * l < 1 := by
    refine lt_of_mul_lt_mul_right (?_ : _ * (u * y) < _ * (u * y)) (mul_pos u0 y0).le
    have : q * l₁ * l * (u * y) = (q * u) * (l * (l₁ * y)) := by ring
    rw [this, hq, hl]; linarith
  have c21 : 1 * l₁ * l < 1 + b ^ 2 := by
    refine lt_of_mul_lt_mul_right (?_ : _ * y < _ * y) y0.le
    have : 1 * l₁ * l * y = l * (l₁ * y) := by ring
    rw [this, hl]; linarith
  have c12 : q * l₂ * l < 1 + b ^ 2 := by have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left l21 q0.le) l0.le; linarith
  have c22 : 1 * l₂ * l < 1 + b ^ 2 := by have := mul_le_mul_of_nonneg_right l21 l0.le; linarith
  have r1 := mul_lt_mul_of_pos_left c11 K0; have r2 := mul_lt_mul_of_pos_left c12 K0; have r3 := mul_lt_mul_of_pos_left c22 K0; have r4 := mul_lt_mul_of_pos_left c21 K0
  have s1 : l₁ * y ^ 2 = x * y := by rw [← hl]; ring
  have s2 : l₂ * y ^ 2 = (x - 1) * y := by rw [← hl2]; ring
  have s3 : q * u ^ 2 = u := by linear_combination u * hq
  have s4 := mul_pos (by linarith : 0 < x) y0; have s5 := mul_pos l10 (pow_pos u0 2); have s6 := mul_pos q0 (pow_pos y0 2); have s7 := mul_nonneg (by linarith : 0 ≤ x - 1) y0.le; have s8 := pow_pos y0 2
  exact h'.ab (neg_ne_zero.2 u0.ne') y0.ne' l₁ q l₂ 1 l10.le l20 q0.le le_rfl (by rw [neg_sq]; linarith) (by rw [neg_sq]; linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by rw [hB]; linarith) (by rw [hB] at r3 ⊢; linarith) (by rw [hB] at r2 ⊢; linarith) (by rw [hB] at r4 ⊢; linarith)

end ThirdWitness
