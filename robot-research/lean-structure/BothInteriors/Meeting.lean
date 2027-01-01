import BothInteriors.Obtuse

/-! # Type 10: one of the two meeting blockers is obtuse (064zr), two-star tests -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PairTypes ReturnTypes

namespace BothInteriors

variable {b u a t m z : ℝ}

/-- The comparison of the entry of `A` at `C` with the one of `E` at `D` (064zr, section 2); `z = 0` gives the one of `B`. -/
theorem compare {R u t n Q Z V : ℝ} (z : ℝ) (hQ : u * Q = 1 + R * (n * t)) (hZ : Z = 1 + u ^ 2 + R * t ^ 2) (hV : V = 1 + R * n ^ 2) :
    V * (Z * n * (n + Q + z)) + (Q + u) * (n - t) * (Q * (n + z) - V) = (V + Q ^ 2) * (n ^ 2 * (1 + u * (R * t + u)) + (u - n) * t + z * (n * (1 + u ^ 2) - t)) := by
  rw [hZ, hV]; linear_combination (-(n ^ 2 * (R * t + u) + t) * Q + n * (1 + R * n ^ 2) * (u - t) + z * (-(n * u * Q) - t * (1 + R * n ^ 2))) * hQ

theorem compare_ratio {V Z n s p S W x : ℝ} (e : V * (Z * n * p) + s * (x - V) = S * W) (w : 0 < S * W / (Z * n * p)) (Z0 : Z * n ≠ 0) (p0 : p ≠ 0) : 0 < V + s / (Z * n) * ((x - V) / p) := by
  have z0 := left_ne_zero_of_mul Z0; have n0 := right_ne_zero_of_mul Z0
  have : V + s / (Z * n) * ((x - V) / p) = S * W / (Z * n * p) := by rw [← e]; field_simp
  rw [this]; exact w

theorem cauchy {R n T u Z V : ℝ} (R0 : 0 < R) (hZ : Z = 1 + u ^ 2 + R * T ^ 2) (hV : V = 1 + R * n ^ 2) : R * (n + T) ^ 2 ≤ V * Z := by
  have : 0 ≤ (1 - R * (n * T)) ^ 2 + (1 + R * n ^ 2) * u ^ 2 := by positivity
  rw [hZ, hV]; linarith

/-- **Above the middle threshold, `z > 0`**: the stars C, D (064zr, section 3). -/
theorem Ten.cd_middle {n T : ℝ} (h : Ten b u a (-T) (-n) z) (u0 : 0 < u) (T0 : 0 < T) (w0 : 0 < u - b ^ 2 * T) (n0 : 0 < n) (z0 : 0 < z) (Tg : 4 * (T * (u + T)) ≤ 1) (P0 : 0 < n * (u ^ 2 + b ^ 2 * T ^ 2) - T) (W0 : 0 < n ^ 2 * (1 + u * (u - b ^ 2 * T)) + (n - u) * T) : False := by
  have hb := h.1
  have ht := h.2.2.2.1
  have hm := h.2.2.2.2.1
  have b2 : 0 < b ^ 2 := by positivity
  have g0 : 0 < u + T := by linarith
  have ht' : T * (1 + a ^ 2) = a - u := by linear_combination (-1 : ℝ) * ht
  have A0 : 0 < 1 + a ^ 2 := by positivity
  have au : u < a := by have := mul_pos T0 A0; linarith
  have a0 : 0 < a := u0.trans au
  have ng : b ^ 2 * (n * (u + T)) < 1 + u * (u - b ^ 2 * T) := by have := mul_pos b2 (mul_pos z0 P0); linarith
  have uT : 4 * (T * u) < 1 := by have := mul_pos T0 T0; linarith
  have nT : b ^ 2 * (n * T) < 1 := by
    refine lt_of_mul_lt_mul_right (?_ : _ * (u + T) < _ * (u + T)) g0.le
    have i1 := mul_lt_mul_of_pos_right ng T0
    have i2 := mul_lt_mul_of_pos_right (by linarith : T * u < 1) u0
    have : 0 < b ^ 2 * (u * T ^ 2) := by positivity
    linarith
  have s0 : 0 < n - -T := by linarith
  obtain ⟨Q, hQ'⟩ : ∃ Q, Q = (1 - b ^ 2 * (n * T)) / u := ⟨_, rfl⟩
  have hQ : u * Q = 1 + b ^ 2 * (n * -T) := by rw [hQ']; field_simp; ring
  have Q0 : 0 < Q := by rw [hQ']; exact div_pos (by linarith) u0
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = 1 + u ^ 2 + b ^ 2 * (-T) ^ 2 := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = 1 + b ^ 2 * n ^ 2 := ⟨_, rfl⟩
  have Z0 : 0 < Z := by rw [hZ]; positivity
  have V0 : 0 < V := by rw [hV]; positivity
  have S0 : 0 < V + Q ^ 2 := by positivity
  have nQ : 0 < n + Q := by linarith
  have pE : 0 < n + Q + z := by linarith
  have D1 : 0 < n * (1 + a ^ 2) + Q + a := by positivity
  have D2 : n + Q ≤ n * (1 + a ^ 2) + Q + a := by have : 0 < n * a ^ 2 := by positivity
                                                  linarith
  have Zn : 0 < Z * n := mul_pos Z0 n0
  have SEB : (V + Q ^ 2) / (n + Q + z) ≤ (V + Q ^ 2) / (n + Q) := div_le_div_of_nonneg_left S0.le nQ (by linarith)
  have SE0 : 0 < (V + Q ^ 2) / (n + Q + z) := div_pos S0 pE
  have SF : (V + Q ^ 2) / (n * (1 + a ^ 2) + Q + a) ≤ (V + Q ^ 2) / (n + Q) := div_le_div_of_nonneg_left S0.le nQ D2
  have SD : 0 < (V + Q ^ 2) / (n * (1 + a ^ 2) + Q + a) := div_pos S0 D1
  have B0 : 0 < Q + u - b ^ 2 * (n - -T) := by
    refine pos_of_mul_pos_right (?_ : 0 < u * _) u0.le; linarith
  have q : b ^ 2 * (a * n) ≤ 1 + a ^ 2 := by
    refine le_of_mul_le_mul_right (?_ : _ * (1 + u * a) ≤ _ * (1 + u * a)) (by positivity)
    have i1 := mul_lt_mul_of_pos_right ng A0
    have e : b ^ 2 * (n * (u + T)) * (1 + a ^ 2) = b ^ 2 * (a * n) * (1 + u * a) := by linear_combination b ^ 2 * n * ht'
    have i2 := mul_lt_mul_of_pos_left au u0
    have i3 := mul_lt_mul_of_pos_right i2 A0
    have : 0 < u * (b ^ 2 * T) * (1 + a ^ 2) := by positivity
    rw [e] at i1; linarith
  have F0 : (V + Q ^ 2) / (n * (1 + a ^ 2) + Q + a) ≤ Q := by
    rw [div_le_iff₀ D1]
    refine le_of_mul_le_mul_left (?_ : u * _ ≤ u * _) u0
    have i1 := mul_nonneg s0.le (sub_nonneg.2 q)
    have e : u * (Q * (n * (1 + a ^ 2) + Q + a)) - u * (V + Q ^ 2) = (n - -T) * (1 + a ^ 2 - b ^ 2 * (a * n)) := by
      rw [hV]; linear_combination (n * (1 + a ^ 2) + a) * hQ + (b ^ 2 * n ^ 2 + 1) * ht
    linarith
  obtain ⟨A, hA⟩ : ∃ A, A = (Q + u) * (n - -T) / (Z * n) := ⟨_, rfl⟩
  have A1 : 0 < A := by rw [hA]; exact div_pos (mul_pos (by linarith) s0) Zn
  have cA : Z * (Q * n) ≤ (Q + u) * (n - -T) := by
    have e : (Q + u) * (n - -T) - Z * (Q * n) = T * Q + T * u - b ^ 2 * T ^ 2 * (n * Q) + b ^ 2 * (n * T) * (u * n) := by rw [hZ]; linear_combination (-(u * n)) * hQ
    have i1 : b ^ 2 * (n * T) * (T * Q) < 1 * (T * Q) := mul_lt_mul_of_pos_right nT (by positivity)
    have i2 : 0 < b ^ 2 * (n * T) * (u * n) + T * u := by positivity
    linarith
  have QA : Q ≤ A := by rw [hA, le_div_iff₀ Zn]; linarith
  have RB0 : 0 ≤ (Q + u - b ^ 2 * (n - -T)) * (n - -T) / (Z * (n + Q)) := by positivity
  have RB : (Q + u - b ^ 2 * (n - -T)) * (n - -T) / (Z * (n + Q)) ≤ A := by
    rw [hA]; exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right (by have := mul_pos b2 s0; linarith) s0.le) (by positivity) (mul_le_mul_of_nonneg_left (by linarith) Z0.le)
  have keyA : ((V + Q ^ 2) / (n + Q) - Q) * A < V := by
    have i := compare_ratio (compare 0 hQ hZ hV) (div_pos (mul_pos S0 (by linarith)) (mul_pos Zn (by linarith : 0 < n + Q + 0))) Zn.ne' (by linarith : 0 < n + Q + 0).ne'
    have e : (Q * (n + 0) - V) / (n + Q + 0) = -((V + Q ^ 2) / (n + Q) - Q) := by rw [add_zero, add_zero]; field_simp; ring
    rw [e, ← hA] at i; linarith
  have key : max 0 ((V + Q ^ 2) / (n + Q) - Q) * A < V := max_lt' (by rw [zero_mul]; exact V0) keyA
  have m1 := le_max_left 0 ((V + Q ^ 2) / (n + Q) - Q)
  have m2 := le_max_right 0 ((V + Q ^ 2) / (n + Q) - Q)
  refine h.cd u0.ne' hQ hZ hV nQ.ne' pE.ne' D1.ne' rfl A 0 Q (max 0 ((V + Q ^ 2) / (n + Q) - Q)) A1.le Q0.le le_rfl (by rw [← hA]; linarith) (by rw [← hA]) (by linarith) le_rfl (by linarith) RB (by linarith) (by have := div_pos S0 nQ; linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) ?_ ?_ (by rw [zero_mul]; exact V0) key
  · rw [zero_mul, zero_mul]; positivity
  · exact (mul_le_mul_of_nonneg_left QA m1).trans_lt key

/-- **`z < 0`, `n > X/g`**: the stars C, D (064zr, section 4). -/
theorem Ten.cd_high {n T d : ℝ} (h : Ten b u a (-T) (-n) (-d)) (u0 : 0 < u) (a0 : 0 < a) (T0 : 0 < T) (w0 : 0 < u - b ^ 2 * T) (n0 : 0 < n) (d0 : 0 < d) (nT : b ^ 2 * (n * T) < 1) (ng : 1 + u * (u - b ^ 2 * T) < b ^ 2 * (n * (u + T))) (dn : d < n) (un : u ≤ n)
    (W0 : 0 < n ^ 2 * (1 + u * (u - b ^ 2 * T)) + (n - u) * T - d * (n * (1 + u ^ 2) + T)) : False := by
  have hb := h.1
  have ht := h.2.2.2.1
  have b2 : 0 < b ^ 2 := by positivity
  have s0 : 0 < n - -T := by linarith
  obtain ⟨Q, hQ'⟩ : ∃ Q, Q = (1 - b ^ 2 * (n * T)) / u := ⟨_, rfl⟩
  have hQ : u * Q = 1 + b ^ 2 * (n * -T) := by rw [hQ']; field_simp; ring
  have Q0 : 0 < Q := by rw [hQ']; exact div_pos (by linarith) u0
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = 1 + u ^ 2 + b ^ 2 * (-T) ^ 2 := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = 1 + b ^ 2 * n ^ 2 := ⟨_, rfl⟩
  have Z0 : 0 < Z := by rw [hZ]; positivity
  have Z1 : 1 ≤ Z := by rw [hZ]; have : 0 < u ^ 2 + b ^ 2 * (-T) ^ 2 := by positivity
                        linarith
  have V0 : 0 < V := by rw [hV]; positivity
  have S0 : 0 < V + Q ^ 2 := by positivity
  have nQ : 0 < n + Q := by linarith
  have pE : 0 < n + Q + -d := by linarith
  have A0 : 0 < 1 + a ^ 2 := by positivity
  have ht' : T * (1 + a ^ 2) = a - u := by linear_combination (-1 : ℝ) * ht
  have D1 : 0 < n * (1 + a ^ 2) + Q + a := by positivity
  have D2 : n + Q ≤ n * (1 + a ^ 2) + Q + a := by have : 0 < n * a ^ 2 := by positivity
                                                  linarith
  have Zn : 0 < Z * n := mul_pos Z0 n0
  have SEB : (V + Q ^ 2) / (n + Q) ≤ (V + Q ^ 2) / (n + Q + -d) := div_le_div_of_nonneg_left S0.le pE (by linarith)
  have SF : (V + Q ^ 2) / (n * (1 + a ^ 2) + Q + a) ≤ (V + Q ^ 2) / (n + Q) := div_le_div_of_nonneg_left S0.le nQ D2
  have SD : 0 < (V + Q ^ 2) / (n * (1 + a ^ 2) + Q + a) := div_pos S0 D1
  have SB0 : 0 < (V + Q ^ 2) / (n + Q) := div_pos S0 nQ
  have B0 : Q + u - b ^ 2 * (n - -T) < 0 := by
    refine neg_of_mul_neg_right (?_ : u * _ < 0) u0.le; linarith
  obtain ⟨A, hA⟩ : ∃ A, A = (Q + u) * (n - -T) / (Z * n) := ⟨_, rfl⟩
  have A1 : 0 < A := by rw [hA]; exact div_pos (mul_pos (by linarith) s0) Zn
  have cA : Z * (Q * n) ≤ (Q + u) * (n - -T) := by
    have e : (Q + u) * (n - -T) - Z * (Q * n) = T * Q + T * u - b ^ 2 * T ^ 2 * (n * Q) + b ^ 2 * (n * T) * (u * n) := by rw [hZ]; linear_combination (-(u * n)) * hQ
    have i1 : b ^ 2 * (n * T) * (T * Q) < 1 * (T * Q) := mul_lt_mul_of_pos_right nT (by positivity)
    have i2 : 0 < b ^ 2 * (n * T) * (u * n) + T * u := by positivity
    linarith
  have QA : Q ≤ A := by rw [hA, le_div_iff₀ Zn]; linarith
  obtain ⟨B, hB⟩ : ∃ B, B = (Q + u - b ^ 2 * (n - -T)) * (n - -T) / (Z * (n + Q)) := ⟨_, rfl⟩
  have B1 : B < 0 := by rw [hB]; exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos B0 s0) (mul_pos Z0 nQ)
  obtain ⟨F, hF⟩ : ∃ F, F = Q - (V + Q ^ 2) / (n * (1 + a ^ 2) + Q + a) := ⟨_, rfl⟩
  obtain ⟨e₂, he⟩ : ∃ e₂, e₂ = (V + Q ^ 2) / (n + Q + -d) - Q := ⟨_, rfl⟩
  have keyA : e₂ * A < V := by
    have i := compare_ratio (compare (-d) hQ hZ hV) (div_pos (mul_pos S0 (by linarith)) (mul_pos Zn pE)) Zn.ne' pE.ne'
    have e : (Q * (n + -d) - V) / (n + Q + -d) = -e₂ := by rw [he]; field_simp; ring
    rw [e, ← hA] at i; linarith
  have key : max 0 e₂ * A < V := max_lt' (by rw [zero_mul]; exact V0) keyA
  have m1 := le_max_left 0 e₂
  have m2 := le_max_right 0 e₂
  have ss := mul_pos s0 s0
  have cB : -B * A * Z < b ^ 2 * (n - -T) ^ 2 := by
    have e : -B * A * Z = -((Q + u - b ^ 2 * (n - -T)) * (Q + u)) * ((n - -T) * (n - -T)) / (Z * n * (n + Q)) := by rw [hA, hB]; field_simp
    rw [e, div_lt_iff₀ (mul_pos Zn nQ)]
    have i1 := mul_le_mul_of_nonneg_right Z1 (by positivity : 0 ≤ b ^ 2 * n * (n + Q))
    have i2 := mul_le_mul_of_nonneg_left un (by positivity : 0 ≤ b ^ 2 * n)
    have i3 := mul_pos w0 (by linarith : 0 < Q + u)
    have i4 : 0 < Q * (Q + u) := by positivity
    have := mul_lt_mul_of_pos_right (by linarith : -((Q + u - b ^ 2 * (n - -T)) * (Q + u)) < b ^ 2 * (Z * n * (n + Q))) ss
    linarith
  have cF : -F * A * Z < b ^ 2 * (n - -T) ^ 2 := by
    have uF : u * (F * (n * (1 + a ^ 2) + Q + a)) = (n - -T) * (1 + a ^ 2 - b ^ 2 * (a * n)) := by
      rw [hF, sub_mul, div_mul_cancel₀ _ D1.ne', hV]; linear_combination (n * (1 + a ^ 2) + a) * hQ + (b ^ 2 * n ^ 2 + 1) * ht
    have AZ : A * Z * n = (Q + u) * (n - -T) := by rw [hA]; field_simp
    have K0 : 0 < n * u * (n * (1 + a ^ 2) + Q + a) := by positivity
    refine lt_of_mul_lt_mul_right (?_ : _ * (n * u * (n * (1 + a ^ 2) + Q + a)) < _ * (n * u * (n * (1 + a ^ 2) + Q + a))) K0.le
    have e : -F * A * Z * (n * u * (n * (1 + a ^ 2) + Q + a)) = -((Q + u) * (1 + a ^ 2 - b ^ 2 * (a * n))) * ((n - -T) * (n - -T)) := by
      linear_combination (-(F * u * (n * (1 + a ^ 2) + Q + a))) * AZ - (Q + u) * (n - -T) * uF
    have i1 : b ^ 2 * (n * Q) * (a - u) < Q * (1 + a ^ 2) := by
      rw [← ht']; have := mul_lt_mul_of_pos_right nT (mul_pos Q0 A0); linarith
    have i2 : 0 < u * (1 + a ^ 2) + b ^ 2 * (n * u) * (n * (1 + a ^ 2)) := by positivity
    have := mul_lt_mul_of_pos_right (by linarith : -((Q + u) * (1 + a ^ 2 - b ^ 2 * (a * n))) < b ^ 2 * (n * u * (n * (1 + a ^ 2) + Q + a))) ss
    rw [e]; linarith
  have n₁ : max (-B) (-F) * A * Z < b ^ 2 * (n - -T) ^ 2 := by
    rcases max_choice (-B) (-F) with e | e <;> rw [e]; exacts [cB, cF]
  have q1 := le_max_left (-B) (-F)
  have q2 := le_max_right (-B) (-F)
  have q0 : 0 < max (-B) (-F) := (neg_pos.2 B1).trans_le q1
  refine h.cd u0.ne' hQ hZ hV nQ.ne' pE.ne' D1.ne' hF A (max (-B) (-F)) Q (max 0 e₂) A1.le Q0.le q0.le (by rw [← hA]; linarith) (by rw [← hA]) (by linarith) le_rfl (by rw [← hB]; linarith) (by rw [← hB]; linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) n₁ ?_ ?_ key
  · exact (mul_le_mul_of_nonneg_left QA m1).trans_lt key
  · refine (mul_le_mul_of_nonneg_left QA q0.le).trans_lt (lt_of_mul_lt_mul_right (n₁.trans_le ?_) Z0.le)
    have := cauchy (n := n) (T := T) b2 (hZ.trans (by ring)) hV; rw [sub_neg_eq_add]; exact this

/-- **Below `T/Y`**, in the exchanged coordinates: the stars C, D (064zr, section 5, end). -/
theorem Ten.cd_low {n : ℝ} (h : Ten b u a t (-n) z) (u0 : 0 < u) (ut : u < t) (n0 : n < 0) (z0 : 0 < z) (zW : z * (u ^ 2 + b ^ 2 * t ^ 2) < t - u) : False := by
  have hb := h.1
  have ht := h.2.2.2.1
  have hm := h.2.2.2.2.1
  have b2 : 0 < b ^ 2 := by positivity
  have t0 : 0 < t := u0.trans ut
  have g0 : 0 < t - u := sub_pos.2 ut
  have s0 : 0 < t - n := by linarith
  have W0 : 0 < u ^ 2 + b ^ 2 * t ^ 2 := by positivity
  have A0 : 0 < 1 + a ^ 2 := by positivity
  have a0 : a < 0 := by by_contra c; have := mul_nonneg t0.le (sq_nonneg a); linarith
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = -n := ⟨_, rfl⟩
  have δ0 : 0 < δ := by rw [hδ]; linarith
  have nδ : n = -δ := by rw [hδ]; ring
  have D1 : 1 + u * (b ^ 2 * t + u) < b ^ 2 * (δ * (t - u)) := by
    have i1 : 0 < (δ * (u ^ 2 + b ^ 2 * t ^ 2) - t) * (b ^ 2 * (t - u - z * (u ^ 2 + b ^ 2 * t ^ 2))) := by
      have e : (δ * (u ^ 2 + b ^ 2 * t ^ 2) - t) * (b ^ 2 * (t - u - z * (u ^ 2 + b ^ 2 * t ^ 2))) = u * (b ^ 2 * t + u) * (1 + (u ^ 2 + b ^ 2 * t ^ 2)) := by rw [hδ]; linear_combination (-(u ^ 2 + b ^ 2 * t ^ 2)) * hm
      rw [e]; positivity
    have i2 := pos_of_mul_pos_left i1 (mul_pos b2 (sub_pos.2 zW)).le
    have := mul_pos b2 (mul_pos z0 i2)
    rw [← hδ] at hm; linarith
  have ut0 := mul_pos u0 t0
  have dt : 1 + u ^ 2 < b ^ 2 * (δ * t) := by have : 0 < u * (b ^ 2 * t) + b ^ 2 * (δ * u) := by positivity
                                              linarith
  obtain ⟨Q, hQ'⟩ : ∃ Q, Q = (1 + b ^ 2 * (n * t)) / u := ⟨_, rfl⟩
  have hQ : u * Q = 1 + b ^ 2 * (n * t) := by rw [hQ']; field_simp
  have Qu : Q + u < 0 := by
    refine neg_of_mul_neg_right (?_ : u * _ < 0) u0.le; rw [nδ] at hQ; linarith
  have Q0 : Q < 0 := by linarith
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = 1 + u ^ 2 + b ^ 2 * t ^ 2 := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = 1 + b ^ 2 * n ^ 2 := ⟨_, rfl⟩
  have Z0 : 0 < Z := by rw [hZ]; positivity
  have V0 : 0 < V := by rw [hV]; positivity
  have S0 : 0 < V + Q ^ 2 := by positivity
  have nQ : n + Q < 0 := by linarith
  have nQn := nQ.ne
  have zδ : z < δ := by
    have i1 : z * (b ^ 2 * t) < 1 := by
      refine lt_of_mul_lt_mul_right (?_ : _ * t < _ * t) t0.le
      have : 0 < z * u ^ 2 := by positivity
      linarith
    refine lt_of_mul_lt_mul_right (?_ : _ * (b ^ 2 * t) < _ * (b ^ 2 * t)) (by positivity)
    have := sq_nonneg u; linarith
  have pE : n + Q + z < 0 := by linarith
  have na := mul_pos_of_neg_of_neg n0 a0
  have D2 : n * (1 + a ^ 2) + Q + a < 0 := by have := mul_neg_of_neg_of_pos n0 A0; linarith
  have B0 : Q + u - b ^ 2 * (n - t) < 0 := by
    refine neg_of_mul_neg_right (?_ : u * _ < 0) u0.le; rw [nδ] at hQ ⊢; linarith
  have Zn : Z * n < 0 := mul_neg_of_pos_of_neg Z0 n0
  obtain ⟨A, hA⟩ : ∃ A, A = (Q + u) * (n - t) / (Z * n) := ⟨_, rfl⟩
  have nt : n - t < 0 := by linarith
  have A1 : A < 0 := by rw [hA]; exact div_neg_of_pos_of_neg (mul_pos_of_neg_of_neg Qu nt) Zn
  have RB0 : (Q + u - b ^ 2 * (n - t)) * (n - t) / (Z * (n + Q)) ≤ 0 := div_nonpos_of_nonneg_of_nonpos (mul_pos_of_neg_of_neg B0 nt).le (mul_neg_of_pos_of_neg Z0 nQ).le
  have RB : A ≤ (Q + u - b ^ 2 * (n - t)) * (n - t) / (Z * (n + Q)) := by
    have e1 : A = -(-(Q + u) * (t - n) / (Z * -n)) := by rw [hA, mul_neg, div_neg, neg_neg]; congr 1; ring
    have e2 : (Q + u - b ^ 2 * (n - t)) * (n - t) / (Z * (n + Q)) = -(-(Q + u - b ^ 2 * (n - t)) * (t - n) / (Z * -(n + Q))) := by rw [mul_neg, div_neg, neg_neg]; congr 1; ring
    rw [e1, e2]; refine neg_le_neg (div_le_div₀ (mul_nonneg (by linarith) s0.le) (mul_le_mul_of_nonneg_right (by have := mul_pos b2 s0; linarith) s0.le) (mul_pos Z0 (by linarith)) (mul_le_mul_of_nonneg_left (by linarith) Z0.le))
  have SE : (V + Q ^ 2) / (n + Q + z) < 0 := div_neg_of_pos_of_neg S0 pE
  have SB : (V + Q ^ 2) / (n + Q) < 0 := div_neg_of_pos_of_neg S0 nQ
  have SF : (V + Q ^ 2) / (n * (1 + a ^ 2) + Q + a) < 0 := div_neg_of_pos_of_neg S0 D2
  have E1 : Q - (V + Q ^ 2) / (n + Q + z) ≤ 0 := by
    rw [sub_nonpos, le_div_iff_of_neg pE]
    have J0 : 0 < (b ^ 2 * t + u) * u := by positivity
    refine le_of_mul_le_mul_left (?_ : (b ^ 2 * t + u) * u * _ ≤ (b ^ 2 * t + u) * u * _) J0
    have e := first_comparison b2 hm (by linarith : Q * u = 1 + b ^ 2 * (n * t)) hV
    have i1 := mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg u0 pE) (by rw [nδ]; have := mul_pos u0 (by positivity : 0 < b ^ 2 * t + u); linarith : 1 - b ^ 2 * (n * (u - t)) < 0)
    linarith
  have F1 : Q - (V + Q ^ 2) / (n * (1 + a ^ 2) + Q + a) ≤ 0 := by
    rw [sub_nonpos, le_div_iff_of_neg D2]
    refine le_of_mul_le_mul_left (?_ : u * _ ≤ u * _) u0
    have q : 1 + a ^ 2 ≤ b ^ 2 * (a * n) := by
      have ua : 0 < 1 + u * a := by
        have e : (t - u) * (1 + a ^ 2) = -a * (1 + u * a) := by linear_combination ht
        refine pos_of_mul_pos_right (?_ : 0 < -a * _) (neg_pos.2 a0).le; rw [← e]; exact mul_pos g0 A0
      refine le_of_mul_le_mul_right (?_ : _ * (1 + u * a) ≤ _ * (1 + u * a)) ua
      have i1 := mul_lt_mul_of_pos_right D1 A0
      have e : b ^ 2 * (δ * (t - u)) * (1 + a ^ 2) = b ^ 2 * (a * n) * (1 + u * a) := by rw [hδ]; linear_combination (-(b ^ 2 * n)) * ht
      rw [e] at i1
      have i2 : 0 < (u * (b ^ 2 * t + u) + u * -a) * (1 + a ^ 2) := mul_pos (add_pos (by positivity) (mul_pos u0 (neg_pos.2 a0))) A0
      linarith
    have e : u * (Q * (n * (1 + a ^ 2) + Q + a)) - u * (V + Q ^ 2) = (n - t) * (1 + a ^ 2 - b ^ 2 * (a * n)) := by
      rw [hV]; linear_combination (n * (1 + a ^ 2) + a) * hQ + (b ^ 2 * n ^ 2 + 1) * ht
    have := mul_nonneg_of_nonpos_of_nonpos nt.le (sub_nonpos.2 q); linarith
  obtain ⟨l₂, hl⟩ : ∃ l₂, l₂ = max 0 (Q - (V + Q ^ 2) / (n + Q)) := ⟨_, rfl⟩
  have l0 : 0 ≤ l₂ := by rw [hl]; exact le_max_left _ _
  have k1 : -Q * l₂ < V := by
    rw [hl]; refine lt_max' (by rw [mul_zero]; exact V0) ?_
    have e : -Q * (Q - (V + Q ^ 2) / (n + Q)) = V - n * (V + Q ^ 2) / (n + Q) := by field_simp; ring
    rw [e]; have : 0 < n * (V + Q ^ 2) / (n + Q) := div_pos_of_neg_of_neg (mul_neg_of_neg_of_pos n0 S0) nQ
    linarith
  have k2 : -A * l₂ < V := by
    rw [hl]; refine lt_max' (by rw [mul_zero]; exact V0) ?_
    have W1 : 0 < n ^ 2 * (1 + u * (b ^ 2 * t + u)) + (u - n) * t := by
      have i1 := mul_pos (by linarith : 0 < u - n) t0; have i2 := pow_pos δ0 2; rw [hδ, neg_sq] at i2; positivity
    have pe : n + Q + 0 < 0 := by linarith
    have i := compare_ratio (compare 0 hQ hZ hV) (div_pos (mul_pos S0 (by linarith)) (mul_pos_of_neg_of_neg Zn pe)) Zn.ne pe.ne
    have e : (Q * (n + 0) - V) / (n + Q + 0) = Q - (V + Q ^ 2) / (n + Q) := by rw [add_zero, add_zero]; field_simp; ring
    rw [e, ← hA] at i; linarith
  refine h.cd u0.ne' hQ hZ hV nQ.ne pE.ne D2.ne rfl 0 (max (-A) (-Q)) l₂ (-Q) le_rfl l0 ((neg_pos.2 A1).le.trans (le_max_left _ _)) (by rw [← hA]; have := le_max_left (-A) (-Q); linarith) (by rw [← hA]; exact A1.le) (by linarith) (by linarith) (by have := le_max_left (-A) (-Q); linarith) RB0 (by linarith) (by rw [hl]; exact le_max_right _ _) (by linarith) (by linarith) (by have := le_max_right (-A) (-Q); linarith) F1 (by linarith) (by linarith) ?_ k1 (max_lt' k2 k1) (by rw [mul_zero]; exact V0)
  rw [mul_zero, zero_mul]; have := pow_pos s0 2; have e : (n - t) ^ 2 = (t - n) ^ 2 := by ring
  rw [e]; positivity

end BothInteriors
