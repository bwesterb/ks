import SecondReturn.Three

/-! # Type 9 (064zn): the stars B, A, C for `t > u > 0 > m` -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PairTypes ReturnTypes

namespace SecondReturn

variable {b u a t m z M : ℝ}

/-- **Drop B, A, C**; `n = -m`, `H = 1+b²`, `J = b²t+u`. -/
theorem Nin.bac (h : Nin b u a t (-m) z M) (H J Z : ℝ) (hH : H = 1 + b ^ 2) (hJ : J = b ^ 2 * t + u) (hZ : Z = b ^ 2 * t ^ 2 + u ^ 2) (u0 : 0 < u) (ut : u < t) (m0 : 0 < m) (z0 : 0 < z) (a0 : a < 0) (at1 : -a * t < 1) (uz : u < z) (q : t ≤ m ∨ u * (t - m) < H * m * (m * Z + t)) : False := by
  obtain ⟨hb, -, -, ht, hm, hz, Y, y, F, t₀, q', ax, k, y0, y1, y2, y3, y4, fA, -, -⟩ := h
  have b2 : 0 < b ^ 2 := by positivity
  have H1 : 1 < H := by rw [hH]; linarith
  have H0 : 0 < H := by linarith
  have t0 : 0 < t := u0.trans ut
  have J0 : 0 < J := by rw [hJ]; positivity
  have Z0 : 0 < Z := by rw [hZ]; positivity
  have n0 : 0 < m * Z + t := by positivity
  have utt : 4 * (t * (t - u)) ≤ 1 := by
    have : 4 * t * (t * (1 + a ^ 2)) = 4 * t * (u - a) := by rw [ht]
    have := sq_nonneg (2 * t * a + 1); linarith
  have utL : u * (t - u) < 1 := by have := mul_lt_mul_of_pos_right ut (sub_pos.2 ut); linarith
  have two : ∀ p : Fin 5, p ≠ 1 → p ≠ 0 → p ≠ 2 → p = 3 ∨ p = 4 := by decide
  obtain ⟨κ₀, hκ⟩ : ∃ κ₀, κ₀ = H / J := ⟨_, rfl⟩
  have κ00 : 0 < κ₀ := by rw [hκ]; positivity
  have gE : (!₂[κ₀ * (b * t), -(κ₀ * u), -κ₀] : E) = (-κ₀) • !₂[-(b * t), u, 1] := by rw [smv]; exact v3 (by ring) (by ring) (by ring)
  have pD : pj (!₂[κ₀ * (b * t), -(κ₀ * u), -κ₀] : E) (y (q' 3)) = (κ₀ ^ 2) • !₂[1 + u ^ 2 + b ^ 2 * t * m, b * (t - m) * u, b * (t + m * Z)] := by
    rw [gE, UnequalIntervals.pjs, y3, pj3, smv, smv, hZ]; exact v3 (by ring) (by ring) (by ring)
  have pE : pj (!₂[κ₀ * (b * t), -(κ₀ * u), -κ₀] : E) (y (q' 4)) = (κ₀ ^ 2 * (b * (t + M) * J)) • !₂[0, 1, -u] := by
    rw [gE, UnequalIntervals.pjs, y4, pj3, smv, smv, hJ, hz]; refine v3 ?_ ?_ ?_
    · linear_combination (-(κ₀ ^ 2)) * hm
    · linear_combination κ₀ ^ 2 * b * (-1 : ℝ) * hm
    · linear_combination (κ₀ ^ 2 * b * (u - t)) * hm
  have M0 : 0 < M := by linarith
  have i1 : 1 - b * (b * (t - u) / J) = u * H / J := by rw [hJ, hH]; field_simp; ring
  have iU : 1 + b * b = H := by rw [hH]; ring
  have E1 : 1 * 1 + b * b + 0 * 0 = H := by rw [hH]; ring
  have E2 : (0 : ℝ) * 0 + 0 * 0 + -1 * -1 = 1 := by ring
  have E3 : b * b + -1 * -1 + 0 * 0 = H := by rw [hH]; ring
  obtain ⟨T, hT⟩ : ∃ T, T = 1 + u ^ 2 - u * t + m * J := ⟨_, rfl⟩
  have T0 : 0 < T := by rw [hT]; have := mul_pos m0 J0; linarith
  obtain ⟨d, hd⟩ : ∃ d, d = max 0 (u * (t - m) / (m * Z + t)) := ⟨_, rfl⟩
  have d0 : 0 ≤ d := by rw [hd]; exact le_max_left _ _
  have d1 : u * (t - m) / (m * Z + t) ≤ d := by rw [hd]; exact le_max_right _ _
  have du : d < u := by rw [hd]; refine max_lt u0 ?_; rw [div_lt_iff₀ n0]; have := mul_pos u0 (mul_pos m0 Z0); have := mul_pos u0 m0; linarith
  have dm : d < H * m := by
    rw [hd]; refine max_lt (by positivity) ?_
    rw [div_lt_iff₀ n0]
    rcases q with q | q
    · have := mul_nonneg u0.le (by linarith : 0 ≤ m - t); have : 0 < H * m * (m * Z + t) := by positivity
      linarith
    · exact q
  have s0 : 0 < 1 / m := by positivity
  have s1 : 0 < 1 / u := by positivity
  have s2 : 0 < T / (m * Z + t) := by positivity
  have s3 : 0 < 1 / z := by positivity
  refine UnequalIntervals.unequal k (m := 1) (n := 0) (o := 2) (by decide) (by decide) (by decide) (j := 0) (by decide) (e₁ := !₂[1, b, 0]) (e₂ := !₂[0, 0, -1]) (e₃ := !₂[b, -1, 0])
    (nz (Or.inl one_ne_zero)) (nz (Or.inr (Or.inr (by norm_num)))) (nz (Or.inl hb.ne')) (by rw [ip3]; ring) (by rw [ip3]; ring) (by rw [ip3]; ring)
    (γ₁ := 1) (γ₂ := 1 / H) (γ₃ := -(J / H)) (s := b) (t := b * (t - u) / J) (h := H / J) (σ := b) (a := max (1 / m) (max (1 / u) (T / (m * Z + t)))) (b := H * max (1 / u) (max (1 / z) (-a))) (c := 0) (d := H * d) one_ne_zero (by positivity) (neg_ne_zero.2 (by positivity))
    (by rw [y1, one_smul]) (by rw [y0, smv, ad3, smv]; exact v3 (by rw [hH]; field_simp) (by ring) (by ring)) (g := !₂[κ₀ * (b * t), -(κ₀ * u), -κ₀]) ?_ (by rw [y2, smv, hκ]; exact v3 (by field_simp) (by field_simp) (by field_simp))
    (by rw [ip3, ip3]; ring) hb.le (div_nonneg (mul_nonneg hb.le (by linarith)) J0.le) (by positivity) ?_ (s0.le.trans (le_max_left _ _)) le_rfl (by positivity) ?_ ?_ ?_ ?_ ?_ !₂[0, a, 1] fA (by rw [ip3]; norm_num)
    (Or.inr ⟨by rw [ip3, ip3]; ring, ?_, ?_⟩) (fun p h1' h0' h4' => ?_) fun p s h1' h0' h4' r1 r0' r4 pr => ?_
  · rw [smv, smv, ad3, ad3, hκ, hH, hJ]; exact v3 (by field_simp; ring) (by field_simp; ring) (by ring)
  · have : 0 < u * H / J := by positivity
    linarith
  · rw [iU, i1]
    have e1 : H / J * H = H * (1 / u) * (u * H / J) := by field_simp
    rw [e1]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) H0.le) (by positivity)
  · rw [ip3, ip3, E2, E3, mul_zero, zero_mul]; exact H0
  · rw [ip3, ip3, E2, E3, iU, mul_one, ← mul_assoc, mul_comm _ H, mul_assoc]
    refine mul_lt_mul_of_pos_left ?_ H0
    refine max_lt' ?_ (max_lt' ?_ ?_)
    · rw [one_div_mul_eq_div, div_lt_iff₀ m0]; exact dm
    · rw [one_div_mul_eq_div, div_lt_iff₀ u0]; have := mul_lt_mul_of_pos_right H1 u0; linarith
    · rw [div_mul_eq_mul_div, div_lt_iff₀ n0]
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left du.le T0.le) ?_
      have j1 : u * J < H * Z := by
        have i1 := mul_lt_mul_of_pos_right ut (mul_pos b2 t0)
        have i2 := mul_lt_mul_of_pos_right H1 Z0
        rw [hZ] at i2 ⊢; rw [hJ]; linarith
      have j2 := mul_lt_mul_of_pos_left j1 m0
      have j3 : (1 + u ^ 2 - u * t) * u < H * t := by
        have := mul_pos (mul_pos u0 u0) (sub_pos.2 ut)
        have := mul_lt_mul_of_pos_right H1 t0; linarith
      rw [hT]; linarith
  · rw [mul_zero, zero_mul, iU, ip3, E3]; exact mul_pos H0 H0
  · rw [ip3, ip3, E2, E3, iU, mul_one]
    have : max (1 / u) (max (1 / z) (-a)) * d < 1 := by
      refine max_lt' ?_ (max_lt' ?_ ?_)
      · rw [one_div_mul_eq_div, div_lt_one u0]; exact du
      · rw [one_div_mul_eq_div, div_lt_one z0]; linarith
      · have := mul_le_mul_of_nonneg_left (du.trans ut).le (neg_pos.2 a0).le; linarith
    have := mul_lt_mul_of_pos_left this (mul_pos H0 H0); linarith
  · rw [ip3, ip3, ip3]
    have := mul_le_mul_of_nonneg_left ((le_max_right (1 / z) (-a)).trans (le_max_right (1 / u) _)) H0.le
    rw [hH] at this ⊢; linarith
  · rw [ip3, ip3, ip3]
    have := mul_pos H0 (neg_pos.2 a0); have := mul_nonneg H0.le d0; rw [hH] at *; linarith
  · rcases two p h1' h0' h4' with rfl | rfl
    · refine ⟨?_, ?_⟩
      · rw [y3]
        have : 0 ≤ H * max (1 / u) (max (1 / z) (-a)) := mul_nonneg H0.le (s1.le.trans (le_max_left _ _))
        exact inF' 1 (-(b * m)) b 1 (-(1 / m)) 0 one_ne_zero (neg_ne_zero.2 (by positivity)) (by rw [ip3]; ring) (by rw [ip3]; ring) (by rw [ip3]; ring) (by field_simp) (by ring) (neg_le_neg (le_max_left _ _)) (by linarith) (by linarith) (by positivity)
      · rw [pD]
        have e2 : 0 < H * max (1 / u) (max (1 / z) (-a)) := mul_pos H0 (lt_of_lt_of_le s1 (le_max_left _ _))
        refine inF' (κ₀ ^ 2) (-(b * (m * Z + t))) (b * T) (1 + u ^ 2 + b ^ 2 * t * m + b ^ 2 * (t - m) * u) (-(T / (m * Z + t))) (H * (u * (t - m) / (m * Z + t))) (by positivity) (neg_ne_zero.2 (by positivity)) (by rw [smv, ip3]; ring) (by rw [smv, ip3, hT, hJ]; ring) (by rw [smv, ip3]; ring) (by field_simp) ?_
          (neg_le_neg ((le_max_right _ _).trans (le_max_right _ _))) (by linarith) ?_ (mul_le_mul_of_nonneg_left d1 H0.le)
        · rw [hT, hJ, hH]; field_simp; ring
        · have j1 : -(1 / u) ≤ u * (t - m) / (m * Z + t) := by
            rw [← neg_div, div_le_div_iff₀ u0 n0]
            have : 0 ≤ m * (b ^ 2 * t ^ 2) := by positivity
            have : 0 ≤ u * u * t := by positivity
            rw [hZ]; linarith
          have j2 := mul_le_mul_of_nonneg_left j1 H0.le
          have j3 := mul_le_mul_of_nonneg_left (le_max_left (1 / u) (max (1 / z) (-a))) H0.le
          linarith
    · refine ⟨?_, ?_⟩
      · rw [y4]
        have : 0 ≤ max (1 / m) (max (1 / u) (T / (m * Z + t))) := s0.le.trans (le_max_left _ _)
        have j1 := mul_le_mul_of_nonneg_left ((le_max_left (1 / z) (-a)).trans (le_max_right (1 / u) _)) H0.le
        have j2 : 0 < H * (1 / z) := by positivity
        exact inF' 1 (b * z) 0 H 0 (-(H * (1 / z))) one_ne_zero (by positivity) (by rw [ip3]; ring) (by rw [ip3]; ring) (by rw [ip3, hH]; ring) (by ring) (by field_simp; ring) (by linarith) le_rfl (by linarith) (by have := mul_nonneg H0.le d0; linarith)
      · rw [pE]
        have j1 := mul_le_mul_of_nonneg_left (le_max_left (1 / u) (max (1 / z) (-a))) H0.le
        have j2 : 0 < H * (1 / u) := by positivity
        exact inF' (κ₀ ^ 2 * (b * (t + M) * J)) u (-1) b (-(1 / u)) (-(H * (1 / u))) (by positivity) u0.ne' (by rw [smv, ip3]; ring) (by rw [smv, ip3]; ring) (by rw [smv, ip3]; ring) (by field_simp) (by rw [hH]; field_simp; ring)
          (neg_le_neg ((le_max_left _ _).trans (le_max_right _ _))) (by linarith) (by linarith) (by have := mul_nonneg H0.le d0; linarith)
  · rcases two p h1' h0' h4' with rfl | rfl <;> rcases two s r1 r0' r4 with rfl | rfl
    · exact (lt_irrefl _ pr).elim
    · rw [pD, pE, y4]; simp only [smv, ip3]
      have e : (κ₀ ^ 2 * (1 + u ^ 2 + b ^ 2 * t * m)) * 1 + κ₀ ^ 2 * (b * (t - m) * u) * b + κ₀ ^ 2 * (b * (t + m * Z)) * -(b * z) = -(κ₀ ^ 2 * b ^ 2 * m * u * (t + M) * J) := by
        rw [hZ, hJ, hz]; linear_combination (-(κ₀ ^ 2) * (1 + b ^ 2 * m * t) + κ₀ ^ 2 * u * b ^ 2 * m) * hm
      rw [e]
      have i3 : 0 < κ₀ ^ 2 * (b * (m * Z + t)) * (κ₀ ^ 2 * (b * (t + M) * J) * u) * (κ₀ ^ 2 * b ^ 2 * m * u * (t + M) * J) := by positivity
      refine lt_of_lt_of_eq i3 (by ring)
    · exact absurd pr (by decide)
    · exact (lt_irrefl _ pr).elim

end SecondReturn
