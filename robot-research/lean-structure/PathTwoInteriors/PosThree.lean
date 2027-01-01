import PathTwoInteriors.PosTwo

/-! # Type 14 with `T > 0`: the three other interval tests -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PairTypes ReturnTypes SamePairTwice CycleOfBlockers UnequalIntervals

namespace PathTwoInteriors

/-- Bounds of a vector from its three products. -/
theorem mkIn {e₁ e₂ e₃ : E} {σ a b c d κ α β γ : ℝ} {v : E} (κ0 : κ ≠ 0) (β0 : 0 < β) (h1 : ⟪v, e₁⟫_ℝ = κ * α) (h2 : ⟪v, e₂⟫_ℝ = κ * β) (h3 : ⟪v, e₃⟫_ℝ = κ * γ)
    (l1 : -a * β ≤ γ) (l2 : γ ≤ c * β) (l3 : -b * β ≤ γ - σ * α) (l4 : γ - σ * α ≤ d * β) : InF e₁ e₂ e₃ σ a b c d v := by
  have k : 0 < κ ^ 2 * β := by positivity
  have t1 := mul_le_mul_of_nonneg_left l1 k.le; have t2 := mul_le_mul_of_nonneg_left l2 k.le; have t3 := mul_le_mul_of_nonneg_left l3 k.le; have t4 := mul_le_mul_of_nonneg_left l4 k.le
  unfold InF; rw [h1, h2, h3]
  exact ⟨mul_ne_zero κ0 β0.ne', by linarith, by linarith, by linarith, by linarith⟩

variable {b R u a T n t M L Z w g X Δ J q j V W e : ℝ}

set_option maxHeartbeats 1000000 in
/-- **Drop `E, B, D`** (064zy1 §2). -/
theorem Pa.ebd (h : Pa b u a T n t) (hR : R = b ^ 2) (m : Co R u a T n t M L Z w g X Δ J q j V W e) (u0 : 0 < u) (T0 : 0 < T) (n0 : n < 0) (Δ0 : Δ < 0) (t0 : 0 < t) (j0 : 0 ≤ j) (k : R * -n < u) : False := by
  obtain ⟨ua, H0, H1, ug, X1, uT, ΔX, XL, Ma⟩ := m.posT u0 T0
  obtain ⟨M1, L1, Z1, V1, W1, VW, A0⟩ := m.pos
  have R0 := m.R0
  have M0 : 0 < M := by linarith
  have L0 : 0 < L := by linarith
  have Z0 : 0 < Z := by linarith
  have a0 : 0 < a := by linarith
  have V0 : 0 < V := by linarith
  have p0 : 0 < -n := by linarith
  have hM : M = 1 + b ^ 2 := by rw [m.hM, hR]
  have hV : V = 1 + b ^ 2 * n ^ 2 := by rw [m.hV, hR]
  have tΔ : n * X + T < 0 := by rw [← m.ht]; exact mul_neg_of_pos_of_neg t0 Δ0
  have uΔ : u * Δ < 0 := mul_neg_of_pos_of_neg u0 Δ0
  have R4 : 4 < R := by
    by_contra c; push Not at c
    have := mul_le_mul_of_nonneg_right c (by positivity : 0 ≤ u * T)
    have : Δ = L - R * (u * T) := by rw [m.hΔ, m.hL, m.hw]; ring
    linarith
  have G0 : w - M * n < 0 := by
    have l1 : L * (w - M * n) = u * Δ - j := by rw [m.hj, m.hΔ, m.hL, m.hw]; ring
    by_contra c; push Not at c; have := mul_nonneg L0.le c; linarith
  have w0 : w < 0 := by have := mul_pos M0 p0; by_contra c; push Not at c; have := mul_nonneg u0.le c; have := m.hΔ; linarith
  have nT : -n < T := by
    refine lt_of_mul_lt_mul_left (?_ : M * _ < M * _) M0.le
    have := m.hw; have hM := m.hM; have : M * T = T + R * T := by rw [hM]; ring
    linarith
  have J0 : J < 0 := by
    have l1 := m.id1.1
    have l2 : M * u * T < M * u * (-n * X) := mul_lt_mul_of_pos_left (by linarith) (by positivity)
    have l3 : J * X = X - M * u * (-n * X) := by rw [m.hJ]; ring
    by_contra c; push Not at c; have := mul_nonneg c (by linarith : 0 ≤ X); linarith
  obtain ⟨c, hc⟩ : ∃ c, c * J = M * n - w := ⟨_, div_mul_cancel₀ _ J0.ne⟩
  have pA := m.proj hR Δ0.ne hc
  obtain ⟨d, hd⟩ : ∃ d, d = -c := ⟨_, rfl⟩
  have cd : c = -d := by linarith
  have du : u ≤ d := by
    refine le_of_mul_le_mul_right (?_ : _ * -J ≤ _ * -J) (by linarith)
    have : d * -J - u * -J = j := by rw [hd, m.hj, m.hL]; have h1 := m.hJ; have h2 := m.hw; linear_combination hc + u * h1 - h2
    linarith
  have d0 : 0 < d := by linarith
  have RT : R * T ^ 2 < 5 * L / 16 := by
    have l1 := mul_lt_mul_of_pos_left tΔ (by positivity : 0 < R * T)
    have l2 := mul_lt_mul_of_pos_right k (by positivity : 0 < T * X)
    have l3 := mul_lt_mul_of_pos_right uT (by linarith : 0 < X)
    linarith
  have ZL : Z = L + R * T ^ 2 := m.hZ
  have jΔ : (b ^ 2 * t + n) * Δ = j := by have := m.id1.2.2.2.2.2.1; rw [← m.ht] at this; rw [← hR]; linarith
  have h0 : b ^ 2 * t + n ≤ 0 := by
    by_contra cc; push Not at cc; have := mul_neg_of_pos_of_neg cc Δ0; linarith
  have Mt : M * t ≤ 5 * u / 16 := by
    have i1 : R * (R * t) ≤ R * -n := mul_le_mul_of_nonneg_left (by rw [hR]; linarith) R0.le
    have i2 := mul_lt_mul_of_pos_right R4 (by positivity : 0 < R * t)
    have i3 := mul_lt_mul_of_pos_right R4 t0
    rw [m.hM]; linarith
  have RnT : R * -n * T < 1 / 4 := by have := mul_lt_mul_of_pos_right k T0; linarith
  obtain ⟨U, hU⟩ : ∃ U, U * u = 5 / 4 := ⟨5 / 4 / u, div_mul_cancel₀ _ u0.ne'⟩
  have U0 : 0 < U := pos_of_mul_pos_left (by rw [hU]; norm_num) u0.le
  have nU : -n ≤ U := by
    refine le_of_mul_le_mul_right (?_ : _ * u ≤ _ * u) u0; have := mul_lt_mul_of_pos_left nT u0; linarith
  have Ua : 1 ≤ U * a := by have := mul_lt_mul_of_pos_left ua U0; linarith
  obtain ⟨hb, -, -, -, -, Y, y, F, t₀, q', ax, k, y0, y1, y2, y3, y4, -, fB, -⟩ := h
  obtain ⟨S, hS⟩ : ∃ S, S = 1 + b ^ 2 * (-n * (t - n)) := ⟨_, rfl⟩
  have S0 : 0 < S := by rw [hS]; have : 0 < b ^ 2 * (-n * (t - n)) := mul_pos (by positivity) (mul_pos p0 (by linarith))
                        linarith
  have ρ0 : 0 < V / S := by positivity
  obtain ⟨g', hg'⟩ : ∃ g' : E, g' = (V / S) • !₂[b * (t - n), b ^ 2 * t + n, 1] := ⟨_, rfl⟩
  have gd : g' = (b * t / S) • !₂[1, 0, b * n] + (-(b ^ 2 * t + n) * (V / S)) • !₂[0, -1, 0] + !₂[-(b * n), 0, 1] := by
    rw [hg', smv]
    have e1 : b * (t - n) * V = b * t - b * n * S := by rw [hV, hS]; ring
    have e2 : V = b * t * (b * n) + S := by rw [hV, hS]; ring
    have e3 : V / S * (b * (t - n)) = b * t / S + -(b * n) := by rw [div_mul_eq_mul_div, div_add' _ _ _ S0.ne']; congr 1; linarith
    have e4 : V / S = b * t / S * (b * n) + 1 := by rw [div_mul_eq_mul_div, div_add' _ _ _ S0.ne']; congr 1; linarith
    ext i; fin_cases i
    · simp; linarith
    · simp; ring
    · simp; linarith
  have U25 : U * (5 * u / 16) = 25 / 64 := by linarith
  have N0 : 0 < 5 * u / 16 := by positivity
  have nv : ∀ v0 v1 v2 : ℝ, ⟪(!₂[v0, v1, v2] : E), !₂[-(b * n), 0, 1]⟫_ℝ = -(b * n) * v0 + v2 := fun v0 v1 v2 => by rw [ip3]; ring
  -- a vector with positive second coordinate
  have mk : ∀ (v : E) (κ v0 v1 v2 : ℝ), κ ≠ 0 → v = κ • !₂[v0, v1, v2] → 0 < v1 → -(5 * u / 16) * v1 ≤ b * -n * v0 + v2 → b * -n * v0 + v2 ≤ U * v1 → -(5 * u / 16) * v1 ≤ v2 → v2 ≤ U * v1 →
      InF !₂[1, 0, b * n] !₂[0, -1, 0] !₂[-(b * n), 0, 1] (b * -n) U (V * U) (5 * u / 16) (V * (5 * u / 16)) v := fun v κ v0 v1 v2 κ0 hv q1 q2 q3 q4 q5 => by
    have q4 := mul_le_mul_of_nonneg_left q4 V0.le; have q5 := mul_le_mul_of_nonneg_left q5 V0.le
    refine mkIn (κ := -κ) (α := -(v0 + b * n * v2)) (β := v1) (γ := -(b * -n * v0 + v2)) (neg_ne_zero.2 κ0) q1 (by rw [hv, smv, ip3]; ring) (by rw [hv, smv, ip3]; ring) (by rw [hv, smv, ip3]; ring) (by linarith) (by linarith) ?_ ?_
    · have : -(b * -n * v0 + v2) - b * -n * -(v0 + b * n * v2) = -(V * v2) := by rw [hV]; ring
      rw [this]; linarith
    · have : -(b * -n * v0 + v2) - b * -n * -(v0 + b * n * v2) = -(V * v2) := by rw [hV]; ring
      rw [this]; linarith
  have r0 : 0 < (J / Δ) ^ 2 * d := by have : J / Δ ≠ 0 := div_ne_zero J0.ne Δ0.ne
                                      positivity
  have pA' : pj g' (y (q' 0)) = ((V / S) ^ 2 * ((J / Δ) ^ 2 * d)) • !₂[d * L * (b * T), d * L * u + Z, d * L - Z * u] := by
    rw [hg', pjs, y0, pA, cd, smul_smul, smv, smv]; exact v3 (by ring) (by ring) (by ring)
  have pC' : pj g' (y (q' 2)) = ((V / S) ^ 2) • !₂[1 + (b ^ 2 * t + n) * M * n, b * (1 - M * (t - n) * n), -(b * (M * t))] := by rw [hg', pjs, y2, pjC, ← hM]
  have VS : 0 < (V / S) ^ 2 := by positivity
  have D1 : 0 < d * L * u + Z := by positivity
  have Mn1 : 1 ≤ 1 - M * (t - n) * n := by have : 0 < M * (t - n) * -n := mul_pos (mul_pos M0 (by linarith)) p0
                                           linarith
  have D2 : 0 < b * (1 - M * (t - n) * n) := mul_pos hb (by linarith)
  have low : -(5 * u / 16) * (d * L * u + Z) ≤ d * L - Z * u := by
    have i1 := mul_le_mul_of_nonneg_right du L0.le
    have i2 := mul_lt_mul_of_pos_left RT u0
    have i3 : 0 < 5 * u / 16 * (d * L * u) := by positivity
    have i4 : 0 < 5 * u / 16 * (R * T ^ 2) := by positivity
    rw [ZL]; linarith
  have rt : b * -n * (b * T) = R * -n * T := by rw [hR]; ring
  have dLp : 0 < d * L := by positivity
  have up : U * (d * L * u + Z) = 5 / 4 * (d * L) + U * Z := by linear_combination (d * L) * hU
  have UZ : 0 < U * Z := by positivity
  have Zu : 0 < Z * u := by positivity
  have e1V : ⟪(!₂[1, 0, b * n] : E), !₂[1, 0, b * n]⟫_ℝ = V := by rw [ip3, hV]; ring
  have e3V : ⟪(!₂[-(b * n), 0, 1] : E), !₂[-(b * n), 0, 1]⟫_ℝ = V := by rw [ip3, hV]; ring
  have e2V : ⟪(!₂[0, -1, 0] : E), !₂[0, -1, 0]⟫_ℝ = 1 := by rw [ip3]; ring
  have sσ : 1 + b * -n * (b * -n) = V := by rw [hV]; ring
  have VV : V < V * V := by have := mul_lt_mul_of_pos_right V1 V0; linarith
  refine tri k (m := 4) (n := 1) (o := 3) (p₁ := 0) (p₂ := 2) (by decide) (by decide) (by decide) (j := 1) (by decide) (by decide) (e₁ := !₂[1, 0, b * n]) (e₂ := !₂[0, -1, 0]) (e₃ := !₂[-(b * n), 0, 1]) (nz (Or.inl one_ne_zero)) (nz (Or.inr (Or.inl (by norm_num)))) (nz (Or.inr (Or.inr one_ne_zero))) (by rw [ip3]; ring) (by rw [ip3]; ring) (by rw [ip3]; ring)
    (γ₁ := 1) (γ₂ := 1 / V) (γ₃ := S / V) (s := b * -n) (t := b * t / S) (h := -(b ^ 2 * t + n) * (V / S)) (σ := b * -n) (a := U) (b := V * U) (c := 5 * u / 16) (d := V * (5 * u / 16)) one_ne_zero (one_div_ne_zero V0.ne') (div_ne_zero S0.ne' V0.ne') (by rw [y4, one_smul]) ?_ gd ?_ (by rw [e1V, e3V]) (by positivity) (by positivity) (mul_nonneg (by linarith) ρ0.le) ?_ U0.le N0.le (by positivity) ?_ ?_ ?_ ?_ ?_ !₂[0, a, 1] fB ?_ (Or.inr ⟨?_, ?_, ?_⟩) ?_ ?_ ?_ ?_ ?_
  · rw [y1]; have : (1 / V) * (1 + b * -n * -(b * n)) = 1 := by rw [show 1 + b * -n * -(b * n) = V by rw [hV]; ring]; field_simp
    ext i; fin_cases i
    · simp; rw [← this]; ring
    · simp
    · simp
  · rw [hg', smul_smul, y3, show S / V * (V / S) = 1 by field_simp, one_smul]
  · rw [mul_div_assoc', div_lt_one S0, hS]; have : 0 < b ^ 2 * (n * n) := by have := mul_pos_of_neg_of_neg n0 n0
                                                                             positivity
    linarith
  · rw [sσ]
    have e5 : 1 - b * -n * (b * t / S) = V / S := by rw [mul_div_assoc', eq_div_iff S0.ne', sub_mul, one_mul, div_mul_cancel₀ _ S0.ne', hV, hS]; ring
    rw [e5]
    have : -(b ^ 2 * t + n) ≤ U := by have : 0 < b ^ 2 * t := (by positivity); linarith
    have := mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ V / S * V); linarith
  · rw [e2V, e3V, mul_one, U25]; linarith
  · rw [e2V, e3V, mul_one, sσ]; have : U * (V * (5 * u / 16)) = V * (25 / 64) := by rw [← U25]; ring
    rw [this]; linarith
  · rw [e2V, e3V, mul_one, sσ]; have : V * U * (5 * u / 16) = V * (25 / 64) := by rw [← U25]; ring
    rw [this]; linarith
  · rw [e2V, e3V, mul_one, sσ]; have : V * U * (V * (5 * u / 16)) = V * V * (25 / 64) := by rw [← U25]; ring
    rw [this]; linarith
  · rw [ip3]; intro h; apply a0.ne'; linarith
  · rw [ip3, ip3]; ring
  · rw [ip3, ip3, ip3]
    have i1 := mul_le_mul_of_nonneg_left Ua (by positivity : 0 ≤ V * a)
    have : (0 * -(b * n) + a * 0 + 1 * 1 - b * -n * (0 * 1 + a * 0 + 1 * (b * n))) * (0 * 0 + a * -1 + 1 * 0) = -(V * a) := by rw [hV]; ring
    rw [this]; linarith
  · rw [ip3, ip3, ip3]
    have : (0 * -(b * n) + a * 0 + 1 * 1 - b * -n * (0 * 1 + a * 0 + 1 * (b * n))) * (0 * 0 + a * -1 + 1 * 0) = -(V * a) := by rw [hV]; ring
    have i1 : 0 < V * a := by positivity
    have i2 : 0 ≤ V * (5 * u / 16) * (0 * 0 + a * -1 + 1 * 0) ^ 2 := by positivity
    rw [this]; linarith
  · have i0 : 0 < u * u := by positivity
    refine mk _ 1 (b * T) u 1 one_ne_zero (by rw [y0, one_smul]) u0 ?_ ?_ ?_ ?_
    · rw [rt]; have : 0 < R * -n * T := by positivity
      linarith
    · rw [rt]; linarith
    · linarith
    · linarith
  · have i0 : 0 < 5 * u / 16 * b := by positivity
    have i1 := mul_le_mul_of_nonneg_right nU hb.le
    have i2 : 0 < b * -n := by positivity
    exact mk _ 1 1 b 0 one_ne_zero (by rw [y2, one_smul]) hb (by linarith) (by linarith) (by linarith) (by positivity)
  · refine mk _ _ _ _ _ (mul_pos VS r0).ne' pA' D1 ?_ ?_ low ?_
    · have : 0 < b * -n * (d * L * (b * T)) := by positivity
      linarith
    · have i1 := mul_lt_mul_of_pos_left RnT dLp
      have i2 : b * -n * (d * L * (b * T)) = d * L * (R * -n * T) := by rw [← rt]; ring
      rw [i2, up]; linarith
    · rw [up]; linarith
  · have i1 : 0 ≤ (b ^ 2 * t + n) * M * n := by have := mul_nonneg (mul_nonneg (neg_nonneg.2 h0) M0.le) p0.le; linarith
    have i2 : b * (M * t) ≤ b * (5 * u / 16) := mul_le_mul_of_nonneg_left Mt hb.le
    have i3 : b * (5 * u / 16) ≤ 5 * u / 16 * (b * (1 - M * (t - n) * n)) := by have := mul_le_mul_of_nonneg_left Mn1 (by positivity : 0 ≤ b * (5 * u / 16)); linarith
    have i4 : 0 ≤ b * -n * ((b ^ 2 * t + n) * M * n) := by positivity
    have i5 : 0 < b * -n := by positivity
    have i6 : 0 < b * (M * t) := by positivity
    have i7 := mul_pos U0 D2
    refine mk _ _ _ _ _ VS.ne' pC' D2 (by linarith) ?_ (by linarith) (by linarith)
    have i8 : (b ^ 2 * t + n) * M * n ≤ -(M * (t - n) * n) := by
      have l1 : (-(b ^ 2 * t + n)) * (M * -n) ≤ (t - n) * (M * -n) := mul_le_mul_of_nonneg_right (by have : 0 < b ^ 2 * t := (by positivity); linarith) (by positivity)
      linarith
    have i9 := mul_le_mul_of_nonneg_left i8 i5.le
    have i10 := mul_le_mul_of_nonneg_right nU D2.le
    linarith
  · rw [pA', pC', y2]; simp only [smv, ip3]
    have l1 : 0 < d * L * (b * T) + (d * L * u + Z) * b := by positivity
    have l2 := mul_pos (mul_pos (mul_pos (mul_pos (mul_pos VS r0) D1) VS) D2) (mul_pos (mul_pos VS r0) l1)
    refine lt_of_lt_of_eq l2 ?_; ring

end PathTwoInteriors
