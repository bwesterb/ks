import PathTwoInteriors.PosThree

/-! # Type 14 with `T > 0`, `n >= u V` (064zy3, 064zy2 §1)

For `M n T < X` the text takes the centres in the order `A, D, C` with the axis of `C`, which lies in the third plane.
Here the order is `C, D, A`; the axis is then in the first plane. -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PairTypes ReturnTypes SamePairTwice CycleOfBlockers UnequalIntervals

namespace PathTwoInteriors

variable {b R u a T n t M L Z w g X Δ J q j V W e : ℝ}

set_option maxHeartbeats 1600000 in
/-- **Drop `C, D, A`**. -/
theorem Pa.cda (h : Pa b u a T n t) (hR : R = b ^ 2) (m : Co R u a T n t M L Z w g X Δ J q j V W e) (u0 : 0 < u) (T0 : 0 < T) (un : u < n) (Δ0 : 0 < Δ) (e0 : 0 < e) (S0 : 0 < X - M * n * T) : False := by
  obtain ⟨ua, H0, H1, ug, X1, uT, ΔX, XL, Ma⟩ := m.posT u0 T0
  obtain ⟨M1, L1, Z1, V1, W1, VW, A0⟩ := m.pos
  have R0 := m.R0
  have M0 : 0 < M := by linarith
  have L0 : 0 < L := by linarith
  have Z0 : 0 < Z := by linarith
  have W0 : 0 < W := by linarith
  have a0 : 0 < a := by linarith
  have n0 : 0 < n := by linarith
  have g0 : 0 < g := by linarith
  have X0 : 0 < X := by linarith
  have tΔ := m.ht
  have t0 : 0 < t := pos_of_mul_pos_left (by rw [tΔ]; positivity) Δ0.le
  have hM : M = 1 + b ^ 2 := by rw [m.hM, hR]
  have hW : W = 1 + (1 + b ^ 2) * n ^ 2 := by rw [m.hW, hM]
  have he : e = 1 + n * (u - b ^ 2 * T) := by rw [m.he, m.hw, hR]
  have wu : w < u := by rw [m.hw]; have := mul_pos R0 T0; linarith
  have G0 : 0 < M * n - w := by have := mul_lt_mul_of_pos_right M1 n0; linarith
  have q0 : 0 < q := by
    refine pos_of_mul_pos_left (b := M) ?_ M0.le
    have l1 : q * M = Δ + R * (X - M * n * T) := by rw [m.hq]; linear_combination (-1 : ℝ) * m.id1.2.1
    rw [l1]; positivity
  obtain ⟨S, hS⟩ : ∃ S, S = X - M * n * T := ⟨_, rfl⟩
  rw [← hS] at S0
  have hS' : S = 1 + u * (u + T) - (1 + b ^ 2) * n * T := by rw [hS, m.hX, m.hg, hM]
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = q + u * (T + n) + M * n * (n * Z - T - n) := ⟨_, rfl⟩
  obtain ⟨A₀, hA⟩ : ∃ A₀, A₀ = Δ - R * n * g := ⟨_, rfl⟩
  have I1 : t * Δ * Q = (n + T) * e * S + n * u * g * Z * W := by
    rw [tΔ, hQ, hS, m.hq, m.he, m.hW, m.hX, m.hZ, m.hL, m.hw, m.hg, m.hM]; ring
  have I2 : Δ * Q = A₀ * S + M * n * u * Z * e := by
    rw [hQ, hS, hA, m.hq, m.he, m.hX, m.hΔ, m.hZ, m.hL, m.hw, m.hg, m.hM]; ring
  have I3 : R * (S * Q + M * (t * Δ) * (n + T) * e) + Δ * W * A₀ = M * Z * W * q := by
    rw [tΔ, hQ, hS, hA, m.hq, m.he, m.hW, m.hX, m.hΔ, m.hZ, m.hL, m.hw, m.hg, m.hM]; ring
  have Q0 : 0 < Q := by
    refine pos_of_mul_pos_right (a := t * Δ) ?_ (by positivity); rw [I1]; positivity
  -- `k = 1 / (R M t)`
  obtain ⟨k, hk⟩ := rec1 (by positivity : R * M * t ≠ 0)
  have k0 := rpos hk (by positivity)
  obtain ⟨α, hα⟩ : ∃ α, α * S = t * Δ := ⟨t * Δ / S, div_mul_cancel₀ _ S0.ne'⟩
  have α0 : 0 < α := pos_of_mul_pos_left (by rw [hα]; positivity) S0.le
  obtain ⟨B, hB⟩ : ∃ B, B = 1 + R * M * W * k ^ 2 := ⟨_, rfl⟩
  have B1 : 1 < B := by rw [hB]; have : 0 < R * M * W * k ^ 2 := by positivity
                        linarith
  have B0 : 0 < B := by linarith
  have tB : t * B = t + W * k := by rw [hB]; linear_combination (W * k) * hk
  have αB : α * B * S = (t + W * k) * Δ := by rw [← tB]; linear_combination B * hα
  -- upper bounds
  obtain ⟨φ, hφ⟩ : ∃ φ, φ * (M * (1 + a * n)) = a - M * n := ⟨_, div_mul_cancel₀ _ (by positivity)⟩
  have hn0 : 0 < 1 + a * n := by positivity
  have pφ : M * (α * φ) < 1 := by
    refine lt_of_mul_lt_mul_right (?_ : _ * (S * (1 + a * n)) < _ * (S * (1 + a * n))) (by positivity)
    have l1 : M * (α * φ) * (S * (1 + a * n)) = (n * X + T) * (a - M * n) := by rw [← tΔ, ← hα, ← hφ]; ring
    have l2 : 1 * (S * (1 + a * n)) - (n * X + T) * (a - M * n) = W * (X - a * T) := by rw [hS, m.hW]; ring
    have : 0 < W * (X - a * T) := mul_pos W0 (by linarith)
    linarith
  obtain ⟨δ, hδ⟩ : ∃ δ, δ * Q = -((n + T) * e + W * A₀ * k) := ⟨_, div_mul_cancel₀ _ Q0.ne'⟩
  have pδ : M * (α * δ) < 1 := by
    refine lt_of_mul_lt_mul_right (?_ : _ * (S * Q) < _ * (S * Q)) (by positivity)
    have l1 : M * (α * δ) * (S * Q) = -(M * (t * Δ) * ((n + T) * e + W * A₀ * k)) := by
      have : M * (α * δ) * (S * Q) = M * (α * S) * (δ * Q) := by ring
      rw [this, hα, hδ]; ring
    have l2 : R * (S * Q + M * (t * Δ) * ((n + T) * e + W * A₀ * k)) = M * Z * W * q := by rw [← I3]; linear_combination (Δ * W * A₀) * hk
    have : 0 < S * Q + M * (t * Δ) * ((n + T) * e + W * A₀ * k) := pos_of_mul_pos_right (by rw [l2]; positivity) R0.le
    rw [l1]; linarith
  have nα : n ≤ α := by
    refine le_of_mul_le_mul_right (?_ : _ * S ≤ _ * S) S0; rw [hα, tΔ, hS]; have : 0 < M * n * T * n := by positivity
    linarith
  have Sd : S ≤ Δ := by
    have l1 := m.id1.1; have l2 := mul_lt_mul_of_pos_left un (by positivity : 0 < M * T); rw [hS]; linarith
  have αβ : α + W * k ≤ α * B := by
    refine le_of_mul_le_mul_right (?_ : _ * S ≤ _ * S) S0; rw [αB, add_mul, hα]; have := mul_le_mul_of_nonneg_left Sd (by positivity : 0 ≤ W * k); linarith
  have kW : k < W * k := by have := mul_lt_mul_of_pos_right W1 k0; linarith
  have αE : (n + T) * e ≤ α * Q := by
    refine le_of_mul_le_mul_right (?_ : _ * S ≤ _ * S) S0
    have : α * Q * S = t * Δ * Q := by rw [← hα]; ring
    rw [this, I1]; have : 0 < n * u * g * Z * W := by positivity
    linarith
  have δβ : -δ ≤ α * B := by
    refine le_of_mul_le_mul_right (?_ : _ * Q ≤ _ * Q) Q0
    refine le_of_mul_le_mul_right (?_ : _ * S ≤ _ * S) S0
    have l1 : -δ * Q * S = (n + T) * e * S + W * k * (A₀ * S) := by linear_combination (-S) * hδ
    have l2 : α * B * Q * S = t * Δ * Q + W * k * (Δ * Q) := by linear_combination Q * αB
    have : 0 < M * n * u * Z * e := by positivity
    have := mul_pos (mul_pos W0 k0) this
    have : 0 < n * u * g * Z * W := by positivity
    rw [l1, l2, I1, I2]; linarith
  have φn : -φ ≤ α := by
    refine le_trans ?_ nα
    refine le_of_mul_le_mul_right (?_ : _ * (M * (1 + a * n)) ≤ _ * (M * (1 + a * n))) (by positivity)
    have : 0 < n * M * (a * n) := by positivity
    linarith
  -- the frame
  obtain ⟨hb, -, -, -, -, Y, y, F, t₀, q', ax, k', y0, y1, y2, y3, y4, -, -, fC⟩ := h
  have hq : q = 1 + u ^ 2 - b ^ 2 * (n * T) := by rw [m.hq, m.hL, hR]
  have hZ : Z = 1 + u ^ 2 + b ^ 2 * T ^ 2 := by rw [m.hZ, m.hL, hR]
  have hk' : b ^ 2 * M * t * k = 1 := by rw [← hR]; linarith
  have bk : 0 < b * k := by positivity
  have e1 : ⟪(!₂[1, b, 0] : E), !₂[1, b, 0]⟫_ℝ = M := by rw [ip3, hM]; ring
  have e3 : ⟪(!₂[-(b * n), n, 1] : E), !₂[-(b * n), n, 1]⟫_ℝ = W := by rw [ip3, hW]; ring
  have e2 : ⟪(!₂[b, -1, M * n] : E), !₂[b, -1, M * n]⟫_ℝ = M * W := by rw [ip3, hW, hM]; ring
  have sb : 1 / (b * t) = b * k * M := by rw [div_eq_iff (by positivity)]; linear_combination (-1 : ℝ) * hk'
  have sσ : 1 + 1 / (b * t) * (b * k * W) = B := by rw [sb, hB, hR]; ring
  obtain ⟨ψ, hψ⟩ : ∃ ψ, ψ * e = W := ⟨W / e, div_mul_cancel₀ _ e0.ne'⟩
  obtain ⟨i, hi⟩ : ∃ i, i * M = 1 := rec1 M0.ne'
  have ψ0 : 0 < ψ := pos_of_mul_pos_left (by rw [hψ]; exact W0) e0.le
  have i0 := rpos hi M0
  have gd : ψ • (!₂[b * T, u, 1] : E) = (b * g * ψ * i) • !₂[1, b, 0] + ((M * n - w) * (ψ * i) * (1 / W)) • !₂[b, -1, M * n] + !₂[-(b * n), n, 1] := by
    obtain ⟨ω, hω⟩ : ∃ ω, ω = 1 / W := ⟨_, rfl⟩
    have hω' : ω * W = 1 := by rw [hω]; field_simp
    have hψω : ψ * ω * e = 1 := by linear_combination ω * hψ + hω'
    rw [← hω]
    have hg := m.hg; have hw := m.hw; rw [hR] at hw
    have hh : (M * n - w) * (ψ * i) * ω * (M * n) + 1 = ψ := by
      have : ψ = ψ * (ω * W) := by rw [hω', mul_one]
      rw [he] at hψω; rw [hW] at this; rw [hw]; linear_combination (ψ * ω * n * (M * n - (u - b ^ 2 * T))) * hi - hψω - this + (ψ * ω * n ^ 2) * hM
    have h3 : ψ * (1 - n * (M * n - w) * 0) = ψ := by ring
    have f1 : (M * n - w) * (ψ * i) * ω = i * ψ * ω * (M * n - w) := by ring
    have f2 : n = n * (ψ * ω * e) := by rw [hψω, mul_one]
    have f3 : ψ = ψ * ω * W := by rw [mul_assoc, hω', mul_one]
    have f4 : ψ * i = ψ * ω * W * i := by rw [← f3]
    have c1 : ψ * (b * T) = b * g * ψ * i + (M * n - w) * (ψ * i) * ω * b + -(b * n) := by
      refine mul_right_cancel₀ M0.ne' ?_
      have : (b * g * ψ * i + (M * n - w) * (ψ * i) * ω * b + -(b * n)) * M = b * g * ψ + (M * n - w) * ψ * ω * b - b * n * M * (ψ * ω * e) := by rw [hψω]; linear_combination (b * g * ψ + (M * n - w) * ψ * ω * b) * hi
      rw [this, he, hw, hg]; nth_rewrite 1 [f3]; nth_rewrite 2 [f3]; rw [hW, hM]; ring
    have c2 : ψ * u = b * g * ψ * i * b + (M * n - w) * (ψ * i) * ω * -1 + n := by
      refine mul_right_cancel₀ M0.ne' ?_
      have : (b * g * ψ * i * b + (M * n - w) * (ψ * i) * ω * -1 + n) * M = b * g * ψ * b - (M * n - w) * ψ * ω + n * M * (ψ * ω * e) := by rw [hψω]; linear_combination (b * g * ψ * b - (M * n - w) * ψ * ω) * hi
      rw [this, he, hw, hg]; nth_rewrite 1 [f3]; nth_rewrite 2 [f3]; rw [hW, hM]; ring
    rw [smv]; ext r; fin_cases r
    · simp; linarith
    · simp; linarith
    · simp; linarith
  have pB : pj (ψ • (!₂[b * T, u, 1] : E)) !₂[1, 0, 0] = (ψ ^ 2) • !₂[1 + u ^ 2, -(b * T * u), -(b * T)] := by
    rw [pjs, UnequalIntervals.pj3]; congr 1; exact v3 (by ring) (by ring) (by ring)
  have pE : pj (ψ • (!₂[b * T, u, 1] : E)) !₂[1, 0, b * n] = (ψ ^ 2) • !₂[q, -(b * u * (T + n)), b * (n * Z - T - n)] := by
    rw [pjs, UnequalIntervals.pj3]; congr 1; rw [hq, hZ]; exact v3 (by ring) (by ring) (by ring)
  have ψ2 : 0 < ψ ^ 2 := by positivity
  have bS : 0 < b * S := by positivity
  have bQ : 0 < b * Q := by positivity
  have hΔ : Δ = 1 + u * (u - b ^ 2 * T) := by rw [m.hΔ, m.hw, hR]
  have tΔ' : t * Δ = n * (1 + u * (u + T)) + T := by rw [tΔ, m.hX, m.hg]
  have i4 := le_max_left 0 φ; have i5 := le_max_right 0 φ; have i6 := le_max_left 0 δ; have i7 := le_max_right 0 δ
  have g2 : M * (α * max 0 φ) < 1 := mxr (by rw [mul_zero, mul_zero]; exact one_pos) pφ
  have g3 : M * (α * max 0 δ) < 1 := mxr (by rw [mul_zero, mul_zero]; exact one_pos) pδ
  have αB1 : α ≤ α * B := le_mul_of_one_le_right α0.le B1.le
  have g2' := mul_lt_mul_of_pos_right g2 (mul_pos W0 B0)
  have g3' := mul_lt_mul_of_pos_right g3 (mul_pos W0 B0)
  have z1 : 0 ≤ max 0 φ * M * n := by positivity
  have z2 : 0 ≤ max 0 φ * (b * S) := by positivity
  have z3 : 0 ≤ max 0 δ * (b * S) := by positivity
  have z4 : 0 ≤ max 0 φ * (b * Q) := by positivity
  have z5 : 0 ≤ max 0 δ := i6
  refine tri k' (m := 2) (n := 3) (o := 0) (p₁ := 1) (p₂ := 4) (by decide) (by decide) (by decide) (j := 2) (by decide) (by decide) (e₁ := !₂[1, b, 0]) (e₂ := !₂[b, -1, M * n]) (e₃ := !₂[-(b * n), n, 1]) (nz (Or.inl one_ne_zero)) (nz (Or.inl hb.ne')) (nz (Or.inr (Or.inr one_ne_zero))) (by rw [ip3]; ring) (by rw [ip3]; ring) (by rw [ip3, hM]; ring)
    (γ₁ := 1) (γ₂ := b * t) (γ₃ := 1 / ψ) (s := 1 / (b * t)) (t := b * g * ψ * i) (h := (M * n - w) * (ψ * i) * (1 / W)) (σ := b * k * W) (a := α) (b := α * B) (c := max 0 φ) (d := max 0 δ) one_ne_zero (by positivity) (by positivity) (by rw [y2, one_smul]) ?_ gd ?_ (by rw [e1, e3, sb]; ring) (by positivity) (by positivity) (by positivity) ?_ α0.le i4 i6 ?_ ?_ ?_ ?_ ?_ !₂[b, -1, a] fC ?_ (Or.inl ⟨?_, ?_, ?_⟩) ?_ ?_ ?_ ?_ ?_
  · rw [y3, smul_add, smul_smul, show b * t * (1 / (b * t)) = 1 by field_simp, one_smul]; ext r; fin_cases r
    · simp; ring
    · simp; ring
    · simp
  · rw [smul_smul, one_div_mul_cancel ψ0.ne', one_smul]; exact y0
  · -- `s t < 1`
    rw [sb]; refine lt_of_mul_lt_mul_right (?_ : _ * (M * t * Δ * e) < _ * (M * t * Δ * e)) (by positivity)
    have l1 : b * k * M * (b * g * ψ * i) * (M * t * Δ * e) = g * Δ * W := by
      linear_combination (g * Δ * (ψ * e) * i * M) * hk' + (g * Δ * (ψ * e)) * hi + (g * Δ) * hψ
    have l2 : M * t * Δ * e - g * Δ * W = (M * n - w) * S := by
      have : M * t * Δ * e = M * e * (t * Δ) := by ring
      rw [this, tΔ, hS, m.he, m.hW, m.hX, m.hΔ, m.hw, m.hg, m.hM]; ring
    have := mul_pos G0 S0; rw [l1]; linarith
  · -- the value at the third centre
    rw [sσ, sb]; refine le_of_eq ?_
    refine mul_right_cancel₀ (by positivity : M * t * Δ * e * S ≠ 0) ?_
    have l2 : M * t * Δ * e - g * Δ * W = (M * n - w) * S := by
      have : M * t * Δ * e = M * e * (t * Δ) := by ring
      rw [this, tΔ, hS, m.he, m.hW, m.hX, m.hΔ, m.hw, m.hg, m.hM]; ring
    have l3 : α * B * (1 - b * k * M * (b * g * ψ * i)) * (M * t * Δ * e * S) = B * (α * S) * (M * t * Δ * e - g * Δ * W) := by
      linear_combination (-(α * B * S * (g * Δ * (ψ * e) * i * M))) * hk' - (α * B * S * (g * Δ * (ψ * e))) * hi - (α * B * S * (g * Δ)) * hψ
    have l4 : (M * n - w) * (ψ * i) * (1 / W) * B * (M * t * Δ * e * S) = (M * n - w) * S * B * (t * Δ) := by
      have : 1 / W * W = 1 := by field_simp
      linear_combination ((M * n - w) * S * B * (t * Δ)) * (ψ * e * (1 / W) * hi + 1 / W * hψ + this)
    rw [l3, l4, l2, hα]; ring
  · rw [e2, e3]; have := mul_lt_mul_of_pos_right g2 W0; linarith
  · rw [e2, e3, sσ]; have l1 := mul_lt_mul_of_pos_right g3 W0; have l2 := mul_lt_mul_of_pos_right B1 W0; linarith
  · rw [e2, e3, sσ]; linarith
  · rw [e2, e3, sσ]; linarith
  · rw [ip3]; have : 0 < b * b + -1 * -1 + a * (M * n) := by positivity
    exact this.ne'
  · rw [ip3]; ring
  · have f2 : ⟪(!₂[b, -1, a] : E), !₂[b, -1, M * n]⟫_ℝ = M * (1 + a * n) := by rw [ip3, hM]; ring
    have f3 : ⟪(!₂[b, -1, a] : E), !₂[-(b * n), n, 1]⟫_ℝ = φ * (M * (1 + a * n)) := by rw [ip3, hφ, hM]; ring
    rw [f2, f3]; have := mul_le_mul_of_nonneg_right (by linarith : -α ≤ φ) (by positivity : 0 ≤ (M * (1 + a * n)) ^ 2); linarith
  · have f2 : ⟪(!₂[b, -1, a] : E), !₂[b, -1, M * n]⟫_ℝ = M * (1 + a * n) := by rw [ip3, hM]; ring
    have f3 : ⟪(!₂[b, -1, a] : E), !₂[-(b * n), n, 1]⟫_ℝ = φ * (M * (1 + a * n)) := by rw [ip3, hφ, hM]; ring
    rw [f2, f3]; have := mul_le_mul_of_nonneg_right i5 (by positivity : 0 ≤ (M * (1 + a * n)) ^ 2); linarith
  · rw [y1]
    refine mkIn (κ := 1) (α := 1) (β := b) (γ := -(b * n)) one_ne_zero hb (by rw [ip3]; ring) (by rw [ip3]; ring) (by rw [ip3]; ring) ?_ ?_ ?_ ?_
    · have := mul_le_mul_of_nonneg_right nα hb.le; linarith
    · have : 0 ≤ max 0 φ * b := by positivity
      have : 0 < b * n := by positivity
      linarith
    · have := mul_le_mul_of_nonneg_right (by linarith : n + W * k ≤ α * B) hb.le; linarith
    · have : 0 ≤ max 0 δ * b := by positivity
      have : 0 < b * n := by positivity
      have : 0 < b * k * W * 1 := by positivity
      linarith
  · rw [y4]
    refine mkIn (κ := 1) (α := 1) (β := b * W) (γ := 0) one_ne_zero (by positivity) (by rw [ip3]; ring) (by rw [ip3, hW, hM]; ring) (by rw [ip3]; ring) ?_ ?_ ?_ ?_
    · have : 0 < α * (b * W) := by positivity
      linarith
    · positivity
    · have := mul_le_mul_of_nonneg_right (by linarith : k ≤ α * B) (by positivity : 0 ≤ b * W); linarith
    · have : 0 ≤ max 0 δ * (b * W) := by positivity
      have : 0 < b * k * W * 1 := by positivity
      linarith
  · rw [y1, pB]
    refine mkIn (κ := ψ ^ 2) (α := Δ) (β := b * S) (γ := -(b * (t * Δ))) ψ2.ne' bS (by rw [smv, ip3, hΔ]; ring) (by rw [smv, ip3, hS', hM]; ring) (by rw [smv, ip3, tΔ']; ring) ?_ ?_ ?_ ?_
    · have : b * (t * Δ) = α * (b * S) := by rw [← hα]; ring
      linarith
    · have : 0 < b * (t * Δ) := by positivity
      linarith
    · have : α * B * (b * S) = b * (t * Δ) + b * k * W * Δ := by linear_combination b * αB
      linarith
    · have : 0 < b * (t * Δ) := by positivity
      have : 0 < b * k * W * Δ := by positivity
      linarith
  · rw [y4, pE]
    have dd : -(b * ((n + T) * e)) - b * k * W * A₀ = δ * (b * Q) := by linear_combination (-b) * hδ
    refine mkIn (κ := ψ ^ 2) (α := A₀) (β := b * Q) (γ := -(b * ((n + T) * e))) ψ2.ne' bQ (by rw [smv, ip3, hA, hq, hΔ, m.hg, hR]; ring) (by rw [smv, ip3, hQ]; ring) (by rw [smv, ip3, hq, hZ, he]; ring) ?_ ?_ ?_ ?_
    · have := mul_le_mul_of_nonneg_left αE hb.le; linarith
    · have : 0 < b * ((n + T) * e) := by positivity
      linarith
    · rw [dd]; have := mul_le_mul_of_nonneg_right δβ bQ.le; linarith
    · rw [dd]; exact mul_le_mul_of_nonneg_right i7 bQ.le
  · rw [y1, y4, pB, pE]; simp only [smv, ip3]
    have l1 : ψ ^ 2 * (1 + u ^ 2) * b + ψ ^ 2 * -(b * T * u) * -1 + ψ ^ 2 * -(b * T) * (M * n) = ψ ^ 2 * (b * S) := by rw [hS', hM]; ring
    have l2 : ψ ^ 2 * q * b + ψ ^ 2 * -(b * u * (T + n)) * -1 + ψ ^ 2 * (b * (n * Z - T - n)) * (M * n) = ψ ^ 2 * (b * Q) := by rw [hQ]; ring
    have l3 : ψ ^ 2 * (1 + u ^ 2) * 1 + ψ ^ 2 * -(b * T * u) * 0 + ψ ^ 2 * -(b * T) * (b * n) = ψ ^ 2 * q := by rw [hq]; ring
    rw [l1, l2, l3]; positivity

end PathTwoInteriors
