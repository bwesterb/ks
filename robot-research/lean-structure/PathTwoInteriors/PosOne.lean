import PathTwoInteriors.NegThree

/-! # Type 14 with `T > 0`: tests on two stars (064zy1) -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PairTypes ReturnTypes SamePairTwice CycleOfBlockers

namespace PathTwoInteriors

variable {b R u a T n t M L Z w g X Δ J q j V W e : ℝ}

theorem Co.posT (m : Co R u a T n t M L Z w g X Δ J q j V W e) (u0 : 0 < u) (T0 : 0 < T) : u < a ∧ 0 < 1 - a * T ∧ 1 - a * T < 1 ∧ u < g ∧ 1 < X ∧ u * T < 1 / 4 ∧ Δ < X ∧ X < L + 1 / 4 ∧ 0 < M + a * w := by
  have R0 := m.R0
  obtain ⟨M1, L1, Z1, V1, W1, VW, A0⟩ := m.pos
  have M0 : 0 < M := by linarith
  have ua : u < a := by have := m.hT; have := mul_pos T0 A0; linarith
  have a0 : 0 < a := by linarith
  have H0 : 0 < 1 - a * T := by
    have := m.axis.1; exact pos_of_mul_pos_left (by rw [this]; positivity) A0.le
  have ug : u < g := by rw [m.hg]; linarith
  have g0 : 0 < g := by linarith
  have uT : u * T < 1 / 4 := by have := mul_lt_mul_of_pos_right ug T0; have := m.gT; linarith
  refine ⟨ua, H0, by have := mul_pos a0 T0; linarith, ug, by rw [m.hX]; have := mul_pos u0 g0; linarith, uT, ?_, ?_, ?_⟩
  · have := m.id1.1; have : 0 < M * (u * T) := by positivity
    linarith
  · rw [m.hX, m.hL, m.hg]; linarith
  · have : M + a * w = 1 + a * u + R * (1 - a * T) := by rw [m.hM, m.hw]; ring
    rw [this]; positivity

/-- `B, E` when its table is nonnegative. -/
theorem Pa.beZero (h : Pa b u a T n t) (hR : R = b ^ 2) (m : Co R u a T n t M L Z w g X Δ J q j V W e) (u0 : 0 < u) (T0 : 0 < T) (n0 : n < 0) (Δj : 0 < Δ * j) : False := by
  obtain ⟨ua, -⟩ := m.posT u0 T0
  obtain ⟨M1, L1, Z1, V1, W1, VW, A0⟩ := m.pos
  have R0 := m.R0
  have Δ0 : Δ ≠ 0 := by rintro rfl; rw [zero_mul] at Δj; exact lt_irrefl _ Δj
  have j0 : j ≠ 0 := by rintro rfl; rw [mul_zero] at Δj; exact lt_irrefl _ Δj
  obtain ⟨x, hx⟩ : ∃ x, x * j = Δ := ⟨Δ / j, div_mul_cancel₀ _ j0⟩
  have x0 : 0 < x := pos_of_mul_pos_left (a := x) (b := j ^ 2) (by have : x * j ^ 2 = Δ * j := by rw [← hx]; ring
                                                                   rw [this]; exact Δj) (by positivity)
  have a0 : 0 < a := by linarith
  have i1 : 0 < 1 / u := by positivity
  have i2 : 0 < 1 / a := by positivity
  have i3 : 0 < (1 - R * (n * T)) / u := div_pos (by have : 0 < R * (-n * T) := mul_pos R0 (mul_pos (by linarith) T0)
                                                     linarith) u0
  have i4 : 0 < W * x := by have : 0 < W := by linarith
                            positivity
  exact h.be' hR m u0.ne' Δ0 j0 hx (1 / u + x + 1 / a) 0 ((1 - R * (n * T)) / u + -n + W * x + 1 / a) 0 (by linarith) (by linarith) le_rfl ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩ ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩ (by rw [zero_mul]; exact one_pos) (by rw [zero_mul]; linarith) (by rw [zero_mul]; linarith) (by rw [zero_mul]; linarith)

/-- 064zy1 §1, `J > 0`. -/
theorem Pa.posA (h : Pa b u a T n t) (hR : R = b ^ 2) (m : Co R u a T n t M L Z w g X Δ J q j V W e) (u0 : 0 < u) (T0 : 0 < T) (n0 : n < 0) (Δ0 : 0 < Δ) (J0 : 0 < J) : False := by
  obtain ⟨ua, H0, H1, ug, X1, uT, ΔX, XL, Ma⟩ := m.posT u0 T0
  obtain ⟨M1, L1, Z1, V1, W1, VW, A0⟩ := m.pos
  have R0 := m.R0
  have L0 : 0 < L := by linarith
  have Z0 : 0 < Z := by linarith
  have W0 : 0 < W := by linarith
  have g0 : 0 < g := by linarith
  have p0 : 0 < -n := by linarith
  rcases lt_or_ge w (M * n) with c | c
  · refine h.beZero hR m u0 T0 n0 (mul_pos Δ0 ?_)
    have : j = u * Δ + L * (M * n - w) := by rw [m.hj, m.hΔ, m.hL, m.hw]; ring
    have : 0 < L * (M * n - w) := mul_pos L0 (by linarith)
    have : 0 < u * Δ := by positivity
    linarith
  · have qL : L < q := by rw [m.hq]; have : 0 < R * (-n * T) := by positivity
                          linarith
    have q0 : 0 < q := by linarith
    have ΔL : Δ ≤ L := by rw [m.hΔ, m.hL, m.hw]; have : 0 < u * (R * T) := by positivity
                          linarith
    obtain ⟨c', xC, yC, xE, yE, A⟩ := m.entries q0.ne' Δ0.ne' J0.ne'
    obtain ⟨e1, e2, e3, e4, -⟩ := m.adId A
    have c0 : 0 ≤ -c' := by
      by_contra cc; push Not at cc
      have := mul_pos (by linarith : 0 < c') J0; have := A.hc; linarith
    have yB : 0 ≤ -(T * c') := by have := mul_nonneg T0.le c0; linarith
    have yBC : -(T * c') < yC := by have := pos_of_mul_pos_left (a := yC + T * c') (by rw [e2]; exact Z0) J0.le; linarith
    have xC1 : 1 < xC := by
      refine lt_of_mul_lt_mul_right (?_ : _ * Δ < _ * Δ) Δ0.le; rw [A.hxC, m.id1.2.2.1]; have : 0 < R * (T * g) := by positivity
      linarith
    have xCy : xC ≤ yC := by
      refine le_of_mul_le_mul_right (?_ : _ * Δ ≤ _ * Δ) Δ0; rw [A.hxC, A.hyC]
      have : 0 ≤ -c' * (L * g) := by positivity
      linarith
    have xE0 : 0 < xE := pos_of_mul_pos_left (by rw [A.hxE]; have : 0 < -n * u * Z := by positivity
                                                 linarith) q0.le
    have xEC : xE ≤ xC := by
      refine le_of_mul_le_mul_right (?_ : _ * (q * Δ) ≤ _ * (q * Δ)) (by positivity)
      have l1 : xE * (q * Δ) = -n * u * (Δ * Z) := by linear_combination Δ * A.hxE
      have l2 : xC * (q * Δ) = q * Z := by linear_combination q * A.hxC
      have l3 : -n * u < 1 := by
        have := m.hJ; have l4 : -n * u ≤ M * (-n * u) := le_mul_of_one_le_left (by positivity) M1.le
        linarith
      have l5 := mul_lt_mul_of_pos_right l3 (by positivity : 0 < Δ * Z)
      have l6 := mul_le_mul_of_nonneg_right (by linarith : Δ ≤ q) Z0.le
      rw [l1, l2]; linarith
    have B1 : 0 < Z + L * c' ^ 2 := by positivity
    have pE : R * (-yE * yC) < Z + L * c' ^ 2 := by
      have i4 : 0 < (Z + L * c' ^ 2 + R * (yC * yE)) * (q * J ^ 2) := by rw [e4]; positivity
      have := pos_of_mul_pos_left i4 (by positivity); linarith
    have j1 := le_max_left 0 (-yE); have j2 := le_max_right 0 (-yE)
    have c22 : R * (max 0 (-yE) * yC) < Z + L * c' ^ 2 := mxl (by rw [zero_mul, mul_zero]; exact B1) pE
    have yEC : yE ≤ yC := by
      have l1 : (yE + T * c') * (q * J) ≤ (yC + T * c') * (q * J) := by
        have l2 : (yC + T * c') * (q * J) = q * Z := by linear_combination q * e2
        have l3 : q * Z - -(n * Z * j) = (L + M * L * n ^ 2) * Z := by rw [m.hj, m.hq]; ring
        have : 0 < (L + M * L * n ^ 2) * Z := by have : 0 < M := by linarith
                                                 positivity
        rw [e3, l2]; linarith
      have := le_of_mul_le_mul_right l1 (by positivity); linarith
    have c21 : R * (max 0 (-yE) * xC) < Z + L * c' ^ 2 := lt_of_le_of_lt (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left xCy j1) R0.le) c22
    exact h.ad' hR m A.hc A.hxC A.hyC A.hxE A.hyE A.q0 A.Δ0 A.J0 xC 0 yC (max 0 (-yE)) (by linarith) (by linarith) le_rfl ⟨by linarith, by linarith⟩ ⟨⟨by linarith, le_rfl⟩, by linarith, le_rfl⟩ ⟨⟨by linarith, xEC⟩, by linarith, yEC⟩ ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩ (by rw [zero_mul, mul_zero]; exact Z0) (by rw [zero_mul, mul_zero]; exact B1) c21 c22

/-- `C, D` for `n < 0`, `Δ < 0`, `t < 0`. -/
theorem Pa.posB (h : Pa b u a T n t) (hR : R = b ^ 2) (m : Co R u a T n t M L Z w g X Δ J q j V W e) (u0 : 0 < u) (T0 : 0 < T) (n0 : n < 0) (Δ0 : Δ < 0) (t0 : t < 0) : False := by
  obtain ⟨ua, H0, H1, ug, X1, uT, ΔX, XL, Ma⟩ := m.posT u0 T0
  obtain ⟨M1, L1, Z1, V1, W1, VW, A0⟩ := m.pos
  have R0 := m.R0
  have M0 : 0 < M := by linarith
  have W0 : 0 < W := by linarith
  have g0 : 0 < g := by linarith
  have a0 : 0 < a := by linarith
  have p0 : 0 < -n := by linarith
  have w0 : w < 0 := by
    by_contra c; push Not at c; have := mul_nonneg u0.le c; have := m.hΔ; linarith
  have tΔ : 0 < n * X + T := by rw [← m.ht]; exact mul_pos_of_neg_of_neg t0 Δ0
  have nT : -n < T := by have := mul_lt_mul_of_pos_left X1 p0; linarith
  have G0 : w - M * n < 0 := by
    have l1 := m.id1.2.2.2.2.1
    have l2 : (w - M * n) * X < 0 := by rw [l1]; have := mul_pos M0 tΔ; have := mul_pos g0 (neg_pos.2 Δ0); linarith
    by_contra c; push Not at c; have := mul_nonneg c (by linarith : 0 ≤ X); linarith
  have h0 : 0 < 1 + a * n := by have := mul_lt_mul_of_pos_left nT a0; linarith
  have e0 : 0 < e := by rw [m.he]; have := mul_pos_of_neg_of_neg n0 w0; linarith
  obtain ⟨y, hy⟩ := rec1 G0.ne
  obtain ⟨z, hz⟩ := rec1 (by positivity : M * (1 + a * n) ≠ 0)
  obtain ⟨σ, hσ'⟩ := rec1 (by have : 0 < -t := by linarith
                              positivity : R * M * -t ≠ 0)
  have σ0 : 0 < σ := rpos hσ' (by have : 0 < -t := by linarith
                                  positivity)
  have y0 := rneg hy G0
  have z0 := rpos hz (by positivity)
  have Wσ : 0 < W * σ := by positivity
  have ae : n + W * y = e * y := by rw [m.hW, m.he]; linear_combination (-n) * hy
  have α0 : n + W * y < 0 := by rw [ae]; exact mul_neg_of_pos_of_neg e0 y0
  have β0 : 0 < R * g * W * σ * -y := by have : 0 < -y := by linarith
                                         positivity
  have f0 : 0 < a * W * z := by positivity
  have B0 : 0 < 1 + R * M * W * σ ^ 2 := by positivity
  exact h.cd' hR m (by linarith) hy hz 0 (-n + -(n + W * y) + a * W * z) 0 (-n + W * σ + σ + -(n + W * y) + R * g * W * σ * -y + a * W * z) le_rfl le_rfl (by linarith) ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩ ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    (by rw [mul_zero, mul_zero]; exact one_pos) (by rw [mul_zero, mul_zero]; exact B0) (by rw [mul_zero, mul_zero]; exact B0) (by rw [mul_zero, mul_zero]; exact B0)

/-- `C, E` for `n < 0`, `Δ < 0 < t`, `0 <= j`: otherwise (2). -/
theorem Pa.posC (h : Pa b u a T n t) (hR : R = b ^ 2) (m : Co R u a T n t M L Z w g X Δ J q j V W e) (u0 : 0 < u) (T0 : 0 < T) (n0 : n < 0) (Δ0 : Δ < 0) (t0 : 0 < t) (j0 : 0 ≤ j) : R * -n < u := by
  by_contra cc; push Not at cc
  obtain ⟨ua, H0, H1, ug, X1, uT, ΔX, XL, Ma⟩ := m.posT u0 T0
  obtain ⟨M1, L1, Z1, V1, W1, VW, A0⟩ := m.pos
  have R0 := m.R0
  have M0 : 0 < M := by linarith
  have L0 : 0 < L := by linarith
  have W0 : 0 < W := by linarith
  have g0 : 0 < g := by linarith
  have a0 : 0 < a := by linarith
  have p0 : 0 < -n := by linarith
  have w0 : w < 0 := by
    by_contra c; push Not at c; have := mul_nonneg u0.le c; have := m.hΔ; linarith
  have G0 : w - M * n < 0 := by
    have l1 : L * (w - M * n) = u * Δ - j := by rw [m.hj, m.hΔ, m.hL, m.hw]; ring
    have l2 := mul_pos u0 (neg_pos.2 Δ0)
    by_contra c; push Not at c; have := mul_nonneg L0.le c; linarith
  have nT : -n < T := by
    refine lt_of_mul_lt_mul_left (?_ : M * _ < M * _) M0.le
    have := m.hw; have hM := m.hM; have : M * T = T + R * T := by rw [hM]; ring
    linarith
  have h0 : 0 < 1 + a * n := by have := mul_lt_mul_of_pos_left nT a0; linarith
  have e1 : 1 < e := by rw [m.he]; have := mul_pos_of_neg_of_neg n0 w0; linarith
  have Mn : M * n < 0 := mul_neg_of_pos_of_neg M0 n0
  obtain ⟨x, hx⟩ := rec1 Mn.ne
  obtain ⟨y, hy⟩ := rec1 (by positivity : M * e ≠ 0)
  obtain ⟨z, hz⟩ := rec1 (by linarith : M * n - a < 0).ne
  have x0 := rneg hx Mn
  have y0 := rpos hy (by positivity)
  have z0 := rneg hz (by linarith)
  have hW := m.hW
  have a1 : -n + w * W * y = (w - M * n) * y := by rw [m.hW]; rw [m.he] at hy; linear_combination n * hy
  have a2 : -n + W * z = (1 + a * n) * z := by rw [m.hW]; linear_combination n * hz
  have α0 : -n + w * W * y < 0 := by rw [a1]; exact mul_neg_of_neg_of_pos G0 y0
  have r0 : -n + W * z < 0 := by rw [a2]; exact mul_neg_of_pos_of_neg h0 z0
  have b1 : x ≤ -n + w * W * y := by
    have : -n + w * W * y - x = -x * (W * M * y) := by rw [m.he] at hy; linear_combination n * hx + (W * x) * hy + x * hW - (w * W * y) * hx
    have : 0 < -x * (W * M * y) := mul_pos (by linarith) (by positivity)
    linarith
  have b2 : x ≤ -n + W * z := by
    have : -n + W * z - x = -x * (a * W * -z) := by linear_combination n * hx + (W * x) * hz + x * hW - (W * z) * hx
    have : 0 < -x * (a * W * -z) := mul_pos (by linarith) (mul_pos (by positivity) (by linarith))
    linarith
  have B3 : 0 < u * W * (M * y) := by positivity
  have Rt : R * t ≤ -n := by
    by_contra c; push Not at c
    have := mul_pos (by linarith : 0 < R * t + n) (neg_pos.2 Δ0)
    have := m.id1.2.2.2.2.2.1; rw [← m.ht] at this; linarith
  have Rt0 : 0 < R * t := by positivity
  have c22 : -x * (-n + u * W * (M * y)) < V := by
    refine lt_of_mul_lt_mul_right (?_ : _ * -(M * n) < _ * -(M * n)) (by linarith)
    have l1 : -x * (-n + u * W * (M * y)) * -(M * n) = -n + u * W * (M * y) := by linear_combination (-n + u * W * (M * y)) * hx
    have l2 : V * -(M * n) = -n + W * (R * -n) := by rw [m.hV, m.hW, m.hM]; ring
    have l3 : M * y < 1 := by
      refine lt_of_mul_lt_mul_right (?_ : _ * e < _ * e) (by linarith); linarith
    have l4 := mul_lt_mul_of_pos_left l3 u0
    have l5 := mul_lt_mul_of_pos_left (lt_of_lt_of_le l4 (by linarith : u * 1 ≤ R * -n)) W0
    rw [l1, l2]; linarith
  exact h.ce' hR m hx hy hz 0 (-x) (-n + u * W * (M * y)) (-x) le_rfl (by linarith) (by linarith) ⟨⟨by linarith, x0.le⟩, by linarith, by linarith⟩ ⟨⟨by linarith, α0.le⟩, by linarith, le_rfl⟩ ⟨by linarith, by linarith⟩ ⟨⟨by linarith, r0.le⟩, by linarith, by linarith⟩ (by rw [mul_zero, mul_zero]; exact one_pos) c22 (by rw [mul_zero]; linarith) c22

end PathTwoInteriors
