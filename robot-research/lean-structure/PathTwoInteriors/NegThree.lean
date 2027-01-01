import PathTwoInteriors.NegTwo

/-! # Type 14 with `T < 0`, `g < 0` (064zzf1) -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PairTypes ReturnTypes SamePairTwice CycleOfBlockers

namespace PathTwoInteriors

variable {b R u a T n t M L Z w g X Δ J q j V W e : ℝ}

theorem Co.neg2 (m : Co R u a T n t M L Z w g X Δ J q j V W e) (u0 : 0 < u) (T0 : T < 0) (g0 : g < 0) : a < 0 ∧ 0 < 1 - a * T ∧ 1 - a * T < 1 ∧ -g ≤ 1 / 2 ∧ X < 1 ∧ 1 < Δ ∧ Δ < Z ∧ T ^ 2 + 1 / 2 ≤ L ∧ M * u < w ∧ Z < M * L := by
  obtain ⟨uw, X0, XΔ, ΔL, Xa, au, uMw, ML⟩ := m.neg u0 T0 g0.ne
  have R0 := m.R0
  obtain ⟨ax1, ax2, ax3⟩ := m.axis
  have a0 : a < 0 := by
    by_contra c; push Not at c
    have : 0 ≤ a * -T := mul_nonneg c (by linarith)
    have : 0 ≤ a * (1 - a * T) := mul_nonneg c (by linarith)
    linarith
  have H0 : 0 < 1 - a * T := by
    by_contra c; push Not at c
    have := mul_nonneg_of_nonpos_of_nonpos a0.le c; linarith
  have gT := m.gT
  have gv : -g < -T := by rw [m.hg]; linarith
  have v0 : 0 < -g := by linarith
  have gg : g ^ 2 ≤ 1 / 4 := by have := mul_lt_mul_of_pos_left gv v0; linarith
  have v2 : -g ≤ 1 / 2 := by have := sq_nonneg (g + 1 / 2 + 0); by_contra c; push Not at c; have := mul_lt_mul c c.le (by norm_num) (by linarith); linarith
  have L2 : T ^ 2 + 1 / 2 ≤ L := by
    have e : L - T ^ 2 = 1 - 2 * (g * T) + g ^ 2 := by rw [m.hL, m.hg]; ring
    have := sq_nonneg g; linarith
  refine ⟨a0, H0, by have := mul_pos_of_neg_of_neg a0 T0; linarith, v2, ?_, ?_, ?_, L2, ?_, ?_⟩
  · rw [m.hX]; have := mul_pos u0 v0; linarith
  · rw [m.hΔ]; have := mul_pos u0 (u0.trans uw); linarith
  · have := m.id1.2.2.1; have := mul_pos R0 (mul_pos_of_neg_of_neg T0 g0); linarith
  · rw [m.hM, m.hw]; have := mul_pos R0 v0; rw [m.hg] at this; linarith
  · rw [m.hZ, m.hM]; have := mul_le_mul_of_nonneg_left L2 R0.le; linarith

theorem sqlt {x y : ℝ} (y0 : 0 ≤ y) (h : x ^ 2 < y ^ 2) : x < y := lt_of_pow_lt_pow_left₀ 2 y0 h

/-- `C, E`: otherwise `M n V <= -R t`. -/
theorem Pa.ceB (h : Pa b u a T n t) (hR : R = b ^ 2) (m : Co R u a T n t M L Z w g X Δ J q j V W e) (u0 : 0 < u) (T0 : T < 0) (g0 : g < 0) (n0 : 0 < n) (j0 : j < 0) : M * n * V ≤ -(R * t) := by
  by_contra cc; push Not at cc
  obtain ⟨uw, X0, XΔ, ΔL, Xa, au, uMw, ML⟩ := m.neg u0 T0 g0.ne
  obtain ⟨a0, H0, H1, v2, X1, Δ1, ΔZ, L2, Mu, ZM⟩ := m.neg2 u0 T0 g0
  obtain ⟨M1, L1, Z1, V1, W1, VW, A0⟩ := m.pos
  have R0 := m.R0
  have M0 : 0 < M := by linarith
  have W0 : 0 < W := by linarith
  have V0 : 0 < V := by linarith
  have Δ0 : 0 < Δ := by linarith
  have w0 : 0 < w := by linarith
  have Xp : 0 < X := by linarith
  have e0 : 0 < e := by rw [m.he]; positivity
  have kk : 0 < M * n - a := by have := mul_pos M0 n0; linarith
  obtain ⟨x, hx⟩ := rec1 (by positivity : M * n ≠ 0)
  obtain ⟨y, hy⟩ := rec1 (by positivity : M * e ≠ 0)
  obtain ⟨z, hz⟩ := rec1 kk.ne'
  have x0 := rpos hx (by positivity)
  have y0 := rpos hy (by positivity)
  have z0 := rpos hz kk
  have xn : M * (n * x) = 1 := by linarith
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = -(R * t) := ⟨_, rfl⟩
  have j' := m.id1.2.2.2.2.2.1
  rw [← m.ht] at j'
  have nτ : n < τ := by refine lt_of_mul_lt_mul_right (?_ : _ * Δ < _ * Δ) Δ0.le; rw [hτ]; linarith
  have τ0 : 0 < τ := n0.trans nτ
  have uτ : τ * u < 1 := by
    refine lt_of_mul_lt_mul_right (?_ : _ * Δ < _ * Δ) Δ0.le
    have e1 : τ * u * Δ = R * u * (-T) - R * u * (n * X) := by rw [hτ]; linear_combination (-(R * u)) * m.ht
    have : 0 < R * u * (n * X) := by positivity
    rw [e1, one_mul, m.hΔ, m.hw]; have := sq_nonneg u; linarith
  have τx : τ * x < V := by rw [← hτ] at cc; have := mul_lt_mul_of_pos_right cc x0; have e1 : M * n * V * x = V := by linear_combination V * xn
                            linarith
  have p1 : M * ((n - w * W * y) * x) < 1 := by
    have : 1 - M * ((n - w * W * y) * x) = M * w * W * y * x := by linear_combination (-1 : ℝ) * xn
    have : 0 < M * w * W * y * x := by positivity
    linarith
  have p2 : M * ((n - W * z) * x) < 1 := by
    have : 1 - M * ((n - W * z) * x) = M * W * z * x := by linear_combination (-1 : ℝ) * xn
    have : 0 < M * W * z * x := by positivity
    linarith
  have hW := m.hW
  have b1 : -n + w * W * y ≤ x := by
    have : x - (-n + w * W * y) = x * (W * M * y) := by rw [m.he] at hy; linear_combination (-(n + w*W*y*0)) * hx + (-(W * x)) * hy + (-x) * hW + (w * W * y) * hx
    have : 0 < x * (W * M * y) := by positivity
    linarith
  have b2 : -n + W * z ≤ x := by
    have : x - (-n + W * z) = x * (-a * W * z) := by linear_combination (-n) * hx + (-(W * x)) * hz + (-x) * hW + (W * z) * hx
    have : 0 < x * (-a * W * z) := by have : 0 < -a := by linarith
                                      positivity
    linarith
  have b3 : -n + u * W * (M * y) ≤ u := by
    have : u - (-n + u * W * (M * y)) = (M * y) * (n * (1 + u * w) + n ^ 2 * (w - M * u)) := by rw [m.he] at hy; linear_combination (-(u + n)) * hy + (-(u * (M * y))) * hW
    have : 0 < (M * y) * (n * (1 + u * w) + n ^ 2 * (w - M * u)) := by have : 0 < w - M * u := by linarith
                                                                       positivity
    linarith
  have B1 : 0 < w * W * y := by positivity
  have B2 : 0 < W * z := by positivity
  have B3 : 0 < u * W * (M * y) := by positivity
  have j1 := le_max_left 0 (max (n - w * W * y) (n - W * z)); have j2 := le_max_right 0 (max (n - w * W * y) (n - W * z)); have j3 := le_max_left (n - w * W * y) (n - W * z); have j4 := le_max_right (n - w * W * y) (n - W * z)
  have k1 := le_max_left u x; have k2 := le_max_right u x
  have nn : max 0 (max (n - w * W * y) (n - W * z)) ≤ τ := max_le τ0.le (max_le (by linarith) (by linarith))
  have c22 : 1 * (τ * max u x) < V := mxr (by linarith) (by linarith)
  have l0 : 0 ≤ max u x := by linarith
  refine h.ce' hR m hx hy hz x (max 0 (max (n - w * W * y) (n - W * z))) (max u x) τ x0.le l0 j1 ⟨⟨by linarith, le_rfl⟩, by linarith, by linarith⟩ ⟨⟨by linarith, b1⟩, by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨⟨by linarith, b2⟩, by linarith, by linarith⟩ ?_ ?_ τx (by linarith)
  · exact mxl (by rw [zero_mul, mul_zero]; exact one_pos) (mxl p1 p2)
  · have := mul_le_mul_of_nonneg_right nn l0; linarith

/-- The order of the entries of `A` and the axis in `C, D` for `g < 0`. -/
theorem Co.ord (m : Co R u a T n t M L Z w g X Δ J q j V W e) (u0 : 0 < u) (T0 : T < 0) (g0 : g < 0) (t0 : t < 0) (z0 : 0 < w - M * n) (h0 : 0 < 1 + a * n) {σ y z : ℝ} (hσ : σ * (R * M * t) = -1) (hy : y * (w - M * n) = 1) (hz : z * (M * (1 + a * n)) = 1) :
    0 < σ ∧ 0 < y ∧ 0 < z ∧ n + W * y + R * g * W * σ * y ≤ n + W * y ∧ n - a * W * z ≤ n + W * y + R * g * W * σ * y ∧ n ≤ n - a * W * z := by
  obtain ⟨uw, X0, XΔ, ΔL, Xa, au, uMw, ML⟩ := m.neg u0 T0 g0.ne
  obtain ⟨a0, -⟩ := m.neg2 u0 T0 g0
  obtain ⟨M1, L1, Z1, V1, W1, VW, A0⟩ := m.pos
  have R0 := m.R0
  have M0 : 0 < M := by linarith
  have W0 : 0 < W := by linarith
  have Δ0 : 0 < Δ := by linarith
  have σ0 : 0 < σ := rpos (K := R * M * -t) (by linarith) (by have : 0 < -t := by linarith
                                                              positivity)
  have y0 := rpos hy z0
  have z1 := rpos hz (by positivity)
  obtain ⟨D, hD⟩ : ∃ D, D = -(t * Δ) := ⟨_, rfl⟩
  have D0 : 0 < D := by rw [hD]; have := mul_pos (neg_pos.2 t0) Δ0; linarith
  have D' : D = -T - n * X := by rw [hD, m.ht]; ring
  obtain ⟨k, hk⟩ := rec1 (by positivity : M * D ≠ 0)
  have k0 := rpos hk (by positivity)
  have zX : (w - M * n) * X = M * D + g * Δ := by rw [m.id1.2.2.2.2.1, D']; ring
  have eR : R * σ = k * Δ := by refine mul_right_cancel₀ (by positivity : M * D ≠ 0) ?_; rw [hD] at hk ⊢; linear_combination (-Δ) * hσ - Δ * hk
  have eβ : n + W * y + R * g * W * σ * y = n + W * X * k := by
    have : y + R * g * σ * y = X * k := by
      have e1 : y + R * g * σ * y = y * (1 + g * (R * σ)) := by ring
      rw [e1, eR]; linear_combination y * (-hk) + y * k * (-zX) + X * k * hy
    linear_combination W * this
  refine ⟨σ0, y0, z1, ?_, ?_, ?_⟩
  · have : 0 < R * -g * W * σ * y := by have : 0 < -g := by linarith
                                        positivity
    linarith
  · have e1 : W * X * k + a * W * z = W * M * k * z * (X - a * T) := by
      rw [D'] at hk; linear_combination (-(W * X * k)) * hz + (-(a * W * z)) * hk
    have : 0 < W * M * k * z * (X - a * T) := by positivity
    linarith
  · have : 0 < -a * W * z := by have : 0 < -a := by linarith
                                positivity
    linarith

set_option maxHeartbeats 1600000 in
/-- **`n > 0`** (064zzf1 §1). -/
theorem Pa.negNegPos (h : Pa b u a T n t) (hR : R = b ^ 2) (m : Co R u a T n t M L Z w g X Δ J q j V W e) (u0 : 0 < u) (T0 : T < 0) (g0 : g < 0) (n0 : 0 < n) (j0 : j < 0) : False := by
  have one := h.ceB hR m u0 T0 g0 n0 j0
  obtain ⟨uw, X0, XΔ, ΔL, Xa, au, uMw, ML⟩ := m.neg u0 T0 g0.ne
  obtain ⟨a0, H0, H1, v2, X1, Δ1, ΔZ, L2, Mu, ZM⟩ := m.neg2 u0 T0 g0
  obtain ⟨M1, L1, Z1, V1, W1, VW, A0⟩ := m.pos
  have R0 := m.R0
  have M0 : 0 < M := by linarith
  have L0 : 0 < L := by linarith
  have Z0 : 0 < Z := by linarith
  have W0 : 0 < W := by linarith
  have V0 : 0 < V := by linarith
  have Δ0 : 0 < Δ := by linarith
  have w0 : 0 < w := by linarith
  have Xp : 0 < X := by linarith
  have d0 : 0 < -T := by linarith
  have v0 : 0 < -g := by linarith
  have J1 : 1 < J := by rw [m.hJ]; have : 0 < M * n * u := by positivity
                        linarith
  have J0 : 0 < J := by linarith
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = -(R * t) := ⟨_, rfl⟩
  rw [← hτ] at one
  have Mn : 0 < M * n := by positivity
  have nV : M * n ≤ M * n * V := le_mul_of_one_le_right Mn.le V1.le
  have τ0 : 0 < τ := by linarith
  have t0 : t < 0 := by by_contra c; push Not at c; have := mul_nonneg R0.le c; linarith
  have hj := m.hj
  have Lj : M * n ≤ M * L * n := by have := mul_le_mul_of_nonneg_left L1 Mn.le; linarith
  have Rdw : R * -T < w := by rw [m.hw]; linarith
  have z0 : 0 < w - M * n := by linarith
  have nd : n < -T := by
    refine lt_of_mul_lt_mul_left (?_ : R * _ < R * _) R0.le
    have : R * n < M * n := mul_lt_mul_of_pos_right (by rw [m.hM]; linarith) n0
    linarith
  have h0 : 0 < 1 + a * n := by have := mul_lt_mul_of_pos_left nd (neg_pos.2 a0); linarith
  obtain ⟨y, hy⟩ := rec1 z0.ne'
  obtain ⟨z, hz⟩ := rec1 (by positivity : M * (1 + a * n) ≠ 0)
  obtain ⟨σ, hσ'⟩ := rec1 (by positivity : M * τ ≠ 0)
  have hσ : σ * (R * M * t) = -1 := by rw [hτ] at hσ'; linarith
  obtain ⟨σ0, y0, z1, o1, o2, o3⟩ := m.ord u0 T0 g0 t0 z0 h0 hσ hy hz
  have B0 : 0 < 1 + R * M * W * σ ^ 2 := by positivity
  have nW : n ≤ n + W * y := by have := mul_pos W0 y0; linarith
  have two : 1 + R * M * W * σ ^ 2 ≤ M * (σ * (n + W * y)) := by
    by_contra c; push Not at c
    have l0 : 0 ≤ n + W * y := by linarith
    refine h.cd' hR m hσ hy hz (n + W * y) 0 (n + W * y) σ l0 l0 le_rfl ⟨⟨by linarith, nW⟩, ?_, by have := mul_pos W0 σ0; linarith⟩ ⟨⟨by linarith, le_rfl⟩, by linarith, o1⟩ ⟨le_rfl, by linarith⟩ ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩ (by rw [zero_mul, mul_zero]; exact one_pos) (by rw [zero_mul, mul_zero]; exact B0) c c
    have e1 : n - W * σ + σ = n * (σ * (M * τ) - M * n * σ) := by rw [hσ', m.hW]; ring
    have e2 := mul_le_mul_of_nonneg_left (by linarith : M * n ≤ τ) σ0.le
    have e3 : σ * τ ≤ σ * (M * τ) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left τ0.le M1.le) σ0.le
    have : 0 ≤ n * (σ * (M * τ) - M * n * σ) := mul_nonneg n0.le (by linarith)
    linarith
  -- (2)
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = w - M * n := ⟨_, rfl⟩
  rw [← hζ] at hy z0
  have B2 : 4 * (R * ζ) ^ 2 ≤ M ^ 2 * W := by
    have i1 : R * ζ * (τ + W * (M * σ)) ≤ M * W := by
      have l1 := mul_le_mul_of_nonneg_left two (by positivity : 0 ≤ M * τ * ζ)
      have l2 : M * τ * ζ * (1 + R * M * W * σ ^ 2) = M * τ * ζ + R * M * W * σ * ζ := by linear_combination (ζ * R * M * W * σ) * hσ'
      have l3 : M * τ * ζ * (M * (σ * (n + W * y))) = M * n * ζ + M * W := by linear_combination (M * ζ * (n + W * y)) * hσ' + (M * W) * hy
      have l4 : M * n * ζ ≤ τ * ζ := mul_le_mul_of_nonneg_right (by linarith) z0.le
      have hM := m.hM
      have l5 : R * ζ * (τ + W * (M * σ)) = M * τ * ζ + R * M * W * σ * ζ - τ * ζ := by linear_combination (-(ζ * τ)) * hM
      linarith
    have i2 : 4 * W ≤ (τ + W * (M * σ)) ^ 2 := by
      have := sq_nonneg (τ - W * (M * σ)); have e : τ * (W * (M * σ)) = W := by linear_combination W * hσ'
      linarith
    have i3 : (R * ζ * (τ + W * (M * σ))) ^ 2 ≤ (M * W) ^ 2 := pow_le_pow_left₀ (by positivity) i1 2
    have i4 := mul_le_mul_of_nonneg_left i2 (by positivity : 0 ≤ (R * ζ) ^ 2)
    refine le_of_mul_le_mul_right (?_ : _ * W ≤ _ * W) W0; linarith
  -- (3)
  have q0 : 0 < q := by rw [m.hq]; have : 0 < R * (n * -T) := by positivity
                        linarith
  obtain ⟨c, xC, yC, xE, yE, A⟩ := m.entries q0.ne' Δ0.ne' J0.ne'
  obtain ⟨e1, e2, e3, -, -⟩ := m.adId A
  obtain ⟨s, hs⟩ : ∃ s, s = -c := ⟨_, rfl⟩
  have sJ : s * J = ζ := by rw [hs, hζ]; linear_combination (-1 : ℝ) * A.hc
  have s0 : 0 < s := pos_of_mul_pos_left (by rw [sJ]; exact z0) J0.le
  have sz : s ≤ ζ := by rw [← sJ]; exact le_mul_of_one_le_right s0.le J1.le
  have c2 : c ^ 2 = s ^ 2 := by rw [hs]; ring
  have xC1 : 1 < xC := by refine lt_of_mul_lt_mul_right (?_ : _ * Δ < _ * Δ) Δ0.le; rw [A.hxC]; linarith
  have three : Δ * (Z + L * s ^ 2) ≤ R * -T * s * Z := by
    by_contra cc; push Not at cc
    have c22 : R * (-T * s * xC) < Z + L * c ^ 2 := by
      refine lt_of_mul_lt_mul_right (?_ : _ * Δ < _ * Δ) Δ0.le; rw [c2]
      have : R * (-T * s * xC) * Δ = R * -T * s * Z := by linear_combination (R * -T * s) * A.hxC
      linarith
    have yBC : -(T * c) < yC := by have := pos_of_mul_pos_left (a := yC + T * c) (by rw [e2]; exact Z0) J0.le; linarith
    have yBE : -(T * c) < yE := by
      have i0 : 0 < n * Z * -j := mul_pos (by positivity) (by linarith)
      have i1 : 0 < (yE + T * c) * (q * J) := by rw [e3]; linarith
      have := pos_of_mul_pos_left i1 (by positivity); linarith
    have yB : -(T * c) = -(-T * s) := by rw [hs]; ring
    have ds : 0 < -T * s := by positivity
    have yCx : yC ≤ xC := by
      refine le_of_mul_le_mul_right (?_ : _ * Δ ≤ _ * Δ) Δ0; rw [A.hxC, A.hyC]
      have : 0 < s * L * -g := by positivity
      rw [hs] at this; linarith
    have yE0 : yE < 0 := by
      refine lt_of_mul_lt_mul_right (?_ : _ * q < 0 * q) q0.le; rw [A.hyE, zero_mul]
      have : 0 < n * u * Z := by positivity
      have : 0 < s * L * (-T - n) := mul_pos (by positivity) (by linarith)
      rw [hs] at this; linarith
    obtain ⟨N, hN⟩ : ∃ N, N = -xE := ⟨_, rfl⟩
    have Nq : N * q = n * u * Z := by rw [hN]; linear_combination (-1 : ℝ) * A.hxE
    have N0 : 0 < N := pos_of_mul_pos_left (by rw [Nq]; positivity) q0.le
    have c11 : R * (N * xC) < Z := by
      refine lt_of_mul_lt_mul_right (?_ : _ * (q * Δ) < _ * (q * Δ)) (by positivity)
      have l1 : R * (N * xC) * (q * Δ) = R * (N * q) * (xC * Δ) := by ring
      have l2 := m.id1.2.2.2.1
      have l3 : 0 < L * (Δ - R * (n * g)) := mul_pos L0 (by have : 0 < R * (n * -g) := (by positivity); linarith)
      have l4 := mul_pos Z0 l3
      rw [l1, Nq, A.hxC]; rw [← l2] at l4; linarith
    have Lc : 0 ≤ L * c ^ 2 := by positivity
    exact h.ad' hR m A.hc A.hxC A.hyC A.hxE A.hyE A.q0 A.Δ0 A.J0 xC N xC (-T * s) (by linarith) (by linarith) N0.le ⟨by linarith, by linarith⟩ ⟨⟨by linarith, le_rfl⟩, by linarith, yCx⟩ ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩ ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩ c11 (by linarith) c22 c22
  have gT := m.gT
  have ZΔ : Z = Δ + R * (T * g) := m.id1.2.2.1
  -- `R > 3`
  have R3 : 3 < R := by
    by_contra c'; push Not at c'
    have i1 : 4 * L * Δ ^ 2 ≤ (R * -T) ^ 2 * Z := by
      have l1 : (Δ * (Z + L * s ^ 2)) ^ 2 ≤ (R * -T * s * Z) ^ 2 := pow_le_pow_left₀ (by positivity) three 2
      have l2 : 4 * (Z * (L * s ^ 2)) ≤ (Z + L * s ^ 2) ^ 2 := by have := sq_nonneg (Z - L * s ^ 2); linarith
      have l3 := mul_le_mul_of_nonneg_left l2 (sq_nonneg Δ)
      refine le_of_mul_le_mul_right (?_ : _ * (Z * s ^ 2) ≤ _ * (Z * s ^ 2)) (by positivity); linarith
    have i2 : T ^ 2 ≤ u * -T + 1 / 4 := by have : T ^ 2 = u * -T + g * T := by rw [m.hg]; ring
                                           linarith
    have i3 : R * (u * -T) = Δ - L := by rw [m.hΔ, m.hL, m.hw]; ring
    have i4 : (R * -T) ^ 2 ≤ 3 * Δ - 3 / 4 := by
      have l1 := mul_le_mul_of_nonneg_left i2 (by positivity : 0 ≤ R ^ 2)
      have l2 := mul_le_mul_of_nonneg_right c' (by positivity : 0 ≤ R * (u * -T))
      have l3 := mul_le_mul c' c' R0.le (by norm_num)
      linarith
    have i5 : Z ≤ Δ + 3 / 4 := by have := mul_le_mul_of_nonneg_left gT R0.le; linarith
    have i6 := mul_le_mul i4 i5 Z0.le (by linarith)
    have i7 := mul_le_mul_of_nonneg_right L1 (by positivity : 0 ≤ 4 * Δ ^ 2)
    have i8 : 0 < (Δ - 3 / 4) ^ 2 := by have : 0 < Δ - 3 / 4 := by linarith
                                        positivity
    linarith
  -- the bounds
  obtain ⟨K, hK⟩ : ∃ K, K * M = R := ⟨R / M, div_mul_cancel₀ _ M0.ne'⟩
  have hM := m.hM
  have K1 : 3 / 4 < K := by refine lt_of_mul_lt_mul_right (?_ : _ * M < _ * M) M0.le; rw [hK, hM]; linarith
  have K2 : K < 1 := by refine lt_of_mul_lt_mul_right (?_ : _ * M < _ * M) M0.le; rw [hK, hM]; linarith
  have K0 : 0 < K := by linarith
  obtain ⟨Y, hY⟩ : ∃ Y, Y = M * n := ⟨_, rfl⟩
  have Y0 : 0 < Y := by rw [hY]; exact Mn
  have WY : M * W = M + Y ^ 2 := by rw [m.hW, hY]; ring
  have B2' : 4 * (K * ζ) ^ 2 ≤ W := by
    refine le_of_mul_le_mul_left (?_ : M ^ 2 * _ ≤ M ^ 2 * _) (by positivity); rw [← hK] at B2; linarith
  have τb : τ ≤ K * (ζ + 1 / 2) := by
    refine le_of_mul_le_mul_right (?_ : _ * (M * Δ) ≤ _ * (M * Δ)) (by positivity)
    have l1 := m.id1.2.2.2.2.1; rw [← m.ht, ← hζ] at l1
    have l2 : τ * (M * Δ) = R * (ζ * X + -g * Δ) := by rw [hτ]; linear_combination (-R) * l1
    have l3 : ζ * X ≤ ζ * Δ := mul_le_mul_of_nonneg_left (by linarith) z0.le
    have l4 := mul_le_mul_of_nonneg_right v2 Δ0.le
    have l5 := mul_le_mul_of_nonneg_left (add_le_add l3 l4) R0.le
    rw [l2]; refine l5.trans (le_of_eq ?_); rw [← hK]; ring
  have VY : M * (M * n * V) = M * Y + K * Y ^ 3 := by rw [m.hV, ← hY, ← hK, hY]; ring
  have Kζ : 2 * (K * ζ) ≤ 1 + (W - 1) / 2 := by
    refine abs_le_of_sq_le_sq' ?_ (by linarith) |>.2
    have := sq_nonneg ((W - 1) / 2); linarith
  have main : M * Y + K * Y ^ 3 ≤ M * (1 + K) / 2 + Y ^ 2 / 4 := by
    have := mul_le_mul_of_nonneg_left (one.trans τb) M0.le
    rw [VY] at this; have := mul_le_mul_of_nonneg_left Kζ M0.le; linarith
  have Yb : Y ≤ (1 + K) / 2 := by
    rcases le_or_gt (1 / 4) (K * Y) with c' | c'
    · have := mul_le_mul_of_nonneg_right c' (by positivity : 0 ≤ Y ^ 2)
      refine le_of_mul_le_mul_left (?_ : M * _ ≤ M * _) M0; linarith
    · have := mul_lt_mul_of_pos_right K1 Y0; linarith
  have W2 : W < 5 / 4 := by
    refine lt_of_mul_lt_mul_left (?_ : M * _ < M * _) M0.le; rw [WY]
    have : Y * Y ≤ 1 * 1 := mul_le_mul (by linarith) (by linarith) Y0.le (by norm_num)
    linarith
  have Kζ2 : K * ζ < 9 / 16 := by have := sqlt (x := 2 * (K * ζ)) (y := 9 / 8) (by norm_num) (by linarith); linarith
  have ζ1 : ζ < 3 / 4 := by
    by_contra c'; push Not at c'; have := mul_le_mul K1.le c' (by norm_num) K0.le; linarith
  have wb : w < 13 / 8 := by
    refine lt_of_mul_lt_mul_left (?_ : K * _ < K * _) K0.le
    have l1 : K * w = K * ζ + K * Y := by rw [hζ, hY]; ring
    have l2 := mul_le_mul_of_nonneg_left Yb K0.le
    have l3 : 0 < (K - 3 / 4) * (3 / 2 - K) := mul_pos (by linarith) (by linarith)
    rw [l1]; linarith
  have Z2 : Z < 2 * Δ := by
    have l1 : R * -T * -g ≤ 13 / 8 * (1 / 2) := mul_le_mul (by linarith) v2 v0.le (by norm_num)
    rw [ZΔ]; linarith
  have f1 : R * -T * s * Z ≤ 13 / 8 * (s * Z) := by have := mul_le_mul_of_nonneg_right (by linarith : R * -T ≤ 13 / 8) (by positivity : 0 ≤ s * Z); linarith
  have f2 : Z + s ^ 2 * Z / 2 ≤ Δ * (Z + L * s ^ 2) := by
    have l1 := mul_le_mul_of_nonneg_right Δ1.le Z0.le
    have l2 := mul_le_mul_of_nonneg_left L1 (by positivity : 0 ≤ Δ * s ^ 2)
    have l3 := mul_le_mul_of_nonneg_left Z2.le (by positivity : 0 ≤ s ^ 2)
    linarith
  have f3 : 0 < Z * ((3 / 4 - s) * (5 / 2 - s)) := mul_pos Z0 (mul_pos (by linarith) (by linarith))
  linarith

set_option maxHeartbeats 1600000 in
/-- **`n < 0`** (064zzf1 §2). -/
theorem Pa.negNegNeg (h : Pa b u a T n t) (hR : R = b ^ 2) (m : Co R u a T n t M L Z w g X Δ J q j V W e) (u0 : 0 < u) (T0 : T < 0) (g0 : g < 0) (n0 : n < 0) : False := by
  obtain ⟨uw, X0, XΔ, ΔL, Xa, au, uMw, ML⟩ := m.neg u0 T0 g0.ne
  obtain ⟨a0, H0, H1, v2, X1, Δ1, ΔZ, L2, Mu, ZM⟩ := m.neg2 u0 T0 g0
  obtain ⟨M1, L1, Z1, V1, W1, VW, A0⟩ := m.pos
  have R0 := m.R0
  have M0 : 0 < M := by linarith
  have L0 : 0 < L := by linarith
  have Z0 : 0 < Z := by linarith
  have W0 : 0 < W := by linarith
  have V0 : 0 < V := by linarith
  have Δ0 : 0 < Δ := by linarith
  have w0 : 0 < w := by linarith
  have Xp : 0 < X := by linarith
  have v0 : 0 < -g := by linarith
  obtain ⟨d, hd⟩ : ∃ d, d = -T := ⟨_, rfl⟩
  have d0 : 0 < d := by linarith
  obtain ⟨p, hp⟩ : ∃ p, p = -n := ⟨_, rfl⟩
  have p0 : 0 < p := by linarith
  have Td : T = -d := by linarith
  have np : n = -p := by linarith
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = -(R * t) := ⟨_, rfl⟩
  have τΔ : τ * Δ = R * (d + p * X) := by rw [hτ, hd, hp]; linear_combination (-R) * m.ht
  have τ0 : 0 < τ := pos_of_mul_pos_left (by rw [τΔ]; positivity) Δ0.le
  have t0 : t < 0 := by by_contra c; push Not at c; have := mul_nonneg R0.le c; linarith
  have z0 : 0 < w - M * n := by rw [np]; have := mul_pos M0 p0; linarith
  have h0 : 0 < 1 + a * n := by have := mul_pos_of_neg_of_neg a0 n0; linarith
  obtain ⟨y, hy⟩ := rec1 z0.ne'
  obtain ⟨z, hz⟩ := rec1 (by positivity : M * (1 + a * n) ≠ 0)
  obtain ⟨σ, hσ'⟩ := rec1 (by positivity : M * τ ≠ 0)
  have hσ : σ * (R * M * t) = -1 := by rw [hτ] at hσ'; linarith
  obtain ⟨σ0, y0, z1, o1, o2, o3⟩ := m.ord u0 T0 g0 t0 z0 h0 hσ hy hz
  have B0 : 0 < 1 + R * M * W * σ ^ 2 := by positivity
  have Wσ : σ < W * σ := by have := mul_lt_mul_of_pos_right W1 σ0; linarith
  have ae : n + W * y = e * y := by rw [m.hW, m.he]; linear_combination (-n) * hy
  have two : 1 + R * M * W * σ ^ 2 ≤ M * ((p + W * σ) * (e * y)) := by
    by_contra c; push Not at c
    have k1 := le_max_left 0 (e * y); have k2 := le_max_right 0 (e * y)
    have c22 : M * ((p + W * σ) * max 0 (e * y)) < 1 + R * M * W * σ ^ 2 := mxr (by rw [mul_zero, mul_zero]; exact B0) c
    have c11 : M * (p * (e * y)) < 1 := by
      have : 1 - M * (p * (e * y)) = W * w * y := by rw [← ae, hp, m.hW]; linear_combination (-(1 + M * n ^ 2)) * hy
      have : 0 < W * w * y := by positivity
      linarith
    have pp : p ≤ p + W * σ := by linarith
    refine h.cd' hR m hσ hy hz (max 0 (e * y)) p (max 0 (e * y)) (p + W * σ) k1 k1 p0.le ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩ ?_ ⟨by linarith, by linarith⟩ ?_ (mxr (by rw [mul_zero, mul_zero]; exact one_pos) c11) ?_ c22 c22
    · rw [← ae] at k2 ⊢; exact ⟨⟨by linarith, k2⟩, by linarith, by linarith⟩
    · rw [← ae] at k2 ⊢; exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · refine lt_of_le_of_lt ?_ c22; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right pp k1) M0.le
  obtain ⟨K, hK⟩ : ∃ K, K * M = R := ⟨R / M, div_mul_cancel₀ _ M0.ne'⟩
  have hM := m.hM
  have K0 : 0 < K := pos_of_mul_pos_left (by rw [hK]; exact R0) M0.le
  have he : e = 1 - p * w := by rw [m.he, hp]; ring
  -- (4)
  have four : w * τ ^ 2 + K * (w + M * p) ≤ e * τ := by
    refine le_of_mul_le_mul_left (?_ : W * _ ≤ W * _) W0
    have l1 := mul_le_mul_of_nonneg_right two (by positivity : 0 ≤ τ ^ 2 * (w - M * n))
    have l2 : (1 + R * M * W * σ ^ 2) * (τ ^ 2 * (w - M * n)) = τ ^ 2 * (w + M * p) + K * W * (w + M * p) := by
      rw [hp, ← hK]; linear_combination (K * W * (w - M * n) * (σ * (M * τ) + 1)) * hσ'
    have l3 : M * ((p + W * σ) * (e * y)) * (τ ^ 2 * (w - M * n)) = M * p * e * τ ^ 2 + W * e * τ := by
      linear_combination (M * (p + W * σ) * e * τ ^ 2) * hy + (W * e * τ) * hσ'
    have l4 : W * w = w + M * p - M * p * e := by rw [he, m.hW, hp]; ring
    rw [l2, l3] at l1; have : W * w * τ ^ 2 = (w + M * p - M * p * e) * τ ^ 2 := by rw [l4]
    linarith
  have e0 : 0 < e := by
    refine pos_of_mul_pos_left (lt_of_lt_of_le ?_ four) τ0.le; positivity
  have pw : p * w < 1 := by linarith
  have J0 : 0 < J := by rw [m.hJ, np]; have := mul_lt_mul_of_pos_left Mu p0; linarith
  have J1 : J < 1 := by rw [m.hJ, np]; have : 0 < M * p * u := by positivity
                        linarith
  have τp : (τ - R * p) * Δ = R * d * J := by
    have := m.id1.1; rw [Td] at this; have hJ := m.hJ; rw [np] at hJ; linear_combination τΔ + (R * p) * this - (R * d) * hJ
  have Rpτ : R * p < τ := by have := pos_of_mul_pos_left (a := τ - R * p) (by rw [τp]; positivity) Δ0.le; linarith
  have Rdw : R * d < w := by rw [m.hw, Td]; linarith
  have five : τ ^ 2 + p * τ + K < X ^ 2 := by
    refine lt_of_mul_lt_mul_left (?_ : w * Δ * _ < w * Δ * _) (by positivity)
    have l1 : w * (τ ^ 2 + p * τ + K) ≤ τ - R * p := by rw [he] at four; rw [← hK]; linarith
    have l2 := mul_le_mul_of_nonneg_right l1 Δ0.le
    have l3 : R * d * J < R * d := mul_lt_of_lt_one_right (by positivity) J1
    have l4 : w * Δ - R * d = u * (1 + w ^ 2) := by rw [m.hΔ, hd]; linear_combination m.hw
    have uv : u * -g ≤ 1 / 4 := by have := m.hX; linarith
    have l5 : 1 - X ^ 2 ≤ 2 * (u * -g) := by rw [m.hX]; have := sq_nonneg (u * g); linarith
    have l6 := mul_le_mul_of_nonneg_left l5 (by positivity : 0 ≤ w * Δ)
    have l7 : 2 * (-g * (w * Δ)) < 1 + w ^ 2 := by
      have q1 : 2 * (-g * (w * Δ)) = w * (2 * -g) + w * w * (2 * (u * -g)) := by rw [m.hΔ]; ring
      have q2 := mul_le_mul_of_nonneg_left v2 w0.le
      have q3 := mul_le_mul_of_nonneg_left uv (mul_self_nonneg w)
      have := sq_nonneg (w - 1); rw [q1]; linarith
    have l8 := mul_lt_mul_of_pos_left l7 u0
    linarith
  have X2 : X ^ 2 < 1 := by have := mul_lt_mul'' X1 X1 Xp.le Xp.le; linarith
  have Mτ : M * τ ^ 2 < X ^ 2 := by
    have l1 : τ ^ 2 < X ^ 2 - K := by have : 0 < p * τ := (by positivity); linarith
    have l2 := mul_lt_mul_of_pos_left l1 M0
    have l3 := mul_lt_mul_of_pos_left X2 R0
    have l4 : M * (X ^ 2 - K) = X ^ 2 + R * X ^ 2 - R := by rw [← hK]; rw [← hK] at hM; linear_combination (X ^ 2) * hM
    linarith
  obtain ⟨E, hE⟩ : ∃ E, E = R * (d + p) := ⟨_, rfl⟩
  have E0 : 0 < E := by rw [hE]; positivity
  have ME : M * E ^ 2 < Δ ^ 2 := by
    refine lt_of_mul_lt_mul_right (?_ : _ * X ^ 2 < _ * X ^ 2) (by positivity)
    have l1 : E * X ≤ τ * Δ := by rw [τΔ, hE]; have := mul_lt_mul_of_pos_left X1 (by positivity : 0 < R * d); linarith
    have l2 := pow_le_pow_left₀ (by positivity) l1 2
    have l3 := mul_le_mul_of_nonneg_left l2 M0.le
    have l4 := mul_lt_mul_of_pos_right Mτ (by positivity : 0 < Δ ^ 2)
    linarith
  have hq : q = L - R * d * p := by rw [m.hq, hd, hp]; ring
  have half : 2 * (R * d * p) < L := by
    rcases le_or_gt 1 R with r | r
    · have k1 : 4 * K * w ^ 2 < 1 := by
        have l1 : 4 * (K * w) * w < e ^ 2 := by
          have q1 : 0 ≤ (2 * w * τ - e) ^ 2 := sq_nonneg _
          have q2 := mul_le_mul_of_nonneg_left four (by positivity : 0 ≤ 4 * w)
          have : 0 < 4 * w * (K * (M * p)) := by positivity
          linarith
        have l2 : e ^ 2 ≤ 1 := by have : 0 < p * w := by positivity
                                  have := mul_le_mul (by linarith : e ≤ 1) (by linarith : e ≤ 1) e0.le zero_le_one; linarith
        linarith
      have k2 : M * (R * p) ^ 2 < 1 := by
        have l1 := pow_lt_pow_left₀ Rpτ (by positivity) two_ne_zero
        have := mul_lt_mul_of_pos_left l1 M0; linarith
      have k3 : (2 * (w * p)) ^ 2 < 1 := by
        have l1 := mul_lt_mul'' k1 k2 (by positivity) (by positivity)
        have l2 : 4 * K * w ^ 2 * (M * (R * p) ^ 2) = R * (R * R) * (2 * (w * p)) ^ 2 := by rw [← hK]; ring
        have l3 : 1 ≤ R * (R * R) := by have := mul_le_mul r r zero_le_one R0.le; have := mul_le_mul r this (by norm_num) R0.le; linarith
        have := mul_le_mul_of_nonneg_right l3 (sq_nonneg (2 * (w * p)))
        rw [l2] at l1; linarith
      have k4 := sqlt (x := 2 * (w * p)) (y := 1) zero_le_one (by linarith)
      have := mul_lt_mul_of_pos_right Rdw p0; linarith
    · have k1 : M * (R * p ^ 2) < 1 := by
        have l1 := mul_lt_mul_of_pos_left Rpτ p0
        have l2 : R * p ^ 2 < 1 - K := by have := sq_nonneg τ; linarith
        have := mul_lt_mul_of_pos_left l2 M0
        have : M * (1 - K) = 1 := by rw [← hK] at hM; linarith
        linarith
      have k2 : (2 * (R * d * p)) ^ 2 < L ^ 2 := by
        have l1 := mul_lt_mul_of_pos_left k1 (by positivity : 0 < 4 * (K * d ^ 2))
        have l2 : 4 * (K * d ^ 2) * (M * (R * p ^ 2)) = (2 * (R * d * p)) ^ 2 := by rw [← hK]; ring
        have l3 : K ≤ 1 / 2 := by refine le_of_mul_le_mul_right (?_ : _ * M ≤ _ * M) M0; rw [hK, hM]; linarith
        have l4 := mul_le_mul_of_nonneg_right l3 (by positivity : 0 ≤ 4 * d ^ 2)
        have l5 := pow_le_pow_left₀ (by positivity) L2 2
        have l6 : T ^ 2 = d ^ 2 := by rw [hd]; ring
        rw [l6] at l5; have := sq_nonneg (d ^ 2 - 1 / 2); rw [l2] at l1; linarith
      exact sqlt L0.le k2
  have q0 : 0 < q := by rw [hq]; linarith
  have jn : j < 0 := by rw [m.hj, np, Td]; have : 0 < M * L * p := by positivity
                        have : 0 < R * d := by positivity
                        linarith
  obtain ⟨c, xC, yC, xE, yE, A⟩ := m.entries q0.ne' Δ0.ne' J0.ne'
  obtain ⟨e1, e2, e3, -, -⟩ := m.adId A
  obtain ⟨s, hs⟩ : ∃ s, s = -c := ⟨_, rfl⟩
  have sJ : s * J = w - M * n := by rw [hs]; linear_combination (-1 : ℝ) * A.hc
  have s0 : 0 < s := pos_of_mul_pos_left (by rw [sJ]; exact z0) J0.le
  have cs : c = -s := by rw [hs]; ring
  have xC1 : 1 < xC := by refine lt_of_mul_lt_mul_right (?_ : _ * Δ < _ * Δ) Δ0.le; rw [A.hxC]; linarith
  have yBC : -(T * c) < yC := by have := pos_of_mul_pos_left (a := yC + T * c) (by rw [e2]; exact Z0) J0.le; linarith
  have yBE : yE < -(T * c) := by
    have : yE + T * c < 0 := by
      refine lt_of_mul_lt_mul_right (?_ : _ * (q * J) < 0 * (q * J)) (by positivity); rw [e3, zero_mul, np]
      have : 0 < p * Z * -j := mul_pos (by positivity) (by linarith)
      linarith
    linarith
  have yB : -(T * c) = -(d * s) := by rw [cs, Td]; ring
  have ds : 0 < d * s := by positivity
  have yCx : yC ≤ xC := by
    refine le_of_mul_le_mul_right (?_ : _ * Δ ≤ _ * Δ) Δ0; rw [A.hxC, A.hyC, cs]
    have : 0 < s * L * -g := by positivity
    linarith
  have xE0 : 0 < xE := pos_of_mul_pos_left (by rw [A.hxE, np]; have : 0 < p * u * Z := by positivity
                                               linarith) q0.le
  have xEC : xE ≤ xC := by
    refine le_of_mul_le_mul_right (?_ : _ * (q * Δ) ≤ _ * (q * Δ)) (by positivity)
    have l1 : xE * (q * Δ) = p * u * Δ * Z := by rw [hp]; linear_combination Δ * A.hxE
    have l2 : xC * (q * Δ) = q * Z := by linear_combination q * A.hxC
    have l3 : q - p * u * Δ = L * e := by rw [hq, he, m.hΔ, m.hL, hd, m.hw]; ring
    have : 0 < L * e * Z := by positivity
    rw [← l3] at this; rw [l1, l2]; linarith
  have yEb : -yE < 2 * (s * (d + p)) := by
    refine lt_of_mul_lt_mul_right (?_ : _ * q < _ * q) q0.le
    have l1 : -yE * q = s * L * (d + p) - p * u * Z := by have := A.hyE; rw [cs, np, Td] at this; linear_combination (-1 : ℝ) * this
    have : 0 < p * u * Z := by positivity
    have l2 : L < 2 * q := by rw [hq]; linarith
    have := mul_lt_mul_of_pos_left l2 (by positivity : 0 < s * (d + p))
    rw [l1]; linarith
  have c22 : R * (-yE * xC) < Z + L * c ^ 2 := by
    obtain ⟨r, hr⟩ : ∃ r, r * Δ = E := ⟨E / Δ, div_mul_cancel₀ _ Δ0.ne'⟩
    have r1 : M * r ^ 2 < 1 := by refine lt_of_mul_lt_mul_right (?_ : _ * Δ ^ 2 < _ * Δ ^ 2) (by positivity); rw [← hr] at ME; linarith
    have l1 := mul_lt_mul_of_pos_left yEb (by positivity : 0 < R * xC)
    have l2 : R * xC * (2 * (s * (d + p))) = 2 * s * (r * Z) := by
      refine mul_right_cancel₀ Δ0.ne' ?_; rw [hE] at hr; linear_combination (2 * R * s * (d + p)) * A.hxC - (2 * s * Z) * hr
    have l3 : r ^ 2 * Z < L := by
      have q1 := mul_le_mul_of_nonneg_left ZM.le (sq_nonneg r)
      have q2 := mul_lt_mul_of_pos_right r1 L0
      linarith
    have l4 : 2 * s * (r * Z) < Z + L * s ^ 2 := by
      refine lt_of_mul_lt_mul_left (?_ : L * _ < L * _) L0.le
      have := sq_nonneg (L * s - r * Z); have := mul_pos Z0 (sub_pos.2 l3); linarith
    have l5 : c ^ 2 = s ^ 2 := by rw [cs]; ring
    rw [l5]; linarith
  have n2 : 0 < -yE := by linarith
  have B1 : 0 < Z + L * c ^ 2 := by positivity
  exact h.ad' hR m A.hc A.hxC A.hyC A.hxE A.hyE A.q0 A.Δ0 A.J0 xC 0 xC (-yE) (by linarith) (by linarith) le_rfl ⟨by linarith, by linarith⟩ ⟨⟨by linarith, le_rfl⟩, by linarith, yCx⟩ ⟨⟨by linarith, xEC⟩, by linarith, by linarith⟩ ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩ (by rw [zero_mul, mul_zero]; exact Z0) (by rw [zero_mul, mul_zero]; exact B1) c22 c22

/-- **064zzf, 064zzf1**: `T < 0` does not occur. -/
theorem Pa.negT (h : Pa b u a T n t) (hR : R = b ^ 2) (m : Co R u a T n t M L Z w g X Δ J q j V W e) (u0 : 0 < u) (T0 : T < 0) (g0 : g ≠ 0) : False := by
  rcases lt_or_gt_of_ne g0 with g1 | g1
  · rcases lt_or_gt_of_ne m.n0 with n1 | n1
    · exact h.negNegNeg hR m u0 T0 g1 n1
    · rcases lt_or_ge j 0 with c | c
      · exact h.negNegPos hR m u0 T0 g1 n1 c
      · refine h.cePos hR m u0 T0 g0 n1 ?_ c
        have := (m.neg2 u0 T0 g1).1; have := mul_pos m.R0 n1; linarith
  · exact h.negPos hR m u0 T0 g1

end PathTwoInteriors
