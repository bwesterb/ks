import PathTwoInteriors.NegOne

/-! # Type 14 with `T = -d < 0 < g`: `A, D`, `B, E` and the end (064zzf §3, 4) -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PairTypes ReturnTypes SamePairTwice CycleOfBlockers

namespace PathTwoInteriors

variable {b R u a T n t M L Z w g X Δ J q j V W e : ℝ}

/-- The entries of the table `A, D`. -/
structure Ad (R u a T n M L Z w g X Δ J q j V W c xC yC xE yE : ℝ) : Prop where
  hc : c * J = M * n - w
  hxC : xC * Δ = Z
  hyC : yC * Δ = Z - c * L * g
  hxE : xE * q = -(n * u * Z)
  hyE : yE * q = -(n * u * Z + c * L * (T + n))
  q0 : q ≠ 0
  Δ0 : Δ ≠ 0
  J0 : J ≠ 0

theorem Co.entries (_ : Co R u a T n t M L Z w g X Δ J q j V W e) (q0 : q ≠ 0) (Δ0 : Δ ≠ 0) (J0 : J ≠ 0) : ∃ c xC yC xE yE, Ad R u a T n M L Z w g X Δ J q j V W c xC yC xE yE :=
  ⟨_, _, _, _, _, ⟨div_mul_cancel₀ _ J0, div_mul_cancel₀ _ Δ0, div_mul_cancel₀ _ Δ0, div_mul_cancel₀ _ q0, div_mul_cancel₀ _ q0, q0, Δ0, J0⟩⟩

theorem Co.adId (m : Co R u a T n t M L Z w g X Δ J q j V W e) {c xC yC xE yE : ℝ} (A : Ad R u a T n M L Z w g X Δ J q j V W c xC yC xE yE) :
    yC * J = X - M * n * T ∧ (yC + T * c) * J = Z ∧ (yE + T * c) * (q * J) = -(n * Z * j) ∧ (Z + L * c ^ 2 + R * (yC * yE)) * (q * J ^ 2) = L * Z * Δ * W ∧
      (Z + L * c ^ 2 + R * ((1 - a * T) * yE)) * (q * J ^ 2 * (1 + a ^ 2)) = L * Δ ^ 2 * ((1 + a ^ 2 - R * n * a) * W + a * (R * t) * (1 + a * n - (M * n - a) * (R * t))) := by
  have e1 : yC * J = X - M * n * T := by
    refine mul_right_cancel₀ A.Δ0 ?_
    have : yC * J * Δ = Z * J - c * J * (L * g) := by have := A.hyC; linear_combination J * this
    rw [this, A.hc, m.hZ, m.hJ, m.hX, m.hΔ, m.hL, m.hw, m.hg, m.hM]; ring
  have e2 : (yC + T * c) * J = Z := by
    have : (yC + T * c) * J = yC * J + T * (c * J) := by ring
    rw [this, e1, A.hc, m.hZ, m.hX, m.hL, m.hw, m.hg, m.hM]; ring
  have f1 : yE * (q * J) = -(n * u * Z * J + (M * n - w) * L * (T + n)) := by rw [← A.hc]; linear_combination J * A.hyE
  refine ⟨e1, e2, ?_, ?_, ?_⟩
  · have : (yE + T * c) * (q * J) = yE * (q * J) + T * q * (c * J) := by ring
    rw [this, f1, A.hc, m.hZ, m.hJ, m.hq, m.hj, m.hL, m.hw, m.hM]; ring
  · have : (Z + L * c ^ 2 + R * (yC * yE)) * (q * J ^ 2) = Z * q * J ^ 2 + L * q * (c * J) ^ 2 + R * (yC * J) * (yE * (q * J)) := by ring
    rw [this, f1, A.hc, e1, m.hW, m.hZ, m.hJ, m.hq, m.hX, m.hΔ, m.hL, m.hw, m.hg, m.hM]; ring
  · have : (Z + L * c ^ 2 + R * ((1 - a * T) * yE)) * (q * J ^ 2 * (1 + a ^ 2)) = (1 + a ^ 2) * (Z * q * J ^ 2 + L * q * (c * J) ^ 2) + R * ((1 - a * T) * (1 + a ^ 2)) * (J * (yE * (q * J))) := by ring
    have t1 : L * Δ ^ 2 * ((1 + a ^ 2 - R * n * a) * W + a * (R * t) * (1 + a * n - (M * n - a) * (R * t))) = L * ((1 + a ^ 2 - R * n * a) * W * Δ ^ 2 + a * R * (t * Δ) * ((1 + a * n) * Δ - (M * n - a) * R * (t * Δ))) := by ring
    have hT : u = a - T * (1 + a ^ 2) := by linarith [m.hT]
    rw [this, f1, A.hc, m.axis.1, t1, m.ht, m.hW, m.hZ, m.hJ, m.hq, m.hX, m.hΔ, m.hL, m.hw, m.hg, m.hM, hT]; ring

/-- **`A, D`** for `t > 0`, `R n <= a` (064zzf §3). -/
theorem Pa.adPosT (h : Pa b u a T n t) (hR : R = b ^ 2) (m : Co R u a T n t M L Z w g X Δ J q j V W e) (u0 : 0 < u) (T0 : T < 0) (g0 : 0 < g) (n0 : 0 < n) (t0 : 0 < t) (k : R * n ≤ a) : False := by
  obtain ⟨uw, X0, XΔ, ΔL, Xa, au, uMw, -⟩ := m.neg u0 T0 g0.ne'
  obtain ⟨M1, L1, Z1, V1, W1, VW, A0⟩ := m.pos
  obtain ⟨ax1, ax2, ax3⟩ := m.axis
  have R0 := m.R0
  have M0 : 0 < M := by linarith
  have L0 : 0 < L := by linarith
  have Z0 : 0 < Z := by linarith
  have W0 : 0 < W := by linarith
  have Δ0 : 0 < Δ := by linarith
  have a0 : 0 < a := lt_of_lt_of_le (by positivity) k
  have X1 : 0 < X := by linarith
  have d0 : 0 < -T := by linarith
  have J0 : 0 < J := by rw [m.hJ]; positivity
  have q0 : 0 < q := by rw [m.hq]; have : 0 < R * (n * -T) := by positivity
                        linarith
  have jp : 0 < j := by have := m.id1.2.2.2.2.2.1; rw [← m.ht] at this; have : 0 < R * (t * Δ) := by positivity
                        have : 0 < n * Δ := by positivity
                        linarith
  obtain ⟨c, xC, yC, xE, yE, A⟩ := m.entries q0.ne' Δ0.ne' J0.ne'
  obtain ⟨e1, e2, e3, e4, e5⟩ := m.adId A
  obtain ⟨H, hH⟩ : ∃ H, H = 1 - a * T := ⟨_, rfl⟩
  have H1 : 1 < H := by rw [hH]; have := mul_pos a0 d0; linarith
  rw [← hH] at e5 ax1 ax2
  have ZΔ : Z < Δ := by have := m.id1.2.2.1; have : 0 < R * (-T * g) := by positivity
                        linarith
  have xC0 : 0 < xC := rpos (x := xC) (K := Δ / Z) (by rw [← mul_div_assoc, A.hxC, div_self Z0.ne']) (by positivity)
  have xC1 : xC < 1 := by refine lt_of_mul_lt_mul_right (?_ : _ * Δ < _ * Δ) Δ0.le; rw [A.hxC]; linarith
  have yC0 : 0 < yC := pos_of_mul_pos_left (by rw [e1]; have : 0 < M * n * -T := by positivity
                                               linarith) J0.le
  have BC : -(T * c) < yC := by have := pos_of_mul_pos_left (a := yC + T * c) (by rw [e2]; exact Z0) J0.le; linarith
  have EB : yE < -(T * c) := by
    have : yE + T * c < 0 := by
      refine lt_of_mul_lt_mul_right (?_ : _ * (q * J) < 0 * (q * J)) (by positivity); rw [e3, zero_mul]; have : 0 < n * Z * j := by positivity
      linarith
    linarith
  have tn : t < n := by
    refine lt_of_mul_lt_mul_right (?_ : _ * Δ < _ * Δ) Δ0.le; rw [m.ht]; have := mul_lt_mul_of_pos_left XΔ n0; linarith
  have B0 : 0 < Z + L * c ^ 2 := by positivity
  have pC : R * (-yE * yC) < Z + L * c ^ 2 := by
    have := pos_of_mul_pos_left (a := Z + L * c ^ 2 + R * (yC * yE)) (b := q * J ^ 2) (by rw [e4]; positivity) (by positivity); linarith
  have pH : R * (-yE * H) < Z + L * c ^ 2 := by
    have D0 : 0 < 1 + a ^ 2 - R * n * a := by have := mul_le_mul_of_nonneg_right k a0.le; linarith
    have Rt : 0 < R * t := by positivity
    have Rt1 : R * t ≤ a := by have := mul_lt_mul_of_pos_left tn R0; linarith
    have i1 : (M * n - a) * (R * t) ≤ n * a := by
      have : M * n - a ≤ n := by rw [m.hM]; linarith
      have i2 := mul_le_mul_of_nonneg_right this Rt.le
      have := mul_le_mul_of_nonneg_left Rt1 n0.le; linarith
    have i3 : 0 < 1 + a * n - (M * n - a) * (R * t) := by linarith
    have i4 : 0 < (Z + L * c ^ 2 + R * (H * yE)) * (q * J ^ 2 * (1 + a ^ 2)) := by rw [e5]; positivity
    have := pos_of_mul_pos_left i4 (by positivity); linarith
  have gH : R * n * H ≤ g := by rw [ax2]; exact mul_le_mul_of_nonneg_right k (by linarith)
  have gC : R * n * yC ≤ g := by
    rcases le_or_gt yC H with hh | hh
    · exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans gH
    · have i0 : (H - yC) * J = (H * u + T) * (M * n - a) := by
        have : (H - yC) * J = H * J - yC * J := by ring
        have r1 : H * a = u + T := by rw [← m.hg, ax2]; ring
        rw [this, e1, m.hJ, m.hX, m.hg]; linear_combination hH + (-u) * r1 * 0 + T * a - T * a + (u) * r1 - (M * n * 0)
      have i1 : 0 < H * u + T := by have := mul_lt_mul_of_pos_right H1 u0; have := m.hg; linarith
      have i2 : M * n - a < 0 := by
        by_contra c'; push Not at c'
        have : 0 ≤ (H - yC) * J := by rw [i0]; exact mul_nonneg i1.le c'
        have := mul_neg_of_neg_of_pos (by linarith : H - yC < 0) J0; linarith
      have i3 : M * n * yC ≤ g := by
        refine le_of_mul_le_mul_right (?_ : _ * (J * (1 + u * a)) ≤ _ * (J * (1 + u * a))) (by positivity)
        have l1 : M * n * yC * (J * (1 + u * a)) = M * n * (X - M * n * T) * (1 + u * a) := by rw [← e1]; ring
        have l2 : g * (J * (1 + u * a)) = a * (X - a * T) * (1 + M * n * u) := by rw [ax3, ax2, ← ax1, m.hJ, ← hH]; ring
        have l3 : a * (X - a * T) * (1 + M * n * u) - M * n * (X - M * n * T) * (1 + u * a) = (a - M * n) * (X + -T * (a + M * n) + a * (M * n) * u * -T) := by ring
        have : 0 ≤ (a - M * n) * (X + -T * (a + M * n) + a * (M * n) * u * -T) := mul_nonneg (by linarith) (by positivity)
        rw [l1, l2]; linarith
      have : R * n * yC ≤ M * n * yC := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by rw [m.hM]; linarith) n0.le) yC0.le
      linarith
  have gu : g * u < q := by
    rw [m.hg, m.hq, m.hL]; have : 0 < -T * u := by positivity
    have : 0 < R * (n * -T) := by positivity
    linarith
  obtain ⟨N, hN⟩ : ∃ N, N = -xE := ⟨_, rfl⟩
  have Nq : N * q = n * u * Z := by rw [hN]; linear_combination (-1 : ℝ) * A.hxE
  have N0 : 0 < N := pos_of_mul_pos_left (by rw [Nq]; positivity) q0.le
  have small : ∀ y, R * n * y ≤ g → R * (N * y) < Z := fun y hy => by
    refine lt_of_mul_lt_mul_right (?_ : _ * q < _ * q) q0.le
    have l1 : R * (N * y) * q = R * n * y * (u * Z) := by linear_combination (R * y) * Nq
    have l2 := mul_le_mul_of_nonneg_right hy (by positivity : 0 ≤ u * Z)
    have l3 := mul_lt_mul_of_pos_right gu Z0
    rw [l1]; linarith
  have Lc : 0 ≤ L * c ^ 2 := by positivity
  have i1 := le_max_left H yC; have i2 := le_max_right H yC; have i3 := le_max_left 0 (-yE); have i4 := le_max_right 0 (-yE)
  refine h.ad' hR m A.hc A.hxC A.hyC A.hxE A.hyE A.q0 A.Δ0 A.J0 H N (max H yC) (max 0 (-yE)) (by linarith) (by linarith) N0.le ⟨by linarith, by linarith⟩ ⟨⟨by linarith, by linarith⟩, by linarith, i2⟩ ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩ ?_ (small _ gH) (mxr (by linarith [small _ gH]) (by linarith [small _ gC])) (mxl (by rw [zero_mul, mul_zero]; exact B0) pH) (mxr (mxl (by rw [zero_mul, mul_zero]; exact B0) pH) (mxl (by rw [zero_mul, mul_zero]; exact B0) pC))
  rw [← hH]; exact ⟨⟨by linarith, le_rfl⟩, by linarith, i1⟩

/-- **`B, E` and `C, E`** for `n < 0` (064zzf §4). -/
theorem Pa.negN (h : Pa b u a T n t) (hR : R = b ^ 2) (m : Co R u a T n t M L Z w g X Δ J q j V W e) (u0 : 0 < u) (T0 : T < 0) (g0 : 0 < g) (n0 : n < 0) (a0 : 0 < a) (U0 : (1 + a * n) * Δ + R * a * (t * Δ) < 0) : False := by
  obtain ⟨uw, X0, XΔ, ΔL, Xa, au, uMw, ML⟩ := m.neg u0 T0 g0.ne'
  obtain ⟨M1, L1, Z1, V1, W1, VW, A0⟩ := m.pos
  have R0 := m.R0
  have M0 : 0 < M := by linarith
  have L0 : 0 < L := by linarith
  have W0 : 0 < W := by linarith
  have V0 : 0 < V := by linarith
  have Δ0 : 0 < Δ := by linarith
  have w0 : 0 < w := by linarith
  have X1 : 0 < X := by linarith
  have d0 : 0 < -T := by linarith
  have p0 : 0 < -n := by linarith
  have Vn : V + n ^ 2 = W := by rw [m.hV, m.hW, m.hM]; ring
  have t0 : t * Δ < 0 := by rw [m.ht]; have := mul_pos p0 X1; linarith
  have jn : j < 0 := by rw [m.hj]; have : 0 < M * L * -n := by positivity
                        have : 0 < R * -T := by positivity
                        linarith
  have j' := m.id1.2.2.2.2.2.1; rw [← m.ht] at j'
  rcases le_or_gt (R * (n * T)) 1 with c | c
  · obtain ⟨x, hx⟩ := rec1 jn.ne
    obtain ⟨l, hl⟩ : ∃ l, l = -(x * Δ) := ⟨_, rfl⟩
    have lj : l * -j = Δ := by rw [hl]; linear_combination Δ * hx
    have l0 : 0 < l := pos_of_mul_pos_left (by rw [lj]; exact Δ0) (by linarith)
    have la : l < a := by refine lt_of_mul_lt_mul_right (?_ : _ * -j < _ * -j) (by linarith); rw [lj, ← j']; linarith
    have pl : -n * l < 1 := by
      refine lt_of_mul_lt_mul_right (?_ : _ * -j < _ * -j) (by linarith)
      have i1 : -n * l * -j = -n * Δ := by rw [mul_assoc, lj]
      have := mul_lt_mul_of_pos_left ΔL p0
      have : 0 < R * -T := by positivity
      rw [i1, m.hj]; linarith
    have ia : 0 < 1 / a := by positivity
    have iu : 0 < 1 / u := by positivity
    have iua : 1 / u < 1 / a := one_div_lt_one_div_of_lt a0 au
    have aa : a * (1 / a) = 1 := by field_simp
    have la1 := mul_lt_mul_of_pos_right la ia
    rw [aa] at la1
    have A1 : (1 - R * (n * T)) / u ≤ 1 / u := div_le_div_of_nonneg_right (by have : 0 < R * (-n * -T) := (by positivity); linarith) u0.le
    have A2 : 0 ≤ (1 - R * (n * T)) / u := div_nonneg (by linarith) u0.le
    have Wl : W * l + n < V * l := by rw [← Vn]; have := mul_lt_mul_of_pos_left pl p0; linarith
    have Va : V * l * (1 / a) < V := by have := mul_lt_mul_of_pos_left la1 V0; linarith
    have Vp : V * l * -n < V := by have := mul_lt_mul_of_pos_left pl V0; linarith
    have i1 := le_max_left (-n) (1 / a); have i2 := le_max_right (-n) (1 / a); have i3 := le_max_left 0 (W * l + n); have i4 := le_max_right 0 (W * l + n)
    have k1 := mul_lt_mul_of_pos_right Wl ia; have k2 := mul_lt_mul_of_pos_right Wl p0
    have c22 : 1 * (max 0 (W * l + n) * max (-n) (1 / a)) < V := mxl (by rw [zero_mul, mul_zero]; exact V0) (mxr (by linarith) (by linarith))
    have c21 : 1 * (max 0 (W * l + n) * (1 / a)) < V := mxl (by rw [zero_mul, mul_zero]; exact V0) (by linarith)
    have c12 : 1 * (l * max (-n) (1 / a)) < V := mxr (by linarith) (by linarith)
    exact h.be' hR m (x := -l) u0.ne' Δ0.ne' jn.ne (by linarith) (1 / a) l (max (-n) (1 / a)) (max 0 (W * l + n)) ia.le (by linarith) l0.le ⟨⟨by linarith, iua.le⟩, by linarith, by linarith⟩ ⟨by linarith, i1⟩ ⟨⟨le_rfl, by linarith⟩, by linarith, by have := mul_pos W0 l0; linarith⟩ ⟨⟨by linarith, le_rfl⟩, by linarith, i2⟩ (by linarith) (by linarith) (by linarith) (by linarith)
  · -- `C, E`
    have Kw : R * -T * M < R * w := by
      have i1 : M * -T < w := by rw [m.hw, m.hM]; have := m.hg; linarith
      have := mul_lt_mul_of_pos_left i1 R0; linarith
    have Kwp : M < R * (w * -n) := by have := mul_lt_mul_of_pos_right Kw p0; have := mul_lt_mul_of_pos_left c M0; linarith
    have wp : 1 < w * -n := by
      refine lt_of_mul_lt_mul_left (?_ : R * _ < R * _) R0.le; rw [m.hM] at Kwp; linarith
    have e0 : e < 0 := by rw [m.he]; linarith
    have kk : M * n - a < 0 := by have := mul_pos M0 p0; linarith
    obtain ⟨x, hx⟩ := rec1 (mul_neg_of_pos_of_neg M0 n0).ne
    obtain ⟨y, hy⟩ := rec1 (mul_neg_of_pos_of_neg M0 e0).ne
    obtain ⟨z, hz⟩ := rec1 kk.ne
    have x0 := rneg hx (mul_neg_of_pos_of_neg M0 n0)
    have y0 := rneg hy (mul_neg_of_pos_of_neg M0 e0)
    have z0 := rneg hz kk
    have xn : M * (n * x) = 1 := by linarith
    have wa : 0 < w - a := by linarith
    have a1 : n - w * W * y = (M * n - w) * y := by rw [m.hW]; rw [m.he] at hy; linear_combination (-n) * hy
    have a2 : n - W * z = -(1 + a * n) * z := by rw [m.hW]; linear_combination (-n) * hz
    have A1 : 0 < n - w * W * y := by rw [a1]; exact mul_pos_of_neg_of_neg (by have := mul_pos M0 p0; linarith) y0
    have a3 : n - u * W * (M * y) = (n - u - R * n ^ 2 * g) * (M * y) := by rw [m.hW]; rw [m.he, m.hw] at hy; rw [m.hg]; have := m.hM; linear_combination (-n) * hy + (-(u * n ^ 2 * M * y)) * this
    have A2 : 0 < n - u * W * (M * y) := by rw [a3]; refine mul_pos_of_neg_of_neg ?_ (mul_neg_of_pos_of_neg M0 y0); have : 0 ≤ R * n ^ 2 * g := by positivity
                                            linarith
    have Wz : 0 < W * -z := mul_pos W0 (by linarith)
    obtain ⟨r, hr⟩ : ∃ r, r = -n + W * z := ⟨_, rfl⟩
    have rp : r < -n := by rw [hr]; linarith
    have p1 : M * (-x * r) < 1 := by
      have : 1 + M * (x * r) = M * W * (x * z) := by rw [hr]; linear_combination (-1 : ℝ) * xn
      have : 0 < M * W * (x * z) := mul_pos (by positivity) (mul_pos_of_neg_of_neg x0 z0)
      linarith
    have p2 : M * ((n - w * W * y) * r) < 1 := by
      have a3 : y * (M * e) * (z * (M * n - a)) = 1 := by rw [hy, hz, one_mul]
      have a4 : r = (1 + a * n) * z := by rw [hr]; linarith
      have : 1 - M * ((n - w * W * y) * r) = W * M * (w - a) * (y * z) := by
        rw [a1, a4, m.hW]; rw [m.he] at a3; linear_combination -a3
      have : 0 < W * M * (w - a) * (y * z) := mul_pos (by positivity) (mul_pos_of_neg_of_neg y0 z0)
      linarith
    have q1 : (n - w * W * y) * -n < V := by
      have : V - (n - w * W * y) * -n = W * (-y) * (R * (w * -n) - M) := by rw [m.he] at hy; have := m.hM; linear_combination Vn - W * hy + (W * y * w * n) * this
      have : 0 < W * (-y) * (R * (w * -n) - M) := mul_pos (mul_pos W0 (by linarith)) (by linarith)
      linarith
    have q2 : (n - u * W * (M * y)) * -n < V := by
      have : V - (n - u * W * (M * y)) * -n = W * (M * -y) * (R * (n * T) - 1) := by rw [m.he, m.hw] at hy; linear_combination Vn - W * hy
      have : 0 < W * (M * -y) * (R * (n * T) - 1) := mul_pos (mul_pos W0 (mul_pos M0 (by linarith))) (by linarith)
      linarith
    have q3 : -r * -n < V := by
      have : V - -r * -n = W * -z * (a - R * n) := by rw [hr]; rw [m.hM] at hz; linear_combination Vn - W * hz
      have : 0 < W * -z * (a - R * n) := mul_pos Wz (by have := mul_pos R0 p0; linarith)
      linarith
    have q4 : -(R * t) * -n < V := by
      refine lt_of_mul_lt_mul_right (?_ : _ * Δ < _ * Δ) Δ0.le
      have e1 : V * Δ - -(R * t) * -n * Δ = Δ - R * (n * T) + R * n ^ 2 * (M * (u * -T)) := by rw [m.hV]; linear_combination (-(n * R)) * m.ht - (R * n ^ 2) * m.id1.1
      have D1 : R * -T < 4 * (M * u) := by
        have i1 : -T < u := by have := m.hg; linarith
        have i2 := mul_lt_mul_of_pos_left i1 R0
        have : R * u < M * u := mul_lt_mul_of_pos_right (by rw [m.hM]; linarith) u0
        have : 0 < M * u := by positivity
        linarith
      have D2 : 0 < Δ - R * (n * T) + R * n ^ 2 * (M * (u * -T)) := by
        refine pos_of_mul_pos_right (a := 4 * (M * u)) ?_ (by positivity)
        have e2 : 4 * (M * u) * (Δ - R * (n * T) + R * n ^ 2 * (M * (u * -T))) = R * -T * (2 * (M * u) * -n - 1) ^ 2 + (4 * (M * u) * Δ - R * -T) := by ring
        have i1 : 4 * (M * u) * 1 < 4 * (M * u) * Δ := by
          refine mul_lt_mul_of_pos_left ?_ (by positivity); rw [m.hΔ]; have := mul_pos u0 w0; linarith
        have : 0 ≤ R * -T * (2 * (M * u) * -n - 1) ^ 2 := by positivity
        rw [e2]; linarith
      linarith
    have q5 : -x * -n < V := by have : n * x < M * (n * x) := lt_mul_of_one_lt_left (mul_pos_of_neg_of_neg n0 x0) M1
                                linarith
    have Rt : 0 < -(R * t) := by have : t < 0 := by by_contra c'; push Not at c'; have := mul_nonneg c' Δ0.le; linarith
                                 have := mul_pos R0 (by linarith : 0 < -t); linarith
    obtain ⟨α, hα⟩ : ∃ α, α = n - w * W * y := ⟨_, rfl⟩
    obtain ⟨β, hβ⟩ : ∃ β, β = n - u * W * (M * y) := ⟨_, rfl⟩
    rw [← hα] at A1 p2 q1; rw [← hβ] at A2 q2
    have i1 := le_max_left (-x) (max α (-r)); have i2 := le_max_right (-x) (max α (-r)); have i3 := le_max_left α (-r); have i4 := le_max_right α (-r)
    have j1 := le_max_left (-(R * t)) (max β (-r)); have j2 := le_max_right (-(R * t)) (max β (-r)); have j3 := le_max_left β (-r); have j4 := le_max_right β (-r)
    have k1 := le_max_left 0 r; have k2 := le_max_right 0 r
    have lp : max 0 r ≤ -n := max_le p0.le rp.le
    have c22 : 1 * (max (-(R * t)) (max β (-r)) * -n) < V := mxl (by linarith) (mxl (by linarith) (by linarith))
    have c12 : 1 * (max (-x) (max α (-r)) * -n) < V := mxl (by linarith) (mxl (by linarith) (by linarith))
    have n2 : 0 ≤ max (-(R * t)) (max β (-r)) := by linarith
    refine h.ce' hR m hx hy hz (max 0 r) (max (-x) (max α (-r))) (-n) (max (-(R * t)) (max β (-r))) k1 p0.le (by linarith) ⟨⟨by linarith, by linarith⟩, by linarith, le_rfl⟩ ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ?_ ?_ (by linarith) ?_ (by linarith)
    · rw [← hr]; exact ⟨⟨by linarith, k2⟩, by linarith, rp.le⟩
    · refine mxr (by rw [mul_zero, mul_zero]; exact one_pos) (mxl p1 (mxl p2 ?_))
      have : 0 ≤ M * (r * r) := mul_nonneg M0.le (mul_self_nonneg r)
      linarith
    · have := mul_le_mul_of_nonneg_left lp n2; linarith

/-- **064zzf**: `T < 0 < g`. -/
theorem Pa.negPos (h : Pa b u a T n t) (hR : R = b ^ 2) (m : Co R u a T n t M L Z w g X Δ J q j V W e) (u0 : 0 < u) (T0 : T < 0) (g0 : 0 < g) : False := by
  obtain ⟨uw, X0, XΔ, ΔL, Xa, au, uMw, ML⟩ := m.neg u0 T0 g0.ne'
  have R0 := m.R0
  have Δ0 : 0 < Δ := by linarith
  have X1 : 0 < X := by linarith
  have d0 : 0 < -T := by linarith
  have M0 : 0 < M := by have := m.pos.1; linarith
  have zX := m.id1.2.2.2.2.1; rw [← m.ht] at zX
  have hU : (1 + a * n) * Δ + R * a * (t * Δ) = L - R * T * (u - a) + M * a * n * L := by
    rw [m.ht, m.hX, m.hΔ, m.hL, m.hw, m.hg, m.hM]; ring
  have big : t < 0 → 0 < w - M * n := fun t0 => by
    refine pos_of_mul_pos_left (?_ : 0 < _ * X) X1.le
    have : 0 < M * (-t * Δ) := mul_pos M0 (mul_pos (by linarith) Δ0)
    have := mul_pos g0 Δ0; rw [zX]; linarith
  rcases lt_or_gt_of_ne m.n0 with n0 | n0
  · have t0 : t < 0 := by
      by_contra c; push Not at c
      have := mul_nonneg c Δ0.le; rw [m.ht] at this; have := mul_pos (neg_pos.2 n0) X1; linarith
    have tΔ : 0 < -t * Δ := mul_pos (by linarith) Δ0
    rcases lt_or_ge ((1 + a * n) * Δ + R * a * (t * Δ)) 0 with c | c
    · rcases lt_or_gt_of_ne m.a0 with a0 | a0
      · exfalso
        have i1 : 0 < a * n := mul_pos_of_neg_of_neg a0 n0
        have : 0 < (1 + a * n) * Δ := by positivity
        have : 0 < R * -a * (-t * Δ) := mul_pos (mul_pos R0 (by linarith)) tΔ
        linarith
      · exact h.negN hR m u0 T0 g0 n0 a0 c
    · refine h.cdPos hR m u0 T0 g0 t0 (big t0) ?_ c
      rcases lt_or_gt_of_ne m.a0 with a0 | a0
      · have i1 : 0 < a * n := mul_pos_of_neg_of_neg a0 n0
        linarith
      · refine pos_of_mul_pos_left (?_ : 0 < _ * Δ) Δ0.le
        have : 0 < R * a * (-t * Δ) := by positivity
        linarith
  · rcases lt_or_gt_of_ne m.t0 with t0 | t0
    · have tΔ : 0 < -t * Δ := mul_pos (by linarith) Δ0
      have ht := m.ht
      rcases lt_or_gt_of_ne m.a0 with a0 | a0
      · have h0 : 0 < 1 + a * n := by
          refine pos_of_mul_pos_left (?_ : 0 < _ * X) X1.le
          have : n * X < -T := by linarith
          have := mul_lt_mul_of_pos_left this (by linarith : 0 < -a); linarith
        refine h.cdPos hR m u0 T0 g0 t0 (big t0) h0 ?_
        have := mul_pos h0 Δ0
        have : 0 < R * -a * (-t * Δ) := mul_pos (mul_pos R0 (by linarith)) tΔ
        linarith
      · refine h.cdPos hR m u0 T0 g0 t0 (big t0) (by positivity) ?_
        have L0 : 0 < L := by have := m.pos.2.1; linarith
        rw [hU]; have : 0 < R * -T * (u - a) := mul_pos (by positivity) (by linarith)
        have : 0 < M * a * n * L := by positivity
        linarith
    · rcases lt_or_ge a (R * n) with c | c
      · refine h.cePos hR m u0 T0 g0.ne' n0 c ?_
        have := m.id1.2.2.2.2.2.1; rw [← m.ht] at this; rw [← this]; positivity
      · exact h.adPosT hR m u0 T0 g0 n0 t0 c

end PathTwoInteriors
