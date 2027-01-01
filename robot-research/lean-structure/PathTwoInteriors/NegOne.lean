import PathTwoInteriors.Common

/-! # Type 14 with `T = -d < 0 < g` (064zzf) -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PairTypes ReturnTypes SamePairTwice CycleOfBlockers

namespace PathTwoInteriors

variable {b R u a T n t M L Z w g X Δ J q j V W e : ℝ}

theorem rec1 {K : ℝ} (h : K ≠ 0) : ∃ x : ℝ, x * K = 1 := ⟨1 / K, one_div_mul_cancel h⟩
theorem rpos {x K : ℝ} (h : x * K = 1) (k : 0 < K) : 0 < x := pos_of_mul_pos_left (by rw [h]; exact one_pos) k.le
theorem rneg {x K : ℝ} (h : x * K = 1) (k : K < 0) : x < 0 := by
  have := rpos (x := -x) (K := -K) (by linarith) (by linarith); linarith

theorem Co.gT (m : Co R u a T n t M L Z w g X Δ J q j V W e) : g * T ≤ 1 / 4 := by
  have : g * T = (1 - a * T) * (a * T) := by rw [m.axis.2.1]; ring
  rw [this]; have := sq_nonneg (a * T - 1 / 2); linarith

/-- `T < 0 < u`: the signs which hold always. -/
theorem Co.neg (m : Co R u a T n t M L Z w g X Δ J q j V W e) (u0 : 0 < u) (T0 : T < 0) (g0 : g ≠ 0) : u < w ∧ 3 / 4 ≤ X ∧ X < Δ ∧ Δ < M * L ∧ 0 < X - a * T ∧ a < u ∧ u < M * w ∧ 1 < M * L := by
  have R0 := m.R0
  have A0 := m.pos.2.2.2.2.2.2
  obtain ⟨M1, L1, -⟩ := m.pos
  obtain ⟨ax1, ax2, ax3⟩ := m.axis
  have Rd : 0 < R * -T := mul_pos R0 (by linarith)
  have uw : u < w := by rw [m.hw]; linarith
  have X0 : 3 / 4 ≤ X := by
    rw [m.hX]
    rcases lt_or_gt_of_ne g0 with h | h
    · have h1 : u ≤ -T := by have := m.hg; linarith
      have := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ -g); have := m.gT; linarith
    · have := mul_pos u0 h; linarith
  have XΔ : X < Δ := by
    have := m.id1.1; have : 0 < M * (u * -T) := by have : 0 < -T := by linarith
                                                   positivity
    linarith
  have hT := m.hT
  have a1 : a < u := by have := mul_pos (neg_pos.2 T0) A0; linarith
  have w0 : 0 < w := by linarith
  have ML : M < M * L ∨ M = M * L := (le_mul_of_one_le_right (by linarith) L1).lt_or_eq
  refine ⟨uw, X0, XΔ, ?_, ?_, a1, ?_, ?_⟩
  · have := m.id1.2.1; have : 0 < R * X := mul_pos R0 (by linarith)
    linarith
  · rw [ax3]; have : 1 - a * T ≠ 0 := by intro h; apply g0; rw [ax2, h, mul_zero]
    positivity
  · have := mul_lt_mul_of_pos_right M1 w0; linarith
  · rcases ML with h | h <;> linarith

/-- **`C, D` with `g > 0`** (064zzf §1). -/
theorem Pa.cdPos (h : Pa b u a T n t) (hR : R = b ^ 2) (m : Co R u a T n t M L Z w g X Δ J q j V W e) (u0 : 0 < u) (T0 : T < 0) (g0 : 0 < g) (t0 : t < 0) (z0 : 0 < w - M * n) (h0 : 0 < 1 + a * n) (U0 : 0 ≤ (1 + a * n) * Δ + R * a * (t * Δ)) : False := by
  obtain ⟨uw, X0, XΔ, ΔL, Xa, au, uMw, -⟩ := m.neg u0 T0 g0.ne'
  obtain ⟨M1, L1, Z1, V1, W1, VW, A0⟩ := m.pos
  have R0 := m.R0
  have M0 : 0 < M := by linarith
  have W0 : 0 < W := by linarith
  have X1 : 0 < X := by linarith
  have Δ0 : 0 < Δ := by linarith
  have w0 : 0 < w := by linarith
  obtain ⟨D, hD⟩ : ∃ D, D = -(t * Δ) := ⟨_, rfl⟩
  have D0 : 0 < D := by rw [hD]; have := mul_pos (neg_pos.2 t0) Δ0; linarith
  have D' : D = -T - n * X := by rw [hD, m.ht]; ring
  have nu : n < u := by
    rcases lt_or_ge n 0 with h | h
    · linarith
    · have X2 : 1 < X := by rw [m.hX]; have := mul_pos u0 g0; linarith
      have := mul_le_mul_of_nonneg_left X2.le h; have := m.hg; linarith
  obtain ⟨σ, hσ⟩ := rec1 (by positivity : R * M * D ≠ 0)
  have σ0 : 0 < σ * Δ := mul_pos (rpos hσ (by positivity)) Δ0
  obtain ⟨y, hy⟩ := rec1 z0.ne'
  obtain ⟨z, hz⟩ := rec1 (by positivity : M * (1 + a * n) ≠ 0)
  have y0 := rpos hy z0
  have z1 := rpos hz (by positivity)
  obtain ⟨k, hk⟩ := rec1 (by positivity : M * D ≠ 0)
  have k0 := rpos hk (by positivity)
  -- the second entry of `A`
  have zX : (w - M * n) * X = M * D + g * Δ := by rw [m.id1.2.2.2.2.1, D']; ring
  have eR : R * (σ * Δ) = k * Δ := by refine mul_right_cancel₀ (by positivity : M * D ≠ 0) ?_; linear_combination Δ * hσ - Δ * hk
  have eβ : n + W * y + R * g * W * (σ * Δ) * y = n + W * X * k := by
    have : y + R * g * (σ * Δ) * y = X * k := by
      have e1 : y + R * g * (σ * Δ) * y = y * (1 + g * (R * (σ * Δ))) := by ring
      rw [e1, eR]; linear_combination y * (-hk) + y * k * (-zX) + X * k * hy
    linear_combination W * this
  have kn : n < n + W * X * k := by have : 0 < W * X * k := (by positivity); linarith
  have αβ : n + W * y ≤ n + W * y + R * g * W * (σ * Δ) * y := by have : 0 ≤ R * g * W * (σ * Δ) * y := (by positivity); linarith
  have wa : 0 < w - a := by linarith
  -- the axis
  have fβ : n - a * W * z ≤ n + W * X * k := by
    have e1 : W * X * k + a * W * z = W * M * k * z * (X - a * T) := by
      rw [D'] at hk; linear_combination (-(W * X * k)) * hz + (-(a * W * z)) * hk
    have : 0 < W * M * k * z * (X - a * T) := by positivity
    linarith
  have Ff : n - W * (σ * Δ) ≤ n - a * W * z := by
    have e1 : W * (σ * Δ) - a * W * z = W * σ * M * z * ((1 + a * n) * Δ - R * a * D) := by
      linear_combination (-(W * σ * Δ)) * hz + (a * W * z) * hσ
    have : 0 ≤ W * σ * M * z * ((1 + a * n) * Δ - R * a * D) := by
      have := rpos hσ (by positivity); refine mul_nonneg (by positivity) ?_; rw [hD]; linarith
    linarith
  have nB : n - W * (σ * Δ) ≤ n := by have := mul_pos W0 σ0; linarith
  -- products
  have p1 : M * (-n * (n + W * y)) < 1 := by
    have : 1 + M * (n * (n + W * y)) = W * w * y := by rw [m.hW]; linear_combination (-(1 + M * n ^ 2)) * hy
    have : 0 < W * w * y := by positivity
    linarith
  have p2 : M * (-n * (n - a * W * z)) < 1 := by
    have : 1 + M * (n * (n - a * W * z)) = W * M * z := by rw [m.hW]; linear_combination (-(1 + M * n ^ 2)) * hz
    have : 0 < W * M * z := by positivity
    linarith
  have p3 : M * (-(n - a * W * z) * (n + W * y)) < 1 := by
    have : 1 + M * ((n - a * W * z) * (n + W * y)) = W * M * (w - a) * z * y := by
      have a1 : n + W * y = (1 + n * w) * y := by rw [m.hW]; linear_combination (-n) * hy
      have a2 : n - a * W * z = (M * n - a) * z := by rw [m.hW]; linear_combination (-n) * hz
      have a3 : y * (w - M * n) * (z * (M * (1 + a * n))) = 1 := by rw [hy, hz, one_mul]
      rw [a1, a2, m.hW]; linear_combination -a3
    have : 0 < W * M * (w - a) * z * y := by positivity
    linarith
  have Q : 0 < R * M ^ 2 * D ^ 2 := by positivity
  have s2 : (R * M * D) ^ 2 * σ ^ 2 = 1 := by rw [← mul_pow, mul_comm, hσ, one_pow]
  have p4 : M * (σ * Δ * (n + W * X * k)) < 1 + R * M * W * (σ * Δ) ^ 2 := by
    refine sub_pos.1 (pos_of_mul_pos_right (a := R * M * D ^ 2) ?_ (by positivity))
    have e1 : R * M * D ^ 2 * (1 + R * M * W * (σ * Δ) ^ 2 - M * (σ * Δ * (n + W * X * k))) = M * (Δ * (-T * (u - n) + n ^ 2 * Δ) + R * D ^ 2) := by
      have e2 : R * M * D ^ 2 * (1 + R * M * W * (σ * Δ) ^ 2 - M * (σ * Δ * (n + W * X * k))) = R * M * D ^ 2 + W * Δ ^ 2 * ((R * M * D) ^ 2 * σ ^ 2) - Δ * (σ * (R * M * D)) * (M * D * n + W * X * (k * (M * D))) := by ring
      rw [e2, s2, hσ, hk, D', m.hW]; linear_combination (-Δ) * m.id1.1
    rw [e1]; have : 0 < -T * (u - n) := mul_pos (by linarith) (by linarith)
    positivity
  have p5 : M * ((W * (σ * Δ) - n) * (n + W * X * k)) < 1 + R * M * W * (σ * Δ) ^ 2 := by
    refine sub_pos.1 (pos_of_mul_pos_right (a := R * M * D ^ 2) ?_ (by positivity))
    have e1 : R * M * D ^ 2 * (1 + R * M * W * (σ * Δ) ^ 2 - M * ((W * (σ * Δ) - n) * (n + W * X * k))) = W * (M * -T * (R * D + (u - n) * Δ)) := by
      have e2 : R * M * D ^ 2 * (1 + R * M * W * (σ * Δ) ^ 2 - M * ((W * (σ * Δ) - n) * (n + W * X * k))) = R * M * D ^ 2 + W * Δ ^ 2 * ((R * M * D) ^ 2 * σ ^ 2) - (W * Δ * (σ * (R * M * D)) - n * (R * M * D)) * (M * D * n + W * X * (k * (M * D))) := by ring
      rw [e2, s2, hσ, hk, D', m.hW]; linear_combination (-(Δ * (1 + M * n ^ 2))) * m.id1.1
    rw [e1]; have : 0 < (u - n) * Δ := mul_pos (by linarith) Δ0
    have : 0 < -T := by linarith
    positivity
  have B0 : 0 < 1 + R * M * W * (σ * Δ) ^ 2 := by positivity
  have nα : n ≤ n + W * y := by have := mul_pos W0 y0; linarith
  obtain ⟨β, hβ⟩ : ∃ β, β = n + W * X * k := ⟨_, rfl⟩
  rw [← hβ] at p4 p5 fβ kn eβ
  obtain ⟨α, hα⟩ : ∃ α, α = n + W * y := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f, f = n - a * W * z := ⟨_, rfl⟩
  rw [eβ] at αβ; rw [← hα] at p1 p3 αβ nα; rw [← hf] at p2 p3 fβ Ff
  have i1 := le_max_left 0 (max α f); have i2 := le_max_right 0 (max α f); have i3 := le_max_left α f; have i4 := le_max_right α f
  have j1 := le_max_left 0 (max (-n) (-f)); have j2 := le_max_right 0 (max (-n) (-f)); have j3 := le_max_left (-n) (-f); have j4 := le_max_right (-n) (-f)
  have k1 := le_max_left 0 β; have k2 := le_max_right 0 β
  have l1 := le_max_left (σ * Δ) (W * (σ * Δ) - n); have l2 := le_max_right (σ * Δ) (W * (σ * Δ) - n)
  have sq : ∀ x : ℝ, M * (-x * x) < 1 := fun x => by have : 0 ≤ M * (x * x) := mul_nonneg M0.le (mul_self_nonneg x)
                                                     linarith
  have c22 : M * (max (σ * Δ) (W * (σ * Δ) - n) * max 0 β) < 1 + R * M * W * (σ * Δ) ^ 2 := mxl (mxr (by rw [mul_zero, mul_zero]; exact B0) p4) (mxr (by rw [mul_zero, mul_zero]; exact B0) p5)
  have lm : max 0 (max α f) ≤ max 0 β := max_le k1 ((max_le αβ fβ).trans k2)
  have nm : max 0 (max (-n) (-f)) ≤ max (σ * Δ) (W * (σ * Δ) - n) := max_le (σ0.le.trans l1) (max_le (by linarith) (by linarith))
  refine h.cd' hR m (σ := σ * Δ) (y := y) (z := z) (by rw [hD] at hσ; linear_combination (-1 : ℝ) * hσ) hy hz (max 0 (max α f)) (max 0 (max (-n) (-f))) (max 0 β) (max (σ * Δ) (W * (σ * Δ) - n)) i1 k1 j1 ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩ ?_ ⟨by linarith, by linarith⟩ ?_ ?_ ?_ ?_ c22
  · rw [eβ, ← hα]; exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · rw [← hf]; exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · refine mxl (by rw [zero_mul, mul_zero]; exact one_pos) (mxl (mxr (by rw [mul_zero, mul_zero]; exact one_pos) (mxr p1 p2)) (mxr (by rw [mul_zero, mul_zero]; exact one_pos) (mxr p3 (sq f))))
  · refine lt_of_le_of_lt ?_ c22; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right nm k1) M0.le
  · refine lt_of_le_of_lt ?_ c22; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left lm (σ0.le.trans l1)) M0.le

/-- **`C, E` with `R n > a > ...` and `0 <= j`** (064zzf §2); `g` has any sign. -/
theorem Pa.cePos (h : Pa b u a T n t) (hR : R = b ^ 2) (m : Co R u a T n t M L Z w g X Δ J q j V W e) (u0 : 0 < u) (T0 : T < 0) (g0 : g ≠ 0) (n0 : 0 < n) (k : a < R * n) (j0 : 0 ≤ j) : False := by
  obtain ⟨uw, X0, XΔ, ΔL, Xa, au, uMw, -⟩ := m.neg u0 T0 g0
  obtain ⟨M1, L1, Z1, V1, W1, VW, A0⟩ := m.pos
  have R0 := m.R0
  have M0 : 0 < M := by linarith
  have W0 : 0 < W := by linarith
  have V0 : 0 < V := by linarith
  have Δ0 : 0 < Δ := by linarith
  have w0 : 0 < w := by linarith
  have e0 : 0 < e := by rw [m.he]; positivity
  have kk : 0 < M * n - a := by rw [m.hM]; linarith
  obtain ⟨x, hx⟩ := rec1 (by positivity : M * n ≠ 0)
  obtain ⟨y, hy⟩ := rec1 (by positivity : M * e ≠ 0)
  obtain ⟨z, hz⟩ := rec1 kk.ne'
  have x0 := rpos hx (by positivity)
  have y0 := rpos hy (by positivity)
  have z0 := rpos hz kk
  have xn : M * (n * x) = 1 := by linarith
  have wa : 0 < w - a := by linarith
  have Vn : V + n ^ 2 = W := by rw [m.hV, m.hW, m.hM]; ring
  have Rt : -(n) ≤ R * t := by
    refine le_of_mul_le_mul_right (?_ : _ * Δ ≤ _ * Δ) Δ0
    have := m.id1.2.2.2.2.2.1; rw [← m.ht] at this; linarith
  have p1 : M * ((n - w * W * y) * x) < 1 := by
    have : 1 - M * ((n - w * W * y) * x) = M * w * W * y * x := by linear_combination (-1 : ℝ) * xn
    have : 0 < M * w * W * y * x := by positivity
    linarith
  have p2 : M * ((n - W * z) * x) < 1 := by
    have : 1 - M * ((n - W * z) * x) = M * W * z * x := by linear_combination (-1 : ℝ) * xn
    have : 0 < M * W * z * x := by positivity
    linarith
  have a1 : n - w * W * y = (M * n - w) * y := by rw [m.hW]; rw [m.he] at hy; linear_combination (-n) * hy
  have a2 : n - W * z = -(1 + a * n) * z := by rw [m.hW]; linear_combination (-n) * hz
  have pr : 1 + M * ((n - w * W * y) * (n - W * z)) = W * M * (w - a) * y * z := by
    have a3 : y * (M * e) * (z * (M * n - a)) = 1 := by rw [hy, hz, one_mul]
    rw [a1, a2, m.hW]; rw [m.he] at a3; linear_combination -a3
  have pr0 : 0 < W * M * (w - a) * y * z := by positivity
  have p3 : M * ((n - w * W * y) * (-n + W * z)) < 1 := by linarith
  have p4 : M * ((n - W * z) * (-n + w * W * y)) < 1 := by linarith
  have sq : ∀ r : ℝ, M * ((n - r) * (-n + r)) < 1 := fun r => by have : 0 ≤ M * ((n - r) * (n - r)) := mul_nonneg M0.le (mul_self_nonneg _)
                                                                 linarith
  have q1 : n * (-n + u * W * (M * y)) < V := by
    have : V - n * (-n + u * W * (M * y)) = W * (M * y) * (1 + R * -T * n) := by
      rw [m.he] at hy; have hw := m.hw; linear_combination Vn - W * hy + (M * n * W * y) * hw
    have : 0 < W * (M * y) * (1 + R * -T * n) := by have : 0 < -T := by linarith
                                                    positivity
    linarith
  have q2 : n * (-n + W * z) < V := by
    have : V - n * (-n + W * z) = W * z * (R * n - a) := by rw [m.hM] at hz; linear_combination Vn - W * hz
    have : 0 < W * z * (R * n - a) := mul_pos (by positivity) (by linarith)
    linarith
  have q3 : n * (R * t) < V := by
    refine lt_of_mul_lt_mul_right (?_ : _ * Δ < _ * Δ) Δ0.le
    have e1 : V * Δ - n * (R * t) * Δ = Δ + R * -T * n + R * n ^ 2 * (M * (u * -T)) := by rw [m.hV]; linear_combination (-(n * R)) * m.ht - (R * n ^ 2) * m.id1.1
    have : 0 < -T := by linarith
    have : 0 < Δ + R * -T * n + R * n ^ 2 * (M * (u * -T)) := by positivity
    linarith
  have q4 : n * (-n + w * W * y) < V := by
    have : V - n * (-n + w * W * y) = W * y * (M + R * (w * n)) := by rw [m.he] at hy; rw [m.hM] at *; linear_combination Vn - W * hy
    have : 0 < W * y * (M + R * (w * n)) := by positivity
    linarith
  have q5 : n * x < V := by have : n * x < M * (n * x) := lt_mul_of_one_lt_left (by positivity) M1
                            linarith
  have i1 := le_max_left x (max (-n + w * W * y) (-n + W * z)); have i2 := le_max_right x (max (-n + w * W * y) (-n + W * z)); have i3 := le_max_left (-n + w * W * y) (-n + W * z); have i4 := le_max_right (-n + w * W * y) (-n + W * z)
  have j1 := le_max_left 0 (max (n - w * W * y) (n - W * z)); have j2 := le_max_right 0 (max (n - w * W * y) (n - W * z)); have j3 := le_max_left (n - w * W * y) (n - W * z); have j4 := le_max_right (n - w * W * y) (n - W * z)
  have k1 := le_max_left 0 (max (R * t) (max (-n + u * W * (M * y)) (-n + W * z))); have k2 := le_max_right 0 (max (R * t) (max (-n + u * W * (M * y)) (-n + W * z))); have k3 := le_max_left (R * t) (max (-n + u * W * (M * y)) (-n + W * z)); have k4 := le_max_right (R * t) (max (-n + u * W * (M * y)) (-n + W * z))
  have k5 := le_max_left (-n + u * W * (M * y)) (-n + W * z); have k6 := le_max_right (-n + u * W * (M * y)) (-n + W * z)
  have nn : max 0 (max (n - w * W * y) (n - W * z)) ≤ n := max_le n0.le (max_le (by have : 0 < w * W * y := (by positivity); linarith) (by have : 0 < W * z := (by positivity); linarith))
  have B1 : 0 < u * W * (M * y) := by positivity
  have B2 : 0 < W * z := by positivity
  have c22 : 1 * (n * max 0 (max (R * t) (max (-n + u * W * (M * y)) (-n + W * z)))) < V := mxr (by linarith) (mxr (by linarith) (mxr (by linarith) (by linarith)))
  have c21 : 1 * (n * max x (max (-n + w * W * y) (-n + W * z))) < V := mxr (by linarith) (mxr (by linarith) (by linarith))
  refine h.ce' hR m hx hy hz (max x (max (-n + w * W * y) (-n + W * z))) (max 0 (max (n - w * W * y) (n - W * z))) (max 0 (max (R * t) (max (-n + u * W * (M * y)) (-n + W * z)))) n (by linarith) k1 j1 ⟨⟨by linarith, i1⟩, le_rfl, by linarith⟩ ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩ ⟨Rt, by linarith⟩ ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩ ?_ ?_ (by linarith) (by linarith)
  · refine mxl (by rw [zero_mul, mul_zero]; exact one_pos) (mxl (mxr p1 (mxr (sq _) p3)) (mxr p2 (mxr p4 (sq _))))
  · have := mul_le_mul_of_nonneg_right nn k1; linarith

end PathTwoInteriors
