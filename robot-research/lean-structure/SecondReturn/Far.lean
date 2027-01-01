import SecondReturn.Three

/-! # Type 9 (064zn, section 7): `u < 0 < t` and `1 + uz < 0`; the stars B, C, E -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PairTypes ReturnTypes

namespace SecondReturn

variable {b v α t m z M : ℝ}

/-- The numbers of this case, with `k = b²`, `v = -u`, `α = -a`. -/
theorem far_numbers {k v α t m z M H U w q : ℝ} (hH : H = 1 + k) (hU : U = H + k * z ^ 2) (hq : q = t + v) (k0 : 0 < k) (v0 : 0 < v) (t0 : 0 < t) (m0 : 0 < m) (α0 : 0 < α) (z0 : 0 < z) (hM : z + v = M) (hm : k * (M * t) = 1 + v ^ 2) (hw : w = v - k * t) (w0 : 0 < w)
    (ht : t * (1 + α ^ 2) = α - v) (mH : m * H ≤ v) (mz : 1 + k * m ^ 2 ≤ m * z) :
    3 / 2 * v < z ∧ 4 / 3 * (v * z) < U ∧ w * M = v * z - 1 ∧ k * z * q = H + w * (k * M + v) ∧ α * z < U ∧ v < α ∧ α * t < 1 ∧ 4 * (t * v) < 1 ∧ w < v := by
  have M0 : 0 < M := by linarith
  have H0 : 0 < H := by rw [hH]; linarith
  have α2 : 0 < 1 + α ^ 2 := by positivity
  have av : v < α := by have := mul_pos t0 α2; linarith
  have at1 : α * t < 1 := by
    refine lt_of_mul_lt_mul_right (?_ : _ * (1 + α ^ 2) < _ * (1 + α ^ 2)) α2.le
    have e : α * t * (1 + α ^ 2) = α ^ 2 - α * v := by linear_combination α * ht
    have := mul_pos α0 v0; rw [e]; linarith
  have tv4 : 4 * (t * (t + v)) ≤ 1 := by
    have : 4 * t * (t * (1 + α ^ 2)) = 4 * t * (α - v) := by rw [ht]
    have := sq_nonneg (2 * t * α - 1); linarith
  have tv : 4 * (t * v) < 1 := by have := mul_pos t0 t0; linarith
  have wM : w * M = v * z - 1 := by rw [hw, ← hM] at *; linear_combination -hm
  -- `kM = L/t > 4vL`
  have kM : 4 * v * (1 + v ^ 2) < k * M := by
    refine lt_of_mul_lt_mul_right (?_ : _ * t < _ * t) t0.le
    have := mul_lt_mul_of_pos_right tv (by positivity : 0 < 1 + v ^ 2); linarith
  have zv : 3 / 2 * v < z := by
    by_contra n
    have n := not_lt.1 n
    have i1 : H ≤ v * z := by
      refine le_of_mul_le_mul_left (?_ : m * _ ≤ m * _) m0
      have := mul_le_mul_of_nonneg_left mz v0.le; have : 0 ≤ v * (k * m ^ 2) := by positivity
      linarith
    have i2 : k * M ≤ v * z * M := mul_le_mul_of_nonneg_right (by linarith) M0.le
    have i3 : v * z * M ≤ v * (3 / 2 * v) * (5 / 2 * v) := by
      rw [← hM]; exact mul_le_mul (mul_le_mul_of_nonneg_left n v0.le) (by linarith) (by linarith) (by positivity)
    have : 0 < v * v ^ 2 := by positivity
    linarith
  have kz : 4 / 3 * v < k * z := by
    refine lt_of_mul_lt_mul_right (?_ : _ * M < _ * M) M0.le
    have i1 := mul_lt_mul_of_pos_right kM z0
    have i2 : v * M ≤ v * (5 / 3 * z) := mul_le_mul_of_nonneg_left (by linarith) v0.le
    have i3 := mul_pos v0 z0
    have : 0 < v * v ^ 2 * z := by positivity
    linarith
  have vz : 4 / 3 * (v * z) < U := by rw [hU]; have := mul_lt_mul_of_pos_right kz z0; linarith
  have kzq : k * z * q = H + w * (k * M + v) := by rw [hq, hH, hw, ← hM] at *; linear_combination (k + 1) * hm
  refine ⟨zv, vz, wM, kzq, ?_, av, at1, tv, by rw [hw]; have := mul_pos k0 t0; linarith⟩
  -- `αz < U`
  have e1 : (U - α * z) * (t * M) = t * M + (1 + v ^ 2) * (1 + z ^ 2) - α * t * (z * M) := by rw [hU, hH]; linear_combination (1 + z ^ 2) * hm
  have i1 : α * t * (z * M) < z * M := by have := mul_lt_mul_of_pos_right at1 (mul_pos z0 M0); linarith
  have i2 : z * M ≤ (1 + v ^ 2) * (1 + z ^ 2) := by rw [← hM]; have := sq_nonneg (v * z - 1 / 2); have := sq_nonneg v; linarith
  have : 0 < (U - α * z) * (t * M) := by rw [e1]; have := mul_pos t0 M0; linarith
  have := (mul_pos_iff_of_pos_right (mul_pos t0 M0)).1 this; linarith

/-- The four products of this case. -/
theorem far_products {k v α t m z M H U w q : ℝ} (hH : H = 1 + k) (hU : U = H + k * z ^ 2) (hq : q = t + v) (k0 : 0 < k) (v0 : 0 < v) (t0 : 0 < t) (m0 : 0 < m) (α0 : 0 < α) (z0 : 0 < z) (hM : z + v = M) (hm : k * (M * t) = 1 + v ^ 2) (hw : w = v - k * t) (w0 : 0 < w)
    (ht : t * (1 + α ^ 2) = α - v) (mH : m * H ≤ v) (mz : 1 + k * m ^ 2 ≤ m * z) :
    0 < U - w * z ∧ (w * U + H * z) * (α - w) < (H + α * w) * (U - w * z) ∧ (w * U + H * z) * (k * t) < H * (U - w * z) ∧
    ((w * U + H * z) * q + (H + w ^ 2) * z ^ 2) * (α - w) * (k * q) < (H + α * w) * (U - w * z) * (k * q ^ 2 + H + w ^ 2) ∧
    ((w * U + H * z) * q + (H + w ^ 2) * z ^ 2) * (k * t) * (k * q) < H * (U - w * z) * (k * q ^ 2 + H + w ^ 2) := by
  obtain ⟨zv, vz, wM, kzq, αz, av, at1, tv, wv⟩ := far_numbers hH hU hq k0 v0 t0 m0 α0 z0 hM hm hw w0 ht mH mz
  have H0 : 0 < H := by rw [hH]; linarith
  have H1 : 1 < H := by rw [hH]; linarith
  have M0 : 0 < M := by linarith
  have q0 : 0 < q := by rw [hq]; linarith
  have U0 : 0 < U := by rw [hU]; positivity
  have kt : k * t = v - w := by rw [hw]; ring
  have G0 : 0 < H + w ^ 2 := by positivity
  have wz : w * z < v * z := mul_lt_mul_of_pos_right wv z0
  have D0 : 0 < U - w * z := by have := mul_pos v0 z0; linarith
  have αw : 0 < α - w := by linarith
  have p1 : (H + α * w) * (U - w * z) - (w * U + H * z) * (α - w) = (H + w ^ 2) * (U - α * z) := by ring
  have p1' : 0 < (H + w ^ 2) * (U - α * z) := mul_pos G0 (by linarith)
  have p3 : (w * U + H * z) * (k * t) < H * (U - w * z) := by
    have i1 : w * (k * t) < k / 4 := by
      have := mul_lt_mul_of_pos_right wv (mul_pos k0 t0); have := mul_lt_mul_of_pos_left tv k0; linarith
    have i2 := mul_lt_mul_of_pos_left i1 U0
    have i3 := mul_lt_mul_of_pos_left vz H0
    have e : H * z * (k * t) = H * (v * z) - H * (w * z) := by rw [kt]; ring
    rw [hH] at i3 e ⊢
    linarith
  obtain ⟨R, hR⟩ : ∃ R, R = k * z * q := ⟨_, rfl⟩
  have R0 : 0 < R := by rw [hR]; positivity
  obtain ⟨h, hh⟩ : ∃ h, h = k * M + v := ⟨_, rfl⟩
  rw [← hR, ← hh] at kzq
  have h0 : 0 < h := by rw [hh]; positivity
  have αh : α < h := by
    have : (h - α) * t = 1 - α * t + v * t + v ^ 2 := by rw [hh]; linear_combination hm
    have : 0 < (h - α) * t := by rw [this]; have := mul_pos v0 t0; have := sq_nonneg v; linarith
    have := (mul_pos_iff_of_pos_right t0).1 this; linarith
  refine ⟨D0, by linarith, p3, ?_, ?_⟩
  · -- reduced by the first product
    have e1 : (H + α * w) * (U - w * z) * (k * q ^ 2 + H + w ^ 2) - ((w * U + H * z) * q + (H + w ^ 2) * z ^ 2) * (α - w) * (k * q) =
        (H + w ^ 2) * (k * q ^ 2 * (U - α * z) + (H + α * w) * (U - w * z) - z * (α - w) * R) := by rw [hR]; linear_combination k * q ^ 2 * p1
    have hwk : 0 ≤ w * h := (mul_pos w0 h0).le
    have e2 : q * (k * q ^ 2 * (U - α * z) + (H + α * w) * (U - w * z) - z * (α - w) * R) =
        q * (k * H * q ^ 2 + R ^ 2 + H ^ 2 + α * w * H - α * q * R) + z * R * (H * (1 - α * t) + w * q) - q * (H * w * z) - q * (α * w ^ 2 * z) := by
      have e3 : k * q ^ 2 * U = k * H * q ^ 2 + R ^ 2 := by rw [hU, hR]; ring
      have e4 : q * U = q * H + z * R := by rw [hU, hR]; ring
      have e5 : H + α * w - q * (α - w) = H * (1 - α * t) + w * q := by rw [hq, hw, hH]; ring
      linear_combination q * e3 + (H + α * w) * e4 + z * R * e5 + q * α * q * hR * (1 : ℝ)
    have f1 : q * (H * w * z) + q * (α * w ^ 2 * z) ≤ z * R * (w * q) := by
      have := mul_le_mul_of_nonneg_left αh.le (by positivity : 0 ≤ q * w ^ 2 * z); rw [kzq]; linarith
    have f2 : 0 < z * R * (H * (1 - α * t)) := mul_pos (by positivity) (mul_pos H0 (by linarith))
    have f3 : α * q * R ≤ k * H * q ^ 2 + R ^ 2 + H ^ 2 + α * w * H := by
      have g1 : α * q ≤ H + α * w := by
        have : α * q = α * t * H + α * w := by rw [hq, hw, hH]; ring
        have := mul_lt_mul_of_pos_right at1 H0; linarith
      have g2 := mul_le_mul_of_nonneg_right g1 R0.le
      have g3 := mul_le_mul_of_nonneg_left αh.le (by positivity : 0 ≤ w * (w * h))
      have g4 : (H + α * w) * R ≤ R ^ 2 + α * w * H := by rw [kzq] at *; have := mul_nonneg hwk H0.le; linarith
      have : 0 ≤ k * H * q ^ 2 := by positivity
      have := sq_nonneg H; linarith
    have f4 := mul_nonneg q0.le (sub_nonneg.2 f3)
    have pos : 0 < k * q ^ 2 * (U - α * z) + (H + α * w) * (U - w * z) - z * (α - w) * R := by
      refine (mul_pos_iff_of_pos_left q0).1 ?_; rw [e2]; linarith
    have := mul_pos G0 pos; rw [← e1] at this; linarith
  · have i1 := mul_lt_mul_of_pos_right p3 (by positivity : 0 < k * q ^ 2)
    have i2 : z * (k * t) * R < H * (U - w * z) := by
      refine lt_of_mul_lt_mul_right (?_ : _ * q < _ * q) q0.le
      have e4 : q * U = q * H + z * R := by rw [hU, hR]; ring
      have tq : t * q < 1 / 2 := by
        have : 4 * (t * (t + v)) ≤ 1 := by
          have : 4 * t * (t * (1 + α ^ 2)) = 4 * t * (α - v) := by rw [ht]
          have := sq_nonneg (2 * t * α - 1); linarith
        rw [hq]; linarith
      have g1 : k * t * q < H / 2 := by have := mul_lt_mul_of_pos_left tq k0; rw [hH]; linarith
      have g2 := mul_lt_mul_of_pos_right g1 (mul_pos z0 R0)
      -- `w q ≤ R/2`
      have g3 : w * q ≤ R / 2 := by
        have j1 : 4 * v * (1 + v ^ 2) ≤ k * M := by
          refine le_of_mul_le_mul_right (?_ : _ * t ≤ _ * t) t0
          have := mul_lt_mul_of_pos_right tv (by positivity : 0 < 1 + v ^ 2); linarith
        have j2 := mul_le_mul_of_nonneg_left j1 w0.le
        have j3 : 0 < w * (v * v ^ 2) := by positivity
        have j4 := mul_lt_mul_of_pos_right wv t0
        have j5 := mul_pos w0 v0
        rw [kzq, hh, hq]; linarith
      have g4 := mul_le_mul_of_nonneg_left g3 (mul_pos H0 z0).le
      have := mul_pos H0 (mul_pos q0 H0)
      have e5 : H * (U - w * z) * q = H * (q * H + z * R) - H * z * (w * q) := by rw [← e4]; ring
      rw [e5]; linarith
    have i3 := mul_lt_mul_of_pos_left i2 G0
    have e : (w * U + H * z) * (k * t) * (k * q ^ 2) + (H + w ^ 2) * (z * (k * t) * R) = ((w * U + H * z) * q + (H + w ^ 2) * z ^ 2) * (k * t) * (k * q) := by rw [hR]; ring
    rw [← e]; linarith

set_option maxHeartbeats 1000000 in
/-- **Drop B, C, E** for `uz < -1`. -/
theorem Nin.bce (h : Nin b (-v) (-α) t m z M) (v0 : 0 < v) (t0 : 0 < t) (m0 : 0 < m) (α0 : 0 < α) (z0 : 0 < z) (w0 : 0 < v - b ^ 2 * t) (mH : m * (1 + b ^ 2) ≤ v) (mz : 1 + b ^ 2 * m ^ 2 ≤ m * z) : False := by
  obtain ⟨hb, -, -, ht, hm, hz, Y, y, F, t₀, q', ax, k, y0, y1, y2, y3, y4, -, fB, -⟩ := h
  have b2 : 0 < b ^ 2 := by positivity
  obtain ⟨H, hH⟩ : ∃ H, H = 1 + b ^ 2 := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = H + b ^ 2 * z ^ 2 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = t + v := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = v - b ^ 2 * t := ⟨_, rfl⟩
  rw [← hH] at mH; rw [← hw] at w0
  have hM : z + v = M := by linarith
  have hm' : b ^ 2 * (M * t) = 1 + v ^ 2 := by linarith
  have ht' : t * (1 + α ^ 2) = α - v := by linarith
  obtain ⟨zv, vz, wM, kzq, αz, av, at1, tv, wv⟩ := far_numbers hH hU hq b2 v0 t0 m0 α0 z0 hM hm' hw w0 ht' mH mz
  obtain ⟨D0, p2, p3, p4, p5⟩ := far_products hH hU hq b2 v0 t0 m0 α0 z0 hM hm' hw w0 ht' mH mz
  have H0 : 0 < H := by rw [hH]; linarith
  have H1 : 1 < H := by rw [hH]; linarith
  have q0 : 0 < q := by rw [hq]; linarith
  have U0 : 0 < U := by rw [hU]; positivity
  have M0 : 0 < M := by linarith
  have αw : 0 < α - w := by linarith
  have kt : b ^ 2 * t = v - w := by rw [hw]; ring
  have kt0 : 0 < b ^ 2 * t := by positivity
  have Hmv : H * m < z := by linarith
  have mz' : m < z := by have := mul_lt_mul_of_pos_right H1 m0; linarith
  have mw := mul_pos m0 w0
  obtain ⟨G, hG⟩ : ∃ G, G = H + w ^ 2 := ⟨_, rfl⟩
  have G0 : 0 < G := by rw [hG]; positivity
  rw [show b ^ 2 * q ^ 2 + H + w ^ 2 = b ^ 2 * q ^ 2 + G by rw [hG]; ring, ← hG] at p4 p5
  obtain ⟨X, hX⟩ : ∃ X, X = (w * U + H * z) * q + G * z ^ 2 := ⟨_, rfl⟩
  rw [← hX] at p4 p5
  have X0 : 0 < X := by rw [hX]; positivity
  obtain ⟨N, hN⟩ : ∃ N, N = w * U + H * z := ⟨_, rfl⟩
  rw [← hN] at p2 p3
  have N0 : 0 < N := by rw [hN]; positivity
  obtain ⟨D, hD⟩ : ∃ D, D = U - w * z := ⟨_, rfl⟩
  rw [← hD] at D0 p2 p3 p4 p5
  have F0 : 0 < H + α * w := by positivity
  obtain ⟨A, hA⟩ : ∃ A, A = N / D := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = X / (q * D) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = max (H * (α - w) / (H + α * w)) (b ^ 2 * t) := ⟨_, rfl⟩
  have A0 : 0 < A := by rw [hA]; positivity
  have B0 : 0 < B := by rw [hB]; positivity
  have c1 : H * (α - w) / (H + α * w) ≤ c := by rw [hc]; exact le_max_left _ _
  have c2 : b ^ 2 * t ≤ c := by rw [hc]; exact le_max_right _ _
  have c0 : 0 < c := by linarith
  have wA : w ≤ A := by rw [hA, le_div_iff₀ D0, hD, hN]; have : 0 < w * (w * z) := by positivity
                        have := mul_pos H0 z0; linarith
  have βB : w + G / (b ^ 2 * q) ≤ B := by
    have e : w + G / (b ^ 2 * q) = (w * (b ^ 2 * q) + G) / (b ^ 2 * q) := by field_simp
    rw [hB, e, div_le_div_iff₀ (by positivity) (by positivity)]
    have i1 : b ^ 2 * X - (w * (b ^ 2 * q) + G) * D = G * (w * (b ^ 2 * M + v) + w * z) := by
      rw [hX, hD]; linear_combination G * kzq - G * hU - b ^ 2 * z * q * hG
    have i2 : 0 < G * (w * (b ^ 2 * M + v) + w * z) := by positivity
    have := mul_pos q0 (by linarith : 0 < b ^ 2 * X - (w * (b ^ 2 * q) + G) * D); linarith
  have g0' : 0 < G / (b ^ 2 * q) := by positivity
  have ac : A * c < H := by
    rw [hc, hA]; refine lt_max' ?_ ?_
    · rw [div_mul_div_comm, div_lt_iff₀ (by positivity)]; have := mul_lt_mul_of_pos_left p2 H0; linarith
    · rw [div_mul_eq_mul_div, div_lt_iff₀ D0]; exact p3
  have bc : B * c < (b ^ 2 * q ^ 2 + G) / (b ^ 2 * q ^ 2) * H := by
    rw [hc, hB]; refine lt_max' ?_ ?_
    · rw [div_mul_div_comm, div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by positivity)]; have := mul_lt_mul_of_pos_left p4 (mul_pos H0 q0); linarith
    · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by positivity)]; have := mul_lt_mul_of_pos_left p5 q0; linarith
  obtain ⟨κ₀, hκ⟩ : ∃ κ₀, κ₀ = G / (b * z) := ⟨_, rfl⟩
  have κ00 : 0 < κ₀ := by rw [hκ]; positivity
  have gE : (!₂[κ₀, κ₀ * b, -G] : E) = κ₀ • !₂[1, b, -(b * z)] := by rw [smv, hκ]; exact v3 (by ring) (by ring) (by field_simp)
  have pA : pj (!₂[κ₀, κ₀ * b, -G] : E) (y (q' 0)) = (κ₀ ^ 2) • !₂[U - 1, -b, b * z] := by
    rw [gE, UnequalIntervals.pjs, y0, pj3, smv, smv, hU, hH]; exact v3 (by ring) (by ring) (by ring)
  have pD : pj (!₂[κ₀, κ₀ * b, -G] : E) (y (q' 3)) = (κ₀ ^ 2) • !₂[U - 1 - b ^ 2 * m * z, -(b * (1 + b ^ 2 * m * z)), -(b * m * U) + b * z * (1 + b ^ 2 * m * z)] := by
    rw [gE, UnequalIntervals.pjs, y3, pj3, smv, smv, hU, hH]; exact v3 (by ring) (by ring) (by ring)
  have two : ∀ p : Fin 5, p ≠ 1 → p ≠ 2 → p ≠ 4 → p = 0 ∨ p = 3 := by decide
  have iU : 1 + 1 / (b * q) * (G / (b * q)) = (b ^ 2 * q ^ 2 + G) / (b ^ 2 * q ^ 2) := by field_simp
  have E2 : b * b + -1 * -1 + -w * -w = G := by rw [hG, hH]; ring
  have E3 : -(b * w) * -(b * w) + w * w + -H * -H = H * G := by rw [hG]; linear_combination (-(w ^ 2)) * hH
  have E1 : 1 * 1 + b * b + 0 * 0 = H := by rw [hH]; ring
  obtain ⟨g, hg⟩ : ∃ g, g = b ^ 2 * M + v := ⟨_, rfl⟩
  have gw : 0 < g - w := by rw [hg]; have := mul_pos b2 M0; linarith
  have i1 : 1 - 1 / (b * q) * (G / (b * z)) = w * (g - w) / (b ^ 2 * z * q) := by
    have : b ^ 2 * z * q - G = w * (g - w) := by rw [kzq, hG, hg]; ring
    rw [← this]; field_simp
  have i0 : 1 ≤ (b ^ 2 * q ^ 2 + G) / (b ^ 2 * q ^ 2) := by rw [one_le_div (by positivity)]; linarith
  have f0 : ⟪(!₂[b, -1, -α] : E), !₂[b, -1, -w]⟫_ℝ ≠ 0 := by
    rw [ip3]; have : 0 < b * b + α * w + 1 := by positivity
    intro e; linarith
  refine UnequalIntervals.unequal k (m := 1) (n := 2) (o := 4) (by decide) (by decide) (by decide) (j := 1) (by decide) (e₁ := !₂[1, b, 0]) (e₂ := !₂[b, -1, -w]) (e₃ := !₂[-(b * w), w, -H])
    (nz (Or.inl one_ne_zero)) (nz (Or.inl hb.ne')) (nz (Or.inr (Or.inl w0.ne'))) (by rw [ip3]; ring) (by rw [ip3]; ring) (by rw [ip3, hH]; ring)
    (γ₁ := 1) (γ₂ := -(b * q / H)) (γ₃ := b * z / G) (s := 1 / (b * q)) (t := G / (b * z)) (h := w) (σ := G / (b * q)) (a := A) (b := B) (c := c) (d := c) one_ne_zero (neg_ne_zero.2 (by positivity)) (by positivity)
    (by rw [y1, one_smul]) (by rw [y2, smv, ad3, smv]; exact v3 (by field_simp; rw [hw, hq, hH]; ring) (by field_simp; rw [hw, hq, hH]; ring) (by field_simp; ring)) (g := !₂[κ₀, κ₀ * b, -G]) ?_ (by rw [y4, smv, hκ]; exact v3 (by field_simp) (by field_simp) (by field_simp))
    (by rw [ip3, ip3, E1, E3]; field_simp) (by positivity) (by positivity) w0.le ?_ A0.le c0.le c0.le ?_ ?_ ?_ ?_ ?_ !₂[b, -1, -α] fB f0
    (Or.inl ⟨by rw [ip3]; ring, ?_, ?_⟩) (fun p h1' h0' h4' => ?_) fun p s h1' h0' h4' r1 r0' r4 pr => ?_
  · rw [smv, smv, ad3, ad3, hκ]; exact v3 (by ring) (by field_simp; ring) (by rw [hG]; ring)
  · have : 0 < w * (g - w) / (b ^ 2 * z * q) := by positivity
    linarith
  · rw [iU, i1]
    have i2 := mul_le_mul_of_nonneg_right βB (by positivity : 0 ≤ w * (g - w) / (b ^ 2 * z * q))
    refine le_trans (le_of_eq ?_) i2
    have gq : g - w = b ^ 2 * (z + q) := by rw [hg, hw, ← hM, hq]; ring
    have kz2 : b ^ 2 * z * q = G + w * (b ^ 2 * (z + q)) := by rw [← gq, kzq, hG, hg]; ring
    rw [gq]; field_simp; linear_combination q * kz2
  · rw [ip3, ip3, E2, E3]; exact mul_lt_mul_of_pos_right ac G0
  · rw [ip3, ip3, E2, E3, iU]; have j1 := mul_lt_mul_of_pos_right ac G0; have j2 := mul_le_mul_of_nonneg_right i0 (mul_pos H0 G0).le; linarith
  · rw [ip3, ip3, E2, E3, iU]; have j1 := mul_lt_mul_of_pos_right bc G0; linarith
  · rw [ip3, ip3, E2, E3, iU]; have j1 := mul_lt_mul_of_pos_right bc G0; linarith
  · have f1 : b * b + -1 * -1 + -α * -w = H + α * w := by rw [hH]; ring
    have f2 : b * -(b * w) + -1 * w + -α * -H = H * (α - w) := by linear_combination w * hH
    rw [ip3, ip3, f1, f2]; have := mul_pos A0 (pow_pos F0 2); have := mul_pos (mul_pos H0 αw) F0; linarith
  · have f1 : b * b + -1 * -1 + -α * -w = H + α * w := by rw [hH]; ring
    have f2 : b * -(b * w) + -1 * w + -α * -H = H * (α - w) := by linear_combination w * hH
    rw [ip3, ip3, f1, f2]; rw [div_le_iff₀ F0] at c1; have := mul_le_mul_of_nonneg_right c1 F0.le; linarith
  · have n1 : 0 < 1 + m * w := by positivity
    have n2 : 0 < D + m * w * H := by positivity
    have n3 : H * (H * m) ≤ N := by rw [hN]; have := mul_le_mul_of_nonneg_left Hmv.le H0.le; have := mul_pos w0 U0; linarith
    have n4 : 0 < G * z * (z - H * m) / q := by have := sub_pos.2 Hmv; positivity
    rcases two p h1' h0' h4' with rfl | rfl
    · refine ⟨?_, ?_⟩
      · rw [y0]
        exact inF' 1 b (-(b * w)) 1 (-w) (-(w + G / (b ^ 2 * q))) one_ne_zero hb.ne' (by rw [ip3]; ring) (by rw [ip3]; ring) (by rw [ip3]; ring) (by ring) (by field_simp; ring) (by linarith) (by linarith) (by linarith) (by linarith)
      · rw [pA]
        refine inF' (κ₀ ^ 2) (b * D) (-(b * N)) (b ^ 2 * z ^ 2) (-A) (-B) (by positivity) (by positivity) (by rw [smv, ip3, hD]; ring) (by rw [smv, ip3, hN]; ring) (by rw [smv, ip3, hU, hH]; ring) (by rw [hA]; field_simp) ?_ le_rfl (by linarith) le_rfl (by linarith)
        rw [hB, hX, ← hN]; field_simp; ring
    · refine ⟨?_, ?_⟩
      · rw [y3]
        have j0 : H * m - w ≤ b ^ 2 * t := by rw [kt]; linarith
        have j1 : 0 ≤ b ^ 2 * t * (m * w) := by positivity
        refine inF' 1 (b * (1 + m * w)) (b * (H * m - w)) 1 ((H * m - w) / (1 + m * w)) ((H * m - w - G / (b ^ 2 * q)) / (1 + m * w)) one_ne_zero (by positivity) (by rw [ip3]; ring) (by rw [ip3]; ring) (by rw [ip3]; ring) (by field_simp) (by field_simp) ?_ ?_ ?_ ?_
        · refine le_trans (neg_le_neg wA) ?_
          rw [le_div_iff₀ n1]; have := mul_pos mw w0; have := mul_pos H0 m0; linarith
        · refine le_trans ?_ c2; rw [div_le_iff₀ n1]; linarith
        · refine le_trans (neg_le_neg βB) ?_
          rw [le_div_iff₀ n1]; have := mul_pos mw (by linarith : 0 < w + G / (b ^ 2 * q)); have := mul_pos H0 m0; linarith
        · refine le_trans ?_ c2; rw [div_le_iff₀ n1]; linarith
      · rw [pD]
        have AD : A * D = N := by rw [hA]; field_simp
        have BD : B * D = N + G * z ^ 2 / q := by rw [hB, hX, ← hN]; field_simp
        have e4 : G * z * (z - H * m) / q ≤ G * z ^ 2 / q := by
          refine div_le_div_of_nonneg_right ?_ q0.le; have : 0 < G * z * (H * m) := by positivity
          linarith
        refine inF' (κ₀ ^ 2) (b * (D + m * w * H)) (b * (H * (H * m) - N)) (b ^ 2 * z * (z - H * m)) ((H * (H * m) - N) / (D + m * w * H)) ((H * (H * m) - N - G * z * (z - H * m) / q) / (D + m * w * H)) (by positivity) (by positivity)
          (by rw [smv, ip3, hD, hU, hH]; ring) (by rw [smv, ip3, hN, hU, hH]; ring) (by rw [smv, ip3, hU, hH]; ring) (by field_simp) (by field_simp) ?_ ?_ ?_ ?_
        · rw [le_div_iff₀ n2]; have : 0 < A * (m * w * H) := by positivity
          have : 0 < H * (H * m) := by positivity
          linarith
        · refine le_trans (div_nonpos_of_nonpos_of_nonneg (by linarith) n2.le) c0.le
        · rw [le_div_iff₀ n2]; have : 0 < B * (m * w * H) := by positivity
          have : 0 < H * (H * m) := by positivity
          linarith
        · refine le_trans (div_nonpos_of_nonpos_of_nonneg (by linarith) n2.le) c0.le
  · rcases two p h1' h0' h4' with rfl | rfl <;> rcases two s r1 r0' r4 with rfl | rfl
    · exact (lt_irrefl _ pr).elim
    · rw [pA, pD, y3]; simp only [smv, ip3]
      have i3 : 0 < (κ₀ ^ 2) ^ 3 * (b * D * (b * (D + m * w * H)) * (b ^ 2 * (1 + z * (z - m)))) := by have := sub_pos.2 mz'; positivity
      refine lt_of_lt_of_eq i3 (by rw [hD, hU, hH]; ring)
    · exact absurd pr (by decide)
    · exact (lt_irrefl _ pr).elim

end SecondReturn
